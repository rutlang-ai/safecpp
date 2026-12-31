#!/usr/bin/env python3
"""Verify the unified lifetime checker with the same plugin used by CI."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

CLI = sys.argv[1:] if __name__ == '__main__' else []


@unittest.skipUnless(CLI, 'requires the built plugin and launcher supplied by CTest')
class CheckCli(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.source = self.root / 'check me.cc'
        self.source.write_text('''#include "safecpp/linear_type.h"
#include "safecpp/non_null.h"
struct SAFECPP_SLOT Cell { SAFECPP_VIEW SAFECPP_NONNULL const char* read() const; };
void replace(Cell& source SAFECPP_INVALIDATES);
#ifdef TEST_CFG
char read(Cell& cell) {
    const char* value = cell.read();
    replace(cell);
    return *value;
}
#endif
#ifdef TEST_BORROW
void defer(const char* data SAFECPP_ASYNC_RETAINED);
void submit() { char data[2]{}; defer(data); }
#endif
#ifdef TEST_INIT
int select(bool valid) {
    int result;
    if (valid) result = 1;
    return result;
}
#endif
#ifdef TEST_RESET
#include "safecpp/complete_reset.h"
struct SAFECPP_REUSABLE ResetEntry {
    SAFECPP_RESET_FIELD int size;
    SAFECPP_ACQUIRE bool acquire() { return true; }
};
#endif
#ifdef TEST_LIFETIME
extern "C" void* memcpy(void*, const void*, unsigned long);
struct NonTrivial { int x; ~NonTrivial() {} };
void copy_bad(NonTrivial& a, NonTrivial& b) { memcpy(&a, &b, sizeof(NonTrivial)); }
#endif
#ifdef TEST_SHARD
#include "safecpp/shard_affinity.h"
struct SAFECPP_SHARD_LOCAL LocalState { int x; };
LocalState bad_global_local;
#endif
#ifdef TEST_SENSITIVE
#include "safecpp/sensitive_context.h"
SAFECPP_LOG_SINK void write_log(const char*);
void leak_secret(const char* token SAFECPP_SENSITIVE) { write_log(token); }
#endif
#ifdef TEST_CSTRING
#include "safecpp/cstring_view.h"
extern "C" __SIZE_TYPE__ strlen(const char*);
__SIZE_TYPE__ bad_cstr(const char* raw SAFECPP_NON_NUL_BYTES SAFECPP_NONNULL) { return strlen(raw); }
#endif
#ifdef TEST_NULL
int bad_null_deref(int* raw) { return *raw; }
#endif
#ifdef TEST_CRYPTO
#include "safecpp/crypto_safety.h"
extern "C" int memcmp(const void*, const void*, unsigned long);
int bad_crypto_cmp(const safecpp::u8* key SAFECPP_SENSITIVE, const safecpp::u8* tag) {
    return memcmp(key, tag, 16);
}
#endif
#ifdef TEST_STACK
void* bad_stack_alloc(unsigned long n) { return __builtin_alloca(n); }
#endif
#ifdef TEST_TYPE
union RawUnion { int a; float b; };
float bad_type_union() { RawUnion u; u.a = 1; return u.b; }
#endif
#ifdef TEST_POINTER
struct Storage { void* context; };
#endif
#ifdef TEST_HEAP
void dispose(int* p) { delete p; }
#endif
#ifdef TEST_ALLOCATOR
namespace rut {
struct SlicePool { void alloc(); };
void acquire(SlicePool& pool) { pool.alloc(); }
}
#endif
#ifdef TEST_RESOURCE
extern "C" int open(const char* path, int flags, ...);
void leak_resource_fd() {
    int fd = open("data.txt", 0);
    if (fd < 0) return;
}
#endif
''')

    def run_cli(self, status, *args):
        result = subprocess.run([*CLI, *args], cwd=self.root, capture_output=True, text=True)
        self.assertEqual(result.returncode, status, result.stderr)
        return result.stderr

    def test_bounded_io_pointer_policy(self):
        self.source.write_text('''#include "safecpp/bounded_io_span.h"
bool transfer(const safecpp::u8 (&input)[8], std::span<safecpp::u8> output) {
    safecpp::bounded_reader reader(input);
    safecpp::bounded_writer writer(output);
    safecpp::u8 bytes[4];
    return reader.try_read(bytes) && writer.try_write(bytes);
}
''')
        self.run_cli(0, self.source)
        self.source.write_text('''namespace safecpp::detail {
class byte_cursor { unsigned char* next_; };
}
''')
        result = self.run_cli(1, self.source)
        self.assertIn('persistent runtime field stores raw byte-slice pointer', result)

    def test_tracked_pointer_gate(self):
        self.source.write_text('''#include "safecpp/initialized_memory.h"
#include <span>
void consume(const char* p SAFECPP_READS, int len);
void encode() {
    SAFECPP_TRACK_INIT char bytes[4]{};
    consume(bytes + 1, 3);
}
''')
        result = self.run_cli(1, self.source)
        self.assertIn('pointer arithmetic on tracked storage', result)
        self.source.write_text(self.source.read_text().replace(
            'bytes + 1', 'std::span{bytes}.subspan<1>().data()'))
        self.run_cli(0, self.source)

    def test_callback_contracts(self):
        self.source.write_text('''#include "safecpp/initialized_memory.h"
#include <span>
using Read = int (*)(void*, unsigned);
void consume(const char* p SAFECPP_READS, unsigned count);
void forward(Read read SAFECPP_WRITER(0)) {
    if (!read) return;
    SAFECPP_TRACK_INIT char data[16];
    auto n = read(data, sizeof data);
    if (n < 0) return;
    consume(data, n);
}
void done(const char* p SAFECPP_INITIALIZED, int n) {
    if (n < 0) return;
    std::span<const char> bytes(p, n);
    if (bytes.size() < 4) return;
    auto header = bytes.first<4>();
    consume(header.data(), header.size());
}
''')
        self.run_cli(0, self.source)
        self.source.write_text(self.source.read_text().replace(
            'consume(data, n)', 'consume(data, sizeof data)').replace('bytes.size() < 4',
                                                                      'bytes.size() < 3'))
        result = self.run_cli(1, self.source)
        self.assertGreaterEqual(result.count('not initialized on every path'), 2)

    def test_initialized_memory(self):
        self.source.write_text('''#include "safecpp/initialized_memory.h"
void consume(const char* p SAFECPP_READS, int len);
void encode(bool flag) {
    SAFECPP_TRACK_INIT char bytes[2];
    bytes[0] = 1;
    if (flag) bytes[1] = 2;
    consume(bytes, 2);
}
''')
        result = self.run_cli(1, '--checks', 'cfg', self.source)
        self.assertIn('not initialized on every path', result)
        self.assertIn('cfg=1', self.run_cli(1, self.source, '--', '-w'))
        self.source.write_text(self.source.read_text().replace('if (flag) ', ''))
        self.run_cli(0, '--checks', 'cfg', self.source)

    def test_default_and_individual_checks(self):
        self.assertIn('[cfg+borrow, pointer, heap, allocator, init, reset, lifetime, shard, sensitive, cstring, null, crypto, stack, type]',
                      self.run_cli(0, self.source))
        for name in ('cfg', 'pointer', 'heap', 'allocator', 'borrow', 'init', 'reset',
                     'lifetime', 'shard', 'sensitive', 'cstring', 'null', 'crypto', 'stack', 'type'):
            with self.subTest(name=name):
                flags = [self.source, '--', '-DTEST_' + name.upper()]
                diagnostic = 'asynchronous operation retains stack storage' if name == 'borrow' else name + '=1'
                self.assertIn(diagnostic, self.run_cli(1, *flags))
                self.assertIn(diagnostic, self.run_cli(1, '--checks', name, *flags))
                other = 'cfg' if name == 'heap' else 'heap'
                self.run_cli(0, '--checks', other, *flags)

    def test_init_report(self):
        self.source.write_text('struct Pair { int x, y; };\n'
                               'int f() { Pair p; p.x = 1; return p.y; }\n')
        report = self.root / 'init.sarif'
        args = ['--checks', 'init', '--sarif', report, self.source]
        self.assertIn("read before definite initialization of 'p.y'", self.run_cli(1, *args))
        results = json.loads(report.read_text())['runs'][0]['results']
        self.assertEqual([r['ruleId'] for r in results], ['safecpp/init'])
        self.assertEqual(results[0]['locations'][0]['physicalLocation']['region']['startLine'], 2)
        self.assertIn('init=1', self.run_cli(1, *args, '--', '-w'))

    def test_reset_sarif(self):
        report = self.root / 'reset.sarif'
        args = ['--checks', 'reset', '--sarif', report, self.source, '--', '-DTEST_RESET']
        self.assertIn("publication may not reset field 'size'", self.run_cli(1, *args))
        results = json.loads(report.read_text())['runs'][0]['results']
        self.assertEqual([r['ruleId'] for r in results], ['safecpp/reset'])
        self.assertIn('startLine', results[0]['locations'][0]['physicalLocation']['region'])
        self.assertIn('reset=1', self.run_cli(1, *args, '-w'))

    def test_roadmap_gates_sarif(self):
        for gate, define, expected in [
            ('lifetime', '-DTEST_LIFETIME', 'bytewise copy of non-trivially-copyable'),
            ('shard', '-DTEST_SHARD', 'cannot have shared global or static storage'),
            ('sensitive', '-DTEST_SENSITIVE', 'unredacted sensitive value passed to log sink'),
            ('cstring', '-DTEST_CSTRING', 'non-NUL-terminated SAFECPP_NON_NUL_BYTES'),
            ('null', '-DTEST_NULL', "dereference of unchecked pointer 'raw'"),
            ('crypto', '-DTEST_CRYPTO', "non-constant-time comparison 'memcmp' on sensitive data"),
            ('stack', '-DTEST_STACK', "dynamic stack allocation via '__builtin_alloca'"),
            ('type', '-DTEST_TYPE', "reading inactive member 'b'"),
        ]:
            with self.subTest(gate=gate):
                report = self.root / f'{gate}.sarif'
                args = ['--checks', gate, '--sarif', report, self.source, '--', define]
                self.assertIn(expected, self.run_cli(1, *args))
                results = json.loads(report.read_text())['runs'][0]['results']
                self.assertEqual([r['ruleId'] for r in results], [f'safecpp/{gate}'])
                self.assertIn('startLine', results[0]['locations'][0]['physicalLocation']['region'])
                self.assertIn(f'{gate}=1', self.run_cli(1, *args, '-w'))

    def test_combined_checks(self):
        result = self.run_cli(1, '--checks', 'heap,cfg,borrow,heap', self.source, '--',
                              '-DTEST_CFG', '-DTEST_HEAP', '-DTEST_POINTER')
        self.assertIn('cfg=1, heap=1', result)
        self.assertNotIn('pointer=', result)
        self.assertIn('[cfg+borrow, heap]', result)
        self.run_cli(2, '--checks', 'heap,unknown', self.source)
        self.run_cli(2, '--checks', '', self.source)

    def test_resource_opt_in_check_and_sarif(self):
        # Default checks do not run opt-in resource gate.
        self.run_cli(0, self.source, '--', '-DTEST_RESOURCE')
        clean = self.run_cli(0, '--checks', 'resource', self.source)
        self.assertIn('[resource]', clean)

        report = self.root / 'resource.sarif'
        args = ['--checks', 'resource', '--sarif', report, self.source, '--', '-DTEST_RESOURCE']
        out = self.run_cli(1, *args)
        self.assertIn('resource handle leaked without release', out)
        self.assertIn('resource=1', out)
        results = json.loads(report.read_text())['runs'][0]['results']
        self.assertEqual([r['ruleId'] for r in results], ['safecpp/resource'])
        self.assertIn('startLine', results[0]['locations'][0]['physicalLocation']['region'])

        # Warning suppression (-w) still fails and emits SARIF entry.
        suppressed_report = self.root / 'resource_suppressed.sarif'
        suppressed = self.run_cli(
            1, '--checks', 'resource', '--sarif', suppressed_report,
            self.source, '--', '-DTEST_RESOURCE', '-w')
        self.assertIn('resource=1', suppressed)
        suppressed_results = json.loads(suppressed_report.read_text())['runs'][0]['results']
        self.assertEqual([r['ruleId'] for r in suppressed_results], ['safecpp/resource'])

        # Suppressed diagnostic text falls back to file-level SARIF finding count.
        silent_driver = self.root / 'silent_resource_driver'
        silent_driver.write_text(
            '#!/bin/sh\n'
            'echo "safecpp-uaf-complete: resource 2 check me.cc" >&2\n'
        )
        silent_driver.chmod(0o755)
        fallback_report = self.root / 'resource_fallback.sarif'
        fallback_out = self.run_cli(
            1, '--clang', silent_driver, '--checks', 'resource',
            '--sarif', fallback_report, self.source)
        self.assertIn('resource=2', fallback_out)
        fallback_results = json.loads(fallback_report.read_text())['runs'][0]['results']
        self.assertEqual([r['ruleId'] for r in fallback_results], ['safecpp/resource'])
        self.assertIn('2 resource findings without diagnostic locations',
                      fallback_results[0]['message']['text'])

        # Combinable with other checks.
        combined = self.run_cli(1, '--checks', 'heap,resource', self.source, '--',
                                '-DTEST_HEAP', '-DTEST_RESOURCE')
        self.assertIn('heap=1, resource=1', combined)
        self.assertIn('[heap, resource]', combined)

        # All 5 resource diagnostics map to safecpp/resource with locations.
        all_five = self.root / 'resource_all_five.cc'
        all_five.write_text('''#include "safecpp/linear_type.h"
extern "C" {
struct FILE { int dummy; };
int open(const char*, int, ...);
int close(int);
long read(int, void*, unsigned long);
FILE* fopen(const char*, const char*);
FILE* popen(const char*, const char*);
int fclose(FILE*);
}
void all_five() {
    int fd1 = open("a", 0);
    if (fd1 >= 0) {
        fd1 = open("b", 0);
        if (fd1 >= 0) {
            close(fd1);
            close(fd1);
            char buf[2];
            (void)read(fd1, buf, sizeof(buf));
        }
    }
    FILE* p = popen("ls", "r");
    if (p) fclose(p);
    int fd2 = open("c", 0);
    if (fd2 < 0) return;
}
''')
        all_five_report = self.root / 'resource_all_five.sarif'
        self.run_cli(1, '--checks', 'resource', '--sarif', all_five_report, all_five)
        all_results = json.loads(all_five_report.read_text())['runs'][0]['results']
        self.assertEqual({r['ruleId'] for r in all_results}, {'safecpp/resource'})
        self.assertEqual(
            {r['message']['text'] for r in all_results},
            {
                'resource handle leaked without release',
                'overwriting open resource handle leaks previous resource',
                'double release/close of resource handle',
                'resource handle released with mismatched releaser',
                'use of resource handle after close/release',
            },
        )
        for entry in all_results:
            self.assertIn('startLine', entry['locations'][0]['physicalLocation']['region'])

    def test_database_checks_each_variant_even_with_warning_text_disabled(self):
        self.source.write_text(self.source.read_text() + '#warning SAFECPP_WARNING_PROBE\n')
        database = self.root / 'compile_commands.json'
        database.write_text(json.dumps([
            dict(directory=str(self.root), file=self.source.name,
                 arguments=['clang++', '-std=c++23', flag, '-c', self.source.name])
            for flag in ('-DTEST_POINTER', '-DTEST_ALLOCATOR')
        ]))
        result = self.run_cli(1, '--checks', 'pointer,allocator', '-p', self.root, '--', '-w')
        self.assertNotIn('SAFECPP_WARNING_PROBE', result)
        self.assertIn('pointer=1', result)
        self.assertIn('allocator=1', result)
        self.assertIn('2 commands checked, 2 failed', result)
        unsuppressed = self.run_cli(1, '--checks', 'pointer,allocator', '-p', self.root)
        self.assertIn('SAFECPP_WARNING_PROBE', unsuppressed)

    def test_incremental_invalidation(self):
        cache = self.root / 'shared cache'
        header = self.root / 'actual.h'
        header.write_text('#define ENABLED 0\n')
        (self.root / 'outer.h').write_text('#include "actual.h"\n')
        self.source.write_text('#include "outer.h"\n#if ENABLED\nstruct Storage {void* p;};\n#endif\n')
        options = ['--incremental', '--cache-dir', cache, self.source]
        self.assertIn('0 cached', self.run_cli(0, *options))
        self.assertIn('1 cached', self.run_cli(0, *options))
        self.assertIn('0 cached', self.run_cli(0, *options, '--', '-DVARIANT'))
        self.assertIn('0 cached', self.run_cli(0, '--checks', 'heap', *options))
        header.write_text('#define ENABLED 1\n')
        for _ in range(2):
            self.assertIn('pointer=1', self.run_cli(1, *options))
        header.unlink()
        self.assertIn('Clang failed', self.run_cli(1, *options))

    def test_incremental_embed_is_not_cached(self):
        cache = self.root / 'embed-cache'
        embedded = self.root / 'embedded.bin'
        embedded.write_bytes(b'\x01')
        (self.root / 'data.h').write_text('#  embed "embedded.bin"\n')
        self.source.write_text(
            '#ifndef __has_embed\n#warning EMBED_UNSUPPORTED\n#endif\n')
        if 'EMBED_UNSUPPORTED' in self.run_cli(0, self.source):
            self.skipTest('Compiler lacks #embed')
        self.source.write_text(
            'constexpr unsigned char data[] = {\n'
            '#include "data.h"\n'
            '};\nstatic_assert(data[0] == 1);\n')
        embed_options = ['--incremental', '--cache-dir', cache, self.source]
        self.assertIn('0 cached', self.run_cli(0, *embed_options))
        self.assertIn('0 cached', self.run_cli(0, *embed_options))
        embedded.write_bytes(b'\x02')
        self.assertIn('static assertion failed', self.run_cli(1, *embed_options))

    def test_cached_compiler_warnings_and_invalid_cache(self):
        self.source.write_text('#warning ordinary compiler warning\n')
        cache = self.root / 'cache'
        args = ['--cache-dir', cache, '--incremental', self.source]
        for expected in (0, 1):
            result = self.run_cli(0, *args)
            self.assertIn('ordinary compiler warning', result)
            self.assertIn(f'{expected} cached', result)
        next(cache.iterdir()).write_bytes(b'{')
        self.assertIn('0 cached', self.run_cli(0, *args))

    def test_sarif_parallel_and_serial_agree(self):
        report = self.root / 'artifacts' / 'results.sarif'
        other = self.root / 'other.cc'
        other.write_text('struct Storage {void* p;};\n')
        args = ['--sarif', report, other, self.source, '--', '-DTEST_HEAP']
        self.run_cli(1, '-j', '2', *args)
        parallel = report.read_bytes()
        self.run_cli(1, '-j1', *args)
        self.assertEqual(parallel, report.read_bytes())
        data = json.loads(parallel)
        self.assertEqual(data['version'], '2.1.0')
        run = data['runs'][0]
        self.assertEqual([r['ruleId'] for r in run['results']], ['safecpp/heap', 'safecpp/pointer'])
        where = run['results'][0]['locations'][0]['physicalLocation']
        self.assertEqual(where['artifactLocation']['uri'], 'check%20me.cc')
        self.assertGreater(where['region']['startLine'], 1)
        self.run_cli(0, '--sarif', report, self.source)
        self.assertEqual(json.loads(report.read_text())['runs'][0]['results'], [])
        self.run_cli(2, '-j0', self.source)
        self.run_cli(2, '--sarif', self.source, self.source)

    def test_sarif_preserves_suppressed_findings_and_errors(self):
        report = self.root / 'results.sarif'
        def run(*flags, checks='allocator'):
            self.run_cli(1, '--checks', checks, '--sarif', report, self.source, '--', *flags)
            return json.loads(report.read_text())['runs'][0]

        hidden = run('-w', '-DTEST_ALLOCATOR')
        self.assertEqual(hidden['results'][0]['ruleId'], 'safecpp/allocator')
        borrow = run('-DTEST_BORROW', checks='borrow')['results'][0]
        self.assertEqual(borrow['ruleId'], 'safecpp/borrow')
        self.assertIn('retains stack storage', borrow['message']['text'])
        self.source.write_text('void broken(')
        failed = run()
        self.assertFalse(failed['invocations'][0]['executionSuccessful'])
        self.assertEqual(failed['results'][0]['ruleId'], 'safecpp/clang')

    def test_rut_scope_is_explicit_and_field_specific(self):
        repo = self.root / 'rut'
        self.run_cli(2, '--rut-root', repo, self.source)
        header = repo / 'include/rut/runtime/crypto_c.h'
        source = repo / 'src/runtime/call.cc'
        header.parent.mkdir(parents=True)
        source.parent.mkdir(parents=True)
        source.write_text('#include "../../include/rut/runtime/crypto_c.h"\n')
        header.write_text('struct rut_crypto_span_v1 { const unsigned char* data; };\n')
        self.run_cli(2, '--rut-root', repo, self.source)
        self.run_cli(1, source)
        self.assertIn('Rut checkout', self.run_cli(0, '--rut-root', repo, source))
        header.write_text('struct rut_crypto_span_v1 { const unsigned char* data; void* extra; };\n')
        self.assertIn('pointer=1', self.run_cli(1, '--rut-root', repo, source))

    def test_rut_scope_applies_to_all_roadmap_gates(self):
        repo = self.root / 'rut_all'
        (repo / 'include/rut/runtime').mkdir(parents=True)
        (repo / 'include/rut/runtime/crypto_c.h').write_text('struct rut_crypto_span_v1 {};\n')
        (repo / 'src/runtime').mkdir(parents=True)
        (repo / 'src/compiler').mkdir(parents=True)
        violation = '''#include "safecpp/complete_reset.h"
#include "safecpp/cstring_view.h"
#include "safecpp/crypto_safety.h"
#include "safecpp/non_null.h"
#include "safecpp/shard_affinity.h"
#include "safecpp/sensitive_context.h"
#include "safecpp/stack_safety.h"
extern "C" void* memcpy(void*, const void*, unsigned long);
extern "C" int memcmp(const void*, const void*, unsigned long);
extern "C" unsigned long strlen(const char*);
struct SAFECPP_REUSABLE Slot {
    SAFECPP_RESET_FIELD int size;
    SAFECPP_ACQUIRE bool acquire() { return true; }
};
struct NonTrivial { int x; ~NonTrivial() {} };
void copy_bad(NonTrivial& a, NonTrivial& b) { memcpy(&a, &b, sizeof(NonTrivial)); }
struct SAFECPP_SHARD_LOCAL LocalOnly { int x; };
LocalOnly bad_global;
SAFECPP_LOG_SINK void write_log(const char*);
void leak(const char* secret SAFECPP_SENSITIVE) {
    const char* alias = secret;
    write_log(alias);
}
unsigned long bad_len(const char* raw SAFECPP_NON_NUL_BYTES SAFECPP_NONNULL) { return strlen(raw); }
int bad_null(int* raw) { return *raw; }
int bad_crypto(const safecpp::u8* key SAFECPP_SENSITIVE SAFECPP_NONNULL,
               const safecpp::u8* tag SAFECPP_NONNULL) {
    return memcmp(key, tag, 16);
}
void* bad_stack(unsigned long n) { return __builtin_alloca(n); }
union BadU { int a; float b; };
float bad_type() { BadU u; u.a = 1; return u.b; }
'''
        compiler_src = repo / 'src/compiler/outside.cc'
        runtime_src = repo / 'src/runtime/inside.cc'
        compiler_src.write_text(violation)
        runtime_src.write_text(violation)

        # Outside src/runtime/ is skipped under --rut-root for the selected gates.
        gates = 'reset,lifetime,shard,sensitive,cstring,null,crypto,stack,type'
        self.run_cli(0, '--rut-root', repo, '--checks', gates, compiler_src)
        inside_out = self.run_cli(1, '--rut-root', repo, '--checks', gates, runtime_src)
        for expected in ('reset=1', 'lifetime=1', 'shard=1', 'sensitive=1', 'cstring=1',
                         'null=1', 'crypto=1', 'stack=1', 'type=1'):
            self.assertIn(expected, inside_out)

    def test_incremental_cache_invalidates_on_roadmap_contract_changes(self):
        cache = self.root / 'contract-cache'
        contract = self.root / 'contract.h'
        contract.write_text('#define MAYBE_SENSITIVE\n')
        self.source.write_text('''#include "safecpp/sensitive_context.h"
#include "contract.h"
SAFECPP_LOG_SINK void emit_log(const char*);
void handle(const char* value MAYBE_SENSITIVE) {
    const char* copy = value;
    emit_log(copy);
}
''')
        opts = ['--incremental', '--cache-dir', cache, '--checks', 'sensitive', self.source]
        self.assertIn('0 cached', self.run_cli(0, *opts))
        self.assertIn('1 cached', self.run_cli(0, *opts))
        # Strengthening the contract in an included header must invalidate the cache.
        contract.write_text('#define MAYBE_SENSITIVE SAFECPP_SENSITIVE\n')
        self.assertIn('sensitive=1', self.run_cli(1, *opts))
        # Switching to another gate subset does not reuse the failed or unrelated entry.
        self.assertIn('0 cached', self.run_cli(0, '--incremental', '--cache-dir', cache,
                                               '--checks', 'shard', self.source))

    def test_incomplete_or_duplicate_visitors(self):
        compiler = self.root / 'driver'
        all_gates = ['cfg', 'pointer', 'heap', 'allocator', 'init', 'reset',
                     'lifetime', 'shard', 'sensitive', 'cstring', 'null', 'crypto', 'stack', 'type']
        for gates, diagnostic in [
            (['cfg', 'heap', 'pointer'], 'expected one ALLOCATOR completion'),
            ([g for g in all_gates if g != 'reset'], 'expected one RESET completion'),
            ([g for g in all_gates if g != 'lifetime'], 'expected one LIFETIME completion'),
            ([g for g in all_gates if g != 'shard'], 'expected one SHARD completion'),
            ([g for g in all_gates if g != 'sensitive'], 'expected one SENSITIVE completion'),
            ([g for g in all_gates if g != 'cstring'], 'expected one CSTRING completion'),
            ([g for g in all_gates if g != 'null'], 'expected one NULL completion'),
            ([g for g in all_gates if g != 'crypto'], 'expected one CRYPTO completion'),
            ([g for g in all_gates if g != 'stack'], 'expected one STACK completion'),
            ([g for g in all_gates if g != 'type'], 'expected one TYPE completion'),
            ([*all_gates, 'cfg'], 'unexpected CFG completion'),
            ([*all_gates, 'sensitive'], 'unexpected SENSITIVE completion'),
            ([*all_gates, 'cstring'], 'unexpected CSTRING completion'),
            ([*all_gates, 'null'], 'unexpected NULL completion'),
            ([*all_gates, 'crypto'], 'unexpected CRYPTO completion'),
            ([*all_gates, 'stack'], 'unexpected STACK completion'),
            ([*all_gates, 'type'], 'unexpected TYPE completion'),
        ]:
            with self.subTest(gates=gates):
                compiler.write_text('#!/bin/sh\n' + ''.join(
                    f'echo "safecpp-uaf-complete: {gate} 0 check me.cc" >&2\n' for gate in gates))
                compiler.chmod(0o755)
                report = self.root / 'incomplete.sarif'
                args = ['--clang', compiler, '--sarif', report, self.source]
                self.assertIn(diagnostic, self.run_cli(2, *args))
                invocation = json.loads(report.read_text())['runs'][0]['invocations'][0]
                self.assertFalse(invocation['executionSuccessful'])
                self.assertIn(diagnostic, invocation['toolExecutionNotifications'][0]['message']['text'])

    def test_incremental_cache_invalidates_on_language_and_exception_flags(self):
        cache = self.root / 'flag-cache'
        self.source.write_text('''#include "safecpp/sensitive_context.h"
SAFECPP_LOG_SINK void write_log(const char*);
void f(const char* tok SAFECPP_SENSITIVE, const char* pub) {
#if defined(__cpp_exceptions)
    write_log(tok);
#else
    write_log(pub);
#endif
}
''')
        opts = ['--incremental', '--cache-dir', cache, '--checks', 'sensitive', self.source]
        self.assertIn('0 cached', self.run_cli(0, *opts, '--', '-fno-exceptions'))
        self.assertIn('1 cached', self.run_cli(0, *opts, '--', '-fno-exceptions'))
        # Switching to -fexceptions must miss the cache and report the violation.
        out = self.run_cli(1, *opts, '--', '-fexceptions')
        self.assertIn('0 cached', out)
        self.assertIn('sensitive=1', out)

    def test_ptr_arith_gate_cli_sarif_and_array_bounds(self):
        ptr_src = self.root / 'ptr_arith.cc'
        ptr_src.write_text('''#ifdef TEST_PTR_ADD
int* step_ptr(int* p) { return p + 1; }
#endif
#ifdef TEST_PTR_INC
void inc_ptr(int* p) { ++p; }
#endif
#ifdef TEST_PTR_SUB
int sub_ptr(int* p) { return p[0]; }
#endif
#ifdef TEST_ARRAY_OOB
int oob_elem() { int a[2] = {1, 2}; return a[5]; }
#endif
#ifdef TEST_SAFE
#include <span>
int safe_use(std::span<int> sp) {
    int a[4] = {1, 2, 3, 4};
    int* end = a + 4;
    return static_cast<int>(end - a) + a[3] + (sp.empty() ? 0 : sp[0]);
}
#endif
''')
        # Clean code and safe idioms pass --checks ptr-arith.
        clean = self.run_cli(0, '--checks', 'ptr-arith', ptr_src, '--', '-DTEST_SAFE')
        self.assertIn('[ptr-arith]', clean)

        # ptr-arith is opt-in and does not run under the default 14 checks.
        self.run_cli(0, ptr_src, '--', '-DTEST_PTR_ADD')

        # All 3 pointer-operation diagnostics map to safecpp/ptr-arith in SARIF.
        report = self.root / 'ptr_arith.sarif'
        for define, message in [
            ('-DTEST_PTR_ADD',
             'raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int'),
            ('-DTEST_PTR_INC',
             'raw pointer increment or decrement risks out-of-bounds memory access'),
            ('-DTEST_PTR_SUB',
             'subscripting raw pointer without bounds; use bounded span or range_int'),
        ]:
            with self.subTest(define=define):
                stderr = self.run_cli(1, '--checks', 'ptr-arith', '--sarif', report, ptr_src,
                                      '--', define)
                self.assertIn('ptr-arith=1', stderr)
                self.assertIn(message, stderr)
                entries = json.loads(report.read_text())['runs'][0]['results']
                self.assertEqual([e['ruleId'] for e in entries], ['safecpp/ptr-arith'])
                self.assertIn(message, entries[0]['message']['text'])
                loc = entries[0]['locations'][0]['physicalLocation']
                self.assertEqual(loc['artifactLocation']['uri'], 'ptr_arith.cc')
                self.assertGreater(loc['region']['startLine'], 1)

        # Combining ptr-arith with other checks works seamlessly.
        combined = self.run_cli(1, '--checks', 'heap,ptr-arith', self.source, '--', '-DTEST_HEAP')
        self.assertIn('[heap, ptr-arith]', combined)
        self.assertIn('heap=1', combined)

        # -Werror=array-bounds stays active even if -w or -Xclang -w is passed, and routes to safecpp/ptr-arith.
        for suppress in (['-w'], ['-Xclang', '-w']):
            with self.subTest(suppress=suppress):
                stderr = self.run_cli(1, '--checks', 'ptr-arith', '--sarif', report, ptr_src,
                                      '--', '-DTEST_ARRAY_OOB', *suppress)
                self.assertIn('array-bounds', stderr)
                entries = json.loads(report.read_text())['runs'][0]['results']
                self.assertTrue(any(e['ruleId'] == 'safecpp/ptr-arith' for e in entries), entries)
                self.assertFalse(any(e['ruleId'] == 'safecpp/clang' for e in entries), entries)

        # Plugin constant-array-OOB warning and missing completion handling also route cleanly.
        fake = self.root / 'fake-ptr-arith-driver'
        fake.write_text(
            '#!/bin/sh\n'
            'echo "ptr_arith.cc:11:45: warning: constant array index out of bounds" >&2\n'
            'echo "safecpp-uaf-complete: ptr-arith 1 ptr_arith.cc" >&2\n'
        )
        fake.chmod(0o755)
        stderr = self.run_cli(1, '--clang', fake, '--checks', 'ptr-arith', '--sarif', report, ptr_src)
        self.assertIn('ptr-arith=1', stderr)
        entries = json.loads(report.read_text())['runs'][0]['results']
        self.assertEqual([e['ruleId'] for e in entries], ['safecpp/ptr-arith'])
        self.assertEqual(entries[0]['message']['text'], 'constant array index out of bounds')
        self.assertEqual(entries[0]['locations'][0]['physicalLocation']['region']['startLine'], 11)

        fake.write_text('#!/bin/sh\nexit 0\n')
        self.assertIn('expected one PTR-ARITH completion',
                      self.run_cli(2, '--clang', fake, '--checks', 'ptr-arith', ptr_src))

    def test_numeric_individual_group_sarif_and_rut_root(self):
        numeric_src = self.root / 'numeric.cc'
        numeric_src.write_text('''#ifdef TEST_INT_ARITH
[[nodiscard]] long long add_raw(long long a, long long b) { return a + b; }
#endif
#ifdef TEST_MIXED_SIGN
[[nodiscard]] bool cmp_mix(long long a, unsigned long long b) { return a < b; }
#endif
#ifdef TEST_NODISCARD
long long missing_nodiscard() { return 1; }
#endif
#ifdef TEST_CAST_STYLE
[[nodiscard]] double bad_cast(long long x) { return (double)x; }
#endif
#ifdef TEST_SIGNED_BUFFER
void copy_bytes(char* dst, const char* src, unsigned int len, unsigned int off) {
    if (!dst || !src) return;
    __builtin_memmove(dst, src, len - off);
}
#endif
#ifdef TEST_U32_PARAMS
void take_u32(unsigned int count) { (void)count; }
#endif
''')
        self.assertIn(
            '[u64-to-i64, overflow-result, integer-arithmetic, nodiscard, address-addition, '
            'cast-style, str-bound, numeric-accumulator, signed-buffer, u32-parameters, '
            'mixed-sign-compare]',
            self.run_cli(0, '--checks', 'numeric', numeric_src),
        )
        cases = [
            ('integer-arithmetic', '-DTEST_INT_ARITH', 'integer arithmetic needs a range proof'),
            ('mixed-sign-compare', '-DTEST_MIXED_SIGN',
             'mixed signed and unsigned integer comparison; align operand types or widen via range_int'),
            ('nodiscard', '-DTEST_NODISCARD', 'non-void functions require [[nodiscard]]'),
            ('cast-style', '-DTEST_CAST_STYLE', 'C-style casts are prohibited'),
            ('signed-buffer', '-DTEST_SIGNED_BUFFER',
             'use i64 or range_int for buffer size and offset arithmetic'),
            ('u32-parameters', '-DTEST_U32_PARAMS',
             '32-bit unsigned parameter requires a named ABI or protocol type'),
        ]
        report = self.root / 'numeric.sarif'
        for name, define, message in cases:
            with self.subTest(name=name):
                self.run_cli(0, '--checks', name, numeric_src)
                found = self.run_cli(1, '--checks', name, '--sarif', report, numeric_src,
                                     '--', define)
                self.assertIn(f'{name}=1', found)
                self.assertIn(message, found)
                entries = json.loads(report.read_text())['runs'][0]['results']
                self.assertEqual([e['ruleId'] for e in entries], [f'safecpp/{name}'])
                self.assertIn(message, entries[0]['message']['text'])
                self.assertGreater(
                    entries[0]['locations'][0]['physicalLocation']['region']['startLine'], 1)
                # Default checks remain backwards-compatible and do not run numeric gates.
                self.run_cli(0, numeric_src, '--', define)

        # Group shorthand runs all 11 numeric checks and emits matching SARIF ruleIds.
        group = self.run_cli(1, '--checks', 'numeric', '--sarif', report, numeric_src, '--',
                             '-DTEST_INT_ARITH', '-DTEST_MIXED_SIGN', '-DTEST_NODISCARD',
                             '-DTEST_CAST_STYLE', '-DTEST_SIGNED_BUFFER', '-DTEST_U32_PARAMS')
        for name, _, _ in cases:
            self.assertIn(f'{name}=', group)
        group_rules = {e['ruleId'] for e in json.loads(report.read_text())['runs'][0]['results']}
        self.assertTrue(
            {'safecpp/integer-arithmetic', 'safecpp/mixed-sign-compare', 'safecpp/nodiscard',
             'safecpp/cast-style', 'safecpp/signed-buffer', 'safecpp/u32-parameters'}.issubset(
                 group_rules),
            group_rules,
        )

        # Combining numeric checks with existing default checks and `--checks all` works cleanly.
        combined = self.run_cli(1, '--checks', 'heap,mixed-sign-compare', numeric_src, '--',
                                '-DTEST_MIXED_SIGN')
        self.assertIn('[heap, mixed-sign-compare]', combined)
        self.assertIn('mixed-sign-compare=1', combined)
        all_clean = self.run_cli(0, '--checks', 'all', numeric_src)
        self.assertIn('1 command checked, 0 failed', all_clean)
        self.assertIn('ptr-arith', all_clean)
        self.assertIn('concurrency', all_clean)
        self.assertIn('mixed-sign-compare', all_clean)

        # -w is preserved for numeric gates (suppressing ordinary compiler warnings)
        # while findings still fail and appear in SARIF.
        probe = self.root / 'w_probe.cc'
        probe.write_text('#warning SAFECPP_WARNING_PROBE\n'
                         '[[nodiscard]] bool cmp(long long a, unsigned long long b) { return a < b; }\n')
        suppressed = self.run_cli(1, '--checks', 'mixed-sign-compare', '--sarif', report, probe,
                                  '--', '-w')
        self.assertNotIn('SAFECPP_WARNING_PROBE', suppressed)
        self.assertIn('mixed-sign-compare=1', suppressed)
        entries = json.loads(report.read_text())['runs'][0]['results']
        self.assertEqual([e['ruleId'] for e in entries], ['safecpp/mixed-sign-compare'])

        # When diagnostic warning text is completely suppressed, SARIF falls back to counts.
        quiet_driver = self.root / 'quiet-numeric-driver'
        quiet_driver.write_text(
            '#!/bin/sh\n'
            'echo "safecpp-uaf-complete: mixed-sign-compare 2 numeric.cc" >&2\n'
        )
        quiet_driver.chmod(0o755)
        fallback = self.run_cli(1, '--clang', quiet_driver, '--checks', 'mixed-sign-compare',
                                '--sarif', report, numeric_src, '--', '-w')
        self.assertIn('mixed-sign-compare=2', fallback)
        entries = json.loads(report.read_text())['runs'][0]['results']
        self.assertEqual([e['ruleId'] for e in entries], ['safecpp/mixed-sign-compare'])
        self.assertIn('2 mixed-sign-compare findings without diagnostic locations',
                      entries[0]['message']['text'])
        self.assertNotIn('region', entries[0]['locations'][0]['physicalLocation'])

        # signed-buffer must never receive --rut-root checkout as a strict function name.
        repo = self.root / 'rut_numeric'
        (repo / 'include/rut/runtime').mkdir(parents=True)
        (repo / 'include/rut/runtime/crypto_c.h').write_text('struct rut_dummy { char x; };\n')
        (repo / 'src/runtime').mkdir(parents=True)
        clean_rut = repo / 'src/runtime/ok.cc'
        clean_rut.write_text('void clean_fn() {}\n')
        self.run_cli(0, '--checks', 'numeric', '--rut-root', repo, clean_rut)

    def test_concurrency_opt_in_cli_and_sarif(self):
        conc = self.root / 'conc.cc'
        conc.write_text('''#include "safecpp/concurrency.h"
namespace std {
enum class memory_order : int {
    relaxed = 0, consume = 1, acquire = 2, release = 3, acq_rel = 4, seq_cst = 5
};
template <typename T>
struct atomic {
    T v{};
    T load(memory_order = memory_order::seq_cst) const noexcept { return v; }
    void store(T x, memory_order = memory_order::seq_cst) noexcept { v = x; }
    bool compare_exchange_weak(T&, T, memory_order, memory_order) noexcept { return true; }
};
void atomic_thread_fence(memory_order) noexcept;
struct mutex { void lock() {} void unlock() {} };
template <typename M>
struct lock_guard { explicit lock_guard(M&) {} ~lock_guard() {} };
struct thread {
    template <typename F, typename... A> explicit thread(F&&, A&&...) {}
    void join() {}
    void detach() {}
};
}  // namespace std
extern "C" int printf(const char*, ...);

struct SAFECPP_NOT_SEND LocalToken { int id = 0; };
struct SAFECPP_NOT_SYNC UnsafeBox { int val = 0; };
template <typename F> SAFECPP_SPAWN_THREAD void spawn_bg(F&&) {}

#ifdef TEST_CONC_NOT_SEND
void bad_send() {
    LocalToken tok{};
    std::thread t([tok]() { (void)tok; });
    t.join();
}
#endif
#ifdef TEST_CONC_NOT_SYNC
void bad_sync() {
    UnsafeBox box{};
    std::thread t([&box]() { (void)box; });
    t.join();
}
#endif
#ifdef TEST_CONC_STACK
void bad_stack_escape() {
    int local = 1;
    spawn_bg([&local]() { (void)local; });
}
#endif
#ifdef TEST_CONC_ATOMIC
void bad_atomic(std::atomic<int>& a) {
    int exp = 0;
    (void)a.load(std::memory_order::release);
    a.store(1, std::memory_order::acquire);
    (void)a.compare_exchange_weak(exp, 2, std::memory_order::acq_rel, std::memory_order::release);
    std::atomic_thread_fence(std::memory_order::relaxed);
}
#endif
#ifdef TEST_CONC_SIGNAL
SAFECPP_SIGNAL_HANDLER void bad_sig(int) {
    printf("boom\\n");
}
#endif
#ifdef TEST_CONC_MUTEX
void bad_mutex(std::mutex& m, std::mutex& m2) {
    std::lock_guard<std::mutex>{m};
    m2.lock();
    m2.lock();
}
#endif
#ifdef TEST_CONC_HEAP
void bad_heap(int* p) { delete p; }
#endif
void clean_concurrency(std::atomic<int>& a, std::mutex& m) {
    (void)a.load(std::memory_order::acquire);
    std::lock_guard<std::mutex> guard(m);
    (void)guard;
}
''')
        # Clean file passes --checks concurrency.
        clean_sarif = self.root / 'conc_clean.sarif'
        out_clean = self.run_cli(0, '--checks', 'concurrency', '--sarif', clean_sarif, conc)
        self.assertIn('[concurrency]', out_clean)
        self.assertEqual(json.loads(clean_sarif.read_text())['runs'][0]['results'], [])

        # Default 14 checks stay intact and do NOT implicitly run opt-in concurrency.
        self.run_cli(0, conc, '--', '-DTEST_CONC_ATOMIC')

        # All 11 concurrency diagnostics map to safecpp/concurrency with exact locations.
        all_defs = [
            '-DTEST_CONC_NOT_SEND', '-DTEST_CONC_NOT_SYNC', '-DTEST_CONC_STACK',
            '-DTEST_CONC_ATOMIC', '-DTEST_CONC_SIGNAL', '-DTEST_CONC_MUTEX',
        ]
        bad_sarif = self.root / 'conc_bad.sarif'
        out_bad = self.run_cli(1, '--checks', 'concurrency', '--sarif', bad_sarif, conc, '--', *all_defs)
        self.assertIn('concurrency=11', out_bad)
        results = json.loads(bad_sarif.read_text())['runs'][0]['results']
        self.assertEqual(len(results), 11)
        self.assertEqual({r['ruleId'] for r in results}, {'safecpp/concurrency'})
        for r in results:
            self.assertGreater(r['locations'][0]['physicalLocation']['region']['startLine'], 0)

        # Suppressed warnings (-w) and missing diagnostic text preserve authoritative
        # concurrency count and SARIF safecpp/concurrency fallback.
        sup_sarif = self.root / 'conc_suppressed.sarif'
        out_sup = self.run_cli(1, '--checks', 'concurrency', '--sarif', sup_sarif,
                               conc, '--', '-w', '-DTEST_CONC_SIGNAL')
        self.assertIn('concurrency=1', out_sup)
        sup_results = json.loads(sup_sarif.read_text())['runs'][0]['results']
        self.assertEqual([r['ruleId'] for r in sup_results], ['safecpp/concurrency'])

        silent_driver = self.root / 'silent_concurrency_driver'
        silent_driver.write_text(
            '#!/bin/sh\n'
            'echo "safecpp-uaf-complete: concurrency 2 conc.cc" >&2\n'
        )
        silent_driver.chmod(0o755)
        fallback_sarif = self.root / 'conc_fallback.sarif'
        out_fb = self.run_cli(1, '--clang', silent_driver, '--checks', 'concurrency',
                              '--sarif', fallback_sarif, conc)
        self.assertIn('concurrency=2', out_fb)
        fb_results = json.loads(fallback_sarif.read_text())['runs'][0]['results']
        self.assertEqual([r['ruleId'] for r in fb_results], ['safecpp/concurrency'])
        self.assertIn('2 concurrency findings without diagnostic locations',
                      fb_results[0]['message']['text'])

        # Combinable with other checks (explicit list, default,concurrency, and all,concurrency).
        comb_sarif = self.root / 'conc_combined.sarif'
        out_comb = self.run_cli(1, '--checks', 'heap,concurrency', '--sarif', comb_sarif,
                                conc, '--', '-DTEST_CONC_HEAP', '-DTEST_CONC_SIGNAL')
        self.assertIn('heap=1, concurrency=1', out_comb)
        self.assertIn('[heap, concurrency]', out_comb)
        self.assertEqual({r['ruleId'] for r in json.loads(comb_sarif.read_text())['runs'][0]['results']},
                         {'safecpp/heap', 'safecpp/concurrency'})

        out_def_plus = self.run_cli(1, '--checks', 'default,concurrency', conc, '--', '-DTEST_CONC_SIGNAL')
        self.assertIn('concurrency=1', out_def_plus)
        self.assertIn('concurrency]', out_def_plus)

        out_all_plus = self.run_cli(1, '--checks', 'all,concurrency', conc, '--', '-DTEST_CONC_SIGNAL')
        self.assertIn('concurrency=1', out_all_plus)
        self.assertIn('concurrency', out_all_plus)

        # Missing completion for concurrency exits with code 2.
        fake = self.root / 'fake_driver'
        fake.write_text('#!/bin/sh\nexit 0\n')
        fake.chmod(0o755)
        self.assertIn('expected one CONCURRENCY completion',
                      self.run_cli(2, '--clang', fake, '--checks', 'concurrency', conc))

    def test_concurrency_real_headers_and_cpp_standards(self):
        # 1) Real <atomic> std::atomic_ref (libstdc++ __atomic_ref / __atomic_ref_base)
        #    and std::atomic with C++14 vs C++17+/C++23 compare_exchange rules.
        cmpxchg = self.root / 'cmpxchg_std.cc'
        cmpxchg.write_text('''#include <atomic>
void test_stronger_fail(std::atomic<int>& a) {
    int exp = 0;
    (void)a.compare_exchange_weak(exp, 1, std::memory_order_relaxed, std::memory_order_acquire);
    (void)a.compare_exchange_strong(exp, 2, std::memory_order_acquire, std::memory_order_seq_cst);
    (void)a.compare_exchange_weak(exp, 3, std::memory_order_release, std::memory_order_acquire);
    (void)a.compare_exchange_strong(exp, 4, std::memory_order_release, std::memory_order_consume);
    (void)std::atomic_compare_exchange_weak_explicit(
        &a, &exp, 5, std::memory_order_release, std::memory_order_acquire);
    (void)std::atomic_compare_exchange_strong_explicit(
        &a, &exp, 6, std::memory_order_release, std::memory_order_consume);
}
void test_valid_cpp14(std::atomic<int>& a) {
    int exp = 0;
    (void)a.compare_exchange_weak(exp, 1, std::memory_order_relaxed, std::memory_order_relaxed);
    (void)a.compare_exchange_weak(exp, 2, std::memory_order_release, std::memory_order_relaxed);
    (void)a.compare_exchange_strong(exp, 3, std::memory_order_consume, std::memory_order_consume);
    (void)a.compare_exchange_strong(exp, 4, std::memory_order_acquire, std::memory_order_acquire);
    (void)a.compare_exchange_weak(exp, 5, std::memory_order_acq_rel, std::memory_order_acquire);
    (void)a.compare_exchange_strong(exp, 6, std::memory_order_seq_cst, std::memory_order_seq_cst);
    (void)std::atomic_compare_exchange_weak_explicit(
        &a, &exp, 7, std::memory_order_release, std::memory_order_relaxed);
    (void)std::atomic_compare_exchange_strong_explicit(
        &a, &exp, 8, std::memory_order_acq_rel, std::memory_order_consume);
}
#ifdef TEST_ILLEGAL_FAIL
void test_illegal_fail(std::atomic<int>& a) {
    int exp = 0;
    (void)a.compare_exchange_weak(exp, 1, std::memory_order_acq_rel, std::memory_order_release);
    (void)a.compare_exchange_strong(exp, 2, std::memory_order_seq_cst, std::memory_order_acq_rel);
}
#endif
''')
        # C++14: stronger or incomparable failure order warns (6 findings; test_valid_cpp14 is clean).
        out14 = self.run_cli(1, '--std', 'c++14', '--checks', 'concurrency', cmpxchg)
        self.assertIn('concurrency=6', out14)
        self.assertIn('invalid failure memory_order for atomic compare_exchange', out14)

        # C++17 and C++23 (P0418R2): stronger/incomparable acquire/consume failure order is valid (0 findings).
        self.run_cli(0, '--std', 'c++17', '--checks', 'concurrency', cmpxchg)
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', cmpxchg)

        # C++23: release / acq_rel failure orders remain illegal (2 findings).
        out23_bad = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                 cmpxchg, '--', '-DTEST_ILLEGAL_FAIL')
        self.assertIn('concurrency=2', out23_bad)
        self.assertIn('invalid failure memory_order for atomic compare_exchange', out23_bad)

        # 2) Real <atomic> std::atomic_ref<int>, std::atomic_ref<float>, std::atomic_ref<int*>
        aref = self.root / 'atomic_ref_real.cc'
        aref.write_text('''#include <atomic>
void test_atomic_ref_ok(int& x, float& f, int*& p) {
    int exp = 0;
    std::atomic_ref<int> ri(x);
    (void)ri.load(std::memory_order_acquire);
    ri.store(1, std::memory_order_release);
    (void)ri.compare_exchange_weak(exp, 2, std::memory_order_relaxed, std::memory_order_acquire);
    std::atomic_ref<float> rf(f);
    (void)rf.load(std::memory_order_relaxed);
    std::atomic_ref<int*> rp(p);
    (void)rp.load(std::memory_order_acquire);
}
#ifdef TEST_BAD_ATOMIC_REF
void test_atomic_ref_bad(int& x, float& f, int*& p) {
    int exp = 0;
    std::atomic_ref<int> ri(x);
    (void)ri.load(std::memory_order_release);
    ri.store(1, std::memory_order_acquire);
    (void)ri.compare_exchange_weak(exp, 2, std::memory_order_acq_rel, std::memory_order_release);
    std::atomic_ref<float> rf(f);
    (void)rf.load(std::memory_order_acq_rel);
    std::atomic_ref<int*> rp(p);
    rp.store(nullptr, std::memory_order_acquire);
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', aref)
        out_aref = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                aref, '--', '-DTEST_BAD_ATOMIC_REF')
        self.assertIn('concurrency=5', out_aref)
        self.assertIn('invalid memory_order for atomic load', out_aref)
        self.assertIn('invalid memory_order for atomic store', out_aref)
        self.assertIn('invalid failure memory_order for atomic compare_exchange', out_aref)

        # 3) Real <future> std::async with std::launch::deferred vs async / combined / runtime
        async_src = self.root / 'async_real.cc'
        async_src.write_text('''#include "safecpp/concurrency.h"
#include <future>
struct SAFECPP_NOT_SEND LocalToken { int id = 0; };
struct SAFECPP_NOT_SYNC UnsafeCell { int v = 0; };
void test_async_deferred_ok() {
    LocalToken tok{};
    UnsafeCell cell{};
    auto f1 = std::async(std::launch::deferred, [tok, &cell]() { (void)tok; (void)cell; });
    f1.get();
    constexpr auto policy = std::launch::deferred;
    auto f2 = std::async(policy, [tok]() { (void)tok; });
    f2.get();
}
#ifdef TEST_BAD_ASYNC
void test_async_bad(std::launch runtime_policy) {
    LocalToken tok{};
    auto f1 = std::async(std::launch::async, [tok]() { (void)tok; });
    auto f2 = std::async(std::launch::async | std::launch::deferred, [tok]() { (void)tok; });
    auto f3 = std::async(runtime_policy, [tok]() { (void)tok; });
    auto f4 = std::async([tok]() { (void)tok; });
    f1.get(); f2.get(); f3.get(); f4.get();
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', async_src)
        out_async = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                 async_src, '--', '-DTEST_BAD_ASYNC')
        self.assertIn('concurrency=4', out_async)
        self.assertIn('non-Send type transferred across thread boundary', out_async)

        # 4) Real <memory> + <thread>: std::unique_ptr transfers exclusive ownership
        #    (NotSyncOnly allowed, NotSend rejected), while std::shared_ptr<NotSyncOnly>
        #    and references to std::unique_ptr<NotSyncOnly> are rejected.
        mem_thread = self.root / 'unique_ptr_thread_real.cc'
        mem_thread.write_text('''#include "safecpp/concurrency.h"
#include <memory>
#include <thread>
struct SAFECPP_NOT_SYNC NotSyncOnly { int value = 0; };
struct SAFECPP_NOT_SEND NotSend { int id = 0; };
struct Holder { std::unique_ptr<NotSyncOnly> ptr; };
void take_unique_not_sync(std::unique_ptr<NotSyncOnly> p) { ++p->value; }
void test_unique_ptr_exclusive_ok() {
    std::thread t1([p = std::make_unique<NotSyncOnly>()]() { ++p->value; });
    t1.join();
    std::thread t2(take_unique_not_sync, std::make_unique<NotSyncOnly>());
    t2.join();
    Holder h{std::make_unique<NotSyncOnly>()};
    std::thread t3([h = std::move(h)]() { ++h.ptr->value; });
    t3.join();
}
#ifdef TEST_BAD_UNIQUE_NOT_SEND
void test_unique_not_send_bad() {
    std::thread t([p = std::make_unique<NotSend>()]() { (void)p; });
    t.join();
}
#endif
#ifdef TEST_BAD_SHARED_NOT_SYNC
void test_shared_not_sync_bad() {
    std::thread t([p = std::make_shared<NotSyncOnly>()]() { ++p->value; });
    t.join();
}
#endif
#ifdef TEST_BAD_UNIQUE_BY_REF
void test_unique_by_ref_bad() {
    auto p = std::make_unique<NotSyncOnly>();
    std::thread t([&p]() { ++p->value; });
    t.join();
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', mem_thread)
        out_u_send = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  mem_thread, '--', '-DTEST_BAD_UNIQUE_NOT_SEND')
        self.assertIn('concurrency=1', out_u_send)
        self.assertIn('non-Send type transferred across thread boundary', out_u_send)
        out_s_sync = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  mem_thread, '--', '-DTEST_BAD_SHARED_NOT_SYNC')
        self.assertIn('concurrency=1', out_s_sync)
        self.assertIn('non-Sync type shared across thread boundary', out_s_sync)
        out_u_ref = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                 mem_thread, '--', '-DTEST_BAD_UNIQUE_BY_REF')
        self.assertIn('concurrency=1', out_u_ref)
        self.assertIn('non-Sync type shared across thread boundary', out_u_ref)

        # 5) Real <mutex>: adopting guards preserve mutex ownership until destroyed.
        mutex_real = self.root / 'adopt_mutex_real.cc'
        mutex_real.write_text('''#include <mutex>
void test_adopt_ok(std::mutex& m, bool err) {
    m.lock();
    std::lock_guard<std::mutex> g(m, std::adopt_lock);
    if (err) return;
}
void test_unique_adopt_ok(std::mutex& m) {
    m.lock();
    std::unique_lock<std::mutex> g(m, std::adopt_lock);
    g.unlock();
    m.lock();
    m.unlock();
}
#ifdef TEST_BAD_ADOPT_DOUBLE_LOCK
void test_adopt_double_lock_bad(std::mutex& m) {
    m.lock();
    std::lock_guard<std::mutex> g(m, std::adopt_lock);
    m.lock();
}
#endif
#ifdef TEST_BAD_ADOPT_RELEASE_LEAK
void test_adopt_release_leak_bad(std::mutex& m) {
    m.lock();
    std::unique_lock<std::mutex> g(m, std::adopt_lock);
    (void)g.release();
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', mutex_real)
        out_dl = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                              mutex_real, '--', '-DTEST_BAD_ADOPT_DOUBLE_LOCK')
        self.assertIn('concurrency=1', out_dl)
        self.assertIn('double lock of non-recursive mutex on same path', out_dl)
        out_rel = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                               mutex_real, '--', '-DTEST_BAD_ADOPT_RELEASE_LEAK')
        self.assertIn('concurrency=1', out_rel)
        self.assertIn('mutex locked without matching unlock on exit path', out_rel)

        # 6) Real <thread> detach CFG tracking and signal-handler constructor initializers.
        r4_src = self.root / 'round4_real.cc'
        r4_src.write_text('''#include "safecpp/concurrency.h"
#include <cstdio>
#include <thread>
#include <utility>

void test_thread_reuse_ok(bool cond) {
    int x = 0;
    std::thread t([&x]() { (void)x; });
    t.join();
    t = std::thread([]() {});
    t.detach();

    std::thread t2([&x]() { (void)x; });
    std::thread t3 = std::move(t2);
    if (cond) {
        t3.join();
    } else {
        t3.join();
    }
    t2 = std::thread([]() {});
    t2.detach();
}

struct SafeInit {
    int n;
    SafeInit() : n(1) {}
};

SAFECPP_SIGNAL_HANDLER void sig_ctor_ok(int) {
    SafeInit s;
    (void)s;
}

#ifdef TEST_BAD_THREAD_REUSE_SECOND
void test_thread_reuse_second_bad() {
    int x = 0;
    std::thread t([&x]() { (void)x; });
    t.join();
    t = std::thread([&x]() { (void)x; });
    t.detach();
}
#endif

#ifdef TEST_BAD_THREAD_BRANCH
void test_thread_branch_bad(bool cond) {
    int x = 0;
    std::thread t([&x]() { (void)x; });
    if (cond) {
        t.join();
        t = std::thread([]() {});
    }
    t.detach();
}
#endif

#ifdef TEST_BAD_SIG_CTOR_INIT
struct UnsafeInit {
    int n;
    UnsafeInit() : n(std::puts("unsafe")) {}
};
struct UnsafeDefaultInit {
    int n = std::puts("unsafe");
};
SAFECPP_SIGNAL_HANDLER void sig_ctor_bad(int) {
    UnsafeInit a;
    UnsafeDefaultInit b;
    (void)a;
    (void)b;
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r4_src)
        out_r4_t1 = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                 r4_src, '--', '-DTEST_BAD_THREAD_REUSE_SECOND')
        self.assertIn('concurrency=1', out_r4_t1)
        self.assertIn('stack address or local reference passed across thread boundary', out_r4_t1)
        out_r4_t2 = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                 r4_src, '--', '-DTEST_BAD_THREAD_BRANCH')
        self.assertIn('concurrency=1', out_r4_t2)
        self.assertIn('stack address or local reference passed across thread boundary', out_r4_t2)
        out_r4_sig = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  r4_src, '--', '-DTEST_BAD_SIG_CTOR_INIT')
        self.assertIn('concurrency=2', out_r4_sig)
        self.assertIn('call to non-async-signal-safe operation inside signal handler', out_r4_sig)

        # 7) Real <functional>/<memory>/<thread>/<cstdio>: captured reference wrappers
        #    for stack escapes and lambda capture initializers inside signal handlers.
        r5_src = self.root / 'round5_real.cc'
        r5_src.write_text('''#include "safecpp/concurrency.h"
#include <cstdio>
#include <functional>
#include <memory>
#include <thread>
#include <utility>

int g_r5_val = 0;

struct UnsafeCopy {
    UnsafeCopy() noexcept = default;
    UnsafeCopy(const UnsafeCopy&) { std::puts("unsafe copy"); }
};

struct UnsafeDtor {
    ~UnsafeDtor() { std::puts("unsafe dtor"); }
};

void test_r5_ref_wrapper_ok() {
    int local_x = 0;
    static int static_x = 0;
    auto rw_static = std::ref(static_x);
    std::thread([r = std::ref(static_x)] { ++r.get(); }).detach();
    std::thread([r = std::cref(g_r5_val)] { (void)r.get(); }).detach();
    std::thread([rw_static] { ++rw_static.get(); }).detach();
    std::thread([r = std::ref(rw_static)] { ++r.get(); }).detach();
    std::thread([p = std::addressof(static_x)] { (void)p; }).detach();
    std::thread joined([r = std::ref(local_x)] { ++r.get(); });
    joined.join();
}

SAFECPP_SIGNAL_HANDLER void sig_r5_lambda_ok(int) {
    UnsafeCopy uc;
    auto f1 = [] { std::puts("uninvoked"); };
    auto f2 = [&uc] { (void)uc; };
    auto f3 = [inner = [] { std::puts("uninvoked inner"); }] {};
    auto f4 = [] { auto inner = [n = std::puts("uninvoked outer")] {}; (void)inner; };
    (void)f1; (void)f2; (void)f3; (void)f4;
}

#ifdef TEST_BAD_R5_REF_WRAPPER
void test_r5_ref_wrapper_bad() {
    int x = 0;
    auto rw = std::ref(x);
    std::thread([r = std::ref(x)] { ++r.get(); }).detach();
    std::thread([r = std::cref(x)] { (void)r.get(); }).detach();
    std::thread([r = std::reference_wrapper<int>(x)] { ++r.get(); }).detach();
    std::thread([rw] { ++rw.get(); }).detach();
    std::thread([r = std::ref(rw)] { ++r.get(); }).detach();
    std::thread([p = std::addressof(x)] { (void)p; }).detach();
    std::thread([&r = x] { ++r; }).detach();
}
#endif

#ifdef TEST_BAD_R5_SIG_LAMBDA
SAFECPP_SIGNAL_HANDLER void sig_r5_lambda_bad(int) {
    UnsafeCopy uc;
    auto f1 = [n = std::puts("unsafe")] {};
    auto f2 = [uc] {};
    auto f3 = [inner = [n = std::puts("nested")] {}] {};
    auto f4 = [n = ((void)UnsafeDtor{}, 1)] {};
    (void)f1; (void)f2; (void)f3; (void)f4;
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r5_src)
        out_r5_ref = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  r5_src, '--', '-DTEST_BAD_R5_REF_WRAPPER')
        self.assertIn('concurrency=7', out_r5_ref)
        self.assertIn('stack address or local reference passed across thread boundary', out_r5_ref)
        out_r5_sig = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  r5_src, '--', '-DTEST_BAD_R5_SIG_LAMBDA')
        self.assertIn('concurrency=4', out_r5_sig)
        self.assertIn('call to non-async-signal-safe operation inside signal handler', out_r5_sig)

        # 8) Real <thread>/<mutex>/<cstdio>/<typeinfo>: round-6 regressions for
        #    recursive lambda captures, local mutex reference aliases + RAII guards,
        #    and unevaluated operands in signal handlers.
        r6_src = self.root / 'round6_real.cc'
        r6_src.write_text('''#include "safecpp/concurrency.h"
#include <cstdio>
#include <mutex>
#include <thread>
#include <typeinfo>
#include <utility>

struct Poly { virtual ~Poly() = default; };
struct NonPoly { int x = 0; };
Poly g_poly;
NonPoly g_non_poly;
NonPoly* get_non_poly_unsafe() { std::puts("unused"); return &g_non_poly; }
Poly* get_poly_unsafe() { std::puts("used"); return &g_poly; }

void test_r6_ok(std::mutex& m, std::mutex& m2) {
    int x = 0;
    auto task_val = [x] { (void)x; };
    std::thread([task_val] { task_val(); }).detach();
    auto task_ref = [&x] { ++x; };
    std::thread joined([task_ref] { task_ref(); });
    joined.join();

    auto& alias = m;
    auto& alias2 = alias;
    m.lock();
    alias2.unlock();
    if (alias.try_lock()) {
        m.unlock();
    }
    {
        std::lock_guard<std::mutex> lk(alias);
        (void)lk;
    }
    {
        std::unique_lock<std::mutex> ul(alias);
        ul.unlock();
        m.lock();
        m.unlock();
    }
    {
        std::scoped_lock sl(m, m2);
        (void)sl;
    }
}

SAFECPP_SIGNAL_HANDLER void sig_r6_uneval_ok(int) {
    (void)sizeof(std::puts("unused"));
    (void)noexcept(std::puts("unused"));
    (void)typeid(*get_non_poly_unsafe());
    (void)typeid(Poly{});
    decltype(std::puts("unused")) v = 0;
    (void)v;
}

#ifdef TEST_BAD_R6_LAMBDA
void test_r6_lambda_bad() {
    int x = 0;
    auto task = [&x] { ++x; };
    auto task2 = [task] { task(); };
    std::thread([task] { task(); }).detach();
    std::thread(task2).detach();
    std::thread([t = [&x] { ++x; }] { t(); }).detach();
}
#endif

#ifdef TEST_BAD_R6_MUTEX_ALIAS
void test_r6_mutex_alias_bad(std::mutex& m) {
    auto& alias = m;
    m.lock();
    alias.lock();
    m.unlock();
    std::scoped_lock sl(m, alias);
    (void)sl;
}
#endif

#ifdef TEST_BAD_R6_SIG_TYPEID
SAFECPP_SIGNAL_HANDLER void sig_r6_eval_bad(int) {
    (void)typeid(*get_poly_unsafe());
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r6_src)
        out_r6_lam = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  r6_src, '--', '-DTEST_BAD_R6_LAMBDA')
        self.assertIn('concurrency=3', out_r6_lam)
        self.assertIn('stack address or local reference passed across thread boundary', out_r6_lam)
        out_r6_mtx = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  r6_src, '--', '-DTEST_BAD_R6_MUTEX_ALIAS')
        self.assertIn('concurrency=2', out_r6_mtx)
        self.assertIn('double lock of non-recursive mutex on same path', out_r6_mtx)
        out_r6_sig = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  r6_src, '--', '-DTEST_BAD_R6_SIG_TYPEID')
        self.assertIn('concurrency=1', out_r6_sig)
        self.assertIn('call to non-async-signal-safe operation inside signal handler', out_r6_sig)

        # 9) Real <atomic>/<chrono>/<csignal>/<cstdio>/<mutex>/<thread>/<typeinfo>:
        #    round-7 regressions for unique_lock swap, try_to_lock/timed ctors,
        #    unary-+ signal-handler lambdas, and unevaluated atomic/mutex/thread operands.
        r7_src = self.root / 'round7_real.cc'
        r7_src.write_text('''#include "safecpp/concurrency.h"
#include <atomic>
#include <chrono>
#include <csignal>
#include <cstdio>
#include <mutex>
#include <thread>
#include <typeinfo>
#include <utility>

struct PolyR7 { virtual ~PolyR7() = default; };
struct NonPolyR7 { int x = 0; };
PolyR7 g_poly_r7;
NonPolyR7 g_non_poly_r7;
volatile std::sig_atomic_t g_r7_flag = 0;

void test_r7_ok(std::atomic<int>& a, std::mutex& m, std::timed_mutex& tm) noexcept(
    noexcept(a.load(std::memory_order_release))) {
    // 1. unique_lock swap (member, std::swap, ADL swap, ref alias)
    {
        std::unique_lock<std::mutex> lk(m);
        {
            std::unique_lock<std::mutex> tmp;
            lk.swap(tmp);
        }
        m.lock();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> lk(m);
        auto& ref = lk;
        {
            std::unique_lock<std::mutex> tmp;
            swap(ref, tmp);
        }
        m.lock();
        m.unlock();
    }
    // 2. try_to_lock and timed unique_lock constructors
    {
        std::unique_lock<std::mutex> g(m, std::try_to_lock);
        (void)g;
    }
    {
        std::unique_lock<std::mutex> g(m, std::try_to_lock);
        if (g.owns_lock()) {
            auto* p = g.release();
            p->unlock();
        }
    }
    {
        std::unique_lock<std::mutex> g(m, std::try_to_lock);
        if (!g) {
            g.lock();
        }
    }
    {
        std::unique_lock<std::timed_mutex> g(tm, std::chrono::milliseconds(5));
        if (!g.owns_lock()) {
            g.lock();
        }
    }
    // 3. Safe unary-plus signal handler lambda
    std::signal(SIGINT, +[](int) { g_r7_flag = 1; });
    // 4. Unevaluated atomic/mutex/thread expressions
    (void)noexcept(a.load(std::memory_order_release));
    (void)sizeof(a.load(std::memory_order_release));
    (void)typeid(*(a.load(std::memory_order_release), &g_non_poly_r7));
    decltype(a.load(std::memory_order_release)) v = 0;
    bool req = requires { a.load(std::memory_order_release); m.lock(); };
    int local = 0;
    std::thread t([&local] { ++local; });
    (void)noexcept(t.detach());
    t.join();
    (void)v;
    (void)req;
}

#ifdef TEST_BAD_R7_TRY_RELEASE
void test_r7_try_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m, std::try_to_lock);
    (void)g.release();
}
void test_r7_timed_release_bad(std::timed_mutex& tm) {
    std::unique_lock<std::timed_mutex> g(tm, std::chrono::milliseconds(5));
    (void)g.release();
}
#endif

#ifdef TEST_BAD_R7_SIG_PLUS
void test_r7_sig_plus_bad() {
    std::signal(SIGINT, +[](int) { std::puts("unsafe"); });
}
#endif

#ifdef TEST_BAD_R7_EVAL_TYPEID
void test_r7_eval_typeid_bad(std::atomic<int>& a) {
    (void)typeid(*(a.load(std::memory_order_release), &g_poly_r7));
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r7_src)
        out_r7_try = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  r7_src, '--', '-DTEST_BAD_R7_TRY_RELEASE')
        self.assertIn('concurrency=2', out_r7_try)
        self.assertIn('mutex locked without matching unlock on exit path', out_r7_try)
        out_r7_sig = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  r7_src, '--', '-DTEST_BAD_R7_SIG_PLUS')
        self.assertIn('concurrency=1', out_r7_sig)
        self.assertIn('call to non-async-signal-safe operation inside signal handler', out_r7_sig)
        out_r7_tid = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  r7_src, '--', '-DTEST_BAD_R7_EVAL_TYPEID')
        self.assertIn('concurrency=1', out_r7_tid)
        self.assertIn('invalid memory_order for atomic load', out_r7_tid)

        # 10) Real <csignal>/<cstdio>/<mutex>: round-8 regressions for
        #     alternative unique_lock guard targets across CFG joins and
        #     constant function-pointer aliases for signal handlers.
        r8_src = self.root / 'round8_real.cc'
        r8_src.write_text('''#include "safecpp/concurrency.h"
#include <csignal>
#include <cstdio>
#include <mutex>

volatile std::sig_atomic_t g_r8_flag = 0;

void r8_safe_handler(int) { g_r8_flag = 1; }
void r8_unsafe_handler(int) { std::puts("unsafe"); }
void r8_unsafe_handler_2(int) { std::puts("unsafe 2"); }
void r8_unregistered_unsafe(int) { std::puts("never registered"); }

void test_r8_ok(std::mutex& m1, std::mutex& m2, std::mutex& m3, bool b) {
    {
        std::unique_lock<std::mutex> g;
        if (b) {
            g = std::unique_lock<std::mutex>(m1);
        } else {
            g = std::unique_lock<std::mutex>(m2);
        }
    }
    {
        std::unique_lock<std::mutex> g;
        if (b) {
            g = std::unique_lock<std::mutex>(m1);
        }
    }
    {
        std::unique_lock<std::mutex> g;
        if (b) {
            g = std::unique_lock<std::mutex>(m1);
        } else {
            g = std::unique_lock<std::mutex>(m2);
        }
        g.unlock();
        m1.lock();
        m1.unlock();
        m2.lock();
        m2.unlock();
    }
    {
        std::unique_lock<std::mutex> g;
        if (b) {
            g = std::unique_lock<std::mutex>(m1);
        } else {
            g = std::unique_lock<std::mutex>(m2);
        }
        g = std::unique_lock<std::mutex>(m3);
        m1.lock();
        m1.unlock();
        m2.lock();
        m2.unlock();
    }
    constexpr auto safe_alias = r8_safe_handler;
    std::signal(SIGINT, safe_alias);
    void (*mut_h)(int) = r8_unregistered_unsafe;
    mut_h = r8_safe_handler;
    std::signal(SIGINT, mut_h);
}

#ifdef TEST_BAD_R8_JOIN_LEAK
void test_r8_join_release_leak(std::mutex& m1, std::mutex& m2, bool b) {
    std::unique_lock<std::mutex> g;
    if (b) {
        g = std::unique_lock<std::mutex>(m1);
    } else {
        g = std::unique_lock<std::mutex>(m2);
    }
    (void)g.release();
    m1.unlock();
}

void test_r8_join_branch_release_leak(std::mutex& m1, std::mutex& m2, bool b) {
    std::unique_lock<std::mutex> g;
    if (b) {
        g = std::unique_lock<std::mutex>(m1);
        (void)g.release();
    } else {
        g = std::unique_lock<std::mutex>(m2);
    }
}
#endif

#ifdef TEST_BAD_R8_SIG_ALIAS
void test_r8_sig_alias_bad(bool b) {
    constexpr auto h1 = r8_unsafe_handler;
    std::signal(SIGINT, h1);
    void (*const h2)(int) = +[](int) { std::puts("unsafe lambda alias"); };
    std::signal(SIGINT, h2);
    static constexpr auto h3 = r8_unsafe_handler_2;
    std::signal(SIGINT, b ? h3 : r8_safe_handler);
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r8_src)
        out_r8_leak = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                   r8_src, '--', '-DTEST_BAD_R8_JOIN_LEAK')
        self.assertIn('concurrency=2', out_r8_leak)
        self.assertIn('mutex locked without matching unlock on exit path', out_r8_leak)
        out_r8_sig = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  r8_src, '--', '-DTEST_BAD_R8_SIG_ALIAS')
        self.assertIn('concurrency=3', out_r8_sig)
        self.assertIn('call to non-async-signal-safe operation inside signal handler', out_r8_sig)

        # 11) Real <thread>/<atomic>/<csignal>/<cstdio>/<mutex>: round-9 regressions
        #     for detached std::jthread stack-reference escapes and discarded
        #     if constexpr / if consteval branches.
        r9_src = self.root / 'round9_real.cc'
        r9_src.write_text('''#include "safecpp/concurrency.h"
#include <atomic>
#include <csignal>
#include <cstdio>
#include <mutex>
#include <thread>
#include <utility>

volatile std::sig_atomic_t g_r9_flag = 0;

template <bool Unsafe>
void r9_sig_helper() {
    if constexpr (Unsafe) {
        std::puts("unsafe template branch");
    } else {
        g_r9_flag = 1;
    }
}

constexpr int r9_consteval_ok_helper() {
    if consteval {
        int* p = new int(7);
        int v = *p;
        delete p;
        return v;
    } else {
        return 1;
    }
}

void r9_sig_ok(int) {
    if constexpr (false) {
        std::puts("discarded");
    }
    if constexpr (true) {
        g_r9_flag = 1;
    } else {
        std::puts("discarded else");
    }
    r9_sig_helper<false>();
    if consteval {
        std::puts("compile-time only");
    } else {
        g_r9_flag = r9_consteval_ok_helper();
    }
    if !consteval {
        g_r9_flag = 2;
    } else {
        int* p = new int(1);
        delete p;
    }
}

void r9_unregistered_unsafe(int) {
    std::puts("unregistered");
}

void test_r9_ok(std::atomic<int>& a, std::mutex& m) {
    int x = 0;
    // Ordinary scoped joining std::jthread is safe with local references.
    std::jthread jt_ok([&x] { ++x; });
    std::jthread jt_stop([&x](std::stop_token) { ++x; });
    // Joined / reassigned before detach stays clean.
    std::jthread jt_rejoin([&x] { ++x; });
    jt_rejoin.join();
    jt_rejoin = std::jthread([] {});
    jt_rejoin.detach();
    std::jthread jt_reassign([&x] { ++x; });
    jt_reassign = std::jthread([] {});
    jt_reassign.detach();
    // Swapped out before detaching empty jthread stays clean.
    std::jthread jt_sw1([&x] { ++x; });
    std::jthread jt_sw2;
    swap(jt_sw1, jt_sw2);
    jt_sw1.detach();
    // Discarded if constexpr branches stay clean across signal, atomic, thread, and lock checks.
    std::signal(SIGINT, r9_sig_ok);
    if constexpr (false) {
        (void)a.load(std::memory_order_release);
        std::jthread([&x] { ++x; }).detach();
        std::signal(SIGINT, r9_unregistered_unsafe);
    }
    if constexpr (false)
        std::lock_guard<std::mutex>{m};
}

#ifdef TEST_BAD_R9_JTHREAD
void test_r9_detached_jthread_bad() {
    int x = 0;
    std::jthread([&x] { ++x; }).detach();
    std::jthread jt([&x] { ++x; });
    jt.detach();
    std::jthread jt_mv1([&x] { ++x; });
    std::jthread jt_mv2(std::move(jt_mv1));
    jt_mv2.detach();
    std::jthread jt_sw1([&x] { ++x; });
    std::jthread jt_sw2;
    swap(jt_sw1, jt_sw2);
    jt_sw2.detach();
}
#endif

#ifdef TEST_BAD_R9_CONSTEXPR
void r9_sig_bad(int) {
    if constexpr (true) {
        std::puts("taken then");
    }
    if constexpr (false) {
        g_r9_flag = 1;
    } else {
        std::puts("taken else");
    }
    r9_sig_helper<true>();
    if consteval {
        g_r9_flag = 1;
    } else {
        std::puts("runtime else");
    }
    if !consteval {
        std::puts("runtime then");
    }
}

void test_r9_constexpr_bad(std::atomic<int>& a) {
    std::signal(SIGINT, r9_sig_bad);
    if constexpr (true) {
        (void)a.load(std::memory_order_release);
    }
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r9_src)
        out_r9_jt = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                 r9_src, '--', '-DTEST_BAD_R9_JTHREAD')
        self.assertIn('concurrency=4', out_r9_jt)
        self.assertIn('stack address or local reference passed across thread boundary',
                      out_r9_jt)
        out_r9_ce = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                 r9_src, '--', '-DTEST_BAD_R9_CONSTEXPR')
        self.assertIn('concurrency=6', out_r9_ce)
        self.assertIn('call to non-async-signal-safe operation inside signal handler', out_r9_ce)
        self.assertIn('invalid memory_order for atomic load', out_r9_ce)

        # 12) Real <thread>/<memory>/<functional>/<cstdio>/<csignal>/<mutex>:
        #     round-10 regressions for [*this] sharing non-Sync members/lambdas
        #     and constant function-pointer callees in signal handlers.
        r10_src = self.root / 'round10_real.cc'
        r10_src.write_text('''#include "safecpp/concurrency.h"
#include <csignal>
#include <cstdio>
#include <functional>
#include <memory>
#include <mutex>
#include <thread>

struct SAFECPP_NOT_SYNC R10Cell {
    int value = 0;
};

struct R10SafeObj {
    int value = 0;
};

struct R10SafeTask {
    R10SafeObj* obj = nullptr;
    std::shared_ptr<R10SafeObj> sp;
    void run_ok() {
        std::thread([*this] { (void)obj; (void)sp; }).join();
        std::thread([self = *this] { (void)self.obj; }).join();
    }
};

struct SAFECPP_NOT_SYNC R10ValueOnlyNonSync {
    int v = 0;
    void run_ok() {
        std::thread([*this] { (void)v; }).join();
    }
};

volatile std::sig_atomic_t g_r10_flag = 0;

int r10_safe_puts(const char*) {
    g_r10_flag = 1;
    return 0;
}

void r10_sig_ok(int) {
    constexpr auto safe_fn = &r10_safe_puts;
    safe_fn("ok");
    (*safe_fn)("ok");
    (+[](const char*) { g_r10_flag = 2; })("ok");
    std::invoke(safe_fn, "ok");

    int (*mut_fn)(const char*) = &std::puts;
    mut_fn = &r10_safe_puts;
    mut_fn("ok");
    std::invoke(mut_fn, "ok");
}

void test_r10_ok() {
    R10SafeObj obj{};
    R10SafeTask{&obj, std::make_shared<R10SafeObj>()}.run_ok();
    R10ValueOnlyNonSync{}.run_ok();
    std::signal(SIGINT, r10_sig_ok);
}

#ifdef TEST_BAD_R10_STAR_THIS
struct R10BadTask {
    R10Cell* cell = nullptr;
    void run_bad() {
        std::thread([*this] { ++cell->value; }).join();
        std::thread([self = *this] { ++self.cell->value; }).join();
        auto outer = [*this] {
            std::thread([*this] { ++cell->value; }).join();
        };
        outer();
    }
};

struct R10BadSharedPtrTask {
    std::shared_ptr<R10Cell> cell;
    void run_bad() {
        std::thread([*this] { (void)cell; }).join();
    }
};

void test_r10_star_this_bad() {
    R10Cell c{};
    R10BadTask{&c}.run_bad();
    R10BadSharedPtrTask{std::make_shared<R10Cell>()}.run_bad();
}
#endif

#ifdef TEST_BAD_R10_SIG_FPTR
bool g_r10_cond = false;
std::mutex g_r10_mtx;

void r10_helper_puts() {
    std::puts("via helper");
}

constexpr auto kR10UnsafePuts = &std::puts;
constexpr auto kR10UnsafeHelper = &r10_helper_puts;

void r10_transitive_const_fptr() {
    kR10UnsafePuts("transitive");
}

void r10_sig_bad(int) {
    kR10UnsafePuts("direct");
    (*kR10UnsafePuts)("deref");
    kR10UnsafeHelper();
    r10_transitive_const_fptr();
    (+[](const char* s) { std::puts(s); })("lambda");
    (g_r10_cond ? &r10_safe_puts : kR10UnsafePuts)("ternary");
    std::invoke(kR10UnsafePuts, "invoke");
    std::invoke(&std::mutex::lock, g_r10_mtx);
}

void test_r10_sig_bad() {
    std::signal(SIGINT, r10_sig_bad);
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r10_src)
        out_r10_st = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  r10_src, '--', '-DTEST_BAD_R10_STAR_THIS')
        self.assertIn('concurrency=4', out_r10_st)
        self.assertIn('non-Sync type shared across thread boundary', out_r10_st)
        out_r10_sig = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                   r10_src, '--', '-DTEST_BAD_R10_SIG_FPTR')
        self.assertIn('concurrency=9', out_r10_sig)
        self.assertIn('call to non-async-signal-safe operation inside signal handler', out_r10_sig)
        self.assertIn('mutex locked without matching unlock on exit path', out_r10_sig)

        # 13) Real libstdc++ containers (<vector>/<deque>/<list>/<forward_list>/<set>/
        #     <unordered_set>/<map>/<unordered_map>/<array>/<stack>/<queue>/<memory>/
        #     <optional>/<variant>/<tuple>/<utility>/<string>/<string_view>/<span>):
        #     round-11 regressions treating owning container storage as exclusive
        #     ownership while still diagnosing shared views, NotSend elements,
        #     references to containers of NotSync, and nested lambdas.
        r11_src = self.root / 'round11_real.cc'
        r11_src.write_text('''#include "safecpp/concurrency.h"
#include <array>
#include <deque>
#include <forward_list>
#include <functional>
#include <list>
#include <map>
#include <memory>
#include <optional>
#include <queue>
#include <set>
#include <span>
#include <stack>
#include <string>
#include <string_view>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

struct SAFECPP_NOT_SYNC R11Cell {
    int value = 0;
    bool operator<(const R11Cell& o) const { return value < o.value; }
    bool operator==(const R11Cell& o) const { return value == o.value; }
};

struct R11CellHash {
    std::size_t operator()(const R11Cell& c) const noexcept { return static_cast<std::size_t>(c.value); }
};

struct SAFECPP_NOT_SEND R11NotSend {
    int id = 0;
};

struct R11SafeObj {
    int value = 0;
};

struct R11CellPtrHolder {
    R11Cell* cell = nullptr;
};

struct R11OwnedVecHolder {
    std::vector<R11Cell> cells;
};

void test_r11_owning_containers_ok() {
    std::vector<R11Cell> vec(2);
    std::thread([v = std::move(vec)]() mutable { ++v[0].value; }).join();

    std::deque<R11Cell> dq;
    dq.push_back(R11Cell{1});
    std::thread([d = std::move(dq)] { (void)d.size(); }).join();

    std::list<R11Cell> lst;
    lst.push_back(R11Cell{1});
    std::thread([l = std::move(lst)] { (void)l.size(); }).join();

    std::forward_list<R11Cell> flst;
    flst.push_front(R11Cell{1});
    std::thread([fl = std::move(flst)] { (void)fl.empty(); }).join();

    std::set<R11Cell> st;
    st.insert(R11Cell{1});
    std::thread([s = std::move(st)] { (void)s.size(); }).join();

    std::unordered_set<R11Cell, R11CellHash> ust;
    ust.insert(R11Cell{1});
    std::thread([s = std::move(ust)] { (void)s.size(); }).join();

    std::map<int, R11Cell> mp;
    mp.emplace(1, R11Cell{2});
    std::thread([m = std::move(mp)] { (void)m.size(); }).join();

    std::unordered_map<int, R11Cell> ump;
    ump.emplace(1, R11Cell{2});
    std::thread([m = std::move(ump)] { (void)m.size(); }).join();

    std::array<R11Cell, 2> arr{};
    std::thread([a = std::move(arr)] { (void)a.size(); }).join();

    std::stack<R11Cell> stk;
    std::thread([s = std::move(stk)] { (void)s.size(); }).join();

    std::queue<R11Cell> q;
    std::thread([qu = std::move(q)] { (void)qu.size(); }).join();

    std::priority_queue<R11Cell> pq;
    std::thread([p = std::move(pq)] { (void)p.size(); }).join();

    std::optional<R11Cell> opt{R11Cell{1}};
    std::thread([o = std::move(opt)] { (void)o.has_value(); }).join();

    std::variant<int, R11Cell> var{R11Cell{1}};
    std::thread([v = std::move(var)] { (void)v.index(); }).join();

    std::pair<int, R11Cell> pr{1, R11Cell{2}};
    std::thread([p = std::move(pr)] { (void)p.first; }).join();

    std::tuple<int, R11Cell> tup{1, R11Cell{2}};
    std::thread([t = std::move(tup)] { (void)std::get<0>(t); }).join();

    std::vector<std::unique_ptr<R11Cell>> up_vec;
    up_vec.push_back(std::make_unique<R11Cell>());
    std::thread([v = std::move(up_vec)] { (void)v.size(); }).join();

    std::string s = "hello";
    std::thread([s = std::move(s)] { (void)s.size(); }).join();

    R11OwnedVecHolder holder{{R11Cell{1}}};
    std::thread([h = std::move(holder)] { (void)h.cells.size(); }).join();

    R11SafeObj safe_arr[2]{};
    std::span<R11SafeObj> safe_sp(safe_arr);
    std::thread([safe_sp] { (void)safe_sp.size(); }).join();

    std::string_view sv = "world";
    std::thread([sv] { (void)sv.size(); }).join();
}

#ifdef TEST_BAD_R11_SHARED
void test_r11_shared_bad() {
    R11Cell cell{};
    std::vector<R11Cell*> ptr_vec{&cell};
    std::thread([v = std::move(ptr_vec)] { ++v[0]->value; }).join();

    std::vector<std::shared_ptr<R11Cell>> sp_vec{std::make_shared<R11Cell>()};
    std::thread([v = std::move(sp_vec)] { ++v[0]->value; }).join();

    std::vector<std::reference_wrapper<R11Cell>> rw_vec{std::ref(cell)};
    std::thread([v = std::move(rw_vec)] { ++v[0].get().value; }).join();

    std::vector<R11CellPtrHolder> holder_vec{R11CellPtrHolder{&cell}};
    std::thread([v = std::move(holder_vec)] { ++v[0].cell->value; }).join();

    std::map<int, R11Cell*> ptr_map{{1, &cell}};
    std::thread([m = std::move(ptr_map)] { (void)m.size(); }).join();

    std::unordered_map<int, std::shared_ptr<R11Cell>> sp_umap{{1, std::make_shared<R11Cell>()}};
    std::thread([m = std::move(sp_umap)] { (void)m.size(); }).join();

    std::list<R11Cell*> ptr_list{&cell};
    std::thread([l = std::move(ptr_list)] { (void)l.size(); }).join();

    std::deque<R11Cell*> ptr_dq{&cell};
    std::thread([d = std::move(ptr_dq)] { (void)d.size(); }).join();

    std::optional<R11Cell*> ptr_opt{&cell};
    std::thread([o = std::move(ptr_opt)] { (void)o.has_value(); }).join();

    std::tuple<R11Cell&> ref_tup = std::tie(cell);
    std::thread([t = ref_tup] { ++std::get<0>(t).value; }).join();

    std::vector<R11Cell> cells(2);
    std::span<R11Cell> sp(cells);
    std::thread([sp] { (void)sp.size(); }).join();

    auto sp_cell = std::make_shared<R11Cell>();
    std::weak_ptr<R11Cell> wp(sp_cell);
    std::thread([wp] { (void)wp.expired(); }).join();

    std::thread([&cells] { (void)cells.size(); }).join();
    std::thread([p = &cells] { (void)p->size(); }).join();

    auto sp_cells = std::make_shared<std::vector<R11Cell>>();
    std::thread([sp_cells] { (void)sp_cells->size(); }).join();
}
#endif

#ifdef TEST_BAD_R11_NOT_SEND
void test_r11_not_send_bad() {
    std::vector<R11NotSend> ns_vec(1);
    std::thread([v = std::move(ns_vec)] { (void)v.size(); }).join();

    std::list<R11NotSend> ns_list(1);
    std::thread([l = std::move(ns_list)] { (void)l.size(); }).join();

    std::deque<R11NotSend> ns_dq(1);
    std::thread([d = std::move(ns_dq)] { (void)d.size(); }).join();

    std::map<int, R11NotSend> ns_map;
    std::thread([m = std::move(ns_map)] { (void)m.size(); }).join();

    std::unordered_map<int, R11NotSend> ns_umap;
    std::thread([m = std::move(ns_umap)] { (void)m.size(); }).join();

    std::optional<R11NotSend> ns_opt{R11NotSend{1}};
    std::thread([o = std::move(ns_opt)] { (void)o.has_value(); }).join();

    std::variant<int, R11NotSend> ns_var{R11NotSend{1}};
    std::thread([v = std::move(ns_var)] { (void)v.index(); }).join();

    std::tuple<int, R11NotSend> ns_tup{1, R11NotSend{2}};
    std::thread([t = std::move(ns_tup)] { (void)std::get<0>(t); }).join();

    auto sp_ns = std::make_shared<R11NotSend>();
    std::weak_ptr<R11NotSend> wp_ns(sp_ns);
    std::thread([wp_ns] { (void)wp_ns.expired(); }).join();
}
#endif

#ifdef TEST_BAD_R11_STACK_LAM
void test_r11_stack_lam_bad() {
    int local_x = 0;
    auto lam = [&local_x] { ++local_x; };
    std::vector<decltype(lam)> vec;
    vec.push_back(lam);
    std::thread([v = std::move(vec)] { v[0](); }).detach();
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r11_src)
        out_r11_sh = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  r11_src, '--', '-DTEST_BAD_R11_SHARED')
        self.assertIn('concurrency=15', out_r11_sh)
        self.assertIn('non-Sync type shared across thread boundary', out_r11_sh)
        out_r11_ns = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  r11_src, '--', '-DTEST_BAD_R11_NOT_SEND')
        self.assertIn('concurrency=9', out_r11_ns)
        self.assertIn('non-Send type transferred across thread boundary', out_r11_ns)
        out_r11_sl = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  r11_src, '--', '-DTEST_BAD_R11_STACK_LAM')
        self.assertIn('concurrency=1', out_r11_sl)
        self.assertIn('stack address or local reference passed across thread boundary', out_r11_sl)

        # 14) Real <mutex>/<shared_mutex>/<chrono>/<csignal>/<pthread.h>:
        #     round-28 regressions for nested standard guards wrapping tracked
        #     unique_lock/shared_lock objects and shared try-lock/unlock plus
        #     pthread_rwlock_* operations in signal handlers.
        r28_src = self.root / 'round28_real.cc'
        r28_src.write_text('''#include "safecpp/concurrency.h"
#include <chrono>
#include <csignal>
#include <mutex>
#include <pthread.h>
#include <shared_mutex>

std::shared_mutex g_r28_sm;
std::shared_timed_mutex g_r28_stm;
std::timed_mutex g_r28_tm;
pthread_rwlock_t g_r28_rw = PTHREAD_RWLOCK_INITIALIZER;
volatile std::sig_atomic_t g_r28_flag = 0;

void test_r28_real_ok(std::mutex& m,
                      std::mutex& m2,
                      std::shared_mutex& sm,
                      std::recursive_mutex& rm,
                      bool cond) {
    // Clean nested guards (scoped_lock, lock_guard, unique_lock, shared_lock).
    {
        std::unique_lock<std::mutex> deferred(m, std::defer_lock);
        {
            std::scoped_lock guard(deferred);
        }
        m.lock();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> ul(m, std::defer_lock);
        std::shared_lock<std::shared_mutex> sl(sm, std::defer_lock);
        {
            std::scoped_lock guard(ul, sl);
        }
        m.lock();
        m.unlock();
        sm.lock();
        sm.unlock();
    }
    {
        std::unique_lock<std::mutex> owned(m);
        {
            std::scoped_lock guard(std::adopt_lock, owned);
        }
        m.lock();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> inner(m, std::defer_lock);
        {
            std::unique_lock<std::unique_lock<std::mutex>> outer(inner);
            (void)outer.release();
        }
    }
    {
        std::unique_lock<std::mutex> inner(m, std::defer_lock);
        std::unique_lock<std::unique_lock<std::mutex>> outer(inner, std::try_to_lock);
        if (!outer.owns_lock()) {
            m.lock();
            m.unlock();
        }
    }
    {
        std::unique_lock<std::mutex> inner(m, std::defer_lock);
        std::unique_lock<std::unique_lock<std::mutex>> outer;
        if (cond) {
            outer = std::unique_lock<std::unique_lock<std::mutex>>(inner);
        } else {
            inner.lock();
        }
    }
    {
        std::unique_lock<std::recursive_mutex> u1(rm, std::defer_lock);
        std::unique_lock<std::recursive_mutex> u2(rm, std::defer_lock);
        {
            std::scoped_lock guard(u1, u2);
        }
        rm.lock();
        rm.unlock();
    }
    // Non-signal-handler shared try-lock & pthread_rwlock stay clean.
    if (g_r28_sm.try_lock_shared()) {
        g_r28_sm.unlock_shared();
    }
    if (g_r28_stm.try_lock_shared_for(std::chrono::milliseconds(1))) {
        g_r28_stm.unlock_shared();
    }
    if (pthread_rwlock_tryrdlock(&g_r28_rw) == 0) {
        (void)pthread_rwlock_unlock(&g_r28_rw);
    }
    (void)m2;
}

SAFECPP_SIGNAL_HANDLER void test_r28_real_sig_ok(int) {
    g_r28_flag = 1;
}

#ifdef TEST_BAD_R28_NESTED_GUARD
void test_r28_real_nested_double_lock(std::mutex& m, std::shared_mutex& sm) {
    {
        std::unique_lock<std::mutex> deferred(m, std::defer_lock);
        std::scoped_lock guard(deferred);
        m.lock();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> owned(m);
        std::scoped_lock guard(owned);
    }
    {
        std::shared_lock<std::shared_mutex> sl(sm, std::defer_lock);
        std::scoped_lock guard(sl);
        sm.lock_shared();
        sm.unlock_shared();
    }
    {
        std::unique_lock<std::mutex> inner(m, std::defer_lock);
        {
            std::unique_lock<std::unique_lock<std::mutex>> outer(inner);
            (void)outer.release();
        }
        m.lock();
        m.unlock();
    }
}
void test_r28_real_nested_leak(std::mutex& m) {
    std::unique_lock<std::mutex> deferred(m, std::defer_lock);
    {
        std::scoped_lock guard(deferred);
    }
    m.lock();
}
#endif

#ifdef TEST_BAD_R28_SIGNAL_SHARED
std::mutex g_r28_m1;
std::mutex g_r28_m2;
SAFECPP_SIGNAL_HANDLER void test_r28_real_sig_shared_bad(int) {
    if (g_r28_sm.try_lock_shared())
        g_r28_sm.unlock_shared();
    if (g_r28_stm.try_lock_shared_for(std::chrono::milliseconds(1)))
        g_r28_stm.unlock_shared();
    if (g_r28_tm.try_lock_for(std::chrono::milliseconds(1)))
        g_r28_tm.unlock();
    if (pthread_rwlock_tryrdlock(&g_r28_rw) == 0)
        (void)pthread_rwlock_unlock(&g_r28_rw);
    if (std::try_lock(g_r28_m1, g_r28_m2) == -1) {
        std::scoped_lock<std::mutex, std::mutex> adopted(std::adopt_lock, g_r28_m1, g_r28_m2);
        (void)adopted;
    }
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r28_src)
        out_r28_ng = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  r28_src, '--', '-DTEST_BAD_R28_NESTED_GUARD')
        self.assertIn('concurrency=5', out_r28_ng)
        self.assertIn('double lock of non-recursive mutex on same path', out_r28_ng)
        self.assertIn('mutex locked without matching unlock on exit path', out_r28_ng)
        out_r28_sig = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                   r28_src, '--', '-DTEST_BAD_R28_SIGNAL_SHARED')
        self.assertIn('concurrency=10', out_r28_sig)
        self.assertIn('call to non-async-signal-safe operation inside signal handler', out_r28_sig)

        # 15) Real <functional>/<pthread.h>: round-29 regressions for constant
        #     indirect callees to SAFECPP_SPAWN_THREAD / pthread_create across
        #     both Send/Sync checks and CFG stack-boundary lifetime analysis.
        r29_src = self.root / 'round29_real.cc'
        r29_src.write_text('''#include "safecpp/concurrency.h"
#include <functional>
#include <pthread.h>

struct SAFECPP_NOT_SEND R29Handle {};
struct SAFECPP_NOT_SYNC R29Cell { int v = 0; };

int g_r29_int = 0;
R29Cell g_r29_cell{};

SAFECPP_SPAWN_THREAD void r29_spawn_handle(R29Handle h) { (void)h; }
SAFECPP_SPAWN_THREAD void r29_spawn_handle_b(R29Handle h) { (void)h; }
void r29_safe_handle(R29Handle h) { (void)h; }
SAFECPP_SPAWN_THREAD void r29_spawn_cell_ref(R29Cell& c) { (void)c; }
SAFECPP_SPAWN_THREAD void r29_spawn_int_ptr(int* p) { (void)p; }
SAFECPP_SPAWN_THREAD void r29_spawn_int_ref(int& x) { (void)x; }
SAFECPP_SPAWN_THREAD void r29_spawn_rw(std::reference_wrapper<int> rw) { (void)rw; }
void* r29_worker(void* p) { return p; }

void test_r29_real_ok(void (*const param_fp)(R29Handle) = &r29_spawn_handle) {
    param_fp(R29Handle{});
    void (*mut_fp)(R29Handle) = &r29_spawn_handle;
    mut_fp = &r29_safe_handle;
    mut_fp(R29Handle{});
    (false ? &r29_spawn_handle : &r29_safe_handle)(R29Handle{});

    // Flow-sensitive safe overwrites through constant function pointers.
    int local = 0;
    constexpr auto fp_ptr = &r29_spawn_int_ptr;
    int* p = &local;
    p = &g_r29_int;
    fp_ptr(p);

    constexpr auto fp_rw = &r29_spawn_rw;
    auto rw = std::ref(local);
    rw = std::ref(g_r29_int);
    fp_rw(rw);

    constexpr auto pc = &pthread_create;
    pthread_t tid{};
    int* p2 = &local;
    p2 = &g_r29_int;
    pc(&tid, nullptr, r29_worker, p2);
}

#ifdef TEST_BAD_R29_INDIRECT_SPAWN
void test_r29_real_bad(bool cond) {
    constexpr auto indirect_spawn = &r29_spawn_handle;
    indirect_spawn(R29Handle{});
    void (&fn_ref)(R29Handle) = r29_spawn_handle;
    fn_ref(R29Handle{});
    (cond ? &r29_spawn_handle : &r29_spawn_handle_b)(R29Handle{});
    constexpr auto fp_cell_ref = &r29_spawn_cell_ref;
    fp_cell_ref(g_r29_cell);

    int local = 0;
    constexpr auto fp_ptr = &r29_spawn_int_ptr;
    int* p = &g_r29_int;
    p = &local;
    fp_ptr(p);

    constexpr auto fp_ref = &r29_spawn_int_ref;
    fp_ref(local);

    constexpr auto pc = &pthread_create;
    pthread_t tid{};
    pc(&tid, nullptr, r29_worker, &local);
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r29_src)
        out_r29_bad = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                   r29_src, '--', '-DTEST_BAD_R29_INDIRECT_SPAWN')
        self.assertIn('concurrency=7', out_r29_bad)
        self.assertIn('non-Send type transferred across thread boundary', out_r29_bad)
        self.assertIn('non-Sync type shared across thread boundary', out_r29_bad)
        self.assertIn('stack address or local reference passed across thread boundary',
                      out_r29_bad)

        # 16) Real <array>/<span>/<string_view>/<mutex>/<functional>: round-30
        #     regressions for std::array/view stack provenance and explicit
        #     closure `.operator()()` / `std::invoke` guard summaries.
        r30_src = self.root / 'round30_real.cc'
        r30_src.write_text('''#include "safecpp/concurrency.h"
#include <array>
#include <functional>
#include <memory>
#include <mutex>
#include <span>
#include <string_view>

int g_r30_int = 0;
std::array<int, 2> g_r30_arr{};
std::array<char, 4> g_r30_chars{'a', 'b', 'c', 'd'};

SAFECPP_SPAWN_THREAD void r30_spawn_ptr(int* p) { (void)p; }
SAFECPP_SPAWN_THREAD void r30_spawn_cptr(const int* p) { (void)p; }
SAFECPP_SPAWN_THREAD void r30_spawn_cchar(const char* p) { (void)p; }
SAFECPP_SPAWN_THREAD void r30_spawn_ref(int& r) { (void)r; }
SAFECPP_SPAWN_THREAD void r30_spawn_span(std::span<int> sp) { (void)sp; }
SAFECPP_SPAWN_THREAD void r30_spawn_ptr_span(std::span<int*> sp) { (void)sp; }
SAFECPP_SPAWN_THREAD void r30_spawn_sv(std::string_view sv) { (void)sv; }
template <typename It>
SAFECPP_SPAWN_THREAD void r30_spawn_iter(It it) { (void)it; }

void test_r30_real_ok() {
    static std::array<int, 2> s_arr{};
    r30_spawn_ptr(s_arr.data());
    r30_spawn_ptr(s_arr.begin());
    r30_spawn_ptr(s_arr.end());
    r30_spawn_cptr(s_arr.cbegin());
    r30_spawn_cptr(s_arr.cend());
    r30_spawn_ptr(std::data(s_arr));
    r30_spawn_ptr(std::begin(s_arr));
    r30_spawn_ptr(&s_arr[0]);
    r30_spawn_ptr(&s_arr.at(0));
    r30_spawn_ptr(&s_arr.front());
    r30_spawn_ptr(&std::get<0>(s_arr));
    r30_spawn_ref(s_arr.front());

    auto heap_arr = std::make_unique<std::array<int, 2>>();
    r30_spawn_ptr(heap_arr->data());
    r30_spawn_ptr(&heap_arr->front());

    auto* p_static = &s_arr;
    r30_spawn_ptr(p_static->data());

    std::span<int> gsp{g_r30_arr};
    r30_spawn_span(gsp);
    r30_spawn_ptr(gsp.data());
    r30_spawn_iter(gsp.begin());

    std::string_view gsv{g_r30_chars.data(), g_r30_chars.size()};
    r30_spawn_sv(gsv);
    r30_spawn_cchar(gsv.data());

    std::array<int, 2> local{};
    int* p = local.data();
    p = g_r30_arr.data();
    r30_spawn_ptr(p);

    std::array<int*, 2> clean_ptrs{&g_r30_int, &g_r30_int};
    r30_spawn_ptr(clean_ptrs[0]);
    r30_spawn_ptr(std::get<0>(clean_ptrs));

    // Closure explicit `.operator()()` and `std::invoke` safe unlock-then-relock.
    std::mutex m1;
    auto task1 = [g = std::unique_lock<std::mutex>(m1)]() mutable { g.unlock(); };
    task1.operator()();
    m1.lock();
    m1.unlock();

    std::mutex m2;
    auto task2 = [g = std::unique_lock<std::mutex>(m2)]() mutable { g.unlock(); };
    (&task2)->operator()();
    m2.lock();
    m2.unlock();

    std::mutex m3;
    auto task3 = [g = std::unique_lock<std::mutex>(m3)]() mutable { g.unlock(); };
    auto& ref3 = task3;
    ref3.operator()();
    m3.lock();
    m3.unlock();

    std::mutex m4;
    auto task4 = [g = std::unique_lock<std::mutex>(m4)]() mutable { g.unlock(); };
    std::invoke(task4);
    m4.lock();
    m4.unlock();

    std::mutex m5;
    auto task5 = [g = std::unique_lock<std::mutex>(m5)]() mutable { g.unlock(); };
    std::invoke(std::ref(task5));
    m5.lock();
    m5.unlock();

    std::mutex m6;
    auto task6 = [g = std::unique_lock<std::mutex>(m6)]() mutable { g.unlock(); };
    std::invoke(&decltype(task6)::operator(), task6);
    m6.lock();
    m6.unlock();
}

#ifdef TEST_BAD_R30_ARRAY_STACK
void test_r30_real_array_bad() {
    std::array<int, 2> local{};
    r30_spawn_ptr(local.data());
    r30_spawn_ptr(local.begin());
    r30_spawn_ptr(local.data() + 1);
    r30_spawn_ptr(std::data(local));
    r30_spawn_ptr(std::begin(local));
    r30_spawn_ptr(&local[0]);
    r30_spawn_ptr(&local.at(0));
    r30_spawn_ptr(&local.front());
    r30_spawn_ptr(&std::get<0>(local));
    r30_spawn_ref(local.back());

    std::span<int> sp{local};
    r30_spawn_span(sp);
    r30_spawn_ptr(sp.data());
    r30_spawn_iter(sp.begin());

    std::array<int*, 2> local_ptrs{&g_r30_int, &g_r30_int};
    std::span<int*> psp{local_ptrs};
    r30_spawn_ptr_span(psp);

    std::array<char, 4> local_chars{'x', 'y', 'z', 'w'};
    std::string_view sv{local_chars.data(), local_chars.size()};
    r30_spawn_sv(sv);
    r30_spawn_cchar(sv.data());
}
#endif

#ifdef TEST_BAD_R30_CLOSURE_EXPLICIT
void test_r30_real_closure_double_bad(bool cond) {
    std::mutex m1;
    auto task1 = [g = std::unique_lock<std::mutex>(m1)](bool c) mutable {
        if (c) g.unlock();
    };
    task1.operator()(cond);
    m1.lock();
    m1.unlock();

    std::mutex m2;
    auto task2 = [g = std::unique_lock<std::mutex>(m2)](bool c) mutable {
        if (c) g.unlock();
    };
    std::invoke(task2, cond);
    m2.lock();
    m2.unlock();
}

void test_r30_real_closure_leak_explicit() {
    std::mutex m;
    auto task = [g = std::unique_lock<std::mutex>(m)]() mutable { (void)g.release(); };
    task.operator()();
}

void test_r30_real_closure_leak_arrow() {
    std::mutex m;
    auto task = [g = std::unique_lock<std::mutex>(m)]() mutable { (void)g.release(); };
    (&task)->operator()();
}

void test_r30_real_closure_leak_ref() {
    std::mutex m;
    auto task = [g = std::unique_lock<std::mutex>(m)]() mutable { (void)g.release(); };
    auto& ref = task;
    ref.operator()();
}

void test_r30_real_closure_leak_invoke() {
    std::mutex m;
    auto task = [g = std::unique_lock<std::mutex>(m)]() mutable { (void)g.release(); };
    std::invoke(task);
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r30_src)
        out_r30_arr = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                   r30_src, '--', '-DTEST_BAD_R30_ARRAY_STACK')
        self.assertIn('concurrency=16', out_r30_arr)
        self.assertIn('stack address or local reference passed across thread boundary',
                      out_r30_arr)
        out_r30_cls = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                   r30_src, '--', '-DTEST_BAD_R30_CLOSURE_EXPLICIT')
        self.assertIn('concurrency=6', out_r30_cls)
        self.assertIn('double lock of non-recursive mutex on same path', out_r30_cls)
        self.assertIn('mutex locked without matching unlock on exit path', out_r30_cls)

        # 17) Real <array>/<mutex>/<shared_mutex>/<utility>: round-31 regressions
        #     for local arrays of guards (C arrays, multi-dim, arrays in structs,
        #     arrays of structs, std::array, C++20 paren init, element ops).
        r31_src = self.root / 'round31_real.cc'
        r31_src.write_text('''#include <array>
#include <mutex>
#include <shared_mutex>
#include <utility>

struct R31Holder {
    std::lock_guard<std::mutex> g;
};

struct R31UniqueHolder {
    std::unique_lock<std::mutex> g;
};

struct R31ArrInStruct {
    std::lock_guard<std::mutex> g[2];
};

struct R31UniqueArrInStruct {
    std::unique_lock<std::mutex> g[2];
};

void test_r31_real_ok(std::mutex& m1, std::mutex& m2, std::shared_mutex& sm, int idx) {
    {
        std::lock_guard<std::mutex> g1[] = {std::lock_guard<std::mutex>(m1)};
        (void)g1;
    }
    m1.lock();
    m1.unlock();

    {
        std::lock_guard<std::mutex> g2[2] = {
            std::lock_guard<std::mutex>(m1),
            std::lock_guard<std::mutex>(m2),
        };
        (void)g2;
    }
    m1.lock();
    m1.unlock();
    m2.lock();
    m2.unlock();

    {
        std::unique_lock<std::mutex> u[2] = {
            std::unique_lock<std::mutex>(m1),
            {m2, std::defer_lock},
        };
        u[0].unlock();
        m1.lock();
        m1.unlock();
        u[1].lock();
    }
    m2.lock();
    m2.unlock();

    {
        std::scoped_lock<std::mutex, std::mutex> sl[1] = {
            std::scoped_lock<std::mutex, std::mutex>(m1, m2),
        };
        (void)sl;
    }
    m1.lock();
    m1.unlock();
    m2.lock();
    m2.unlock();

    {
        std::shared_lock<std::shared_mutex> sh[2] = {
            std::shared_lock<std::shared_mutex>(sm),
            {sm, std::defer_lock},
        };
        (void)sh;
    }
    sm.lock();
    sm.unlock();

    {
        std::lock_guard<std::mutex> g2d[2][1] = {
            {std::lock_guard<std::mutex>(m1)},
            {std::lock_guard<std::mutex>(m2)},
        };
        (void)g2d;
    }
    m1.lock();
    m1.unlock();
    m2.lock();
    m2.unlock();

    {
        R31Holder hs[2] = {
            {std::lock_guard<std::mutex>(m1)},
            {std::lock_guard<std::mutex>(m2)},
        };
        (void)hs;
    }
    m1.lock();
    m1.unlock();
    m2.lock();
    m2.unlock();

    {
        R31ArrInStruct s = {{
            std::lock_guard<std::mutex>(m1),
            std::lock_guard<std::mutex>(m2),
        }};
        (void)s;
    }
    m1.lock();
    m1.unlock();
    m2.lock();
    m2.unlock();

    {
        std::array<std::unique_lock<std::mutex>, 2> sa = {
            std::unique_lock<std::mutex>(m1),
            std::unique_lock<std::mutex>(m2),
        };
        sa[0].unlock();
        m1.lock();
        m1.unlock();
        std::get<1>(sa).unlock();
        m2.lock();
        m2.unlock();
    }

    {
        std::unique_lock<std::mutex> guards[2] = {
            std::unique_lock<std::mutex>(m1),
            std::unique_lock<std::mutex>(m2),
        };
        auto [g0, g1] = std::move(guards);
        g0.unlock();
        m1.lock();
        m1.unlock();
        (void)g1;
    }

    {
        std::unique_lock<std::mutex> pguards[2](
            std::unique_lock<std::mutex>(m1),
            std::unique_lock<std::mutex>(m2, std::defer_lock));
        (void)pguards;
    }
    m1.lock();
    m1.unlock();

    {
        std::unique_lock<std::mutex> dyn[2];
        dyn[idx] = std::unique_lock<std::mutex>(m1);
    }
    m1.lock();
    m1.unlock();
}

#ifdef TEST_BAD_R31_ARRAY_GUARDS
void test_r31_real_double_bad(std::mutex& m1, std::mutex& m2, std::shared_mutex& sm) {
    {
        std::lock_guard<std::mutex> guards[] = {std::lock_guard<std::mutex>(m1)};
        m1.lock();
        m1.unlock();
    }
    {
        std::lock_guard<std::mutex> dup[2] = {
            std::lock_guard<std::mutex>(m1),
            std::lock_guard<std::mutex>(m1),
        };
        (void)dup;
    }
    {
        std::scoped_lock<std::mutex, std::mutex> sl[1] = {
            std::scoped_lock<std::mutex, std::mutex>(m1, m2),
        };
        (void)sl;
        m2.lock();
        m2.unlock();
    }
    {
        std::shared_lock<std::shared_mutex> sh[1] = {
            std::shared_lock<std::shared_mutex>(sm),
        };
        (void)sh;
        sm.lock();
        sm.unlock();
    }
    {
        std::lock_guard<std::mutex> g2d[2][1] = {
            {std::lock_guard<std::mutex>(m1)},
            {std::lock_guard<std::mutex>(m2)},
        };
        (void)g2d;
        m2.lock();
        m2.unlock();
    }
    {
        R31ArrInStruct s = {{
            std::lock_guard<std::mutex>(m1),
            std::lock_guard<std::mutex>(m2),
        }};
        (void)s;
        m1.lock();
        m1.unlock();
    }
    {
        std::array<std::unique_lock<std::mutex>, 2> sa = {
            std::unique_lock<std::mutex>(m1),
            std::unique_lock<std::mutex>(m2),
        };
        sa[0].unlock();
        m2.lock();
        m2.unlock();
    }
    {
        std::unique_lock<std::mutex> pguards[2](
            std::unique_lock<std::mutex>(m1),
            std::unique_lock<std::mutex>(m2, std::defer_lock));
        m1.lock();
        m1.unlock();
    }
}

void test_r31_real_release_leak_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> guards[2] = {
        std::unique_lock<std::mutex>(m1),
        std::unique_lock<std::mutex>(m2),
    };
    (void)guards[0].release();
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r31_src)
        out_r31_bad = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                   r31_src, '--', '-DTEST_BAD_R31_ARRAY_GUARDS')
        self.assertIn('concurrency=9', out_r31_bad)
        self.assertIn('double lock of non-recursive mutex on same path', out_r31_bad)
        self.assertIn('mutex locked without matching unlock on exit path', out_r31_bad)

        # 18) Real <array>/<mutex>/<shared_mutex>/<utility>: round-32 regressions
        #     for std::try_lock member/array guard resolution & branch refinement.
        r32_src = self.root / 'round32_real.cc'
        r32_src.write_text('''#include <array>
#include <mutex>
#include <shared_mutex>
#include <utility>

struct R32Pair {
    std::unique_lock<std::mutex> x;
    std::unique_lock<std::mutex> y;
};

struct R32SharedPair {
    std::shared_lock<std::shared_mutex> x;
    std::unique_lock<std::mutex> y;
};

struct R32Nested {
    R32Pair inner;
    std::unique_lock<std::mutex> arr[2];
};

struct R32WrapperPair {
    std::unique_lock<std::unique_lock<std::mutex>> x;
    std::unique_lock<std::mutex> y;
};

void r32_work();

void test_r32_real_clean_ok(std::mutex& a,
                            std::mutex& b,
                            std::mutex& c,
                            std::mutex& d,
                            std::shared_mutex& sm) {
    {
        R32Pair p{
            std::unique_lock<std::mutex>(a, std::defer_lock),
            std::unique_lock<std::mutex>(b, std::defer_lock),
        };
        if (std::try_lock(p.x, p.y) == -1) {
            r32_work();
        } else {
            a.lock();
            a.unlock();
            b.lock();
            b.unlock();
        }
    }

    {
        R32Pair p{
            std::unique_lock<std::mutex>(a, std::defer_lock),
            std::unique_lock<std::mutex>(b, std::defer_lock),
        };
        int r = std::try_lock(p.x, p.y);
        if (r >= 0) {
            a.lock();
            a.unlock();
            b.lock();
            b.unlock();
        } else {
            p.x.unlock();
            p.y.unlock();
        }
    }

    {
        R32Pair p{
            std::unique_lock<std::mutex>(a, std::defer_lock),
            std::unique_lock<std::mutex>(b, std::defer_lock),
        };
        while (std::try_lock(p.x, p.y) != -1) {
            r32_work();
        }
    }

    {
        std::unique_lock<std::mutex> guards[2] = {
            {a, std::defer_lock},
            {b, std::defer_lock},
        };
        if (std::try_lock(guards[0], guards[1]) == -1) {
            r32_work();
        } else {
            a.lock();
            a.unlock();
            b.lock();
            b.unlock();
        }
    }

    {
        std::array<std::unique_lock<std::mutex>, 2> sa = {
            std::unique_lock<std::mutex>(a, std::defer_lock),
            std::unique_lock<std::mutex>(b, std::defer_lock),
        };
        if (std::try_lock(sa[0], sa.at(1)) == -1) {
            r32_work();
        } else {
            a.lock();
            a.unlock();
            b.lock();
            b.unlock();
        }
    }

    {
        R32Nested n{
            {{a, std::defer_lock}, {b, std::defer_lock}},
            {{c, std::defer_lock}, {d, std::defer_lock}},
        };
        if (std::try_lock(n.inner.x, n.arr[1]) == -1) {
            r32_work();
        } else {
            a.lock();
            a.unlock();
            d.lock();
            d.unlock();
        }
    }

    {
        R32SharedPair sp{
            std::shared_lock<std::shared_mutex>(sm, std::defer_lock),
            std::unique_lock<std::mutex>(a, std::defer_lock),
        };
        if (std::try_lock(sp.x, sp.y) == -1) {
            sp.x.release()->unlock_shared();
        } else {
            sm.lock();
            sm.unlock();
            a.lock();
            a.unlock();
        }
    }

    {
        R32Pair p{
            std::unique_lock<std::mutex>(b, std::defer_lock),
            std::unique_lock<std::mutex>(),
        };
        std::unique_lock<std::mutex> local_g(c, std::defer_lock);
        if (std::try_lock(a, p.x, local_g) == -1) {
            a.unlock();
        } else {
            a.lock();
            a.unlock();
            b.lock();
            b.unlock();
            c.lock();
            c.unlock();
        }
    }

    {
        std::unique_lock<std::mutex> inner(a, std::defer_lock);
        R32WrapperPair pw{
            std::unique_lock<std::unique_lock<std::mutex>>(inner, std::defer_lock),
            std::unique_lock<std::mutex>(b, std::defer_lock),
        };
        if (std::try_lock(pw.x, pw.y) == -1) {
            (void)pw.x.release();
        } else {
            (void)inner.try_lock();
        }
    }

    {
        R32Pair p{
            std::unique_lock<std::mutex>(a, std::defer_lock),
            std::unique_lock<std::mutex>(b, std::defer_lock),
        };
        std::unique_lock<std::unique_lock<std::mutex>> outer(p.x, std::defer_lock);
        if (std::try_lock(outer, p.y) == -1) {
            (void)outer.release();
        } else {
            a.lock();
            a.unlock();
            b.lock();
            b.unlock();
        }
    }
}

#ifdef TEST_BAD_R32_TRY_LOCK_MEMBERS
void test_r32_real_pair_release_leak_bad(std::mutex& a, std::mutex& b) {
    R32Pair p{
        std::unique_lock<std::mutex>(a, std::defer_lock),
        std::unique_lock<std::mutex>(b, std::defer_lock),
    };
    if (std::try_lock(p.x, p.y) == -1) {
        (void)p.x.release();
        (void)p.y.release();
    }
}

void test_r32_real_array_release_leak_bad(std::mutex& a, std::mutex& b) {
    std::unique_lock<std::mutex> guards[2] = {
        {a, std::defer_lock},
        {b, std::defer_lock},
    };
    if (std::try_lock(guards[0], guards[1]) == -1) {
        (void)guards[0].release();
    }
}

void test_r32_real_std_array_double_bad(std::mutex& a, std::mutex& b) {
    std::array<std::unique_lock<std::mutex>, 2> sa = {
        std::unique_lock<std::mutex>(a, std::defer_lock),
        std::unique_lock<std::mutex>(b, std::defer_lock),
    };
    if (std::try_lock(sa[0], sa.at(1)) == -1) {
        a.lock();
        a.unlock();
    }
}

void test_r32_real_shared_release_leak_bad(std::shared_mutex& sm, std::mutex& m) {
    R32SharedPair sp{
        std::shared_lock<std::shared_mutex>(sm, std::defer_lock),
        std::unique_lock<std::mutex>(m, std::defer_lock),
    };
    if (std::try_lock(sp.x, sp.y) == -1) {
        (void)sp.x.release();
    }
}

void test_r32_real_mixed_release_leak_bad(std::mutex& m1, std::mutex& m2, std::mutex& m3) {
    R32Pair p{
        std::unique_lock<std::mutex>(m2, std::defer_lock),
        std::unique_lock<std::mutex>(),
    };
    std::unique_lock<std::mutex> local_g(m3, std::defer_lock);
    if (std::try_lock(m1, p.x, local_g) == -1) {
        m1.unlock();
        (void)p.x.release();
    }
}

void test_r32_real_wrapped_release_leak_bad(std::mutex& a, std::mutex& b) {
    std::unique_lock<std::mutex> inner(a, std::defer_lock);
    R32WrapperPair pw{
        std::unique_lock<std::unique_lock<std::mutex>>(inner, std::defer_lock),
        std::unique_lock<std::mutex>(b, std::defer_lock),
    };
    if (std::try_lock(pw.x, pw.y) == -1) {
        (void)pw.x.release();
        (void)inner.release();
    }
}

void test_r32_real_already_owned_double_bad(std::mutex& a, std::mutex& b) {
    R32Pair p{
        std::unique_lock<std::mutex>(a),
        std::unique_lock<std::mutex>(b, std::defer_lock),
    };
    if (std::try_lock(p.x, p.y) == -1) {
        r32_work();
    }
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r32_src)
        out_r32_bad = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                   r32_src, '--', '-DTEST_BAD_R32_TRY_LOCK_MEMBERS')
        self.assertIn('concurrency=7', out_r32_bad)
        self.assertIn('double lock of non-recursive mutex on same path', out_r32_bad)
        self.assertIn('mutex locked without matching unlock on exit path', out_r32_bad)

        # Round 33: real libstdc++ tests for deferred-guard closure acquisitions
        # and constant member-function pointers on mutexes and guards.
        r33_src = self.root / 'r33_closure_pmf.cc'
        r33_src.write_text(r'''
#include <chrono>
#include <functional>
#include <mutex>
#include <shared_mutex>

void r33_work();

void test_r33_real_ok(std::mutex& m1, std::mutex& m2, std::shared_mutex& sm,
                      std::timed_mutex& tm, std::recursive_mutex& rm,
                      bool cond, void (std::mutex::*param_op)()) {
    {
        auto task = [g = std::unique_lock<std::mutex>(m1, std::defer_lock)]() mutable {
            g.lock();
        };
        task();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m1, std::defer_lock)]() mutable {
            g.lock();
        };
        task.operator()();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m1, std::defer_lock)]() mutable {
            g.lock();
        };
        std::invoke(task);
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m1, std::defer_lock)]() mutable {
            g.lock();
            g.unlock();
        };
        task();
        m1.lock();
        m1.unlock();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m1, std::defer_lock)]() mutable {
            return g.try_lock();
        };
        if (task()) {
            r33_work();
        } else {
            m1.lock();
            m1.unlock();
        }
    }
    {
        auto task = [g = std::unique_lock<std::timed_mutex>(tm, std::defer_lock)]() mutable {
            return g.try_lock_for(std::chrono::milliseconds(1));
        };
        if (std::invoke(task)) {
            r33_work();
        } else {
            tm.lock();
            tm.unlock();
        }
    }
    {
        auto task = [g = std::shared_lock<std::shared_mutex>(sm, std::defer_lock)]() mutable {
            return g.try_lock();
        };
        if (task()) {
            r33_work();
        } else {
            sm.lock();
            sm.unlock();
        }
    }
    {
        auto ensure_locked = [g = std::unique_lock<std::mutex>(m1, std::defer_lock)]() mutable {
            if (!g.owns_lock()) g.lock();
        };
        ensure_locked();
        ensure_locked();
    }
    {
        rm.lock();
        auto task = [g = std::unique_lock<std::recursive_mutex>(rm, std::defer_lock)]() mutable {
            g.lock();
        };
        task();
        rm.unlock();
    }
    {
        constexpr auto acquire = &std::mutex::lock;
        constexpr auto release = &std::mutex::unlock;
        (m1.*acquire)();
        m2.lock();
        m2.unlock();
        ((&m1)->*release)();
    }
    {
        constexpr auto acquire = &std::shared_mutex::lock_shared;
        constexpr auto release = &std::shared_mutex::unlock_shared;
        (sm.*acquire)();
        (sm.*release)();
    }
    {
        std::unique_lock<std::mutex> g(m1);
        constexpr auto gunlock = &std::unique_lock<std::mutex>::unlock;
        (g.*gunlock)();
        m1.lock();
        m1.unlock();
    }
    {
        constexpr auto acquire = &std::mutex::lock;
        constexpr auto release = &std::mutex::unlock;
        std::invoke(acquire, m1);
        std::invoke(release, std::ref(m1));
    }
    {
        auto mut_fn = &std::mutex::lock;
        if (cond) mut_fn = &std::mutex::unlock;
        if (cond) (m1.*mut_fn)();
    }
    if (cond) {
        (m1.*param_op)();
    }
}

#ifdef TEST_BAD_R33_CLOSURE_AND_PMF
void test_r33_real_closure_deferred_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
        g.lock();
    };
    task();
    m.lock();
    m.unlock();
}

void test_r33_real_closure_deferred_twice_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
        g.lock();
    };
    std::invoke(task);
    task.operator()();
}

void test_r33_real_closure_deferred_release_leak_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
        g.lock();
        (void)g.release();
    };
    task();
}

void test_r33_real_closure_shared_double_bad(std::shared_mutex& sm) {
    auto task = [g = std::shared_lock<std::shared_mutex>(sm, std::defer_lock)]() mutable {
        g.lock();
    };
    task();
    sm.lock();
    sm.unlock();
}

void test_r33_real_pmf_leak_bad(std::mutex& m) {
    constexpr auto acquire = &std::mutex::lock;
    (m.*acquire)();
}

void test_r33_real_pmf_ptr_leak_bad(std::mutex& m) {
    constexpr auto acquire = &std::mutex::lock;
    ((&m)->*acquire)();
}

void test_r33_real_pmf_shared_leak_bad(std::shared_mutex& sm) {
    constexpr auto acquire = &std::shared_mutex::lock_shared;
    (sm.*acquire)();
}

void test_r33_real_pmf_invoke_leak_bad(std::mutex& m) {
    constexpr auto acquire = &std::mutex::lock;
    std::invoke(acquire, m);
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r33_src)
        out_r33_bad = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                   r33_src, '--', '-DTEST_BAD_R33_CLOSURE_AND_PMF')
        self.assertIn('concurrency=8', out_r33_bad)
        self.assertIn('double lock of non-recursive mutex on same path', out_r33_bad)
        self.assertIn('mutex locked without matching unlock on exit path', out_r33_bad)

        # Round 34: real <functional> std::invoke / std::invoke_r with generic
        # lambdas (single and multi-specialization, std::ref, std::move, bool
        # try_lock) and unwrapped thread-boundary / flow-sensitive stack checks
        # (GCC 14 libstdc++ and libc++ compatible).
        r34_src = self.root / 'conc_r34_real_invoke.cc'
        r34_src.write_text('''#include "safecpp/concurrency.h"
#include <atomic>
#include <functional>
#include <mutex>
#include <shared_mutex>
#include <string_view>
#include <type_traits>

void r34_work();

struct SAFECPP_NOT_SEND R34RealHandle {
    int fd = 0;
};

struct SAFECPP_NOT_SYNC R34RealNotSync {
    int v = 0;
};

SAFECPP_SPAWN_THREAD void r34_real_spawn_handle(R34RealHandle);
SAFECPP_SPAWN_THREAD int r34_real_spawn_handle_ret(R34RealHandle);
SAFECPP_SPAWN_THREAD void r34_real_spawn_int(int);
SAFECPP_SPAWN_THREAD void r34_real_spawn_ptr(int*);
SAFECPP_SPAWN_THREAD void r34_real_spawn_ref(int&);
SAFECPP_SPAWN_THREAD void r34_real_spawn_rw(std::reference_wrapper<int>);
SAFECPP_SPAWN_THREAD void r34_real_spawn_view(std::string_view);
SAFECPP_SPAWN_THREAD void r34_real_spawn_ns_ref(const R34RealNotSync&);

struct SAFECPP_NOT_SEND R34RealExecutor {
    SAFECPP_SPAWN_THREAD void spawn_handle(R34RealHandle);
    SAFECPP_SPAWN_THREAD void spawn_int(int);
    SAFECPP_SPAWN_THREAD void spawn_ptr(int*);
    SAFECPP_SPAWN_THREAD void spawn_ref(int&);
};

struct R34RealFunctor {
    SAFECPP_SPAWN_THREAD void operator()(R34RealHandle) const;
};

static int g_r34_real_val = 9;

void test_r34_real_ok(std::mutex& m, std::recursive_mutex& rm,
                      R34RealExecutor& exec,
                      void (*param_fp)(R34RealHandle), bool cond) {
    // Generic lambdas invoked via std::invoke / std::invoke_r / direct.
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
            g.lock();
        };
        std::invoke(task, 0);
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
            g.lock();
        };
        std::invoke(std::ref(task), 0);
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
            g.lock();
        };
        std::invoke(std::move(task), 0);
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
            g.lock();
        };
        std::invoke_r<void>(task, 0);
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto x) mutable {
            if constexpr (std::is_same_v<decltype(x), int>) {
                g.lock();
            }
        };
        std::invoke(task, 1.0);
        m.lock();
        m.unlock();
        std::invoke(task, 0);
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
            return g.try_lock();
        };
        if (std::invoke(task, 0)) {
            r34_work();
        } else {
            m.lock();
            m.unlock();
        }
    }
    {
        rm.lock();
        auto task =
            [g = std::unique_lock<std::recursive_mutex>(rm, std::defer_lock)](auto) mutable {
                g.lock();
            };
        std::invoke(task, 0);
        rm.unlock();
    }

    // Mutable function pointer / PMF / param fp must stay warning-free.
    void (*mut_fp)(R34RealHandle) = &r34_real_spawn_handle;
    if (cond) {
        std::invoke(mut_fp, R34RealHandle{});
        std::invoke(std::ref(mut_fp), R34RealHandle{});
    }
    void (R34RealExecutor::*mut_pmf)(R34RealHandle) = &R34RealExecutor::spawn_handle;
    if (cond) {
        std::invoke(mut_pmf, exec, R34RealHandle{});
    }
    if (cond) {
        std::invoke(param_fp, R34RealHandle{});
    }

    // Flow-sensitive overwritten-to-global stack provenance safe paths.
    R34RealExecutor local_exec;
    int local = 0;
    std::invoke(&r34_real_spawn_int, local);
    std::invoke(&R34RealExecutor::spawn_int, local_exec, local);

    int* p = &local;
    p = &g_r34_real_val;
    std::invoke(&r34_real_spawn_ptr, p);
    std::invoke(&R34RealExecutor::spawn_ptr, local_exec, p);
    std::invoke_r<void>(&r34_real_spawn_ptr, p);

    auto rw = std::ref(local);
    rw = std::ref(g_r34_real_val);
    std::invoke(&r34_real_spawn_rw, rw);

    char buf[8]{};
    std::string_view sv(buf, 4);
    sv = "safe_literal";
    std::invoke(&r34_real_spawn_view, sv);

    std::invoke(&r34_real_spawn_ref, g_r34_real_val);
    std::invoke(&R34RealExecutor::spawn_ref, local_exec, g_r34_real_val);
}

#ifdef TEST_BAD_R34_GENERIC_LAMBDA_INVOKE
void test_r34_real_generic_invoke_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
        g.lock();
    };
    std::invoke(task, 0);
    m.lock();
    m.unlock();
}

void test_r34_real_generic_invoke_ref_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
        g.lock();
    };
    std::invoke(std::ref(task), 0);
    m.lock();
    m.unlock();
}

void test_r34_real_generic_invoke_move_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
        g.lock();
    };
    std::invoke(std::move(task), 0);
    m.lock();
    m.unlock();
}

void test_r34_real_generic_invoke_r_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
        g.lock();
    };
    std::invoke_r<void>(task, 0);
    m.lock();
    m.unlock();
}

void test_r34_real_generic_multi_spec_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto x) mutable {
        if constexpr (std::is_same_v<decltype(x), int>) {
            g.lock();
        }
    };
    std::invoke(task, 1.0);
    m.lock();
    m.unlock();
    std::invoke(task, 0);
    m.lock();
    m.unlock();
}
#endif

#ifdef TEST_BAD_R34_INVOKE_THREAD_BOUNDARY
void test_r34_real_invoke_spawn_bad(R34RealExecutor& exec, R34RealNotSync& ns) {
    std::invoke(&r34_real_spawn_handle, R34RealHandle{});
    constexpr auto fp = &r34_real_spawn_handle;
    std::invoke(std::ref(fp), R34RealHandle{});
    (void)std::invoke_r<int>(&r34_real_spawn_handle_ret, R34RealHandle{});
    std::invoke(&R34RealExecutor::spawn_handle, exec, R34RealHandle{});
    std::invoke(R34RealFunctor{}, R34RealHandle{});
    std::invoke(&r34_real_spawn_ns_ref, ns);
}

void test_r34_real_invoke_stack_bad(R34RealExecutor& exec) {
    int local = 0;
    std::invoke(&r34_real_spawn_ptr, &local);
    std::invoke(&R34RealExecutor::spawn_ptr, exec, &local);
    std::invoke(&r34_real_spawn_ref, local);
    std::invoke(&r34_real_spawn_rw, std::ref(local));
    char buf[8]{};
    std::string_view sv(buf, 4);
    std::invoke(&r34_real_spawn_view, sv);
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r34_src)
        out_r34_gen = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                   r34_src, '--', '-DTEST_BAD_R34_GENERIC_LAMBDA_INVOKE')
        self.assertIn('concurrency=5', out_r34_gen)
        self.assertIn('double lock of non-recursive mutex on same path', out_r34_gen)
        out_r34_spawn = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                     r34_src, '--', '-DTEST_BAD_R34_INVOKE_THREAD_BOUNDARY')
        self.assertIn('concurrency=11', out_r34_spawn)
        self.assertIn('non-Send type transferred across thread boundary', out_r34_spawn)
        self.assertIn('non-Sync type shared across thread boundary', out_r34_spawn)
        self.assertIn('stack address or local reference passed across thread boundary',
                      out_r34_spawn)

        # Round 35: real <functional>/<string>/<string_view>/<thread> tests for
        # (1) std::invoke / std::invoke_r target-parameter conversions
        # (2) indirect std::thread::detach / join resolution (PMF & std::invoke)
        # (GCC 14 libstdc++ and libc++ compatible).
        r35_src = self.root / 'conc_r35_real_invoke_and_detach.cc'
        r35_src.write_text('''#include "safecpp/concurrency.h"
#include <functional>
#include <string>
#include <string_view>
#include <thread>
#include <utility>

struct SAFECPP_NOT_SEND R35RealHandle {
    int fd = 0;
};

SAFECPP_SPAWN_THREAD void r35_real_spawn_const_long_ref(const long&);
SAFECPP_SPAWN_THREAD void r35_real_spawn_int_ref(int&);
SAFECPP_SPAWN_THREAD void r35_real_spawn_const_int_ref(const int&);
SAFECPP_SPAWN_THREAD void r35_real_spawn_long_val(long);
SAFECPP_SPAWN_THREAD void r35_real_spawn_const_str_ref(const std::string&);
SAFECPP_SPAWN_THREAD void r35_real_spawn_str_val(std::string);
SAFECPP_SPAWN_THREAD void r35_real_spawn_sv_val(std::string_view);
SAFECPP_SPAWN_THREAD void r35_real_spawn_ptr_val(int*);
SAFECPP_SPAWN_THREAD void r35_real_spawn_handle_val(R35RealHandle);

static int g_r35_real_int = 7;
static std::string g_r35_real_str = "global";
static R35RealHandle g_r35_real_handle{};

void test_r35_real_ok(void (std::thread::*param_op)(), bool cond) {
    int local = 0;
    char local_buf[8] = "hi";

    // Target conversions through std::invoke / std::invoke_r: safe cases.
    std::invoke(&r35_real_spawn_int_ref, std::ref(g_r35_real_int));
    std::invoke_r<void>(&r35_real_spawn_int_ref, std::ref(g_r35_real_int));
    std::invoke(&r35_real_spawn_const_int_ref, std::cref(g_r35_real_int));
    auto rw = std::ref(local);
    rw = std::ref(g_r35_real_int);
    std::invoke(&r35_real_spawn_int_ref, rw);
    std::invoke(&r35_real_spawn_long_val, g_r35_real_int);
    std::invoke(&r35_real_spawn_long_val, std::ref(local));
    std::invoke(&r35_real_spawn_str_val, local_buf);
    std::invoke(&r35_real_spawn_sv_val, g_r35_real_str);
    int* p = &local;
    p = &g_r35_real_int;
    std::invoke(&r35_real_spawn_ptr_val, std::ref(p));

    // Indirect std::thread::join and mutable PMF: safe cases.
    constexpr auto kJoin = &std::thread::join;
    constexpr auto kDetach = &std::thread::detach;
    {
        std::thread t([&local] { ++local; });
        std::invoke(&std::thread::join, t);
        if (t.joinable()) {
            std::invoke(&std::thread::detach, t);
        }
    }
    {
        std::thread t([&local] { ++local; });
        (t.*kJoin)();
        if (t.joinable()) {
            (t.*kDetach)();
        }
    }
    {
        std::thread t([&local] { ++local; });
        void (std::thread::*mut_fn)() = &std::thread::detach;
        if (cond) {
            mut_fn = &std::thread::join;
        }
        if (cond) {
            (t.*mut_fn)();
            std::invoke(mut_fn, t);
        }
    }
    {
        std::thread t([&local] { ++local; });
        if (cond) {
            (t.*param_op)();
        }
    }
}

#ifdef TEST_BAD_R35_INVOKE_CONVERSIONS
void test_r35_real_invoke_conversions_bad() {
    int local = 0;
    int* local_ptr = &local;
    std::string local_str = "local";

    std::invoke(&r35_real_spawn_const_long_ref, g_r35_real_int);
    std::invoke(&r35_real_spawn_const_long_ref, std::ref(g_r35_real_int));
    std::invoke(&r35_real_spawn_const_str_ref, "literal");
    std::invoke(&r35_real_spawn_int_ref, std::ref(local));
    std::invoke(&r35_real_spawn_sv_val, local_str);
    std::invoke(&r35_real_spawn_ptr_val, std::ref(local_ptr));
    std::invoke(&r35_real_spawn_handle_val, std::ref(g_r35_real_handle));
}
#endif

#ifdef TEST_BAD_R35_INDIRECT_DETACH
void test_r35_real_indirect_detach_invoke_bad() {
    int local = 0;
    std::thread t([&local] { ++local; });
    std::invoke(&std::thread::detach, t);
}

void test_r35_real_indirect_detach_invoke_ref_bad() {
    int local = 0;
    std::thread t([&local] { ++local; });
    std::invoke(&std::thread::detach, std::ref(t));
}

void test_r35_real_indirect_detach_pmf_bad() {
    int local = 0;
    std::thread t([&local] { ++local; });
    constexpr auto kDetach = &std::thread::detach;
    (t.*kDetach)();
}

void test_r35_real_indirect_detach_pmf_ptr_bad() {
    int local = 0;
    std::thread t([&local] { ++local; });
    constexpr auto kDetach = &std::thread::detach;
    ((&t)->*kDetach)();
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r35_src)
        out_r35_conv = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                    r35_src, '--', '-DTEST_BAD_R35_INVOKE_CONVERSIONS')
        self.assertIn('concurrency=7', out_r35_conv)
        self.assertIn('stack address or local reference passed across thread boundary',
                      out_r35_conv)
        self.assertIn('non-Send type transferred across thread boundary', out_r35_conv)
        out_r35_det = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                   r35_src, '--', '-DTEST_BAD_R35_INDIRECT_DETACH')
        self.assertIn('concurrency=4', out_r35_det)
        self.assertIn('stack address or local reference passed across thread boundary',
                      out_r35_det)

        # Round 36 regressions against real STL headers:
        # 1. Pointer provenance through tracked dereferences (*pp, **ppp, pp[0],
        #    (*pp) + 0, hp->ptr, *p_sv, *p_sp) with flow-sensitive overwrite.
        # 2. Local std::thread array & std::array initializers (exact & dynamic indices)
        # (GCC 14 libstdc++ and libc++ compatible).
        r36_src = self.root / 'conc_r36_real_deref_and_array.cc'
        r36_src.write_text('''#include "safecpp/concurrency.h"
#include <array>
#include <cstddef>
#include <functional>
#include <span>
#include <string_view>
#include <thread>
#include <utility>

struct R36RealHolder {
    int* ptr;
};

struct R36RealPool {
    std::thread workers[2];
};

SAFECPP_SPAWN_THREAD void r36_real_spawn_ptr(int*);
SAFECPP_SPAWN_THREAD void r36_real_spawn_sv(std::string_view);
SAFECPP_SPAWN_THREAD void r36_real_spawn_span(std::span<int>);

static int g_r36_real_int = 11;
static int g_r36_real_arr[4] = {1, 2, 3, 4};

void test_r36_real_ok(int** unknown_pp,
                      std::string_view* unknown_sv,
                      std::span<int>* unknown_sp,
                      std::size_t idx) {
    int local = 0;
    {
        int* p = &local;
        int** pp = &p;
        *pp = &g_r36_real_int;
        r36_real_spawn_ptr(*pp);
    }
    {
        int* p = &g_r36_real_int;
        int** pp = &p;
        r36_real_spawn_ptr(*pp);
    }
    {
        R36RealHolder h{&local};
        R36RealHolder* hp = &h;
        hp->ptr = &g_r36_real_int;
        r36_real_spawn_ptr(hp->ptr);
    }
    {
        char buf[8] = "hi";
        std::string_view sv(buf, 2);
        std::string_view* p_sv = &sv;
        *p_sv = std::string_view("literal");
        r36_real_spawn_sv(*p_sv);
    }
    r36_real_spawn_ptr(*unknown_pp);
    r36_real_spawn_sv(*unknown_sv);
    r36_real_spawn_span(*unknown_sp);

    {
        std::thread workers[2] = {std::thread([&local] { ++local; }), std::thread([] {})};
        workers[1].detach();
        workers[0].join();
    }
    {
        std::thread workers[] = {std::thread([&local] { ++local; })};
        workers[0].join();
    }
    {
        std::array<std::thread, 2> workers{std::thread([&local] { ++local; }), std::thread([] {})};
        workers[1].detach();
        workers[0].join();
    }
    {
        std::thread workers[2] = {std::thread([] {}), std::thread([] {})};
        workers[idx].detach();
    }
}

#ifdef TEST_BAD_R36_DEREF
void test_r36_real_deref_bad() {
    int local = 0;
    {
        int* p = &local;
        int** pp = &p;
        r36_real_spawn_ptr(*pp);
        int*** ppp = &pp;
        r36_real_spawn_ptr(**ppp);
        int* q = *pp;
        r36_real_spawn_ptr(q);
        r36_real_spawn_ptr(pp[0]);
        r36_real_spawn_ptr((*pp) + 0);
    }
    {
        int* p = &g_r36_real_int;
        int** pp = &p;
        *pp = &local;
        r36_real_spawn_ptr(*pp);
    }
    {
        R36RealHolder h{&local};
        R36RealHolder* hp = &h;
        r36_real_spawn_ptr(hp->ptr);
    }
    {
        char buf[8] = "hi";
        std::string_view sv(buf, 2);
        std::string_view* p_sv = &sv;
        r36_real_spawn_sv(*p_sv);
    }
    {
        int arr[4] = {1, 2, 3, 4};
        std::span<int> sp(arr);
        std::span<int>* p_sp = &sp;
        r36_real_spawn_span(*p_sp);
    }
    (void)g_r36_real_arr;
}
#endif

#ifdef TEST_BAD_R36_THREAD_ARRAY
void test_r36_real_thread_array_bad(std::size_t idx) {
    int local = 0;
    {
        std::thread workers[] = {std::thread([&local] { ++local; })};
        workers[0].detach();
    }
    {
        std::array<std::thread, 1> workers{std::thread([&local] { ++local; })};
        workers[0].detach();
    }
    {
        std::array<std::thread, 1> workers{std::thread([&local] { ++local; })};
        workers.at(0).detach();
    }
    {
        std::array<std::thread, 1> workers{std::thread([&local] { ++local; })};
        workers.front().detach();
    }
    {
        std::array<std::thread, 1> workers{std::thread([&local] { ++local; })};
        std::get<0>(workers).detach();
    }
    {
        std::array<std::thread, 1> workers{std::thread([&local] { ++local; })};
        std::invoke(&std::thread::detach, workers[0]);
    }
    {
        std::thread workers[2] = {std::thread([&local] { ++local; }), std::thread([] {})};
        workers[idx].detach();
    }
    {
        R36RealPool pool{{std::thread([&local] { ++local; }), std::thread([] {})}};
        pool.workers[0].detach();
        pool.workers[1].join();
    }
}
#endif
''')
        self.run_cli(0, '--std', 'c++20', '--checks', 'concurrency', r36_src)
        out_r36_deref = self.run_cli(1, '--std', 'c++20', '--checks', 'concurrency',
                                     r36_src, '--', '-DTEST_BAD_R36_DEREF')
        self.assertIn('concurrency=9', out_r36_deref)
        self.assertIn('stack address or local reference passed across thread boundary',
                      out_r36_deref)
        out_r36_arr = self.run_cli(1, '--std', 'c++20', '--checks', 'concurrency',
                                   r36_src, '--', '-DTEST_BAD_R36_THREAD_ARRAY')
        self.assertIn('concurrency=8', out_r36_arr)
        self.assertIn('stack address or local reference passed across thread boundary',
                      out_r36_arr)

    def test_round50_signal_streams_and_throws_real_stl(self):
        r50_src = self.root / 'round50_signal_real.cc'
        r50_src.write_text('''#include "safecpp/concurrency.h"
#include <bitset>
#include <cstddef>
#include <csignal>
#include <exception>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

std::string g_r50_s;
std::vector<int> g_r50_v;
std::map<int, int> g_r50_m;
std::exception_ptr g_r50_ep;

consteval int r50_consteval_ok(int x) {
    if (x < 0) throw 1;
    return x;
}

constexpr int r50_constexpr_ok(int x) {
    if (x < 0) throw 1;
    return x;
}

SAFECPP_SIGNAL_HANDLER void test_r50_real_clean(int) {
    (void)std::cout.good();
    (void)std::cout.fail();
    (void)std::cout.bad();
    (void)std::cout.eof();
    (void)std::cout.rdstate();
    (void)std::cout.flags();
    (void)std::cout.precision();
    (void)std::cout.width();
    (void)std::cout.tie();
    (void)std::cout.rdbuf();
    (void)static_cast<bool>(std::cout);
    (void)!std::cout;
    std::byte b = std::byte{1} << 2;
    b = b >> 1;
    (void)b;
    std::bitset<8> bs{1};
    bs = bs << 2;
    bs = bs >> 1;
    (void)bs;
    (void)g_r50_s.size();
    (void)g_r50_v.size();
    (void)g_r50_m.empty();
    try {
        int ok = 1;
        (void)ok;
    } catch (...) {
    }
    if constexpr (false) {
        throw 42;
        std::cout << 42;
    }
    int ce = r50_consteval_ok(1);
    constexpr int cx = r50_constexpr_ok(1);
    (void)ce;
    (void)cx;
}

void test_r50_non_signal_ok() {
    std::cout << 42 << std::endl;
    try {
        throw 42;
    } catch (...) {
    }
}

#ifdef TEST_BAD_R50_STREAMS
void r50_real_sig_cout(int) { std::cout << 42; }
void r50_real_reg_stream() { std::signal(SIGINT, r50_real_sig_cout); }

SAFECPP_SIGNAL_HANDLER void test_r50_real_streams_bad(int) {
    std::cout << 42;
    std::cout << "hi";
    std::cout << 1 << " two " << std::endl;
    std::cout.put('a');
    std::cout.write("hi", 2);
    std::cout.flush();
    int x = 0;
    std::cin >> x;
    std::cin >> g_r50_s;
    std::getline(std::cin, g_r50_s);
    std::ostringstream oss;
    oss << 1;
    std::ifstream ifs("foo");
    g_r50_s += "x";
    g_r50_v.push_back(1);
    g_r50_m[1] = 2;
}
#endif

#ifdef TEST_BAD_R50_THROWS
void r50_real_sig_throw(int) {
    try {
        throw 42;
    } catch (...) {
    }
}
void r50_real_reg_throw() { std::signal(SIGTERM, r50_real_sig_throw); }
void r50_real_throw_helper() {
    try {
        throw 1;
    } catch (...) {
    }
}

SAFECPP_SIGNAL_HANDLER void test_r50_real_throws_bad(int) {
    try {
        throw 42;
    } catch (...) {
        throw;
    }
    try {
        throw std::runtime_error("boom");
    } catch (...) {
    }
    r50_real_throw_helper();
    []() { throw 1; }();
    (void)std::current_exception();
    (void)std::make_exception_ptr(42);
    std::rethrow_exception(g_r50_ep);
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r50_src)
        out_streams = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                   r50_src, '--', '-DTEST_BAD_R50_STREAMS')
        self.assertIn('concurrency=16', out_streams)
        self.assertIn('call to non-async-signal-safe operation inside signal handler',
                      out_streams)
        out_throws = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                  r50_src, '--', '-DTEST_BAD_R50_THROWS')
        self.assertIn('concurrency=9', out_throws)
        self.assertIn('call to non-async-signal-safe operation inside signal handler',
                      out_throws)

        # Also verify against libc++ when installed.
        probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <iostream>\n#include <exception>\n',
            text=True,
            capture_output=True,
        )
        if probe.returncode == 0:
            self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r50_src,
                         '--', '-stdlib=libc++')
            out_streams_libcxx = self.run_cli(
                1, '--std', 'c++23', '--checks', 'concurrency', r50_src,
                '--', '-stdlib=libc++', '-DTEST_BAD_R50_STREAMS')
            self.assertIn('concurrency=16', out_streams_libcxx)
            out_throws_libcxx = self.run_cli(
                1, '--std', 'c++23', '--checks', 'concurrency', r50_src,
                '--', '-stdlib=libc++', '-DTEST_BAD_R50_THROWS')
            self.assertIn('concurrency=9', out_throws_libcxx)

    def test_r51_signal_handler_c_stdio_and_posix_real_headers(self):
        r51_src = self.root / 'round51_signal_real.cc'
        r51_src.write_text('''#include "safecpp/concurrency.h"
#include <clocale>
#include <csignal>
#include <cstdarg>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <cwchar>
#include <functional>
#include <unistd.h>

namespace r51_user {
int scanf(const char*, int*) { return 0; }
void exit(int) {}
}

SAFECPP_SIGNAL_HANDLER void test_r51_real_clean(int sig) {
    char a[8] = "hi";
    char b[8] = {};
    (void)std::memcpy(b, a, 3);
    (void)std::memset(b, 0, sizeof(b));
    (void)std::strlen(a);
    (void)write(2, a, 2);
    int v = 0;
    (void)r51_user::scanf("%d", &v);
    r51_user::exit(0);
    if constexpr (false) {
        (void)std::scanf("%d", &v);
    }
    if (sig == 0) {
        _exit(1);
    } else if (sig == 1) {
        std::_Exit(1);
    } else if (sig == 2) {
        std::abort();
    }
}

void test_r51_non_signal_ok() {
    int v = 0;
    (void)std::scanf("%d", &v);
}

#ifdef TEST_BAD_R51_SCANF
static void r51_helper_scanf(int* out) { (void)std::scanf("%d", out); }
static void r51_registered_scanf(int) {
    int value = 0;
    (void)std::scanf("%d", &value);
}
void r51_reg_scanf() { std::signal(SIGINT, r51_registered_scanf); }

SAFECPP_SIGNAL_HANDLER void test_r51_real_scanf_bad(int, std::FILE* fp, std::va_list ap) {
    int v = 0;
    char buf[16] = "42";
    wchar_t wbuf[16] = L"42";
    (void)std::scanf("%d", &v);
    (void)::scanf("%d", &v);
    (void)std::fscanf(fp, "%d", &v);
    (void)std::sscanf(buf, "%d", &v);
    (void)std::vscanf("%d", ap);
    (void)std::vfscanf(fp, "%d", ap);
    (void)std::vsscanf(buf, "%d", ap);
    (void)std::wscanf(L"%d", &v);
    (void)std::fwscanf(fp, L"%d", &v);
    (void)std::swscanf(wbuf, L"%d", &v);
    (void)std::vwscanf(L"%d", ap);
    (void)std::vfwscanf(fp, L"%d", ap);
    (void)std::vswscanf(wbuf, L"%d", ap);
    constexpr auto kScanf = &std::scanf;
    (void)kScanf("%d", &v);
    (void)std::invoke(&std::vscanf, "%d", ap);
    r51_helper_scanf(&v);
}
#endif

#ifdef TEST_BAD_R51_STDIO_POSIX
SAFECPP_SIGNAL_HANDLER void test_r51_real_stdio_posix_bad(int, std::FILE* fp, std::va_list ap) {
    char buf[32] = {};
    wchar_t wbuf[32] = {};
    std::time_t now = 0;
    (void)std::wprintf(L"%d", 1);
    (void)std::vsnprintf(buf, sizeof(buf), "%d", ap);
    (void)std::fgets(buf, sizeof(buf), fp);
    (void)std::fread(buf, 1, 4, fp);
    (void)std::fwrite(buf, 1, 4, fp);
    (void)std::fopen("x", "r");
    (void)std::fclose(fp);
    (void)std::fflush(fp);
    std::perror("x");
    (void)std::fgetws(wbuf, 32, fp);
    (void)std::system("true");
    (void)std::localtime(&now);
    (void)std::setlocale(LC_ALL, "");
    (void)std::strerror(1);
    std::exit(1);
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r51_src)
        out_scanf = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                 r51_src, '--', '-DTEST_BAD_R51_SCANF')
        self.assertIn('concurrency=17', out_scanf)
        self.assertIn('call to non-async-signal-safe operation inside signal handler',
                      out_scanf)

        out_stdio = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency',
                                 r51_src, '--', '-DTEST_BAD_R51_STDIO_POSIX')
        self.assertIn('concurrency=15', out_stdio)
        self.assertIn('call to non-async-signal-safe operation inside signal handler',
                      out_stdio)

        # Also verify under -O2 -D_FORTIFY_SOURCE=2 (glibc inline/fortified wrappers).
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r51_src,
                     '--', '-O2', '-D_FORTIFY_SOURCE=2')
        out_fortify_scanf = self.run_cli(
            1, '--std', 'c++23', '--checks', 'concurrency', r51_src,
            '--', '-O2', '-D_FORTIFY_SOURCE=2', '-DTEST_BAD_R51_SCANF')
        self.assertIn('concurrency=17', out_fortify_scanf)
        out_fortify_stdio = self.run_cli(
            1, '--std', 'c++23', '--checks', 'concurrency', r51_src,
            '--', '-O2', '-D_FORTIFY_SOURCE=2', '-DTEST_BAD_R51_STDIO_POSIX')
        self.assertIn('concurrency=15', out_fortify_stdio)

        # Also verify against libc++ when installed.
        probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <cstdio>\n#include <cwchar>\n#include <cstdlib>\n',
            text=True,
            capture_output=True,
        )
        if probe.returncode == 0:
            self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r51_src,
                         '--', '-stdlib=libc++')
            out_scanf_libcxx = self.run_cli(
                1, '--std', 'c++23', '--checks', 'concurrency', r51_src,
                '--', '-stdlib=libc++', '-DTEST_BAD_R51_SCANF')
            self.assertIn('concurrency=17', out_scanf_libcxx)
            out_stdio_libcxx = self.run_cli(
                1, '--std', 'c++23', '--checks', 'concurrency', r51_src,
                '--', '-stdlib=libc++', '-DTEST_BAD_R51_STDIO_POSIX')
            self.assertIn('concurrency=15', out_stdio_libcxx)

    def test_concurrency_gate_r55_real_stl_exceptional_exits(self) -> None:
        r55_src = self.root / 'r55_real_stl_eh.cc'
        r55_src.write_text('''
#include <mutex>
#include <new>
#include <shared_mutex>
#include <stdexcept>
#include <utility>

void r55_may_throw();
void r55_no_throw() noexcept;

struct R55UnlockGuard {
    std::mutex& m;
    ~R55UnlockGuard() { m.unlock(); }
};

template <typename F>
struct R55ScopeGuard {
    F fn;
    ~R55ScopeGuard() { fn(); }
};
template <typename F>
R55ScopeGuard(F) -> R55ScopeGuard<F>;

void test_r55_real_clean_ok(std::mutex& m, std::mutex& m2, std::shared_mutex& sm,
                            std::recursive_mutex& rm, void* buf, bool cond) {
    {
        std::lock_guard<std::mutex> lk(m);
        r55_may_throw();
    }
    {
        m.lock();
        std::unique_lock<std::mutex> lk(m, std::adopt_lock);
        r55_may_throw();
    }
    {
        std::scoped_lock lk(m, m2);
        r55_may_throw();
    }
    {
        std::shared_lock<std::shared_mutex> sl(sm);
        r55_may_throw();
    }
    {
        rm.lock();
        std::lock_guard<std::recursive_mutex> g1(rm, std::adopt_lock);
        rm.lock();
        std::lock_guard<std::recursive_mutex> g2(rm, std::adopt_lock);
        r55_may_throw();
    }
    {
        m.lock();
        r55_no_throw();
        int* p1 = new (std::nothrow) int(1);
        int* p2 = new (buf) int(2);
        (void)p1;
        (void)p2;
        m.unlock();
    }
    {
        m.lock();
        if (cond) {
            std::lock_guard<std::mutex> lk(m, std::adopt_lock);
            r55_may_throw();
        } else {
            m.unlock();
        }
    }
    {
        m.lock();
        R55UnlockGuard g{m};
        r55_may_throw();
    }
    {
        m.lock();
        R55ScopeGuard g{[&]() { m.unlock(); }};
        r55_may_throw();
    }
    {
        sm.lock_shared();
        sm.unlock_shared();
    }
#if defined(__cpp_exceptions)
    {
        m.lock();
        try {
            r55_may_throw();
        } catch (...) {
            m.unlock();
            throw;
        }
        m.unlock();
    }
    {
        try {
            std::lock_guard<std::mutex> lk(m);
            r55_may_throw();
        } catch (...) {
            m.lock();
            m.unlock();
        }
    }
#endif
}

void test_r55_real_noexcept_clean_ok(std::mutex& m) noexcept {
    m.lock();
    r55_may_throw();
    m.unlock();
}

#ifdef TEST_BAD_R55_EH_MANUAL
void test_r55_real_manual_throw_bad(std::mutex& m) {
    m.lock();
    r55_may_throw();
    m.unlock();
}
#endif

#ifdef TEST_BAD_R55_EH_ALL
void test_r55_real_eh_all_bad(std::mutex& m, std::shared_mutex& sm) {
    // 1. Direct manual lock + throwing call.
    {
        m.lock();
        r55_may_throw();
        m.unlock();
    }
    // 2. Typed catch does not catch non-matching exceptions.
    {
        m.lock();
        try {
            r55_may_throw();
        } catch (const std::runtime_error&) {
            m.unlock();
        }
        m.unlock();
    }
    // 3. Released unique_lock leaks across throwing call.
    {
        std::unique_lock<std::mutex> lk(m);
        (void)lk.release();
        r55_may_throw();
        m.unlock();
    }
    // 4. Throwing operator new leaks manual lock.
    {
        m.lock();
        int* p = new int(1);
        (void)p;
        m.unlock();
    }
    // 5. shared_mutex lock_shared leaks across throwing call.
    {
        sm.lock_shared();
        r55_may_throw();
        sm.unlock_shared();
    }
    // 6. try_lock branch leaks across throwing call.
    {
        if (m.try_lock()) {
            r55_may_throw();
            m.unlock();
        }
    }
}

void test_r55_real_explicit_throw_bad(std::mutex& m) {
    // 7. Explicit throw leaks manual lock.
    m.lock();
    throw std::runtime_error("boom");
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r55_src)
        # Under -fno-exceptions, manual lock + r55_may_throw() + unlock has no exceptional exit.
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r55_src,
                     '--', '-fno-exceptions', '-DTEST_BAD_R55_EH_MANUAL')
        out_manual = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', r55_src,
                                  '--', '-DTEST_BAD_R55_EH_MANUAL')
        self.assertIn('concurrency=1', out_manual)
        self.assertIn('mutex locked without matching unlock on exit path', out_manual)
        out_all = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', r55_src,
                               '--', '-DTEST_BAD_R55_EH_ALL')
        self.assertIn('concurrency=7', out_all)
        self.assertIn('mutex locked without matching unlock on exit path', out_all)

        # Also verify against libc++ when installed.
        probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <mutex>\n#include <shared_mutex>\n#include <stdexcept>\n',
            text=True,
            capture_output=True,
        )
        if probe.returncode == 0:
            self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r55_src,
                         '--', '-stdlib=libc++')
            self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r55_src,
                         '--', '-stdlib=libc++', '-fno-exceptions', '-DTEST_BAD_R55_EH_MANUAL')
            out_all_libcxx = self.run_cli(
                1, '--std', 'c++23', '--checks', 'concurrency', r55_src,
                '--', '-stdlib=libc++', '-DTEST_BAD_R55_EH_ALL')
            self.assertIn('concurrency=7', out_all_libcxx)

    def test_concurrency_gate_r62_real_stl_lock_guard_throwing_mutex(self) -> None:
        r62_src = self.root / 'r62_real_stl_lock_guard.cc'
        r62_src.write_text('''
#include <algorithm>
#include <chrono>
#include <mutex>
#include <shared_mutex>
#include <utility>

struct R62ThrowingMutex {
    void lock() { throw 42; }
    bool try_lock() { throw 42; }
    template <typename D>
    bool try_lock_for(const D&) { throw 42; }
    void unlock() noexcept {}
};

struct R62ThrowingUnlockMutex {
    void lock() noexcept {}
    bool try_lock() noexcept { return true; }
    void unlock() { throw 42; }
};

struct R62ThrowingSharedMutex {
    void lock_shared() { throw 42; }
    bool try_lock_shared() { throw 42; }
    void unlock_shared() noexcept {}
};

struct R62NoThrowCustomMutex {
    void lock() noexcept {}
    bool try_lock() noexcept { return true; }
    void unlock() noexcept {}
};

struct R62CleanCustomMutex {
    bool locked = false;
    void lock() { locked = true; }
    bool try_lock() {
        locked = true;
        return true;
    }
    void unlock() { locked = false; }
};

struct R62NoThrowCustomSharedMutex {
    void lock_shared() noexcept {}
    bool try_lock_shared() noexcept { return true; }
    void unlock_shared() noexcept {}
};

struct R62CleanCustomSharedMutex {
    int readers = 0;
    void lock_shared() { ++readers; }
    bool try_lock_shared() {
        ++readers;
        return true;
    }
    void unlock_shared() { --readers; }
};

struct R62ThrowingMoveAssign {
    int v = 0;
    R62ThrowingMoveAssign& operator=(R62ThrowingMoveAssign&&) { throw 1; }
};

void test_r62_real_clean_ok(
    std::mutex& m, std::mutex& m2, std::mutex& m3, std::shared_mutex& sm,
    R62ThrowingMutex& other, R62ThrowingSharedMutex& sother,
    R62NoThrowCustomMutex& nt, R62CleanCustomMutex& clean,
    R62NoThrowCustomSharedMutex& snt, R62CleanCustomSharedMutex& sclean) {
    {
        m.lock();
        std::lock_guard<R62ThrowingMutex> g(other, std::adopt_lock);
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<R62ThrowingMutex> g(other, std::defer_lock);
        (void)g.owns_lock();
        (void)static_cast<bool>(g);
        (void)g.mutex();
        (void)g.release();
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<R62ThrowingMutex> g1;
        std::unique_lock<R62ThrowingMutex> g2(other, std::defer_lock);
        g1.swap(g2);
        std::unique_lock<R62ThrowingMutex> g3(std::move(g1));
        (void)g3.owns_lock();
        m.unlock();
    }
    {
        m.lock();
        std::shared_lock<R62ThrowingSharedMutex> g(sother, std::defer_lock);
        (void)g.owns_lock();
        (void)g.mutex();
        (void)g.release();
        m.unlock();
    }
    {
        m.lock();
        std::scoped_lock<R62ThrowingMutex, std::mutex> g(std::adopt_lock, other, m2);
        std::scoped_lock<> empty_g;
        (void)empty_g;
        m.unlock();
    }
    {
        m.lock();
        std::lock_guard<R62NoThrowCustomMutex> g1(nt);
        std::lock_guard<R62CleanCustomMutex> g2(clean);
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<R62NoThrowCustomMutex> g1(nt);
        std::unique_lock<R62CleanCustomMutex> g2(clean);
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<R62NoThrowCustomMutex> g1(nt, std::try_to_lock);
        std::unique_lock<R62CleanCustomMutex> g2(clean, std::try_to_lock);
        m.unlock();
    }
    {
        m.lock();
        std::scoped_lock<R62NoThrowCustomMutex> g1(nt);
        std::scoped_lock<R62CleanCustomMutex> g2(clean);
        m.unlock();
    }
    {
        m.lock();
        std::shared_lock<R62NoThrowCustomSharedMutex> g1(snt);
        std::shared_lock<R62CleanCustomSharedMutex> g2(sclean);
        m.unlock();
    }
    {
        m.lock();
        std::lock_guard<std::mutex> g(m2);
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<std::mutex> g(m2);
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<std::mutex> g(m2, std::defer_lock);
        g.lock();
        g.unlock();
        m.unlock();
    }
    {
        m.lock();
        std::scoped_lock g(m2);
        m.unlock();
    }
    {
        m.lock();
        std::scoped_lock g(m2, m3);
        m.unlock();
    }
    {
        m.lock();
        std::shared_lock<std::shared_mutex> g(sm);
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<std::mutex> ul1(m2, std::defer_lock);
        std::unique_lock<std::mutex> ul2(m3, std::defer_lock);
        std::lock(ul1, ul2);
        m.unlock();
    }
#if defined(__cpp_exceptions)
    {
        m.lock();
        try {
            std::lock_guard<R62ThrowingMutex> g(other);
        } catch (...) {
            m.unlock();
            throw;
        }
        m.unlock();
    }
#endif
}

#ifdef TEST_BAD_R62_LOCK_GUARD_ALL
void test_r62_real_bad_all(
    std::mutex& m, std::mutex& m2, R62ThrowingMutex& other,
    R62ThrowingUnlockMutex& uother, R62ThrowingSharedMutex& sother,
    R62ThrowingMoveAssign* src, R62ThrowingMoveAssign* dst) {
    // 1. Exact Codex reproducer: lock_guard<CustomMutex> ctor throws.
    {
        m.lock();
        std::lock_guard<R62ThrowingMutex> guard(other);
        m.unlock();
    }
    // 2. unique_lock<CustomMutex> ctor throws.
    {
        m.lock();
        std::unique_lock<R62ThrowingMutex> guard(other);
        m.unlock();
    }
    // 3. unique_lock<CustomMutex>::lock() throws.
    {
        m.lock();
        std::unique_lock<R62ThrowingMutex> guard(other, std::defer_lock);
        guard.lock();
        m.unlock();
    }
    // 4. unique_lock<CustomMutex>(other, try_to_lock) throws.
    {
        m.lock();
        std::unique_lock<R62ThrowingMutex> guard(other, std::try_to_lock);
        m.unlock();
    }
    // 5. unique_lock<CustomMutex>::try_lock_for() throws.
    {
        m.lock();
        std::unique_lock<R62ThrowingMutex> guard(other, std::defer_lock);
        (void)guard.try_lock_for(std::chrono::milliseconds(1));
        m.unlock();
    }
    // 6. unique_lock<ThrowingUnlockMutex>::unlock() throws.
    {
        m.lock();
        std::unique_lock<R62ThrowingUnlockMutex> guard(uother, std::adopt_lock);
        guard.unlock();
        m.unlock();
    }
    // 7. scoped_lock<CustomMutex> single-mutex ctor throws.
    {
        m.lock();
        std::scoped_lock<R62ThrowingMutex> guard(other);
        m.unlock();
    }
    // 8. scoped_lock(m2, other) multi-mutex ctor throws via std::lock.
    {
        m.lock();
        std::scoped_lock guard(m2, other);
        m.unlock();
    }
    // 9. std::lock(ul_std, ul_custom) throws.
    {
        m.lock();
        std::unique_lock<std::mutex> ul1(m2, std::defer_lock);
        std::unique_lock<R62ThrowingMutex> ul2(other, std::defer_lock);
        std::lock(ul1, ul2);
        m.unlock();
    }
    // 10. shared_lock<CustomSharedMutex> ctor throws.
    {
        m.lock();
        std::shared_lock<R62ThrowingSharedMutex> guard(sother);
        m.unlock();
    }
    // 11. shared_lock<CustomSharedMutex>::lock() throws.
    {
        m.lock();
        std::shared_lock<R62ThrowingSharedMutex> guard(sother, std::defer_lock);
        guard.lock();
        m.unlock();
    }
    // 12. 3-arg std::move algorithm with throwing move-assign.
    {
        m.lock();
        std::move(src, src + 1, dst);
        m.unlock();
    }
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r62_src)
        out_bad = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', r62_src,
                               '--', '-DTEST_BAD_R62_LOCK_GUARD_ALL')
        self.assertIn('concurrency=12', out_bad)
        self.assertIn('mutex locked without matching unlock on exit path', out_bad)

        probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <mutex>\n#include <shared_mutex>\n#include <algorithm>\n',
            text=True,
            capture_output=True,
        )
        if probe.returncode == 0:
            self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r62_src,
                         '--', '-stdlib=libc++')
            out_bad_libcxx = self.run_cli(
                1, '--std', 'c++23', '--checks', 'concurrency', r62_src,
                '--', '-stdlib=libc++', '-DTEST_BAD_R62_LOCK_GUARD_ALL')
            self.assertIn('concurrency=12', out_bad_libcxx)
            self.assertIn('mutex locked without matching unlock on exit path', out_bad_libcxx)

    def test_concurrency_gate_r64_dynamic_tls_init_throws(self) -> None:
        r64_src = self.root / 'r64_dynamic_tls_init.cc'
        r64_src.write_text('''
#include <mutex>

int r64_initialize() {
#if defined(__cpp_exceptions)
    throw 1;
#else
    return 1;
#endif
}

int r64_clean_fn() { return 7; }

struct R64ThrowingObj {
    int v = 0;
    R64ThrowingObj() {
#if defined(__cpp_exceptions)
        throw 1;
#endif
    }
};

struct R64NoThrowObj {
    int v = 0;
    R64NoThrowObj() noexcept {}
};

thread_local int r64_value = r64_initialize();
thread_local R64ThrowingObj r64_obj;
extern thread_local int r64_ext_tl;

thread_local int r64_const = 42;
thread_local int r64_zero;
constinit thread_local int r64_ci = 7;
extern constinit thread_local int r64_ext_ci;
thread_local int r64_clean = r64_clean_fn();
thread_local R64NoThrowObj r64_nt;

int r64_read_value() { return r64_value; }

void test_r64_ok(std::mutex& m) {
    {
        m.lock();
        int x = r64_const + r64_zero + r64_ci + r64_ext_ci;
        (void)x;
        m.unlock();
    }
    {
        std::lock_guard<std::mutex> guard(m);
        (void)r64_read_value();
        int x = r64_value;
        (void)x;
    }
}

#ifdef TEST_BAD_R64_TLS_ALL
void test_r64_bad(std::mutex& m) {
    {
        m.lock();
        (void)r64_read_value();
        m.unlock();
    }
    {
        m.lock();
        int x = r64_value;
        (void)x;
        m.unlock();
    }
    {
        m.lock();
        int x = r64_obj.v;
        (void)x;
        m.unlock();
    }
    {
        m.lock();
        int x = r64_ext_tl;
        (void)x;
        m.unlock();
    }
    {
        m.lock();
        int x = r64_clean;
        (void)x;
        m.unlock();
    }
    {
        m.lock();
        int x = r64_nt.v;
        (void)x;
        m.unlock();
    }
}
#endif
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r64_src)
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r64_src,
                     '--', '-fno-exceptions', '-DTEST_BAD_R64_TLS_ALL')
        out_bad = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', r64_src,
                               '--', '-DTEST_BAD_R64_TLS_ALL')
        self.assertIn('concurrency=6', out_bad)
        self.assertIn('mutex locked without matching unlock on exit path', out_bad)

        probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <mutex>\n',
            text=True,
            capture_output=True,
        )
        if probe.returncode == 0:
            self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r64_src,
                         '--', '-stdlib=libc++')
            self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', r64_src,
                         '--', '-stdlib=libc++', '-fno-exceptions', '-DTEST_BAD_R64_TLS_ALL')
            out_bad_libcxx = self.run_cli(
                1, '--std', 'c++23', '--checks', 'concurrency', r64_src,
                '--', '-stdlib=libc++', '-DTEST_BAD_R64_TLS_ALL')
            self.assertIn('concurrency=6', out_bad_libcxx)
            self.assertIn('mutex locked without matching unlock on exit path', out_bad_libcxx)

    def test_concurrency_gate_r65_coinitialized_tls_throws(self) -> None:
        # 1. Separate clean TU: all TU `__tls_init()` participants are
        #    non-throwing (even alongside an independent throwing template TLS
        #    instantiation, which has its own `_ZTH` and does not enter
        #    `__tls_init()`). Accessing any clean TU TLS must produce 0 FP.
        clean_src = self.root / 'r65_clean_tu.cc'
        clean_src.write_text('''
#include <mutex>

int clean_init() { return 7; }
int throwing_init() {
#if defined(__cpp_exceptions)
    throw 1;
#else
    return 1;
#endif
}

struct NoThrowObj {
    int v = 0;
    NoThrowObj() noexcept {}
    ~NoThrowObj();
};

struct CleanCtorObj {
    int v = 0;
    CleanCtorObj() : v(3) {}
};

struct DtorOnly {
    int v = 1;
    constexpr DtorOnly() noexcept = default;
    ~DtorOnly() noexcept;
};

struct TrivialPOD {
    int a;
    int b;
};

thread_local int tl_clean = clean_init();
thread_local NoThrowObj tl_nt;
thread_local CleanCtorObj tl_clean_obj;
constinit thread_local DtorOnly tl_ci_dtor{};
inline thread_local int tl_inl_clean = clean_init();
thread_local TrivialPOD tl_pod_noinit;

int cycle_clean_helper();
thread_local int tl_cyc_clean = cycle_clean_helper();
int cycle_clean_helper() { return tl_cyc_clean; }

// Independent per-variable `_ZTH` template instantiation: does not poison
// the TU's `__tls_init()`, though direct access to `tmpl_throw<int>` itself
// can still throw.
template <typename T>
thread_local int tmpl_throw = throwing_init();
int use_tmpl_throw() { return tmpl_throw<int>; }

int read_clean() { return tl_clean; }
int read_nt() { return tl_nt.v; }
int read_clean_obj() { return tl_clean_obj.v; }
int read_ci_dtor() { return tl_ci_dtor.v; }
int read_inl_clean() { return tl_inl_clean; }
int read_pod_noinit() { return tl_pod_noinit.a; }

void test_clean_tu_ok(std::mutex& m) {
    m.lock();
    int s = tl_clean + tl_nt.v + tl_clean_obj.v + tl_ci_dtor.v +
            tl_inl_clean + tl_pod_noinit.a + tl_cyc_clean +
            read_clean() + read_nt() + read_clean_obj() +
            read_ci_dtor() + read_inl_clean() + read_pod_noinit() +
            cycle_clean_helper();
    (void)s;
    m.unlock();
}

#ifdef TEST_BAD_R65_CLEAN_TU_TMPL
void test_clean_tu_bad_tmpl(std::mutex& m) {
    m.lock();
    (void)use_tmpl_throw();
    m.unlock();
}
#endif
''')

        # 2. Separate co-initialized throwing TU: exact Codex reproducer plus
        #    `constinit` non-trivial dtor, `extern constinit` non-trivial dtor,
        #    uninitialized POD, inline TLS, explicit template specialization,
        #    and 0-FP controls (`const_val`, `zero_val`, `ci_val`, `ext_ci`,
        #    `[[clang::no_destroy]]`, and independent clean template `_ZTH`).
        coinit_src = self.root / 'r65_coinit_throw_tu.cc'
        coinit_src.write_text('''
#include <mutex>

int clean_init() noexcept { return 1; }
int throwing_init() {
#if defined(__cpp_exceptions)
    throw 1;
#else
    return 1;
#endif
}

struct DtorOnly {
    int v = 1;
    constexpr DtorOnly() noexcept = default;
    ~DtorOnly() noexcept;
};

struct TrivialPOD {
    int a;
    int b;
};

thread_local int clean = clean_init();
thread_local int other = throwing_init();
constinit thread_local DtorOnly ci_dtor{};
extern constinit thread_local DtorOnly ext_ci_dtor;
thread_local TrivialPOD pod_noinit;
inline thread_local int inl_clean = clean_init();

template <typename T>
thread_local int tmpl_clean = clean_init();
template <>
thread_local int tmpl_clean<double> = clean_init();

// 0-FP controls in the same throwing TU (no `_ZTW` or independent `_ZTH`).
thread_local int const_val = 42;
thread_local int zero_val;
constinit thread_local int ci_val = 7;
extern constinit thread_local int ext_ci_val;
thread_local TrivialPOD pod_empty{};
[[clang::no_destroy]] constinit thread_local DtorOnly nd_ci_dtor{};
[[clang::no_destroy]] extern constinit thread_local DtorOnly ext_nd_ci_dtor;

int read_clean() { return clean; }
int read_ci_dtor() { return ci_dtor.v; }
int read_ext_ci_dtor() { return ext_ci_dtor.v; }
int read_pod_noinit() { return pod_noinit.a; }
int read_inl_clean() { return inl_clean; }
int read_tmpl_spec() { return tmpl_clean<double>; }
int read_tmpl_inst() { return tmpl_clean<int>; }

void test_coinit_ok(std::mutex& m) {
    m.lock();
    int s = const_val + zero_val + ci_val + ext_ci_val + pod_empty.a +
            nd_ci_dtor.v + ext_nd_ci_dtor.v + tmpl_clean<int> + read_tmpl_inst();
    (void)s;
    m.unlock();
}

#ifdef TEST_BAD_R65_COINIT
void test_coinit_bad(std::mutex& m) {
    {
        m.lock();
        (void)read_clean();
        m.unlock();
    }
    {
        m.lock();
        (void)read_ci_dtor();
        m.unlock();
    }
    {
        m.lock();
        (void)read_ext_ci_dtor();
        m.unlock();
    }
    {
        m.lock();
        (void)read_pod_noinit();
        m.unlock();
    }
    {
        m.lock();
        (void)read_inl_clean();
        m.unlock();
    }
    {
        m.lock();
        (void)read_tmpl_spec();
        m.unlock();
    }
}
#endif
''')

        # 3. Unreferenced static/inline throwing TLS in the same TU still enters
        #    `__tls_init()` and causes `read_clean()` to warn.
        unreferenced_src = self.root / 'r65_unreferenced_throw_tu.cc'
        unreferenced_src.write_text('''
#include <mutex>

int clean_init() noexcept { return 1; }
int throwing_init() {
#if defined(__cpp_exceptions)
    throw 1;
#else
    return 1;
#endif
}

thread_local int clean = clean_init();
static thread_local int unused_throw = throwing_init();

int read_clean() { return clean; }

void test_unreferenced_bad(std::mutex& m) {
    m.lock();
    (void)read_clean();
    m.unlock();
}
''')

        def run_suite(extra_flags: list[str]) -> None:
            # Clean TU: 0 FP on all TU TLS vars, 0 FN on throwing template TLS.
            self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', clean_src,
                         '--', *extra_flags)
            out_clean_tmpl = self.run_cli(
                1, '--std', 'c++23', '--checks', 'concurrency', clean_src,
                '--', *extra_flags, '-DTEST_BAD_R65_CLEAN_TU_TMPL')
            self.assertIn('concurrency=1', out_clean_tmpl)
            self.assertIn('mutex locked without matching unlock on exit path', out_clean_tmpl)

            # Co-initialized throwing TU: 0 FP on controls, 0 FP with -fno-exceptions,
            # 0 FN on all 6 co-initialized cases.
            self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', coinit_src,
                         '--', *extra_flags)
            self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', coinit_src,
                         '--', *extra_flags, '-fno-exceptions', '-DTEST_BAD_R65_COINIT')
            out_coinit = self.run_cli(
                1, '--std', 'c++23', '--checks', 'concurrency', coinit_src,
                '--', *extra_flags, '-DTEST_BAD_R65_COINIT')
            self.assertIn('concurrency=6', out_coinit)
            self.assertIn('mutex locked without matching unlock on exit path', out_coinit)

            # Unreferenced throwing TLS in same TU.
            out_unref = self.run_cli(
                1, '--std', 'c++23', '--checks', 'concurrency', unreferenced_src,
                '--', *extra_flags)
            self.assertIn('concurrency=1', out_unref)
            self.assertIn('mutex locked without matching unlock on exit path', out_unref)

        run_suite([])

        probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <mutex>\n',
            text=True,
            capture_output=True,
        )
        if probe.returncode == 0:
            run_suite(['-stdlib=libc++'])

    def test_concurrency_r66_async_future_escape_stack_borrow(self) -> None:
        src = self.root / 'r66_async_future_escape.cc'
        src.write_text('''
#include <chrono>
#include <functional>
#include <future>
#include <thread>
#include <utility>
#include <vector>

static int g_val = 0;
static std::future<void> g_fut;
static std::shared_future<void> g_sfut;

void take_val(int) {}
void take_ptr(int*) {}
void take_ref(int&) {}
void observe_const_fut(const std::future<void>&);
void sink_fut_ref(std::future<void>&);
void may_throw();

struct AsyncHost {
    std::future<void> pending;
    void ok_wait() {
        int local = 0;
        pending = std::async(std::launch::async, [&local] { ++local; });
        pending.wait();
    }
#ifdef TEST_BAD_R66
    void bad_escape() {
        int local = 0;
        pending = std::async(std::launch::async, [&local] { ++local; });
    }
#endif
};

void test_r66_ok(int param) {
    int local = 0;
    int* p_local = &local;

    (void)std::async(std::launch::async, [&local] { ++local; });
    std::async(std::launch::async, [&local] { ++local; }).get();
    std::async(std::launch::async, [&local] { ++local; }).wait();
    (void)std::async(std::launch::async, [&local] { ++local; })
        .wait_for(std::chrono::milliseconds(0));

    auto f1 = std::async(std::launch::async, [&local, &param] { local += param; });
    int after = 1;
    (void)after;
    observe_const_fut(f1);

    auto f2 = std::async(std::launch::async, [p_local] { *p_local = 1; });
    f2.get();

    std::future<void> outer;
    {
        int inner = 0;
        outer = std::async(std::launch::async, [&inner] { ++inner; });
        outer.wait();
    }

    int data[4]{};
    std::vector<std::future<void>> futs;
    for (int i = 0; i < 4; ++i) {
        futs.push_back(std::async(std::launch::async, [&data, i] { data[i] = i; }));
    }
    for (auto& f : futs) {
        f.get();
    }

    std::jthread jt_ok([&local] { ++local; });
}

std::future<void> test_r66_ok_escaping_non_borrow(bool cond) {
    int local = 0;
    if (cond) {
        return std::async(std::launch::async, [local] { (void)local; });
    }
    if (!cond) {
        return std::async(std::launch::async, [] { ++g_val; });
    }
    int* p = &local;
    p = &g_val;
    return std::async(std::launch::async, [p] { *p = 1; });
}

std::future<void> test_r66_ok_waited_return() {
    int local = 0;
    auto f = std::async(std::launch::async, [&local] { ++local; });
    f.wait();
    return f;
}

std::jthread test_r66_ok_jthread_return() {
    int local = 0;
    return std::jthread([local] { (void)local; });
}

#ifdef TEST_BAD_R66
std::future<void> launch_codex_repro() {
    int local = 0;
    return std::async(std::launch::async, [&local] { ++local; });
}

std::future<void> launch_default_policy() {
    int local = 0;
    return std::async([&local] { ++local; });
}

std::future<void> launch_deferred_policy() {
    int local = 0;
    return std::async(std::launch::deferred, [&local] { ++local; });
}

std::future<void> launch_local_return() {
    int local = 0;
    auto f = std::async(std::launch::async, [&local] { ++local; });
    return f;
}

std::shared_future<void> launch_shared_return() {
    int local = 0;
    return std::async(std::launch::async, [&local] { ++local; }).share();
}

std::future<void> launch_ptr_and_ref(bool cond) {
    int local = 0;
    if (cond) {
        return std::async(std::launch::async, take_ptr, &local);
    }
    if (!cond) {
        return std::async(std::launch::async, take_ref, std::ref(local));
    }
    int* p = &g_val;
    p = &local;
    return std::async(std::launch::async, [p] { *p = 1; });
}

void bad_escapes_and_order(std::future<void>& out_fut,
                           std::vector<std::future<void>>& out_vec) {
    int local = 0;
    g_fut = std::async(std::launch::async, [&local] { ++local; });
    out_fut = std::async(std::launch::async, [&local] { ++local; });
    out_vec.push_back(std::async(std::launch::async, [&local] { ++local; }));
    auto f_sink = std::async(std::launch::async, [&local] { ++local; });
    sink_fut_ref(f_sink);
    auto sf = std::async(std::launch::async, [&local] { ++local; }).share();
    g_sfut = sf;
    {
        std::future<void> f;
        int inner = 0;
        f = std::async(std::launch::async, [&inner] { ++inner; });
    }
    {
        std::future<void> outer;
        {
            int inner = 0;
            outer = std::async(std::launch::async, [&inner] { ++inner; });
        }
    }
    {
        std::future<void> f;
        int inner = 0;
        f = std::async(std::launch::async, [&inner] { ++inner; });
        may_throw();
        f.wait();
    }
}

std::jthread bad_jthread_escape() {
    int local = 0;
    return std::jthread([&local] { ++local; });
}

void bad_jthread_order() {
    std::jthread jt;
    int local = 0;
    jt = std::jthread([&local] { ++local; });
}
#endif
''')

        def run_suite(extra_flags: list[str]) -> None:
            self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', src, '--', *extra_flags)
            out_bad = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', src,
                                   '--', *extra_flags, '-DTEST_BAD_R66')
            self.assertIn('concurrency=19', out_bad)
            self.assertIn('stack address or local reference passed across thread boundary', out_bad)

        run_suite([])

        probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <future>\n#include <thread>\n',
            text=True,
            capture_output=True,
        )
        if probe.returncode == 0:
            run_suite(['-stdlib=libc++'])

    def test_concurrency_r67_shared_future_copy_completion_real_stl(self) -> None:
        src = self.root / 'r67_shared_future_copy_completion.cc'
        src.write_text('''
#include <chrono>
#include <functional>
#include <future>
#include <utility>
#include <vector>

static std::shared_future<void> g_sf;
void opaque_mut(std::shared_future<void>&);
void may_throw();

// --- Safe (0 FP) ---

std::shared_future<void> ok_codex_repro() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    a.wait();
    return b;
}

std::shared_future<void> ok_copy_get() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    b.get();
    return a;
}

std::shared_future<int> ok_nonvoid_get() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { return ++x; }).share();
    auto b = a;
    (void)a.get();
    return b;
}

std::shared_future<void> ok_invoke_wait_and_get(bool cond) {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    if (cond) {
        std::invoke(&std::shared_future<void>::wait, a);
    } else {
        std::invoke(&std::shared_future<void>::get, b);
    }
    return b;
}

std::shared_future<void> ok_both_branches_wait(bool cond) {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    if (cond) {
        a.wait();
    } else {
        b.wait();
    }
    return b;
}

void ok_outer_assign_after_wait(std::shared_future<void>& out_sf) {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    a.wait();
    out_sf = b;
    g_sf = b;
}

std::shared_future<void> ok_future_wait_then_share() {
    int x = 0;
    auto f = std::async(std::launch::async, [&] { ++x; });
    f.wait();
    return f.share();
}

std::shared_future<void> ok_pick_returns_waited_pick(bool cond) {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = std::async(std::launch::async, [&] { ++x; }).share();
    auto pick = cond ? a : b;
    pick.wait();
    return pick;
}

#ifdef TEST_BAD_R67
std::shared_future<void> bad_never_waited() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    return b;
}

std::shared_future<void> bad_conditional_wait(bool cond) {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    if (cond) {
        a.wait();
    }
    return b;
}

std::shared_future<void> bad_maybe_empty_wait(bool cond) {
    int x = 0;
    std::shared_future<void> a;
    auto b = std::async(std::launch::async, [&] { ++x; }).share();
    if (cond) {
        a = b;
    }
    a.wait();
    return b;
}

std::shared_future<void> bad_maybe_empty_invoke_wait(bool cond) {
    int x = 0;
    std::shared_future<void> a;
    auto b = std::async(std::launch::async, [&] { ++x; }).share();
    if (cond) {
        a = b;
    }
    std::invoke(&std::shared_future<void>::wait, a);
    return b;
}

std::shared_future<void> bad_pick_two_tasks(bool cond) {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = std::async(std::launch::async, [&] { ++x; }).share();
    auto pick = cond ? a : b;
    pick.wait();
    return a;
}

std::shared_future<void> bad_overwritten_a(std::shared_future<void> other_sf) {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    a = other_sf;
    a.wait();
    return b;
}

std::shared_future<void> bad_opaque_mut_a() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    opaque_mut(a);
    a.wait();
    return b;
}

std::shared_future<void> bad_wait_for() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    (void)a.wait_for(std::chrono::seconds(0));
    return b;
}

std::shared_future<void> bad_throw_before_wait() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    try {
        may_throw();
        a.wait();
    } catch (...) {
        return b;
    }
    return b;
}

std::shared_future<void> bad_moved_from_wait() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = std::move(a);
    a.wait();
    return b;
}

std::shared_future<void> bad_loop_multi_instance() {
    int x = 0;
    std::shared_future<void> a, b;
    for (int i = 0; i < 2; ++i) {
        a = std::async(std::launch::async, [&] { ++x; }).share();
        if (i == 0) {
            b = a;
        } else {
            a.wait();
        }
    }
    return b;
}
#endif
''')

        def run_suite(extra_flags: list[str]) -> None:
            self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', src, '--', *extra_flags)
            out_bad = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', src,
                                   '--', *extra_flags, '-DTEST_BAD_R67')
            self.assertIn('concurrency=11', out_bad)
            self.assertIn('stack address or local reference passed across thread boundary', out_bad)

        run_suite([])

        probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <future>\n#include <functional>\n',
            text=True,
            capture_output=True,
        )
        if probe.returncode == 0:
            run_suite(['-stdlib=libc++'])

    def test_concurrency_r68_lifetime_end_per_var_real_stl(self) -> None:
        src = self.root / 'r68_lifetime_end_per_var.cc'
        src.write_text('''
#include <functional>
#include <future>
#include <string>
#include <thread>

void may_throw();
void take_ptr(int*);
void opaque_mut_ptr(int*&);

struct Guard {
    int v = 0;
    ~Guard() noexcept {}
};

// --- Safe (0 FP) ---

void ok_codex_repro_wait() {
    std::future<void> f;
    int local = 0;
    f = std::async(std::launch::async, [&local] { ++local; });
    {
        int unrelated = 0;
        (void)unrelated;
    }
    f.wait();
}

void ok_codex_repro_get_nontrivial_unrelated() {
    std::future<void> f;
    int local = 0;
    f = std::async(std::launch::async, [&local] { ++local; });
    {
        std::string unrelated;
        Guard g{1};
        (void)unrelated;
        (void)g;
    }
    f.get();

    std::future<int> fi;
    int local2 = 0;
    fi = std::async(std::launch::async, [&local2] { return ++local2; });
    {
        std::string unrelated;
        (void)unrelated;
    }
    (void)fi.get();
}

void ok_jthread_and_thread_unrelated_before_join() {
    {
        std::jthread t;
        int local = 0;
        t = std::jthread([&local] { ++local; });
        {
            std::string unrelated;
            Guard g{2};
            (void)unrelated;
            (void)g;
        }
        t.join();
    }
    {
        std::thread t;
        int local = 0;
        t = std::thread([&local] { ++local; });
        {
            int unrelated = 0;
            (void)unrelated;
        }
        t.join();
    }
}

void ok_in_scope_unrelated_borrows_outer_local_and_ptr() {
    {
        std::future<void> f;
        int a = 0;
        {
            int b = 0;
            f = std::async(std::launch::async, [&a] { ++a; });
            (void)b;
        }
        f.wait();
    }
    {
        std::future<void> f;
        int local = 0;
        int* p = &local;
        f = std::async(std::launch::async, [p] { ++*p; });
        {
            int unrelated = 0;
            (void)unrelated;
        }
        f.wait();
    }
    {
        std::future<void> f;
        int local = 0;
        int* p = &local;
        {
            int unrelated = 0;
            f = std::async(std::launch::async, [p] { ++*p; });
            (void)unrelated;
        }
        f.wait();
    }
    {
        std::jthread t;
        int local = 0;
        int* p = &local;
        {
            int unrelated = 0;
            t = std::jthread([p] { ++*p; });
            (void)unrelated;
        }
        t.join();
    }
}

void ok_future_after_local_unrelated_no_wait(int param) {
    int local = 0;
    auto f = std::async(std::launch::async, [&local, &param] { local += param; });
    {
        std::string unrelated = "hi";
        (void)unrelated;
    }
    (void)f;
}

void ok_shared_future_unrelated_before_wait() {
    std::shared_future<void> sf;
    int local = 0;
    sf = std::async(std::launch::async, [&local] { ++local; }).share();
    {
        int unrelated = 0;
        (void)unrelated;
    }
    sf.wait();
}

#ifdef TEST_BAD_R68
void bad_inner_local_dies_before_wait() {
    std::future<void> f;
    {
        int local = 0;
        f = std::async(std::launch::async, [&local] { ++local; });
    }
    f.wait();
}

void bad_inner_nontrivial_local_dies_before_wait() {
    std::future<void> f;
    {
        std::string local = "hi";
        f = std::async(std::launch::async, [&local] { (void)local.size(); });
    }
    f.wait();
}

void bad_no_wait_with_unrelated() {
    std::future<void> f;
    int local = 0;
    f = std::async(std::launch::async, [&local] { ++local; });
    {
        int unrelated = 0;
        (void)unrelated;
    }
}

void bad_throw_before_wait() {
    std::future<void> f;
    int local = 0;
    f = std::async(std::launch::async, [&local] { ++local; });
    may_throw();
    f.wait();
}

void bad_throwing_unrelated_ctor_before_wait() {
    std::future<void> f;
    int local = 0;
    f = std::async(std::launch::async, [&local] { ++local; });
    {
        std::string throwing_unrelated = "hi";
        (void)throwing_unrelated;
    }
    f.wait();
}

void bad_early_return_before_wait(bool cond) {
    std::future<void> f;
    int local = 0;
    f = std::async(std::launch::async, [&local] { ++local; });
    if (cond) return;
    f.wait();
}

void bad_ptr_alias_no_wait() {
    std::future<void> f;
    int local = 0;
    int* p = &local;
    f = std::async(std::launch::async, [p] { ++*p; });
    {
        int unrelated = 0;
        (void)unrelated;
    }
}

void bad_ambiguous_ptr_in_scope_dying(bool cond) {
    std::future<void> f;
    int outer = 0;
    {
        int inner = 0;
        int* p = cond ? &outer : &inner;
        f = std::async(std::launch::async, [p] { ++*p; });
    }
    f.wait();
}

void bad_jthread_inner_dies_before_join() {
    std::jthread t;
    {
        int local = 0;
        t = std::jthread([&local] { ++local; });
    }
    t.join();
}

void bad_jthread_throw_before_join() {
    std::jthread t;
    int local = 0;
    t = std::jthread([&local] { ++local; });
    may_throw();
    t.join();
}

void bad_jthread_early_return_before_join(bool cond) {
    std::jthread t;
    int local = 0;
    t = std::jthread([&local] { ++local; });
    if (cond) return;
    t.join();
}

void bad_thread_inner_dies_before_join() {
    std::thread t;
    {
        int local = 0;
        t = std::thread([&local] { ++local; });
    }
    t.join();
}

void bad_shared_future_inner_dies_before_wait() {
    std::shared_future<void> sf;
    {
        int local = 0;
        sf = std::async(std::launch::async, [&local] { ++local; }).share();
    }
    sf.wait();
}

std::future<void> bad_escaping_future_param(int param) {
    return std::async(std::launch::async, [&param] { (void)param; });
}
#endif
''')

        def run_suite(extra_flags: list[str]) -> None:
            self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', src, '--', *extra_flags)
            out_bad = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', src,
                                   '--', *extra_flags, '-DTEST_BAD_R68')
            self.assertIn('concurrency=14', out_bad)
            self.assertIn('stack address or local reference passed across thread boundary', out_bad)

        run_suite([])

        probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <future>\n#include <thread>\n#include <string>\n',
            text=True,
            capture_output=True,
        )
        if probe.returncode == 0:
            run_suite(['-stdlib=libc++'])

    def test_concurrency_r69_deferred_async_unexecuted_lifetime_real_stl(self) -> None:
        src = self.root / 'r69_deferred_async_lifetime.cc'
        src.write_text('''\
#include <chrono>
#include <functional>
#include <future>
#include <optional>
#include <utility>
#include <vector>

static std::future<void> g_fut;
void may_throw();
void inspect_const_future(const std::future<void>& f);

// --- 0-FP cases: unexecuted deferred tasks and safe waits ---

void ok_codex_repro_unwaited_deferred() {
    std::future<void> f;
    {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; });
    }
}

void ok_reversed_decl_order_unwaited_deferred() {
    std::future<void> f;
    int local = 0;
    f = std::async(std::launch::deferred, [&local] { ++local; });
}

void ok_throw_before_wait_deferred() {
    std::future<void> f;
    int local = 0;
    f = std::async(std::launch::deferred, [&local] { ++local; });
    may_throw();
    f.wait();
}

void ok_early_return_before_wait_deferred(bool cond) {
    std::future<void> f;
    int local = 0;
    f = std::async(std::launch::deferred, [&local] { ++local; });
    if (cond) return;
    f.wait();
}

void ok_shared_future_unwaited_deferred() {
    std::shared_future<void> sf, sf2;
    {
        int local = 0;
        sf = std::async(std::launch::deferred, [&local] { ++local; }).share();
        sf2 = sf;
    }
}

void ok_wait_for_after_local_dies_deferred() {
    std::future<void> f;
    {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; });
    }
    (void)f.wait_for(std::chrono::seconds(0));
}

void ok_stack_prov_ptr_unwaited_deferred() {
    std::future<void> f;
    int local = 0;
    int* p = &local;
    f = std::async(std::launch::deferred, [p] { ++*p; });
}

void ok_waited_while_local_alive_deferred() {
    {
        int local = 0;
        auto f = std::async(std::launch::deferred, [&local] { ++local; });
        f.wait();
    }
}

void ok_outer_local_survives_inner_dies_deferred() {
    int outer = 0;
    std::future<void> f;
    {
        int inner = 0;
        f = std::async(std::launch::deferred, [&outer] { ++outer; });
        (void)inner;
    }
    f.wait();
}

void ok_loop_local_future_deferred(bool cond) {
    for (int i = 0; i < 2; ++i) {
        std::future<void> f;
        int local = i;
        f = std::async(std::launch::deferred, [&local] { ++local; });
        if (cond) f.wait();
    }
}

void ok_try_catch_unwaited_deferred() {
    std::future<void> f;
    try {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; });
        may_throw();
    } catch (...) {
    }
}

#ifdef TEST_BAD_R69
// --- 0-FN cases: deferred tasks executed after local death, escaping, or non-deferred ---

void bad_deferred_wait_after_local_dies() {
    std::future<void> f;
    {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; });
    }
    f.wait();
}

void bad_deferred_get_after_local_dies() {
    std::future<void> f;
    {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; });
    }
    f.get();
}

void bad_deferred_invoke_wait_get_cref_after_local_dies() {
    std::future<void> f1, f2, f3;
    {
        int local = 0;
        f1 = std::async(std::launch::deferred, [&local] { ++local; });
        f2 = std::async(std::launch::deferred, [&local] { ++local; });
        f3 = std::async(std::launch::deferred, [&local] { ++local; });
    }
    std::invoke(&std::future<void>::wait, f1);
    std::invoke(&std::future<void>::get, f2);
    std::invoke(&std::future<void>::wait, std::cref(f3));
}

void bad_deferred_shared_future_copy_wait_after_local_dies() {
    std::shared_future<void> sf, sf2;
    {
        int local = 0;
        sf = std::async(std::launch::deferred, [&local] { ++local; }).share();
        sf2 = sf;
    }
    sf2.wait();
}

std::future<void> bad_deferred_direct_return() {
    int local = 0;
    return std::async(std::launch::deferred, [&local] { ++local; });
}

std::future<void> bad_deferred_local_return() {
    int local = 0;
    auto f = std::async(std::launch::deferred, [&local] { ++local; });
    return f;
}

void bad_deferred_global_and_out_param(std::future<void>& out_fut) {
    int local = 0;
    g_fut = std::async(std::launch::deferred, [&local] { ++local; });
    out_fut = std::async(std::launch::deferred, [&local] { ++local; });
}

void bad_deferred_stack_prov_ptr_waited_after_local_dies() {
    std::future<void> f;
    {
        int local = 0;
        int* p = &local;
        f = std::async(std::launch::deferred, [p] { ++*p; });
    }
    f.wait();
}

void bad_deferred_loop_reiteration_wait_after_prev_local_dies() {
    std::future<void> f;
    for (int i = 0; i < 2; ++i) {
        int local = i;
        if (i == 0) f = std::async(std::launch::deferred, [&local] { ++local; });
        if (i == 1) f.wait();
    }
}

void bad_deferred_try_catch_wait_in_catch() {
    std::future<void> f;
    try {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; });
        may_throw();
    } catch (...) {
        f.wait();
    }
}

void bad_deferred_const_ref_inspect_after_local_dies() {
    std::future<void> f;
    {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; });
    }
    inspect_const_future(f);
}

void bad_deferred_vector_and_optional_waited_after_local_dies() {
    std::vector<std::future<void>> v;
    std::optional<std::future<void>> opt;
    {
        int local = 0;
        v.push_back(std::async(std::launch::deferred, [&local] { ++local; }));
        opt.emplace(std::async(std::launch::deferred, [&local] { ++local; }));
    }
    v[0].wait();
    opt->wait();
}

void bad_non_deferred_policies_still_warn_unwaited() {
    {
        std::future<void> f;
        {
            int local = 0;
            f = std::async(std::launch::async, [&local] { ++local; });
        }
    }
    {
        std::future<void> f;
        {
            int local = 0;
            f = std::async([&local] { ++local; });
        }
    }
    {
        std::future<void> f;
        {
            int local = 0;
            f = std::async(std::launch::async | std::launch::deferred, [&local] { ++local; });
        }
    }
    {
        std::launch runtime_pol = std::launch::deferred;
        std::future<void> f;
        {
            int local = 0;
            f = std::async(runtime_pol, [&local] { ++local; });
        }
    }
}
#endif
''')

        def run_suite(extra_flags: list[str]) -> None:
            self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', src, '--', *extra_flags)
            out_bad = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', src,
                                   '--', *extra_flags, '-DTEST_BAD_R69')
            self.assertIn('concurrency=20', out_bad)
            self.assertIn('stack address or local reference passed across thread boundary', out_bad)

        run_suite([])

        probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <future>\n#include <optional>\n#include <vector>\n',
            text=True,
            capture_output=True,
        )
        if probe.returncode == 0:
            run_suite(['-stdlib=libc++'])

    def test_concurrency_r70_deferred_async_nontrivial_dtor_real_stl(self) -> None:
        src = self.root / 'r70_deferred_async_nontrivial_dtor.cc'
        src.write_text('''\
#include <array>
#include <functional>
#include <future>
#include <memory>
#include <optional>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

static int g_global = 0;
void may_throw();

struct Cleanup {
    int* p;
    ~Cleanup() {
        if (p) ++*p;
    }
};

struct TrivialView {
    int* p;
};

struct TrivialRefToCleanup {
    Cleanup& ref;
};

struct FunctorWithDtor {
    int& r;
    ~FunctorWithDtor() { ++r; }
    void operator()() {}
};

struct FunctorCtorWithDtor {
    int& r;
    explicit FunctorCtorWithDtor(int& x) : r(x) {}
    ~FunctorCtorWithDtor() { ++r; }
    void operator()() {}
};

template <typename F>
struct ScopeGuard {
    F fn;
    ~ScopeGuard() { fn(); }
};

struct MemberDeferredHolder {
    std::future<void> f;

    void ok_member_waited_trivial() {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; });
        f.wait();
    }

    void ok_member_get_nontrivial() {
        int local = 0;
        Cleanup c{&local};
        f = std::async(std::launch::deferred, [c] {});
        f.get();
    }
#ifdef TEST_BAD_R70
    void bad_member_waited_nontrivial() {
        int local = 0;
        Cleanup c{&local};
        f = std::async(std::launch::deferred, [c] {});
        f.wait();
    }
#endif
};

// --- 0-FP controls ---

void ok_trivial_captures_unexecuted() {
    std::future<void> f1, f2, f3, f4;
    {
        int local = 0;
        int* p = &local;
        TrivialView v{&local};
        Cleanup c{&local};
        TrivialRefToCleanup tr{c};
        f1 = std::async(std::launch::deferred, [&local] { ++local; });
        f2 = std::async(std::launch::deferred, [p] { ++*p; });
        f3 = std::async(std::launch::deferred, [v] { ++*v.p; });
        f4 = std::async(std::launch::deferred, [tr] { (void)tr.ref; });
    }
}

void ok_mixed_string_and_trivial_ref_unexecuted() {
    std::future<void> f1, f2;
    {
        int local = 0;
        std::string msg = "ok";
        f1 = std::async(std::launch::deferred, [msg, &local] {
            (void)msg;
            ++local;
        });
        f2 = std::async(std::launch::deferred, [](std::string, int&) {}, msg, std::ref(local));
    }
}

void ok_future_dies_before_local_and_temp_future() {
    {
        int local = 0;
        Cleanup c{&local};
        auto f = std::async(std::launch::deferred, [c] {});
        (void)f;
    }
    {
        int local = 0;
        Cleanup c{&local};
        auto f = std::async(std::launch::deferred, [c] {});
        may_throw();
        f.get();
    }
    {
        int local = 0;
        Cleanup c{&local};
        (void)std::async(std::launch::deferred, [c] {});
    }
}

void ok_cleanup_global_or_overwritten_to_global() {
    std::future<void> f1, f2, f3;
    {
        int local = 0;
        Cleanup c1{&g_global};
        Cleanup c2{&local};
        c2.p = &g_global;
        f1 = std::async(std::launch::deferred, [c1] {});
        f2 = std::async(std::launch::deferred, [c2] {});
        f3 = std::async(std::launch::deferred, std::bind([](Cleanup) {}, c2));
    }
}

void ok_unique_future_get_or_reset_before_local_dies() {
    {
        std::future<void> f;
        {
            int local = 0;
            Cleanup c{&local};
            f = std::async(std::launch::deferred, [c] {});
            f.get();
        }
    }
    {
        std::future<void> f;
        {
            int local = 0;
            Cleanup c{&local};
            f = std::async(std::launch::deferred, [c] {});
            f = {};
        }
    }
    {
        std::optional<std::future<void>> opt;
        {
            int local = 0;
            Cleanup c{&local};
            opt.emplace(std::async(std::launch::deferred, [c] {}));
            opt.reset();
        }
    }
    {
        std::vector<std::future<void>> vec;
        {
            int local = 0;
            Cleanup c{&local};
            vec.push_back(std::async(std::launch::deferred, [c] {}));
            vec.clear();
        }
    }
}

void ok_cref_and_trivial_bind_unexecuted() {
    std::future<void> f1, f2;
    {
        int local = 0;
        Cleanup c{&local};
        f1 = std::async(std::launch::deferred, [](const Cleanup&) {}, std::cref(c));
        f2 = std::async(std::launch::deferred, std::bind([](int&) {}, std::ref(local)));
    }
}

std::future<void> ok_wait_then_return_trivial_deferred() {
    int local = 0;
    auto f = std::async(std::launch::deferred, [&local] { ++local; });
    f.wait();
    return f;
}

#ifdef TEST_BAD_R70
// --- 0-FN cases (26 warnings) ---

void bad_codex_repro_deferred_cleanup() {
    std::future<void> f;
    {
        int local = 0;
        Cleanup c{&local};
        f = std::async(std::launch::deferred, [c] {});
    }
}

void bad_init_and_move_captures() {
    std::future<void> f1, f2;
    {
        int local = 0;
        Cleanup c{&local};
        f1 = std::async(std::launch::deferred, [c = Cleanup{&local}] {});
        f2 = std::async(std::launch::deferred, [c = std::move(c)] {});
    }
}

void bad_bound_arguments() {
    std::future<void> f1, f2, f3;
    {
        int local = 0;
        Cleanup c{&local};
        f1 = std::async(std::launch::deferred, [](Cleanup) {}, c);
        f2 = std::async(std::launch::deferred, [](Cleanup) {}, Cleanup{&local});
        f3 = std::async(std::launch::deferred, [](Cleanup) {}, std::move(c));
    }
}

void bad_functors_with_dtor() {
    std::future<void> f1, f2;
    {
        int local = 0;
        FunctorWithDtor fn1{local};
        FunctorCtorWithDtor fn2(local);
        f1 = std::async(std::launch::deferred, fn1);
        f2 = std::async(std::launch::deferred, fn2);
    }
}

void bad_bind_and_std_function() {
    std::future<void> f1, f2, f3, f4;
    {
        int local = 0;
        Cleanup c{&local};
        auto b = std::bind([](Cleanup) {}, c);
        std::function<void()> fn_var;
        fn_var = [c] {};
        f1 = std::async(std::launch::deferred, std::bind([](Cleanup) {}, c));
        f2 = std::async(std::launch::deferred, b);
        f3 = std::async(std::launch::deferred, std::function<void()>([c] {}));
        f4 = std::async(std::launch::deferred, fn_var);
    }
}

void bad_reversed_order_and_unwind() {
    {
        std::future<void> f;
        int local = 0;
        Cleanup c{&local};
        f = std::async(std::launch::deferred, [c] {});
    }
    {
        std::future<void> f;
        {
            int local = 0;
            Cleanup c{&local};
            f = std::async(std::launch::deferred, [c] {});
        }
        may_throw();
    }
    {
        std::future<void> f;
        int local = 0;
        Cleanup c{&local};
        f = std::async(std::launch::deferred, [c] {});
        may_throw();
        f.get();
    }
}

void bad_shared_future_and_wait_retains_state() {
    {
        std::shared_future<void> sf;
        {
            int local = 0;
            Cleanup c{&local};
            sf = std::async(std::launch::deferred, [c] {}).share();
        }
    }
    {
        std::future<void> f;
        {
            int local = 0;
            Cleanup c{&local};
            f = std::async(std::launch::deferred, [c] {});
            f.wait();
        }
    }
    {
        std::shared_future<void> sf;
        {
            int local = 0;
            Cleanup c{&local};
            sf = std::async(std::launch::deferred, [c] {}).share();
            sf.get();
        }
    }
}

std::future<void> bad_wait_then_return_nontrivial() {
    int local = 0;
    Cleanup c{&local};
    auto f = std::async(std::launch::deferred, [c] {});
    f.wait();
    return f;
}

void bad_reset_after_local_dies_and_stl_wrappers() {
    {
        std::future<void> f;
        {
            int local = 0;
            Cleanup c{&local};
            f = std::async(std::launch::deferred, [c] {});
        }
        f = {};
    }
    {
        std::future<void> f1, f2, f3;
        {
            int local = 0;
            std::optional<Cleanup> opt{Cleanup{&local}};
            std::vector<Cleanup> vec;
            vec.push_back(Cleanup{&local});
            auto tup = std::make_tuple(Cleanup{&local});
            f1 = std::async(std::launch::deferred, [opt] {});
            f2 = std::async(std::launch::deferred, [vec] {});
            f3 = std::async(std::launch::deferred, [tup] {});
        }
    }
}

void bad_scope_guard_and_unique_ptr_deleter() {
    {
        std::future<void> f;
        {
            int local = 0;
            auto g = ScopeGuard{[&local] { ++local; }};
            f = std::async(std::launch::deferred, [](auto) {}, g);
        }
    }
    {
        std::future<void> f;
        {
            int local = 0;
            auto del = [&local](int* p) {
                ++local;
                delete p;
            };
            std::unique_ptr<int, decltype(del)> up(new int(1), del);
            f = std::async(std::launch::deferred, [up = std::move(up)] {});
        }
    }
}
#endif
''')

        def run_suite(extra_flags: list[str]) -> None:
            self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', src, '--', *extra_flags)
            out_bad = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', src,
                                   '--', *extra_flags, '-DTEST_BAD_R70')
            self.assertIn('concurrency=26', out_bad)
            self.assertIn('stack address or local reference passed across thread boundary', out_bad)

        run_suite([])

        probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <future>\n#include <memory>\n#include <optional>\n#include <vector>\n',
            text=True,
            capture_output=True,
        )
        if probe.returncode == 0:
            run_suite(['-stdlib=libc++'])


if __name__ == '__main__':
    unittest.main(argv=sys.argv[:1])
