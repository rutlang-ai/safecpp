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

    def test_concurrency_custom_unlocker_throw_before_unlock(self) -> None:
        src = self.root / 'custom_unlocker_throw_before_unlock.cc'
        src.write_text('''
#include <mutex>

void may_throw();
void no_throw() noexcept;

struct BadUnlocker {
    std::mutex& m;
    ~BadUnlocker() noexcept(false) { may_throw(); m.unlock(); }
};

struct BadIfUnlocker {
    std::mutex* m;
    ~BadIfUnlocker() noexcept(false) { if (may_throw(); m) m->unlock(); }
};

struct NoexceptUnlocker {
    std::mutex& m;
    ~NoexceptUnlocker() noexcept { no_throw(); m.unlock(); }
};

void bad() { std::mutex m; m.lock(); BadUnlocker guard{m}; }
void bad_if() { std::mutex m; m.lock(); BadIfUnlocker guard{&m}; }
void good() { std::mutex m; m.lock(); NoexceptUnlocker guard{m}; }
''')
        result = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', src)
        self.assertIn('concurrency=2', result)
        self.assertIn('mutex locked without matching unlock on exit path', result)
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', src,
                     '--', '-fno-exceptions')

    def test_concurrency_custom_unlocker_mutated_mutex_field(self) -> None:
        src = self.root / 'custom_unlocker_mutated_mutex_field.cc'
        src.write_text('''
#include <mutex>

struct BadDirect {
    std::mutex* p;
    ~BadDirect() { p = nullptr; if (p) p->unlock(); }
};

struct BadGuarded {
    std::mutex* p;
    ~BadGuarded() { if (p = nullptr; p) p->unlock(); }
};

struct GoodUnrelated {
    std::mutex* p;
    int n = 0;
    ~GoodUnrelated() { n = 1; if (p) p->unlock(); }
};

struct GoodReadOnly {
    std::mutex* p;
    ~GoodReadOnly() { if (p) p->unlock(); p = nullptr; }
};

void bad_direct() { std::mutex m; m.lock(); BadDirect guard{&m}; }
void bad_guarded() { std::mutex m; m.lock(); BadGuarded guard{&m}; }
void good_unrelated() { std::mutex m; m.lock(); GoodUnrelated guard{&m}; }
void good_read_only() { std::mutex m; m.lock(); GoodReadOnly guard{&m}; }
''')
        result = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', src)
        self.assertIn('concurrency=2', result)
        noexc = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', src,
                             '--', '-fno-exceptions')
        self.assertIn('concurrency=2', noexc)

    def test_concurrency_custom_unlocker_constructor_mutation(self) -> None:
        src = self.root / 'custom_unlocker_constructor_mutation.cc'
        src.write_text('''
#include <mutex>

struct BadCtor {
    std::mutex* p;
    BadCtor(std::mutex* q) : p(q) { p = nullptr; }
    ~BadCtor() { if (p) p->unlock(); }
};

struct BadCtorGuarded {
    std::mutex* p;
    BadCtorGuarded(std::mutex* q) : p(q) { if (p) p = nullptr; }
    ~BadCtorGuarded() { if (p) p->unlock(); }
};

struct GoodCtor {
    std::mutex* p;
    int n;
    GoodCtor(std::mutex* q) : p(q), n(1) {}
    ~GoodCtor() { if (p) p->unlock(); }
};

struct BadLaterDefault {
    std::mutex* p;
    int n = (p = nullptr, 1);
    BadLaterDefault(std::mutex* q) : p(q) {}
    ~BadLaterDefault() { if (p) p->unlock(); }
};

void bad_ctor() { std::mutex m; m.lock(); BadCtor guard{&m}; }
void bad_ctor_guarded() { std::mutex m; m.lock(); BadCtorGuarded guard{&m}; }
void good_ctor() { std::mutex m; m.lock(); GoodCtor guard{&m}; }
void bad_later_default() { std::mutex m; m.lock(); BadLaterDefault guard{&m}; }
''')
        result = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', src)
        self.assertIn('concurrency=3', result)
        noexc = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', src,
                             '--', '-fno-exceptions')
        self.assertIn('concurrency=3', noexc)

    def test_concurrency_custom_unlocker_caller_field_mutation(self) -> None:
        src = self.root / 'custom_unlocker_caller_field_mutation.cc'
        src.write_text('''
#include <mutex>

struct Guard {
    std::mutex* p;
    int other = 0;
    ~Guard() { if (p) p->unlock(); }
};

void bad_direct() { std::mutex m; m.lock(); Guard g{&m}; g.p = nullptr; }
void bad_replace(std::mutex& n) {
    std::mutex m; m.lock(); Guard g{&m}; g.p = &n;
}
void bad_branch(bool b) {
    std::mutex m; m.lock(); Guard g{&m}; if (b) g.p = nullptr;
}
void bad_alias() {
    std::mutex m; m.lock(); Guard g{&m}; auto& r = g; r.p = nullptr;
}
void good_other() { std::mutex m; m.lock(); Guard g{&m}; g.other = 1; }
void good_explicit() { std::mutex m; m.lock(); Guard g{&m}; g.p = nullptr; m.unlock(); }
''')
        result = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', src)
        self.assertIn('concurrency=4', result)
        noexc = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', src,
                             '--', '-fno-exceptions')
        self.assertIn('concurrency=4', noexc)
        nested_src = self.root / 'custom_unlocker_caller_extra.cc'
        nested_src.write_text('''
#include <mutex>
struct Cleanup { std::mutex* p; std::mutex* other=nullptr; ~Cleanup(){if(p)p->unlock();} };
using M = std::mutex;
void sibling(M& m, M& n) {
    m.lock(); Cleanup g{&m}; n.lock(); Cleanup h{&n}; g.p = nullptr; m.unlock();
}
struct Multi { M* p; std::unique_lock<M> lk; ~Multi() { if (p) p->unlock(); } };
void nested(M& m, M& n) {
    m.lock(); Multi g{&m, {}}; n.lock();
    g.lk = std::unique_lock<M>(n, std::adopt_lock); g.p = nullptr; m.unlock();
}
''')
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', nested_src,
                     '--', '-fno-exceptions')

    def test_concurrency_custom_lambda_unlocker_throw_before_unlock(self) -> None:
        src = self.root / 'custom_lambda_unlocker_throw_before_unlock.cc'
        src.write_text('''
#include <mutex>

void may_throw();
void no_throw() noexcept;

template <typename F>
struct Guard {
    F fn;
    ~Guard() noexcept(false) { fn(); }
};
template <typename F>
Guard(F) -> Guard<F>;

void bad(std::mutex& m) {
    m.lock();
    Guard guard{[&] { may_throw(); m.unlock(); }};
}
void good(std::mutex& m) {
    m.lock();
    Guard guard{[&] { no_throw(); m.unlock(); }};
}
void after_unlock(std::mutex& m) {
    m.lock();
    Guard guard{[&] { m.unlock(); may_throw(); }};
}
''')
        result = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', src)
        self.assertIn('concurrency=1', result)
        self.assertIn('mutex locked without matching unlock on exit path', result)
        self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', src,
                     '--', '-fno-exceptions')

    def test_concurrency_virtual_operator_call_may_throw(self) -> None:
        src = self.root / 'virtual_operator_call_may_throw.cc'
        src.write_text('''
#include <mutex>

struct Base { virtual void operator()(); };
void Base::operator()() {}
void fail();
struct Throwing : Base { void operator()() override { fail(); } };
struct FinalSafe final : Base { void operator()() noexcept override {} };
struct Plain { void operator()() {} };

void bad(Base& action) {
    std::mutex m; m.lock(); action(); m.unlock();
}
void safe_final(FinalSafe& action) {
    std::mutex m; m.lock(); action(); m.unlock();
}
void safe_plain() {
    std::mutex m; m.lock(); Plain action; action(); m.unlock();
}
''')
        result = self.run_cli(1, '--std', 'c++23', '--checks', 'concurrency', src)
        self.assertIn('concurrency=1', result)
        noexc = self.run_cli(0, '--std', 'c++23', '--checks', 'concurrency', src,
                             '--', '-fno-exceptions')
        self.assertIn('safecpp check: 1 command checked, 0 failed', noexc)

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


    def test_lifetime_ext_opt_in_sarif_and_dangling_gsl(self):
        src = self.root / 'lifetime_ext.cc'
        src.write_text('''#ifdef TEST_PERSISTENT_FIELD
struct RawHolder { int* raw; };
#endif
#ifdef TEST_USE_AFTER_MOVE
namespace std {
template <typename T> struct remove_reference { using type = T; };
template <typename T> struct remove_reference<T&> { using type = T; };
template <typename T> struct remove_reference<T&&> { using type = T; };
template <typename T>
constexpr typename remove_reference<T>::type&& move(T&& t) noexcept {
    return static_cast<typename remove_reference<T>::type&&>(t);
}
}
struct Movable {
    int val = 0;
    Movable() = default;
    ~Movable() {}
    Movable(Movable&& o) noexcept : val(o.val) { o.val = 0; }
    int get() const { return val; }
};
int bad_uam() {
    Movable a;
    Movable b(std::move(a));
    return a.get() + b.get();
}
#endif
#ifdef TEST_ESCAPING_LAMBDA
#include "safecpp/linear_type.h"
template <typename F>
void schedule_async(SAFECPP_ASYNC_RETAINED F&& cb) { (void)cb; }
void bad_lambda() {
    int local = 1;
    schedule_async([&local]() { return local; });
}
#endif
#ifdef TEST_DANGLING_GSL
struct [[gsl::Owner]] Box { int x = 0; };
struct [[gsl::Pointer]] View { View(const Box&) {} };
void dangling_view() {
    View v = Box{};
    (void)v;
}
#endif
''')
        # Clean file passes opt-in check and reports [lifetime-ext].
        clean = self.run_cli(0, '--checks', 'lifetime-ext', src)
        self.assertIn('[lifetime-ext]', clean)

        # Default 14 checks stay intact and do not enable opt-in lifetime-ext.
        self.assertIn('[cfg+borrow, pointer, heap, allocator, init, reset, lifetime, shard, sensitive, cstring, null, crypto, stack, type]',
                      self.run_cli(0, src, '--', '-DTEST_USE_AFTER_MOVE'))

        report = self.root / 'lifetime_ext.sarif'
        for define, expected in [
            ('-DTEST_PERSISTENT_FIELD',
             'persistent struct field stores raw pointer, reference, or non-owning view'),
            ('-DTEST_USE_AFTER_MOVE', 'use of object after std::move'),
            ('-DTEST_ESCAPING_LAMBDA',
             'escaping lambda captures local variable or this by reference'),
        ]:
            with self.subTest(define=define):
                out = self.run_cli(1, '--checks', 'lifetime-ext', '--sarif', report,
                                   src, '--', define)
                self.assertIn('lifetime-ext=1', out)
                self.assertIn(expected, out)
                results = json.loads(report.read_text())['runs'][0]['results']
                self.assertEqual([r['ruleId'] for r in results], ['safecpp/lifetime-ext'])
                self.assertIn(expected, results[0]['message']['text'])
                self.assertGreater(
                    results[0]['locations'][0]['physicalLocation']['region']['startLine'], 1)

        # Combinable with other checks (e.g. heap,lifetime-ext, default,lifetime-ext, and all).
        combined = self.run_cli(1, '--checks', 'heap,lifetime-ext', '--sarif', report,
                                src, '--', '-DTEST_USE_AFTER_MOVE')
        self.assertIn('[heap, lifetime-ext]', combined)
        self.assertIn('lifetime-ext=1', combined)
        self.assertIn('[cfg+borrow, pointer, heap, allocator, init, reset, lifetime, shard, '
                      'sensitive, cstring, null, crypto, stack, type, lifetime-ext]',
                      self.run_cli(0, '--checks', 'default,lifetime-ext', src))
        all_out = self.run_cli(0, '--checks', 'all', src)
        self.assertIn('lifetime-ext', all_out)
        self.assertIn('ptr-arith', all_out)
        self.assertIn('mixed-sign-compare', all_out)

        # Built-in -Werror=dangling-gsl fires even if -w or -Xclang -w is passed and routes to safecpp/lifetime-ext.
        for suppress in (['-w'], ['-Xclang', '-w']):
            with self.subTest(suppress=suppress):
                out = self.run_cli(1, '--checks', 'lifetime-ext', '--sarif', report,
                                   src, '--', '-DTEST_DANGLING_GSL', *suppress)
                self.assertIn('dangling-gsl', out)
                results = json.loads(report.read_text())['runs'][0]['results']
                self.assertTrue(
                    any(r['ruleId'] == 'safecpp/lifetime-ext' for r in results), results)
                self.assertFalse(
                    any(r['ruleId'] == 'safecpp/clang' for r in results), results)
    def test_lifetime_ext_stdlib_iter_swap_and_array_fill(self):
        src = self.root / 'lifetime_ext_stdlib.cc'
        src.write_text('''#include <algorithm>
#include <array>
#include <functional>
#include <iterator>
#include <span>
#include <vector>

#ifdef TEST_STD_ITER_SWAP_BAD
std::function<int()> bad_std_iter_swap() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x] { return x; };
    std::iter_swap(&a, &b);
    return b;
}
#endif

#ifdef TEST_RANGES_ITER_SWAP_BAD
std::function<int()> bad_ranges_iter_swap() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x] { return x; };
    auto* pa = &a;
    auto* pb = &b;
    std::ranges::iter_swap(pa, pb);
    return b;
}
#endif

#ifdef TEST_ARRAY_FILL_BAD
int bad_array_fill() {
    std::array<std::vector<int>, 1> a{std::vector<int>{1}};
    auto it = a[0].begin();
    a.fill(std::vector<int>{});
    return *it;
}
#endif

#ifdef TEST_ARRAY_FILL_NESTED_BAD
int bad_array_fill_nested() {
    std::array<std::array<std::vector<int>, 1>, 1> aa{
        std::array<std::vector<int>, 1>{std::vector<int>{1}}};
    auto it = aa[0][0].begin();
    aa.fill({});
    return *it;
}
#endif

std::function<int()> ok_iter_swap_safe() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x] { return x; };
    b = [x] { return x; };
    std::iter_swap(&a, &b);
    return a;
}

std::function<int()> ok_ranges_iter_swap_double() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x] { return x; };
    b = [x] { return x; };
    auto* pa = &a;
    auto* pb = &b;
    std::ranges::iter_swap(pa, pb);
    std::ranges::iter_swap(pa, pb);
    return b;
}

int ok_array_fill_primitives() {
    std::array<int, 2> a{1, 2};
    auto it = a.begin();
    int& r = a[0];
    int* p = a.data();
    std::span<int> sp(a);
    a.fill(42);
    return *it + r + *p + sp[0];
}

std::size_t ok_array_fill_outer_iter_and_ref() {
    std::array<std::vector<int>, 1> a{std::vector<int>{1}};
    auto it = a.begin();
    auto& r = a[0];
    a.fill(std::vector<int>{2, 3});
    return it->size() + r.size();
}
''')
        # Negative cases pass cleanly with no false positives.
        self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++20')

        for define, expected in [
            ('-DTEST_STD_ITER_SWAP_BAD',
             'escaping lambda captures local variable or this by reference'),
            ('-DTEST_RANGES_ITER_SWAP_BAD',
             'escaping lambda captures local variable or this by reference'),
            ('-DTEST_ARRAY_FILL_BAD',
             'use of iterator, pointer, or view invalidated by container mutation'),
            ('-DTEST_ARRAY_FILL_NESTED_BAD',
             'use of iterator, pointer, or view invalidated by container mutation'),
        ]:
            with self.subTest(define=define):
                out = self.run_cli(1, '--checks', 'lifetime-ext', src, '--', '-std=c++20', define)
                self.assertIn('lifetime-ext=1', out)
                self.assertIn(expected, out)
    def test_lifetime_ext_stdlib_structured_binding_moves(self):
        src = self.root / 'lifetime_ext_sb_moves.cc'
        src.write_text('''#include <algorithm>
#include <array>
#include <memory>
#include <tuple>
#include <utility>

#ifdef TEST_SB_VALUE_PAIR_BAD
int bad_sb_value_pair() {
    auto [p, tag] = std::pair{std::make_unique<int>(42), 0};
    auto taken = std::move(p);
    (void)taken;
    (void)tag;
    return *p;
}
#endif

#ifdef TEST_SB_VALUE_TUPLE_BAD
int bad_sb_value_tuple() {
    auto [a, b] = std::tuple{std::make_unique<int>(1), std::make_unique<int>(2)};
    auto taken = std::move(a);
    (void)taken;
    (void)*b;
    return *a;
}
#endif

#ifdef TEST_SB_REF_PAIR_USE_FIELD_BAD
int bad_sb_ref_pair_use_field() {
    auto pv = std::pair{std::make_unique<int>(42), 0};
    auto& [p, tag] = pv;
    auto taken = std::move(p);
    (void)taken;
    (void)tag;
    return *pv.first;
}
#endif

#ifdef TEST_SB_TIE_USE_ORIG_BAD
int bad_sb_tie_use_orig() {
    auto u = std::make_unique<int>(42);
    int tag0 = 0;
    auto [rp, rt] = std::tie(u, tag0);
    auto taken = std::move(rp);
    (void)taken;
    (void)rt;
    return *u;
}
#endif

int ok_sb_value_reinit_and_swap() {
    auto [p, tag] = std::pair{std::make_unique<int>(42), 7};
    auto taken = std::move(p);
    p = std::make_unique<int>(1);
    int sum = *p + tag;

    auto q = std::make_unique<int>(2);
    auto taken2 = std::move(p);
    std::swap(p, q);
    sum += *p;

    auto q2 = std::make_unique<int>(22);
    auto taken3 = std::move(p);
    std::iter_swap(&p, &q2);
    (void)taken;
    (void)taken2;
    (void)taken3;
    return sum + *p;
}

int ok_sb_ref_pair_reinit() {
    auto pv = std::pair{std::make_unique<int>(42), 1};
    auto& [p, tag] = pv;
    auto t1 = std::move(p);
    pv.first = std::make_unique<int>(2);
    int sum = *p;

    auto t2 = std::move(p);
    pv = std::pair{std::make_unique<int>(3), 2};
    (void)t1;
    (void)t2;
    return sum + *p + tag;
}

int ok_sb_tie_reinit() {
    auto u = std::make_unique<int>(42);
    int tag0 = 0;
    auto [rp, rt] = std::tie(u, tag0);
    auto taken = std::move(rp);
    u = std::make_unique<int>(7);
    (void)taken;
    return *rp + rt;
}
''')
        # Negative cases pass cleanly with no false positives.
        self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++20')

        for define in [
            '-DTEST_SB_VALUE_PAIR_BAD',
            '-DTEST_SB_VALUE_TUPLE_BAD',
            '-DTEST_SB_REF_PAIR_USE_FIELD_BAD',
            '-DTEST_SB_TIE_USE_ORIG_BAD',
        ]:
            with self.subTest(define=define):
                out = self.run_cli(1, '--checks', 'lifetime-ext', src, '--', '-std=c++20', define)
                self.assertIn('lifetime-ext=1', out)
                self.assertIn('use of object after std::move', out)
    def test_lifetime_ext_stdlib_structured_binding_captures(self):
        src = self.root / 'lifetime_ext_sb_captures.cc'
        src.write_text('''#include <algorithm>
#include <array>
#include <functional>
#include <tuple>
#include <utility>

struct CbAgg {
    std::function<int()> cb;
    int tag;
};

template <class F>
struct GenAgg {
    F cb;
    int tag;
};

static int g_sb_cap_val = 7;

#ifdef TEST_SB_PAIR_BAD
auto bad_sb_pair() {
    int x = 1;
    auto [cb, tag] = std::pair{[&x] { return x; }, 0};
    (void)tag;
    return cb;
}
#endif

#ifdef TEST_SB_TUPLE_BAD
auto bad_sb_tuple() {
    int x = 1;
    auto [cb, tag] = std::tuple{[&x] { return x; }, 0};
    (void)tag;
    return cb;
}
#endif

#ifdef TEST_SB_GEN_AGG_BAD
auto bad_sb_gen_agg() {
    int x = 1;
    auto fn = [&x] { return x; };
    auto [cb, tag] = GenAgg<decltype(fn)>{fn, 0};
    (void)tag;
    return cb;
}
#endif

#ifdef TEST_SB_NESTED_BAD
auto bad_sb_nested() {
    int x = 1;
    auto [inner, outer_tag] = std::pair{std::pair{[&x] { return x; }, 0}, 1};
    auto [cb, inner_tag] = inner;
    (void)outer_tag;
    (void)inner_tag;
    return cb;
}
#endif

#ifdef TEST_SB_RVALUE_TEMP_BAD
auto bad_sb_rvalue_temp() {
    int x = 1;
    auto&& [cb, tag] = std::make_pair([&x] { return x; }, 0);
    (void)tag;
    return cb;
}
#endif

#ifdef TEST_SB_STD_ARRAY_BAD
std::function<int()> bad_sb_std_array() {
    int x = 1;
    std::array<std::function<int()>, 2> arr;
    arr[0] = [&x] { return x; };
    arr[1] = [] { return 1; };
    auto [cb, ok] = arr;
    (void)ok;
    return cb;
}
#endif

#ifdef TEST_SB_C_ARRAY_BAD
std::function<int()> bad_sb_c_array() {
    int x = 1;
    std::function<int()> arr[2];
    arr[0] = [&x] { return x; };
    arr[1] = [] { return 1; };
    auto [cb, ok] = arr;
    (void)ok;
    return cb;
}
#endif

#ifdef TEST_SB_REF_PAIR_BAD
auto bad_sb_ref_pair() {
    int x = 1;
    auto p = std::pair{[&x] { return x; }, 0};
    auto& [cb, tag] = p;
    (void)tag;
    return cb;
}
#endif

#ifdef TEST_SB_REF_REBIND_UPDATES_PAIR_BAD
std::function<int()> bad_sb_ref_rebind_updates_pair() {
    int x = 1;
    std::pair<std::function<int()>, int> p;
    auto& [cb, tag] = p;
    cb = [&x] { return x; };
    (void)tag;
    return p.first;
}
#endif

#ifdef TEST_SB_TIE_WHOLE_ASSIGN_BAD
std::function<int()> bad_sb_tie_whole_assign() {
    int x = 1;
    std::function<int()> cb;
    int tag = 0;
    std::tie(cb, tag) = std::pair{[&x] { return x; }, 1};
    (void)tag;
    return cb;
}
#endif

#ifdef TEST_SB_FORWARD_AS_TUPLE_BAD
auto bad_sb_forward_as_tuple() {
    int x = 1;
    auto [cb, tag] = std::forward_as_tuple([&x] { return x; }, 0);
    (void)tag;
    return cb;
}
#endif

#ifdef TEST_SB_SWAP_BAD
std::function<int()> bad_sb_swap() {
    int x = 1;
    auto [cb1, cb2] = std::pair<std::function<int()>, std::function<int()>>{};
    cb1 = [&x] { return x; };
    cb2 = [] { return 1; };
    std::swap(cb1, cb2);
    return cb2;
}
#endif

#ifdef TEST_SB_ITER_SWAP_BAD
std::function<int()> bad_sb_iter_swap() {
    int x = 1;
    auto [cb1, cb2] = std::pair<std::function<int()>, std::function<int()>>{};
    cb1 = [&x] { return x; };
    cb2 = [] { return 1; };
    std::iter_swap(&cb1, &cb2);
    return cb2;
}
#endif

auto ok_sb_value_static_global_param(int* ext_ptr, int param_val) {
    static int s_val = 3;
    int local_v = 5;
    auto [a, b, c, d, e] = std::tuple{
        [local_v] { return local_v; },
        [&] { return g_sb_cap_val; },
        [&] { return s_val; },
        [ext_ptr] { return *ext_ptr; },
        [param_val] { return param_val; },
    };
    return std::tuple{a, b, c, d, e};
}

int ok_sb_safe_sibling_and_nested() {
    int x = 1;
    auto [cb, tag] = std::pair{[&x] { return x; }, 42};
    int sum = cb() + tag;

    auto [inner, outer_tag] = std::pair{std::pair{[&x] { return x; }, 10}, 20};
    auto [cb2, inner_tag] = inner;
    sum += cb2() + inner_tag + outer_tag;
    return sum;
}

std::function<int()> ok_sb_ref_clear_tie_and_swap() {
    int x = 1;
    std::pair<std::function<int()>, int> p;
    p.first = [&x] { return x; };
    auto& [cb, tag] = p;
    cb = [] { return 1; };
    (void)tag;

    std::function<int()> f;
    f = [&x] { return x; };
    int t = 0;
    std::tie(f, t) = std::pair{[] { return 2; }, 3};

    auto [s1, s2] = std::pair<std::function<int()>, std::function<int()>>{};
    s1 = [&x] { return x; };
    s2 = [] { return 3; };
    std::swap(s1, s2);

    std::function<int()> s3;
    s3 = [] { return 4; };
    std::iter_swap(&s2, &s3);

    CbAgg agg;
    agg.cb = [&x] { return x; };
    agg.tag = 5;
    auto [acb, atag] = agg;
    acb = [] { return 6; };
    (void)atag;

    std::function<int()> carr[2];
    carr[0] = [&x] { return x; };
    carr[1] = [] { return 7; };
    auto [cbad, cgood] = carr;
    (void)cbad;
    (void)cgood;

    (void)p.first;
    (void)f;
    (void)s1;
    (void)s2;
    return acb;
}
''')
        # Negative cases pass cleanly with no false positives.
        self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++20')

        for define in [
            '-DTEST_SB_PAIR_BAD',
            '-DTEST_SB_TUPLE_BAD',
            '-DTEST_SB_GEN_AGG_BAD',
            '-DTEST_SB_NESTED_BAD',
            '-DTEST_SB_RVALUE_TEMP_BAD',
            '-DTEST_SB_STD_ARRAY_BAD',
            '-DTEST_SB_C_ARRAY_BAD',
            '-DTEST_SB_REF_PAIR_BAD',
            '-DTEST_SB_REF_REBIND_UPDATES_PAIR_BAD',
            '-DTEST_SB_TIE_WHOLE_ASSIGN_BAD',
            '-DTEST_SB_FORWARD_AS_TUPLE_BAD',
            '-DTEST_SB_SWAP_BAD',
            '-DTEST_SB_ITER_SWAP_BAD',
        ]:
            with self.subTest(define=define):
                out = self.run_cli(1, '--checks', 'lifetime-ext', src, '--', '-std=c++20', define)
                self.assertIn('lifetime-ext=1', out)
                self.assertIn('escaping lambda captures local variable or this by reference', out)
    def test_lifetime_ext_ctor_callback_field_extraction(self):
        src = self.root / 'lifetime_ext_ctor_cb.cc'
        src.write_text('''#include <functional>
#include <utility>

template <class F>
struct Box {
    F cb;
    explicit Box(F f) : cb(f) {}
};

template <class F1, class F2>
struct Box2 {
    F1 bad;
    F2 safe;
    Box2(F1 a, F2 b) : bad(std::move(a)), safe(std::move(b)) {}
};

struct FnBox {
    std::function<int()> cb;
    template <class F>
    explicit FnBox(F f) : cb(std::move(f)) {}
};

template <class F>
struct DelegBox {
    F cb;
    int tag;
    DelegBox(F f, int t) : cb(std::move(f)), tag(t) {}
    explicit DelegBox(F f) : DelegBox(std::move(f), 0) {}
};

template <class F1, class F2>
struct DerivedBox : Box<F1> {
    F2 safe;
    DerivedBox(F1 a, F2 b) : Box<F1>(std::move(a)), safe(std::move(b)) {}
};

struct BodyBox {
    std::function<int()> cb;
    std::function<int()> safe;
    template <class F1, class F2>
    BodyBox(F1 a, F2 b) {
        cb = std::move(a);
        safe = std::move(b);
    }
};

struct OpaqueBox {
    std::function<int()> cb;
    int tag;
    explicit OpaqueBox(const std::function<int()>& f);
};

#ifdef TEST_CTOR_BOX_RETURN_BAD
auto bad_ctor_box_return() {
    int x = 1;
    Box b([&x] { return x; });
    return b.cb;
}
#endif

#ifdef TEST_CTOR_TEMP_RETURN_BAD
auto bad_ctor_temp_return() {
    int x = 1;
    return Box([&x] { return x; }).cb;
}
#endif

#ifdef TEST_CTOR_SB_RETURN_BAD
auto bad_ctor_sb_return() {
    int x = 1;
    Box b([&x] { return x; });
    auto [cb] = b;
    return cb;
}
#endif

#ifdef TEST_CTOR_DELEG_BAD
auto bad_ctor_deleg() {
    int x = 1;
    DelegBox b([&x] { return x; });
    return b.cb;
}
#endif

#ifdef TEST_CTOR_BASE_INIT_BAD
auto bad_ctor_base_init() {
    int x = 1;
    DerivedBox b([&x] { return x; }, [] { return 1; });
    return b.cb;
}
#endif

#ifdef TEST_CTOR_BODY_ASSIGN_BAD
std::function<int()> bad_ctor_body_assign() {
    int x = 1;
    BodyBox b([&x] { return x; }, [] { return 1; });
    return b.cb;
}
#endif

#ifdef TEST_CTOR_OPAQUE_BAD
std::function<int()> bad_ctor_opaque() {
    int x = 1;
    std::function<int()> f;
    f = [&x] { return x; };
    OpaqueBox b(f);
    return b.cb;
}
#endif

auto ok_ctor_safe_sibling() {
    int x = 1;
    Box2 b2([&x] { return x; }, [] { return 7; });
    (void)b2.bad();
    return b2.safe;
}

auto ok_ctor_derived_safe_sibling() {
    int x = 1;
    DerivedBox db([&x] { return x; }, [] { return 8; });
    (void)db.cb();
    return db.safe;
}

std::function<int()> ok_ctor_body_safe_sibling() {
    int x = 1;
    BodyBox bb([&x] { return x; }, [] { return 9; });
    (void)bb.cb();
    return bb.safe;
}

std::function<int()> ok_ctor_overwrite_clears() {
    int x = 1;
    FnBox fb([&x] { return x; });
    fb.cb = [] { return 0; };
    return fb.cb;
}

int ok_ctor_opaque_scalar_field() {
    int x = 1;
    std::function<int()> f;
    f = [&x] { return x; };
    OpaqueBox ob(f);
    return ob.tag;
}
''')
        # Negative cases pass cleanly with no false positives.
        self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++20')

        for define in [
            '-DTEST_CTOR_BOX_RETURN_BAD',
            '-DTEST_CTOR_TEMP_RETURN_BAD',
            '-DTEST_CTOR_SB_RETURN_BAD',
            '-DTEST_CTOR_DELEG_BAD',
            '-DTEST_CTOR_BASE_INIT_BAD',
            '-DTEST_CTOR_BODY_ASSIGN_BAD',
            '-DTEST_CTOR_OPAQUE_BAD',
        ]:
            with self.subTest(define=define):
                out = self.run_cli(1, '--checks', 'lifetime-ext', src, '--', '-std=c++20', define)
                self.assertIn('lifetime-ext=1', out)
                self.assertIn('escaping lambda captures local variable or this by reference', out)
    def test_lifetime_ext_ranges_iter_move(self):
        src = self.root / 'lifetime_ext_iter_move.cc'
        src.write_text('''#include <array>
#include <functional>
#include <iterator>
#include <memory>
#include <new>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

namespace custom_adl {
template <class T>
constexpr T&& iter_move(T* p) noexcept {
    return std::move(*p);
}
}  // namespace custom_adl

struct Holder {
    std::unique_ptr<int> p;
    std::unique_ptr<int> q;
};

void sink_by_val(std::unique_ptr<int> p) { (void)p; }
void observe_const_ref(const std::unique_ptr<int>& p) { (void)p; }

#ifdef TEST_IM_MOVE_CTOR_BAD
int bad_im_move_ctor() {
    auto p = std::make_unique<int>(42);
    auto taken = std::ranges::iter_move(&p);
    (void)taken;
    return *p;
}
#endif

#ifdef TEST_IM_COPIED_CPO_BAD
int bad_im_copied_cpo() {
    auto p = std::make_unique<int>(42);
    auto im = std::ranges::iter_move;
    auto taken = im(&p);
    (void)taken;
    return *p;
}
#endif

#ifdef TEST_IM_TRACKED_PTR_BAD
int bad_im_tracked_ptr() {
    auto p = std::make_unique<int>(42);
    auto* ptr = &p;
    auto taken = std::ranges::iter_move(ptr);
    (void)taken;
    return *p;
}
#endif

#ifdef TEST_IM_ADDRESSOF_LAUNDER_TO_ADDR_BAD
int bad_im_helpers() {
    auto p = std::make_unique<int>(42);
    auto taken = std::ranges::iter_move(std::to_address(std::launder(std::addressof(p))));
    (void)taken;
    return *p;
}
#endif

#ifdef TEST_IM_FREE_QUALIFIED_BAD
int bad_im_free_qualified() {
    auto p = std::make_unique<int>(42);
    auto taken = custom_adl::iter_move(&p);
    (void)taken;
    return *p;
}
#endif

#ifdef TEST_IM_SB_BAD
int bad_im_sb() {
    auto [a, b] = std::make_pair(std::make_unique<int>(1), std::make_unique<int>(2));
    auto taken = std::ranges::iter_move(&b);
    (void)a;
    (void)taken;
    return *b;
}
#endif

#ifdef TEST_IM_SUBOBJECT_BAD
int bad_im_subobject() {
    Holder h{std::make_unique<int>(1), std::make_unique<int>(2)};
    auto taken = std::ranges::iter_move(&h.p);
    (void)taken;
    return *h.p;
}
#endif

#ifdef TEST_IM_DEFERRED_RREF_BAD
int bad_im_deferred_rref() {
    auto p = std::make_unique<int>(42);
    auto&& r = std::ranges::iter_move(&p);
    auto taken = std::move(r);
    (void)taken;
    return *p;
}
#endif

#ifdef TEST_IM_VECTOR_INVALIDATE_BAD
int bad_im_vector_invalidate() {
    std::vector<int> v{1};
    auto it = v.begin();
    auto v2 = std::ranges::iter_move(&v);
    (void)v2;
    return *it;
}
#endif

#ifdef TEST_IM_VECTOR_ITER_INVALIDATE_BAD
int bad_im_vector_iter_invalidate() {
    std::vector<std::vector<int>> vv{{1, 2}};
    auto inner = vv[0].begin();
    auto outer = vv.begin();
    auto v2 = std::ranges::iter_move(outer);
    (void)v2;
    return *inner;
}
#endif

#ifdef TEST_IM_LAMBDA_ESCAPE_BAD
auto bad_im_lambda_escape() {
    int x = 1;
    auto f1 = [&x] { return x; };
    auto f2 = std::ranges::iter_move(&f1);
    return f2;
}
#endif

#ifdef TEST_IM_STD_FUNCTION_PTR_ESCAPE_BAD
std::function<int()> bad_im_std_function_ptr_escape() {
    int x = 1;
    std::function<int()> f1;
    f1 = [&x] { return x; };
    auto* pf = &f1;
    std::function<int()> f2;
    f2 = std::ranges::iter_move(pf);
    return f2;
}
#endif

int ok_im_unconsumed_and_safe() {
    auto p = std::make_unique<int>(42);
    (void)std::ranges::iter_move(&p);
    auto&& r = std::ranges::iter_move(&p);
    const auto& cr = std::ranges::iter_move(&p);
    observe_const_ref(std::ranges::iter_move(&p));
    (void)r;
    (void)cr;

    std::vector<int> v{1, 2};
    auto it = v.begin();
    auto&& rv = std::ranges::iter_move(&v);
    (void)rv;

    const std::vector<int> cv{3, 4};
    auto cit = cv.begin();
    auto cv2 = std::ranges::iter_move(&cv);
    (void)cv2;

    auto taken = std::ranges::iter_move(&p);
    (void)taken;
    p = std::make_unique<int>(7);

    auto [a, b] = std::make_pair(std::make_unique<int>(10), std::make_unique<int>(20));
    auto taken_b = std::ranges::iter_move(&b);
    (void)taken_b;

    int x = 5;
    auto f1 = [&x] { return x; };
    auto f2 = std::ranges::iter_move(&f1);

    std::vector<std::string> vs{"hello"};
    auto vit = vs.begin();
    auto moved_s = std::ranges::iter_move(vit);
    (void)moved_s;

    return *p + *it + *cit + *a + f2() + (vit == vs.end() ? 0 : 1);
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++20', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <iterator>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        uam_msg = 'use of object after std::move'
        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        esc_msg = 'escaping lambda captures local variable or this by reference'
        cases = [
            ('-DTEST_IM_MOVE_CTOR_BAD', uam_msg),
            ('-DTEST_IM_COPIED_CPO_BAD', uam_msg),
            ('-DTEST_IM_TRACKED_PTR_BAD', uam_msg),
            ('-DTEST_IM_ADDRESSOF_LAUNDER_TO_ADDR_BAD', uam_msg),
            ('-DTEST_IM_FREE_QUALIFIED_BAD', uam_msg),
            ('-DTEST_IM_SB_BAD', uam_msg),
            ('-DTEST_IM_SUBOBJECT_BAD', uam_msg),
            ('-DTEST_IM_DEFERRED_RREF_BAD', uam_msg),
            ('-DTEST_IM_VECTOR_INVALIDATE_BAD', inv_msg),
            ('-DTEST_IM_VECTOR_ITER_INVALIDATE_BAD', inv_msg),
            ('-DTEST_IM_LAMBDA_ESCAPE_BAD', esc_msg),
            ('-DTEST_IM_STD_FUNCTION_PTR_ESCAPE_BAD', esc_msg),
        ]

        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++20', *stdlib_flags)
            for define, expected_msg in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++20', *stdlib_flags, define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(expected_msg, out)
    def test_lifetime_ext_uninitialized_move_n(self):
        src = self.root / 'lifetime_ext_uninitialized_move_n.cc'
        src.write_text('''#include <deque>
#include <memory>
#include <tuple>
#include <utility>
#include <vector>
#include <version>
#if defined(__cpp_lib_execution)
#include <execution>
#endif

#ifdef TEST_UMN_SECOND_BAD
int bad_umn_second() {
    std::vector<int> src{1}, dst(1);
    auto res = std::uninitialized_move_n(src.begin(), 1, dst.begin());
    auto it = res.second;
    --it;
    dst.clear();
    return *it;
}
#endif

#ifdef TEST_UMN_FIRST_BAD
int bad_umn_first() {
    std::vector<int> src{1}, dst(1);
    auto res = std::uninitialized_move_n(src.begin(), 1, dst.begin());
    auto it = res.first;
    --it;
    src.clear();
    return *it;
}
#endif

#ifdef TEST_UMN_SB_FIRST_BAD
int bad_umn_sb_first() {
    std::vector<int> src{1}, dst(1);
    auto [in_it, out_it] = std::uninitialized_move_n(src.begin(), 1, dst.begin());
    --in_it;
    (void)out_it;
    src.clear();
    return *in_it;
}
#endif

#ifdef TEST_UMN_SB_SECOND_BAD
int bad_umn_sb_second() {
    std::vector<int> src{1}, dst(1);
    auto [in_it, out_it] = std::uninitialized_move_n(src.begin(), 1, dst.begin());
    --out_it;
    (void)in_it;
    dst.clear();
    return *out_it;
}
#endif

#ifdef TEST_UMN_GET_0_BAD
int bad_umn_get_0() {
    std::vector<int> src{1}, dst(1);
    auto res = std::uninitialized_move_n(src.begin(), 1, dst.begin());
    auto it = std::get<0>(res);
    --it;
    src.clear();
    return *it;
}
#endif

#ifdef TEST_UMN_GET_1_BAD
int bad_umn_get_1() {
    std::vector<int> src{1}, dst(1);
    auto res = std::uninitialized_move_n(src.begin(), 1, dst.begin());
    auto it = std::get<1>(res);
    --it;
    dst.clear();
    return *it;
}
#endif

#ifdef TEST_UMN_GET_TYPE_BAD
int bad_umn_get_type() {
    std::vector<int> src{1};
    std::deque<int> dst(1);
    auto res = std::uninitialized_move_n(src.begin(), 1, dst.begin());
    auto it = std::get<std::deque<int>::iterator>(res);
    --it;
    dst.clear();
    return *it;
}
#endif

#ifdef TEST_UMN_TIE_BAD
int bad_umn_tie() {
    std::vector<int> src{1}, dst(1);
    auto in_it = src.begin();
    auto out_it = dst.begin();
    std::tie(in_it, out_it) = std::uninitialized_move_n(src.begin(), 1, dst.begin());
    --out_it;
    (void)in_it;
    dst.clear();
    return *out_it;
}
#endif

#if defined(TEST_UMN_EXEC_SECOND_BAD) && defined(__cpp_lib_execution)
int bad_umn_exec_second() {
    std::vector<int> src{1}, dst(1);
    auto res = std::uninitialized_move_n(std::execution::seq, src.begin(), 1, dst.begin());
#ifdef TEST_UMN_EXEC_RETURNS_PAIR
    auto it = res.second;
#else
    auto it = res;
#endif
    --it;
    dst.clear();
    return *it;
}
#endif

#if defined(TEST_UMN_EXEC_FIRST_BAD) && defined(__cpp_lib_execution) && defined(TEST_UMN_EXEC_RETURNS_PAIR)
int bad_umn_exec_first() {
    std::vector<int> src{1}, dst(1);
    auto res = std::uninitialized_move_n(std::execution::seq, src.begin(), 1, dst.begin());
    auto it = res.first;
    --it;
    src.clear();
    return *it;
}
#endif

int ok_umn_disjoint_and_valid() {
    std::vector<int> src1{10}, dst1(1);
    auto res1 = std::uninitialized_move_n(src1.begin(), 1, dst1.begin());
    auto [in1, out1] = std::uninitialized_move_n(src1.begin(), 1, dst1.begin());
    (void)in1;
    --res1.second;
    --out1;
    src1.clear();
    int acc = *res1.second + *std::get<1>(res1) + *out1;

    std::vector<int> src2{20}, dst2(1);
    auto res2 = std::uninitialized_move_n(src2.begin(), 1, dst2.begin());
    auto [in2, out2] = std::uninitialized_move_n(src2.begin(), 1, dst2.begin());
    (void)out2;
    --res2.first;
    --in2;
    dst2.clear();
    acc += *res2.first + *std::get<0>(res2) + *in2;

#if defined(__cpp_lib_execution)
    std::vector<int> src3{30}, dst3(1);
    auto res3 = std::uninitialized_move_n(std::execution::seq, src3.begin(), 1, dst3.begin());
#ifdef TEST_UMN_EXEC_RETURNS_PAIR
    --res3.second;
    src3.clear();
    acc += *res3.second;

    std::vector<int> src4{40}, dst4(1);
    auto res4 = std::uninitialized_move_n(std::execution::seq, src4.begin(), 1, dst4.begin());
    --res4.first;
    dst4.clear();
    acc += *res4.first;
#else
    --res3;
    src3.clear();
    acc += *res3;
#endif
#endif

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++20', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <memory>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        common_cases = [
            '-DTEST_UMN_SECOND_BAD',
            '-DTEST_UMN_FIRST_BAD',
            '-DTEST_UMN_SB_FIRST_BAD',
            '-DTEST_UMN_SB_SECOND_BAD',
            '-DTEST_UMN_GET_0_BAD',
            '-DTEST_UMN_GET_1_BAD',
            '-DTEST_UMN_GET_TYPE_BAD',
            '-DTEST_UMN_TIE_BAD',
        ]

        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            exec_probe = subprocess.run(
                ['clang++', '-std=c++20', *stdlib_flags, '-fsyntax-only', '-x', 'c++', '-'],
                input='#include <version>\n#if !defined(__cpp_lib_execution)\n#error no exec\n#endif\n',
                text=True,
                capture_output=True,
            )
            extra_flags = list(stdlib_flags)
            cases = list(common_cases)
            if exec_probe.returncode == 0:
                cases.append('-DTEST_UMN_EXEC_SECOND_BAD')
                exec_pair_probe = subprocess.run(
                    ['clang++', '-std=c++20', *stdlib_flags, '-fsyntax-only', '-x', 'c++', '-'],
                    input=(
                        '#include <execution>\n#include <memory>\n#include <vector>\n'
                        'void f() { std::vector<int> a{1}, b(1); '
                        'auto r = std::uninitialized_move_n(std::execution::seq, a.begin(), 1, b.begin()); '
                        '(void)r.first; }\n'
                    ),
                    text=True,
                    capture_output=True,
                )
                if exec_pair_probe.returncode == 0:
                    extra_flags.append('-DTEST_UMN_EXEC_RETURNS_PAIR')
                    cases.append('-DTEST_UMN_EXEC_FIRST_BAD')
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++20', *extra_flags)
            for define in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++20', *extra_flags, define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
    def test_lifetime_ext_owning_wrapper_reset_and_emplace(self):
        src = self.root / 'lifetime_ext_owning_wrappers.cc'
        src.write_text('''#include <any>
#include <bitset>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <variant>
#include <vector>
#include <version>
#if defined(__cpp_lib_expected)
#include <expected>
#endif

#ifdef TEST_OPT_EMPLACE_ITER_RESET_BAD
int bad_opt_emplace_iter_reset() {
    std::optional<std::vector<int>> o;
    auto& v = o.emplace(1, 42);
    auto it = v.begin();
    o.reset();
    return *it;
}
#endif

#ifdef TEST_OPT_ARROW_ITER_RESET_BAD
int bad_opt_arrow_iter_reset() {
    std::optional<std::vector<int>> o;
    o.emplace(1, 42);
    auto it = o->begin();
    o.reset();
    return *it;
}
#endif

#ifdef TEST_OPT_DEREF_ITER_RESET_BAD
int bad_opt_deref_iter_reset() {
    std::optional<std::vector<int>> o;
    o.emplace(1, 42);
    auto it = (*o).begin();
    o.reset();
    return *it;
}
#endif

#ifdef TEST_OPT_VALUE_ITER_RESET_BAD
int bad_opt_value_iter_reset() {
    std::optional<std::vector<int>> o;
    o.emplace(1, 42);
    auto it = o.value().begin();
    o.reset();
    return *it;
}
#endif

#ifdef TEST_OPT_DIRECT_REF_RESET_BAD
int bad_opt_direct_ref_reset() {
    std::optional<std::vector<int>> o;
    o.emplace(1, 42);
    auto& r = *o;
    o.reset();
    return r[0];
}
#endif

#ifdef TEST_OPT_DIRECT_PTR_RESET_BAD
int bad_opt_direct_ptr_reset() {
    std::optional<std::vector<int>> o;
    o.emplace(1, 42);
    auto* p = &*o;
    o.reset();
    return (*p)[0];
}
#endif

#ifdef TEST_OPT_STRING_VIEW_RESET_BAD
char bad_opt_sv_reset() {
    std::optional<std::string> o;
    o.emplace("hello");
    std::string_view sv = *o;
    o.reset();
    return sv[0];
}
#endif

#ifdef TEST_OPT_REEMPLACE_BAD
int bad_opt_reemplace() {
    std::optional<std::vector<int>> o;
    auto& v = o.emplace(1, 42);
    auto it = v.begin();
    o.emplace(1, 7);
    return *it;
}
#endif

#ifdef TEST_OPT_ASSIGN_NULLOPT_BAD
int bad_opt_assign_nullopt() {
    std::optional<std::vector<int>> o;
    auto& v = o.emplace(1, 42);
    auto it = v.begin();
    o = std::nullopt;
    return *it;
}
#endif

#ifdef TEST_OPT_ASSIGN_EMPTY_BRACE_BAD
int bad_opt_assign_empty_brace() {
    std::optional<std::vector<int>> o;
    auto& v = o.emplace(1, 42);
    auto it = v.begin();
    o = {};
    return *it;
}
#endif

#ifdef TEST_OPT_NESTED_RESET_BAD
int bad_opt_nested_reset() {
    std::optional<std::optional<std::vector<int>>> oo;
    auto& inner = oo.emplace();
    auto& v = inner.emplace(1, 42);
    auto it = v.begin();
    oo.reset();
    return *it;
}
#endif

#ifdef TEST_OPT_PTR_RESET_BAD
int bad_opt_ptr_reset() {
    std::optional<std::vector<int>> o;
    o.emplace(1, 42);
    auto* po = &o;
    auto it = po->value().begin();
    po->reset();
    return *it;
}
#endif

#ifdef TEST_UPTR_ARROW_RESET_BAD
int bad_uptr_arrow_reset() {
    auto u = std::make_unique<std::vector<int>>(1, 42);
    auto it = u->begin();
    u.reset();
    return *it;
}
#endif

#ifdef TEST_UPTR_GET_ITER_RESET_BAD
int bad_uptr_get_iter_reset() {
    auto u = std::make_unique<std::vector<int>>(1, 42);
    auto* p = u.get();
    auto it = p->begin();
    u.reset();
    return *it;
}
#endif

#ifdef TEST_UPTR_DEREF_REF_RESET_BAD
int bad_uptr_deref_ref_reset() {
    auto u = std::make_unique<std::vector<int>>(1, 42);
    auto& r = *u;
    u.reset();
    return r[0];
}
#endif

#ifdef TEST_UPTR_ASSIGN_NULLPTR_BAD
int bad_uptr_assign_nullptr() {
    auto u = std::make_unique<std::vector<int>>(1, 42);
    auto it = u->begin();
    u = nullptr;
    return *it;
}
#endif

#ifdef TEST_SPTR_ARROW_RESET_BAD
int bad_sptr_arrow_reset() {
    auto s = std::make_shared<std::vector<int>>(1, 42);
    auto it = s->begin();
    s.reset();
    return *it;
}
#endif

#ifdef TEST_SPTR_GET_RESET_BAD
int bad_sptr_get_reset() {
    auto s = std::make_shared<std::vector<int>>(1, 42);
    auto* p = s.get();
    s.reset();
    return (*p)[0];
}
#endif

#ifdef TEST_ANY_EMPLACE_RESET_BAD
int bad_any_emplace_reset() {
    std::any a;
    auto& v = a.emplace<std::vector<int>>(1, 42);
    auto it = v.begin();
    a.reset();
    return *it;
}
#endif

#ifdef TEST_ANY_CAST_RESET_BAD
int bad_any_cast_reset() {
    std::any a;
    a.emplace<std::vector<int>>(1, 42);
    auto& v = std::any_cast<std::vector<int>&>(a);
    auto it = v.begin();
    a.reset();
    return *it;
}
#endif

#ifdef TEST_VARIANT_EMPLACE_BAD
int bad_variant_emplace() {
    std::variant<int, std::vector<int>> var;
    auto& v = var.emplace<std::vector<int>>(1, 42);
    auto it = v.begin();
    var.emplace<int>(7);
    return *it;
}
#endif

#ifdef TEST_VARIANT_GET_IF_EMPLACE_BAD
int bad_variant_get_if_emplace() {
    std::variant<int, std::vector<int>> var;
    var.emplace<std::vector<int>>(1, 42);
    auto* p = std::get_if<std::vector<int>>(&var);
    auto it = p->begin();
    var.emplace<int>(7);
    return *it;
}
#endif

#if defined(TEST_EXPECTED_EMPLACE_BAD) && defined(__cpp_lib_expected)
int bad_expected_emplace() {
    std::expected<std::vector<int>, int> ex;
    auto& v = ex.emplace(std::vector<int>{42});
    auto it = v.begin();
    ex.emplace();
    return *it;
}
#endif

#if defined(TEST_EXPECTED_VALUE_ASSIGN_BAD) && defined(__cpp_lib_expected)
int bad_expected_value_assign() {
    std::expected<std::vector<int>, int> ex;
    ex.emplace(std::vector<int>{42});
    auto& v = ex.value();
    ex = std::unexpected(1);
    return v[0];
}
#endif

int ok_owning_wrapper_safe_patterns(int& ext) {
    // std::bitset::reset() does NOT invalidate anything.
    std::bitset<8> bs;
    auto bref = bs[0];
    bs.reset();
    int acc = bref ? 1 : 0;

    // Fresh iterator/reference after o.reset(); o.emplace(...) is SAFE.
    std::optional<std::vector<int>> o;
    auto& v1 = o.emplace(1, 42);
    (void)v1;
    o.reset();
    auto& v2 = o.emplace(1, 7);
    auto it2 = v2.begin();
    acc += *it2;

    // Inner push_back does not invalidate outer reference/pointer.
    auto* p = &*o;
    v2.push_back(99);
    acc += static_cast<int>(v2.size() + p->size());

    // Unrelated optional and vector variables stay unaffected.
    std::optional<std::vector<int>> o_other;
    auto it_o = o->begin();
    std::vector<int> vec{3, 4};
    auto it_v = vec.begin();
    o_other.reset();
    acc += *it_o + *it_v;

    // Non-owning copies from optional / any stay valid across reset().
    std::optional<int*> opt_ptr(&ext);
    int* copied_ptr = *opt_ptr;
    opt_ptr.reset();
    acc += *copied_ptr;

    std::any a_int(11);
    int copied_any = std::any_cast<int>(a_int);
    a_int.reset();
    acc += copied_any;

    // Moving a unique_ptr transfers ownership without destroying the pointee.
    auto u = std::make_unique<std::vector<int>>(1, 42);
    auto u_it = u->begin();
    auto u2 = std::move(u);
    acc += *u_it;

    // Fresh iterator after unique_ptr/shared_ptr reset is safe.
    u2.reset(new std::vector<int>{5});
    auto u2_it = u2->begin();
    acc += *u2_it;

    auto s = std::make_shared<std::vector<int>>(1, 42);
    s.reset(new std::vector<int>{6});
    auto s_it = s->begin();
    acc += *s_it;

#if defined(__cpp_lib_expected)
    std::expected<std::vector<int>, int> ex;
    ex.emplace();
    auto& ev = ex.emplace(std::vector<int>{9});
    auto eit = ev.begin();
    acc += *eit;
#endif

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <optional>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        common_cases = [
            '-DTEST_OPT_EMPLACE_ITER_RESET_BAD',
            '-DTEST_OPT_ARROW_ITER_RESET_BAD',
            '-DTEST_OPT_DEREF_ITER_RESET_BAD',
            '-DTEST_OPT_VALUE_ITER_RESET_BAD',
            '-DTEST_OPT_DIRECT_REF_RESET_BAD',
            '-DTEST_OPT_DIRECT_PTR_RESET_BAD',
            '-DTEST_OPT_STRING_VIEW_RESET_BAD',
            '-DTEST_OPT_REEMPLACE_BAD',
            '-DTEST_OPT_ASSIGN_NULLOPT_BAD',
            '-DTEST_OPT_ASSIGN_EMPTY_BRACE_BAD',
            '-DTEST_OPT_NESTED_RESET_BAD',
            '-DTEST_OPT_PTR_RESET_BAD',
            '-DTEST_UPTR_ARROW_RESET_BAD',
            '-DTEST_UPTR_GET_ITER_RESET_BAD',
            '-DTEST_UPTR_DEREF_REF_RESET_BAD',
            '-DTEST_UPTR_ASSIGN_NULLPTR_BAD',
            '-DTEST_SPTR_ARROW_RESET_BAD',
            '-DTEST_SPTR_GET_RESET_BAD',
            '-DTEST_ANY_EMPLACE_RESET_BAD',
            '-DTEST_ANY_CAST_RESET_BAD',
            '-DTEST_VARIANT_EMPLACE_BAD',
            '-DTEST_VARIANT_GET_IF_EMPLACE_BAD',
        ]

        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            exp_probe = subprocess.run(
                ['clang++', '-std=c++23', *stdlib_flags, '-fsyntax-only', '-x', 'c++', '-'],
                input='#include <version>\n#if !defined(__cpp_lib_expected)\n#error no expected\n#endif\n',
                text=True,
                capture_output=True,
            )
            cases = list(common_cases)
            if exp_probe.returncode == 0:
                cases.extend(['-DTEST_EXPECTED_EMPLACE_BAD', '-DTEST_EXPECTED_VALUE_ASSIGN_BAD'])
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
    def test_lifetime_ext_smart_ptr_move_and_release(self):
        src = self.root / 'lifetime_ext_smart_ptr_move_release.cc'
        src.write_text('''#include <algorithm>
#include <iterator>
#include <memory>
#include <tuple>
#include <utility>
#include <vector>

#ifdef TEST_UPTR_MOVE_RESET_BAD
int bad_uptr_move_reset() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    auto b = std::move(a);
    b.reset();
    return *it;
}
#endif

#ifdef TEST_UPTR_MOVE_CLEAR_BAD
int bad_uptr_move_clear() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    auto b = std::move(a);
    b->clear();
    return *it;
}
#endif

#ifdef TEST_UPTR_MOVE_ASSIGN_OLD_BAD
int bad_uptr_move_assign_old() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto b = std::make_unique<std::vector<int>>(1, 7);
    auto it_b = b->begin();
    b = std::move(a);
    return *it_b;
}
#endif

#ifdef TEST_UPTR_MOVE_ASSIGN_NEW_RESET_BAD
int bad_uptr_move_assign_new_reset() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto b = std::make_unique<std::vector<int>>(1, 7);
    auto it_a = a->begin();
    b = std::move(a);
    b.reset();
    return *it_a;
}
#endif

#ifdef TEST_UPTR_EXCHANGE_RESET_BAD
int bad_uptr_exchange_reset() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    auto b = std::exchange(a, nullptr);
    b.reset();
    return *it;
}
#endif

#ifdef TEST_UPTR_SWAP_RESET_BAD
int bad_uptr_swap_reset() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto b = std::make_unique<std::vector<int>>(1, 7);
    auto it = a->begin();
    std::swap(a, b);
    b.reset();
    return *it;
}
#endif

#ifdef TEST_UPTR_ITER_SWAP_RESET_BAD
int bad_uptr_iter_swap_reset() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto b = std::make_unique<std::vector<int>>(1, 7);
    auto it = a->begin();
    std::iter_swap(&a, &b);
    b.reset();
    return *it;
}
#endif

#ifdef TEST_UPTR_ITER_MOVE_RESET_BAD
int bad_uptr_iter_move_reset() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    auto b = std::ranges::iter_move(&a);
    b.reset();
    return *it;
}
#endif

#ifdef TEST_UPTR_SCOPE_EXIT_BAD
int bad_uptr_scope_exit() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    {
        auto b = std::move(a);
        (void)b;
    }
    return *it;
}
#endif

#ifdef TEST_SPTR_MOVE_RESET_BAD
int bad_sptr_move_reset() {
    auto a = std::make_shared<std::vector<int>>(1, 42);
    auto it = a->begin();
    auto b = std::move(a);
    b.reset();
    return *it;
}
#endif

#ifdef TEST_SPTR_COPY_CLEAR_BAD
int bad_sptr_copy_clear() {
    auto a = std::make_shared<std::vector<int>>(1, 42);
    auto it = a->begin();
    auto b = a;
    b->clear();
    return *it;
}
#endif

#ifdef TEST_SPTR_COPY_BOTH_RESET_BAD
int bad_sptr_copy_both_reset() {
    auto a = std::make_shared<std::vector<int>>(1, 42);
    auto it = a->begin();
    auto b = a;
    b.reset();
    a.reset();
    return *it;
}
#endif

#ifdef TEST_UPTR_RELEASE_CLEAR_BAD
int bad_uptr_release_clear() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    auto* raw = a.release();
    raw->clear();
    return *it;
}
#endif

#ifdef TEST_UPTR_RELEASE_DELETE_BAD
int bad_uptr_release_delete() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    auto* raw = a.release();
    delete raw;
    return *it;
}
#endif

#ifdef TEST_UPTR_RELEASE_READOPT_RESET_BAD
int bad_uptr_release_readopt_reset() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    std::unique_ptr<std::vector<int>> b(a.release());
    b.reset();
    return *it;
}
#endif

#ifdef TEST_UPTR_RELEASE_RESET_ADOPT_BAD
int bad_uptr_release_reset_adopt() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    std::unique_ptr<std::vector<int>> b;
    b.reset(a.release());
    b.reset();
    return *it;
}
#endif

#ifdef TEST_UPTR_DISCARDED_FUNC_CAST_BAD
int bad_uptr_discarded_func_cast() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    std::unique_ptr<std::vector<int>>(std::move(a));
    return *it;
}
#endif

#ifdef TEST_UPTR_BRACELESS_IF_EXCHANGE_BAD
int bad_uptr_braceless_if_exchange(bool cond) {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    if (cond)
        std::exchange(a, nullptr);
    return *it;
}
#endif

#ifdef TEST_UPTR_STRUCTURED_BINDING_RESET_BAD
int bad_uptr_structured_binding_reset() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    auto [u, n] = std::make_pair(std::move(a), 1);
    (void)n;
    u.reset();
    return *it;
}
#endif

#ifdef TEST_UPTR_STRUCTURED_BINDING_SCOPE_BAD
int bad_uptr_structured_binding_scope() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    {
        auto [u, n] = std::make_pair(std::move(a), 1);
        (void)u;
        (void)n;
    }
    return *it;
}
#endif

#ifdef TEST_UPTR_STRUCTURED_BINDING_TUPLE_HOLDER_BAD
int bad_uptr_structured_binding_tuple_holder() {
    struct Holder {
        std::unique_ptr<std::vector<int>> p;
        int tag;
    };
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    {
        auto [u, n] = Holder{std::move(a), 1};
        (void)u;
        (void)n;
    }
    return *it;
}
#endif

#ifdef TEST_UPTR_STRUCTURED_BINDING_MAKE_TUPLE_BAD
int bad_uptr_structured_binding_make_tuple() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    auto [u, n] = std::make_tuple(std::move(a), 1);
    (void)n;
    u.reset();
    return *it;
}
#endif

int ok_smart_ptr_move_and_release_safe() {
    int acc = 0;

    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    auto b = std::move(a);
    a.reset();
    acc += *it;

    a = std::make_unique<std::vector<int>>(1, 99);
    a.reset();
    acc += *it;

    auto s1 = std::make_unique<std::vector<int>>(1, 1);
    auto s2 = std::make_unique<std::vector<int>>(1, 2);
    auto it_s2 = s2->begin();
    std::swap(s1, s2);
    s2.reset();
    acc += *it_s2;

    auto sp1 = std::make_shared<std::vector<int>>(1, 42);
    auto sp_it = sp1->begin();
    auto sp2 = sp1;
    sp2.reset();
    acc += *sp_it;
    {
        auto sp3 = sp1;
        (void)sp3;
    }
    acc += *sp_it;

    auto r = std::make_unique<std::vector<int>>(1, 42);
    auto rit = r->begin();
    auto* raw = r.release();
    r.reset();
    acc += *rit + static_cast<int>(raw->size());

    auto r2 = std::make_unique<std::vector<int>>(1, 42);
    auto rit2 = r2->begin();
    std::unique_ptr<std::vector<int>> rb2(r2.release());
    r2.reset();
    acc += *rit2;
    (void)rb2;

    auto sb_sp = std::make_shared<std::vector<int>>(1, 42);
    auto sb_sp_it = sb_sp->begin();
    {
        auto [su, tag] = std::make_pair(sb_sp, 1);
        (void)tag;
        su.reset();
    }
    (void)std::shared_ptr<std::vector<int>>(sb_sp);
    std::shared_ptr<std::vector<int>>{sb_sp};
    acc += *sb_sp_it;

    auto sb_u = std::make_unique<std::vector<int>>(1, 42);
    auto sb_u_it = sb_u->begin();
    {
        auto [u, tag] = std::make_pair(std::move(sb_u), 1);
        (void)tag;
        sb_u = std::move(u);
    }
    acc += *sb_u_it;

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <memory>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        cases = [
            '-DTEST_UPTR_MOVE_RESET_BAD',
            '-DTEST_UPTR_MOVE_CLEAR_BAD',
            '-DTEST_UPTR_MOVE_ASSIGN_OLD_BAD',
            '-DTEST_UPTR_MOVE_ASSIGN_NEW_RESET_BAD',
            '-DTEST_UPTR_EXCHANGE_RESET_BAD',
            '-DTEST_UPTR_SWAP_RESET_BAD',
            '-DTEST_UPTR_ITER_SWAP_RESET_BAD',
            '-DTEST_UPTR_ITER_MOVE_RESET_BAD',
            '-DTEST_UPTR_SCOPE_EXIT_BAD',
            '-DTEST_SPTR_MOVE_RESET_BAD',
            '-DTEST_SPTR_COPY_CLEAR_BAD',
            '-DTEST_SPTR_COPY_BOTH_RESET_BAD',
            '-DTEST_UPTR_RELEASE_CLEAR_BAD',
            '-DTEST_UPTR_RELEASE_DELETE_BAD',
            '-DTEST_UPTR_RELEASE_READOPT_RESET_BAD',
            '-DTEST_UPTR_RELEASE_RESET_ADOPT_BAD',
            '-DTEST_UPTR_DISCARDED_FUNC_CAST_BAD',
            '-DTEST_UPTR_BRACELESS_IF_EXCHANGE_BAD',
            '-DTEST_UPTR_STRUCTURED_BINDING_RESET_BAD',
            '-DTEST_UPTR_STRUCTURED_BINDING_SCOPE_BAD',
            '-DTEST_UPTR_STRUCTURED_BINDING_TUPLE_HOLDER_BAD',
            '-DTEST_UPTR_STRUCTURED_BINDING_MAKE_TUPLE_BAD',
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
    def test_lifetime_ext_shared_ptr_aliasing_and_container_smart_ptrs_real_stl(self) -> None:
        src = self.root / 'lifetime_ext_aliasing_and_container_smart_ptrs.cc'
        src.write_text('''
#include <deque>
#include <forward_list>
#include <list>
#include <map>
#include <memory>
#include <set>
#include <unordered_map>
#include <utility>
#include <vector>

struct Box {
    std::vector<int> v{42};
    std::vector<int> other{7};
};

#ifdef TEST_ALIAS_LVALUE_CLEAR_BAD
int bad_alias_lvalue_clear() {
    std::vector<int> v{42};
    auto it = v.begin();
    auto owner = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias(owner, &v);
    alias->clear();
    return *it;
}
#endif

#ifdef TEST_ALIAS_RVALUE_CLEAR_BAD
int bad_alias_rvalue_clear() {
    std::vector<int> v{42};
    auto it = v.begin();
    auto owner = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias(std::move(owner), &v);
    alias->clear();
    return *it;
}
#endif

#ifdef TEST_ALIAS_DEREF_PUSH_BACK_BAD
int bad_alias_deref_push_back() {
    std::vector<int> v{42};
    auto it = v.begin();
    auto owner = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias(owner, &v);
    (*alias).push_back(99);
    return *it;
}
#endif

#ifdef TEST_ALIAS_GET_CLEAR_BAD
int bad_alias_get_clear() {
    std::vector<int> v{42};
    auto it = v.begin();
    auto owner = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias(owner, &v);
    alias.get()->clear();
    return *it;
}
#endif

#ifdef TEST_ALIAS_COPY_MOVE_SWAP_BAD
int bad_alias_copy_move_swap() {
    std::vector<int> v{42};
    auto it = v.begin();
    auto owner = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias(owner, &v);
    auto moved = std::move(alias);
    auto other = std::make_shared<std::vector<int>>(1, 7);
    std::swap(moved, other);
    other->clear();
    return *it;
}
#endif

#ifdef TEST_ALIAS_OWNED_MEMBER_BOTH_RESET_BAD
int bad_alias_owned_member_both_reset() {
    auto owner = std::make_shared<Box>();
    auto it = owner->v.begin();
    std::shared_ptr<std::vector<int>> alias(owner, &owner->v);
    owner.reset();
    alias.reset();
    return *it;
}
#endif

#ifdef TEST_ALIAS_OWNED_MEMBER_RVALUE_RESET_BAD
int bad_alias_owned_member_rvalue_reset() {
    auto owner = std::make_shared<Box>();
    auto it = owner->v.begin();
    auto* vp = &owner->v;
    std::shared_ptr<std::vector<int>> alias(std::move(owner), vp);
    alias.reset();
    return *it;
}
#endif

#ifdef TEST_VEC_PUSH_BACK_CLEAR_BAD
int bad_vec_push_back_clear() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners;
    owners.push_back(std::move(p));
    owners.clear();
    return *it;
}
#endif

#ifdef TEST_VEC_EMPLACE_BACK_POP_BACK_BAD
int bad_vec_emplace_back_pop_back() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners;
    owners.emplace_back(std::move(p));
    owners.pop_back();
    return *it;
}
#endif

#ifdef TEST_VEC_PUSH_BACK_ERASE_BAD
int bad_vec_push_back_erase() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners;
    owners.push_back(std::move(p));
    owners.erase(owners.begin());
    return *it;
}
#endif

#ifdef TEST_VEC_PUSH_BACK_SCOPE_EXIT_BAD
int bad_vec_push_back_scope_exit() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    {
        std::vector<std::unique_ptr<std::vector<int>>> owners;
        owners.push_back(std::move(p));
    }
    return *it;
}
#endif

#ifdef TEST_VEC_REASSIGN_EMPTY_BAD
int bad_vec_reassign_empty() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners;
    owners.push_back(std::move(p));
    owners = std::vector<std::unique_ptr<std::vector<int>>>{};
    return *it;
}
#endif

#ifdef TEST_SPTR_VEC_REASSIGN_BRACE_EMPTY_BAD
int bad_sptr_vec_reassign_brace_empty() {
    auto sp = std::make_shared<std::vector<int>>(1, 42);
    auto it = sp->begin();
    std::vector<std::shared_ptr<std::vector<int>>> owners;
    owners.push_back(std::move(sp));
    owners = {};
    return *it;
}
#endif

#ifdef TEST_VEC_RESIZE_ZERO_BAD
int bad_vec_resize_zero() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners;
    owners.push_back(std::move(p));
    owners.resize(0);
    return *it;
}
#endif

#ifdef TEST_VEC_AT_ASSIGN_CLEAR_BAD
int bad_vec_at_assign_clear() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners(1);
    owners.at(0) = std::move(p);
    owners.clear();
    return *it;
}
#endif

#ifdef TEST_VEC_FRONT_ASSIGN_CLEAR_BAD
int bad_vec_front_assign_clear() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners(1);
    owners.front() = std::move(p);
    owners.clear();
    return *it;
}
#endif

#ifdef TEST_VEC_EMPLACE_BACK_RELEASE_CLEAR_BAD
int bad_vec_emplace_back_release_clear() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners;
    owners.emplace_back(p.release());
    owners.clear();
    return *it;
}
#endif

#ifdef TEST_MAP_INSERT_PAIR_CLEAR_BAD
int bad_map_insert_pair_clear() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::map<int, std::unique_ptr<std::vector<int>>> m;
    m.insert({1, std::move(p)});
    m.clear();
    return *it;
}
#endif

#ifdef TEST_MAP_SUBSCRIPT_ASSIGN_CLEAR_BAD
int bad_map_subscript_assign_clear() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::map<int, std::unique_ptr<std::vector<int>>> m;
    m[1] = std::move(p);
    m.clear();
    return *it;
}
#endif

#ifdef TEST_STD_ERASE_IF_BAD
int bad_std_erase_if() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners;
    owners.push_back(std::move(p));
    std::erase_if(owners, [](const auto&) { return true; });
    return *it;
}
#endif

#ifdef TEST_VEC_SUBSCRIPT_AND_BACK_ASSIGN_CLEAR_BAD
int bad_vec_back_assign_clear() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners(1);
    owners.back() = std::move(p);
    owners.clear();
    return *it;
}
#endif

#ifdef TEST_DEQUE_PUSH_FRONT_POP_FRONT_BAD
int bad_deque_push_front_pop_front() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::deque<std::unique_ptr<std::vector<int>>> dq;
    dq.push_front(std::move(p));
    dq.pop_front();
    return *it;
}
#endif

#ifdef TEST_LIST_EMPLACE_FRONT_CLEAR_BAD
int bad_list_emplace_front_clear() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::list<std::unique_ptr<std::vector<int>>> ls;
    ls.emplace_front(std::move(p));
    ls.clear();
    return *it;
}
#endif

#ifdef TEST_FWD_LIST_PUSH_FRONT_POP_FRONT_BAD
int bad_fwd_list_push_front_pop_front() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::forward_list<std::unique_ptr<std::vector<int>>> fl;
    fl.push_front(std::move(p));
    fl.pop_front();
    return *it;
}
#endif

#ifdef TEST_MAP_TRY_EMPLACE_ERASE_BAD
int bad_map_try_emplace_erase() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::map<int, std::unique_ptr<std::vector<int>>> m;
    m.try_emplace(1, std::move(p));
    m.erase(1);
    return *it;
}
#endif

#ifdef TEST_UMAP_INSERT_OR_ASSIGN_CLEAR_BAD
int bad_umap_insert_or_assign_clear() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::unordered_map<int, std::unique_ptr<std::vector<int>>> m;
    m.insert_or_assign(1, std::move(p));
    m.clear();
    return *it;
}
#endif

#ifdef TEST_SET_EMPLACE_CLEAR_BAD
int bad_set_emplace_clear() {
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::set<std::unique_ptr<std::vector<int>>> s;
    s.emplace(std::move(p));
    s.clear();
    return *it;
}
#endif

#ifdef TEST_SPTR_VEC_COPY_RESET_CLEAR_BAD
int bad_sptr_vec_copy_reset_clear() {
    auto sp = std::make_shared<std::vector<int>>(1, 42);
    auto it = sp->begin();
    std::vector<std::shared_ptr<std::vector<int>>> owners;
    owners.push_back(sp);
    sp.reset();
    owners.clear();
    return *it;
}
#endif

int ok_aliasing_and_container_smart_ptrs_safe() {
    int acc = 0;

    // Aliasing shared_ptr reset / scope exit does NOT invalidate separate live local v.
    std::vector<int> v1{42};
    auto it1 = v1.begin();
    auto owner1 = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias1(owner1, &v1);
    alias1.reset();
    acc += *it1;

    std::vector<int> v2{42};
    auto it2 = v2.begin();
    {
        auto owner2 = std::make_shared<int>(0);
        std::shared_ptr<std::vector<int>> alias2(std::move(owner2), &v2);
        alias2 = nullptr;
    }
    acc += *it2;

    // Aliasing owned member keeps Box alive after owner.reset() while alias lives.
    auto box = std::make_shared<Box>();
    auto it_box = box->v.begin();
    std::shared_ptr<std::vector<int>> alias_box(box, &box->v);
    box.reset();
    acc += *it_box;

    // Container growth/reallocation MUST NOT invalidate heap pointee iterators.
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it_p = p->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners;
    owners.push_back(std::move(p));
    owners.reserve(100);
    owners.push_back(std::make_unique<std::vector<int>>(1, 99));
    owners.emplace_back(std::make_unique<std::vector<int>>(1, 100));
    owners.shrink_to_fit();
    p.reset();
    acc += *it_p;

    // shared_ptr copied into container stays alive when container is cleared.
    auto sp = std::make_shared<std::vector<int>>(1, 42);
    auto it_sp = sp->begin();
    std::vector<std::shared_ptr<std::vector<int>>> sp_owners;
    sp_owners.push_back(sp);
    sp_owners.clear();
    acc += *it_sp;

    // shared_ptr copied into container stays alive when local sp is reset while container lives.
    auto sp2 = std::make_shared<std::vector<int>>(1, 42);
    auto it_sp2 = sp2->begin();
    std::vector<std::shared_ptr<std::vector<int>>> sp_owners2;
    sp_owners2.push_back(sp2);
    sp2.reset();
    acc += *it_sp2;

    // Moving container transfers ownership cleanly; clearing moved-from container is safe.
    auto p_mv = std::make_unique<std::vector<int>>(1, 42);
    auto it_mv = p_mv->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners_mv1;
    owners_mv1.push_back(std::move(p_mv));
    auto owners_mv2 = std::move(owners_mv1);
    owners_mv1.clear();
    acc += *it_mv;
    (void)owners_mv2;

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <memory>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        cases = [
            '-DTEST_ALIAS_LVALUE_CLEAR_BAD',
            '-DTEST_ALIAS_RVALUE_CLEAR_BAD',
            '-DTEST_ALIAS_DEREF_PUSH_BACK_BAD',
            '-DTEST_ALIAS_GET_CLEAR_BAD',
            '-DTEST_ALIAS_COPY_MOVE_SWAP_BAD',
            '-DTEST_ALIAS_OWNED_MEMBER_BOTH_RESET_BAD',
            '-DTEST_ALIAS_OWNED_MEMBER_RVALUE_RESET_BAD',
            '-DTEST_VEC_PUSH_BACK_CLEAR_BAD',
            '-DTEST_VEC_EMPLACE_BACK_POP_BACK_BAD',
            '-DTEST_VEC_PUSH_BACK_ERASE_BAD',
            '-DTEST_VEC_PUSH_BACK_SCOPE_EXIT_BAD',
            '-DTEST_VEC_REASSIGN_EMPTY_BAD',
            '-DTEST_SPTR_VEC_REASSIGN_BRACE_EMPTY_BAD',
            '-DTEST_VEC_RESIZE_ZERO_BAD',
            '-DTEST_VEC_AT_ASSIGN_CLEAR_BAD',
            '-DTEST_VEC_FRONT_ASSIGN_CLEAR_BAD',
            '-DTEST_VEC_EMPLACE_BACK_RELEASE_CLEAR_BAD',
            '-DTEST_MAP_INSERT_PAIR_CLEAR_BAD',
            '-DTEST_MAP_SUBSCRIPT_ASSIGN_CLEAR_BAD',
            '-DTEST_STD_ERASE_IF_BAD',
            '-DTEST_VEC_SUBSCRIPT_AND_BACK_ASSIGN_CLEAR_BAD',
            '-DTEST_DEQUE_PUSH_FRONT_POP_FRONT_BAD',
            '-DTEST_LIST_EMPLACE_FRONT_CLEAR_BAD',
            '-DTEST_FWD_LIST_PUSH_FRONT_POP_FRONT_BAD',
            '-DTEST_MAP_TRY_EMPLACE_ERASE_BAD',
            '-DTEST_UMAP_INSERT_OR_ASSIGN_CLEAR_BAD',
            '-DTEST_SET_EMPLACE_CLEAR_BAD',
            '-DTEST_SPTR_VEC_COPY_RESET_CLEAR_BAD',
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
    def test_lifetime_ext_real_stl_shared_ptr_casts_and_scope_exit(self):
        src = self.root / 'real_stl_shared_ptr_casts_scope_exit.cc'
        src.write_text(r'''
#include <array>
#include <deque>
#include <functional>
#include <list>
#include <map>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <variant>
#include <vector>

struct Base {
    virtual ~Base() = default;
    std::vector<int> v{42};
};

struct Derived : Base {};

struct Box {
    std::vector<int> v{42};
};

struct [[clang::annotate("safecpp.allow_view_field")]] RefPtrViewBox {
    std::vector<int>* vp;
    std::vector<int>& vr;
    std::span<int> sp;
};

struct SmartPtrBox {
    std::unique_ptr<std::vector<int>> u;
    std::vector<int> v{42};
};

extern std::span<int> get_ext_span();
extern std::vector<int>* get_ext_vec_ptr();
extern RefPtrViewBox get_ext_ref_ptr_view_box();
extern std::vector<std::string_view> get_ext_svs();

#ifdef TEST_STATIC_CAST_LVALUE_A_CLEAR_BAD
int test_case() {
    auto a = std::make_shared<std::vector<int>>(1, 42);
    auto b = std::static_pointer_cast<std::vector<int>>(a);
    auto it = b->begin();
    a->clear();
    return *it;
}
#elif defined(TEST_STATIC_CAST_LVALUE_B_CLEAR_BAD)
int test_case() {
    auto a = std::make_shared<std::vector<int>>(1, 42);
    auto b = std::static_pointer_cast<std::vector<int>>(a);
    auto it = a->begin();
    b->clear();
    return *it;
}
#elif defined(TEST_CONST_CAST_LVALUE_BAD)
int test_case() {
    std::shared_ptr<const std::vector<int>> a = std::make_shared<std::vector<int>>(1, 42);
    auto b = std::const_pointer_cast<std::vector<int>>(a);
    auto it = a->begin();
    b->clear();
    return *it;
}
#elif defined(TEST_DYNAMIC_CAST_LVALUE_BAD)
int test_case() {
    auto a = std::make_shared<Derived>();
    std::shared_ptr<Base> base = a;
    auto b = std::dynamic_pointer_cast<Derived>(base);
    auto it = b->v.begin();
    a->v.clear();
    return *it;
}
#elif defined(TEST_REINTERPRET_CAST_LVALUE_BAD)
int test_case() {
    auto a = std::make_shared<std::vector<int>>(1, 42);
    auto b = std::reinterpret_pointer_cast<std::vector<int>>(a);
    auto it = b->begin();
    a->clear();
    return *it;
}
#elif defined(TEST_STATIC_CAST_RVALUE_RESET_BAD)
int test_case() {
    auto a = std::make_shared<std::vector<int>>(1, 42);
    auto b = std::static_pointer_cast<std::vector<int>>(std::move(a));
    auto it = b->begin();
    b.reset();
    return *it;
}
#elif defined(TEST_DYNAMIC_CAST_RVALUE_RESET_BAD)
int test_case() {
    auto a = std::make_shared<Derived>();
    std::shared_ptr<Base> base = std::move(a);
    auto b = std::dynamic_pointer_cast<Derived>(std::move(base));
    auto it = b->v.begin();
    b.reset();
    return *it;
}
#elif defined(TEST_ALIASING_CONST_CAST_CLEAR_BAD)
int test_case() {
    std::vector<int> v{42};
    auto it = v.begin();
    auto owner = std::make_shared<int>(0);
    std::shared_ptr<const std::vector<int>> alias(owner, &v);
    auto mut = std::const_pointer_cast<std::vector<int>>(alias);
    mut->clear();
    return *it;
}
#elif defined(TEST_ALIASING_CONST_CAST_RVALUE_RESET_BAD)
int test_case() {
    auto box = std::make_shared<Box>();
    auto it = box->v.begin();
    std::shared_ptr<const std::vector<int>> alias(box, &box->v);
    auto mut = std::const_pointer_cast<std::vector<int>>(std::move(alias));
    box.reset();
    mut.reset();
    return *it;
}
#elif defined(TEST_SCOPE_EXIT_VECTOR_DATA_BAD)
int test_case() {
    int* p = nullptr;
    {
        std::vector<int> v{42};
        p = v.data();
    }
    return *p;
}
#elif defined(TEST_SCOPE_EXIT_VECTOR_ITER_BAD)
int test_case() {
    std::vector<int>::iterator it;
    {
        std::vector<int> v{42};
        it = v.begin();
    }
    return *it;
}
#elif defined(TEST_SCOPE_EXIT_SPAN_BAD)
int test_case() {
    std::span<int> sp;
    {
        std::vector<int> v{42};
        sp = v;
    }
    return sp[0];
}
#elif defined(TEST_SCOPE_EXIT_STRING_VIEW_BAD)
int test_case() {
    std::string_view sv;
    {
        std::string s = "hello world 1234567890";
        sv = s;
    }
    return static_cast<int>(sv[0]);
}
#elif defined(TEST_SCOPE_EXIT_STRUCT_MEMBER_VEC_BAD)
int test_case() {
    int* p = nullptr;
    {
        Box b;
        p = b.v.data();
    }
    return *p;
}
#elif defined(TEST_SCOPE_EXIT_OPTIONAL_BAD)
int test_case() {
    int* p = nullptr;
    {
        std::optional<int> o{42};
        p = &*o;
    }
    return *p;
}
#elif defined(TEST_SCOPE_EXIT_VARIANT_BAD)
int test_case() {
    int* p = nullptr;
    {
        std::variant<int, double> var{42};
        p = std::get_if<int>(&var);
    }
    return *p;
}
#elif defined(TEST_SCOPE_EXIT_DEQUE_BAD)
int test_case() {
    int* p = nullptr;
    {
        std::deque<int> d{42};
        p = &d.front();
    }
    return *p;
}
#elif defined(TEST_SCOPE_EXIT_MAP_BAD)
int test_case() {
    int* p = nullptr;
    {
        std::map<int, int> m{{1, 42}};
        p = &m.at(1);
    }
    return *p;
}
#elif defined(TEST_SCOPE_EXIT_STRUCTURED_BINDING_BAD)
int test_case() {
    int* p = nullptr;
    {
        auto [v, n] = std::make_pair(std::vector<int>{42}, 1);
        p = v.data();
        (void)n;
    }
    return *p;
}
#endif

int ok_safe_cases() {
    int acc = 0;

    // Shared ownership preserved across lvalue static_pointer_cast.
    auto a1 = std::make_shared<std::vector<int>>(1, 42);
    auto b1 = std::static_pointer_cast<std::vector<int>>(a1);
    auto it1 = b1->begin();
    a1.reset();
    acc += *it1;

    // C++20 rvalue static_pointer_cast: resetting moved-from a does NOT invalidate b.
    auto a2 = std::make_shared<std::vector<int>>(1, 42);
    auto b2 = std::static_pointer_cast<std::vector<int>>(std::move(a2));
    auto it2 = b2->begin();
    a2.reset();
    acc += *it2;

    // C++20 rvalue dynamic_pointer_cast leaving inner scope while outer b lives.
    std::shared_ptr<Derived> b3;
    int* p3 = nullptr;
    {
        auto a3 = std::make_shared<Derived>();
        p3 = a3->v.data();
        b3 = std::dynamic_pointer_cast<Derived>(std::move(a3));
    }
    if (b3) acc += *p3;

    // Aliasing shared_ptr to live local vector passed through const_pointer_cast.
    std::vector<int> v4{42};
    auto it4 = v4.begin();
    {
        auto owner4 = std::make_shared<int>(0);
        std::shared_ptr<const std::vector<int>> alias4(owner4, &v4);
        auto mut4 = std::const_pointer_cast<std::vector<int>>(std::move(alias4));
        mut4.reset();
    }
    acc += *it4;

    // Scope exit exclusions: references, views, pointers, ref/ptr/view structs, moved smart ptrs.
    std::vector<int> outer{42};
    int* p_ref = nullptr;
    {
        std::vector<int>& r = outer;
        p_ref = r.data();
    }
    acc += *p_ref;

    const int* p_cref = nullptr;
    {
        const int& cr = outer[0];
        p_cref = &cr;
    }
    acc += *p_cref;

    int* p_span = nullptr;
    {
        std::span<int> sp = outer;
        p_span = sp.data();
    }
    acc += *p_span;

    int* p_ext_span = nullptr;
    {
        std::span<int> sp = get_ext_span();
        p_ext_span = sp.data();
    }
    acc += *p_ext_span;

    int* p_ext_ptr = nullptr;
    {
        std::vector<int>* q = get_ext_vec_ptr();
        p_ext_ptr = q->data();
    }
    acc += *p_ext_ptr;

    int* p_box_ptr = nullptr;
    int* p_box_ref = nullptr;
    int* p_box_span = nullptr;
    {
        RefPtrViewBox box = get_ext_ref_ptr_view_box();
        p_box_ptr = box.vp->data();
        p_box_ref = box.vr.data();
        p_box_span = box.sp.data();
    }
    acc += *p_box_ptr + *p_box_ref + *p_box_span;

    const char* p_svs = nullptr;
    {
        std::vector<std::string_view> svs = get_ext_svs();
        p_svs = svs[0].data();
    }
    acc += static_cast<int>(*p_svs);

    int* p_up = nullptr;
    std::unique_ptr<int> keep_up;
    {
        auto u = std::make_unique<int>(42);
        p_up = u.get();
        keep_up = std::move(u);
    }
    acc += *p_up;

    int* p_box_up = nullptr;
    std::unique_ptr<std::vector<int>> keep_box_up;
    {
        SmartPtrBox sb;
        sb.u = std::make_unique<std::vector<int>>(1, 42);
        p_box_up = sb.u->data();
        keep_box_up = std::move(sb.u);
    }
    acc += *p_box_up;

    auto sp_keep = std::make_shared<int>(42);
    int* p_sp = sp_keep.get();
    {
        auto sp_copy = sp_keep;
    }
    acc += *p_sp;

    int x_tie = 1;
    int* p_tie = nullptr;
    {
        auto [r_tie, rx_tie] = std::tie(outer, x_tie);
        p_tie = r_tie.data();
        (void)rx_tie;
    }
    acc += *p_tie;

    std::list<int> outer_list;
    int* p_splice = nullptr;
    {
        std::list<int> inner_list{42};
        p_splice = &inner_list.front();
        outer_list.splice(outer_list.end(), inner_list);
    }
    acc += *p_splice;

    int* p_rw = nullptr;
    {
        auto rw = std::ref(outer);
        p_rw = rw.get().data();
    }
    acc += *p_rw;

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <memory>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        cases = [
            '-DTEST_STATIC_CAST_LVALUE_A_CLEAR_BAD',
            '-DTEST_STATIC_CAST_LVALUE_B_CLEAR_BAD',
            '-DTEST_CONST_CAST_LVALUE_BAD',
            '-DTEST_DYNAMIC_CAST_LVALUE_BAD',
            '-DTEST_REINTERPRET_CAST_LVALUE_BAD',
            '-DTEST_STATIC_CAST_RVALUE_RESET_BAD',
            '-DTEST_DYNAMIC_CAST_RVALUE_RESET_BAD',
            '-DTEST_ALIASING_CONST_CAST_CLEAR_BAD',
            '-DTEST_ALIASING_CONST_CAST_RVALUE_RESET_BAD',
            '-DTEST_SCOPE_EXIT_VECTOR_DATA_BAD',
            '-DTEST_SCOPE_EXIT_VECTOR_ITER_BAD',
            '-DTEST_SCOPE_EXIT_SPAN_BAD',
            '-DTEST_SCOPE_EXIT_STRING_VIEW_BAD',
            '-DTEST_SCOPE_EXIT_STRUCT_MEMBER_VEC_BAD',
            '-DTEST_SCOPE_EXIT_OPTIONAL_BAD',
            '-DTEST_SCOPE_EXIT_VARIANT_BAD',
            '-DTEST_SCOPE_EXIT_DEQUE_BAD',
            '-DTEST_SCOPE_EXIT_MAP_BAD',
            '-DTEST_SCOPE_EXIT_STRUCTURED_BINDING_BAD',
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
    def test_lifetime_ext_real_stl_dynamic_cast_and_lambda_captures(self):
        src = self.root / 'real_stl_dynamic_cast_lambda_captures.cc'
        src.write_text('''#include <cstddef>
#include <functional>
#include <memory>
#include <optional>
#include <utility>
#include <vector>

struct Base {
    virtual ~Base() = default;
    std::vector<int> v{42};
};

struct Derived : Base {};

struct Holder {
    std::shared_ptr<std::vector<int>> p;
};

#ifdef TEST_DYNAMIC_CAST_LVALUE_RESET_BAD
int bad_dynamic_cast_lvalue_reset() {
    auto a = std::make_shared<Base>();
    auto b = std::dynamic_pointer_cast<Derived>(a);
    auto it = a->v.begin();
    a.reset();
    (void)b;
    return *it;
}
#endif

#ifdef TEST_DYNAMIC_CAST_LVALUE_ALIAS_CLEAR_BAD
int bad_dynamic_cast_lvalue_alias_clear() {
    auto a = std::make_shared<Base>();
    auto b = std::dynamic_pointer_cast<Derived>(a);
    auto it = b->v.begin();
    a->v.clear();
    return *it;
}
#endif

#ifdef TEST_DYNAMIC_CAST_RVALUE_B_RESET_BAD
int bad_dynamic_cast_rvalue_b_reset() {
    auto a = std::make_shared<Base>();
    auto b = std::dynamic_pointer_cast<Derived>(std::move(a));
    auto it = b->v.begin();
    b.reset();
    return *it;
}
#endif

#ifdef TEST_DYNAMIC_CAST_RVALUE_A_RESET_BAD
int bad_dynamic_cast_rvalue_a_reset() {
    auto a = std::make_shared<Base>();
    auto b = std::dynamic_pointer_cast<Derived>(std::move(a));
    auto it = a->v.begin();
    a.reset();
    (void)b;
    return *it;
}
#endif

#ifdef TEST_DYNAMIC_CAST_CONTAINER_RESET_BAD
int bad_dynamic_cast_container_reset() {
    auto a = std::make_shared<Base>();
    auto it = a->v.begin();
    std::vector<std::shared_ptr<Derived>> owners;
    owners.push_back(std::dynamic_pointer_cast<Derived>(a));
    a.reset();
    return *it;
}
#endif

#ifdef TEST_LAMBDA_SCOPE_EXIT_SHARED_BAD
int bad_lambda_scope_exit_shared() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    {
        auto keep = [p] { return p->size(); };
        p.reset();
        (void)keep;
    }
    return *it;
}
#endif

#ifdef TEST_LAMBDA_SCOPE_EXIT_UNIQUE_BAD
int bad_lambda_scope_exit_unique() {
    auto u = std::make_unique<std::vector<int>>(1, 42);
    auto it = u->begin();
    {
        auto keep = [u = std::move(u)] { return u->size(); };
        (void)keep;
    }
    return *it;
}
#endif

#ifdef TEST_LAMBDA_BY_REF_CAPTURE_BAD
int bad_lambda_by_ref_capture() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = [&p] { return p->size(); };
    p.reset();
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_LAMBDA_DISCARDED_TEMP_SHARED_BAD
int bad_lambda_discarded_temp_shared() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    [p] {};
    p.reset();
    return *it;
}
#endif

#ifdef TEST_LAMBDA_DISCARDED_TEMP_UNIQUE_BAD
int bad_lambda_discarded_temp_unique() {
    auto u = std::make_unique<std::vector<int>>(1, 42);
    auto it = u->begin();
    [u = std::move(u)] {};
    return *it;
}
#endif

#ifdef TEST_LAMBDA_IIFE_UNIQUE_BAD
int bad_lambda_iife_unique() {
    auto u = std::make_unique<std::vector<int>>(1, 42);
    auto it = u->begin();
    (void)[u = std::move(u)] { return u->size(); }();
    return *it;
}
#endif

#ifdef TEST_LAMBDA_MOVED_CLOSURE_SCOPE_EXIT_BAD
int bad_lambda_moved_closure_scope_exit() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = [p] { return p->size(); };
    {
        auto keep2 = std::move(keep);
        p.reset();
        (void)keep2;
    }
    return *it;
}
#endif

#ifdef TEST_LAMBDA_STD_FUNCTION_RESET_BAD
int bad_lambda_std_function_reset() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::function<std::size_t()> fn = [p] { return p->size(); };
    p.reset();
    fn = nullptr;
    return *it;
}
#endif

#ifdef TEST_LAMBDA_WEAK_PTR_CAPTURE_BAD
int bad_lambda_weak_ptr_capture() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = [wp = std::weak_ptr<std::vector<int>>(p)] { return wp.lock(); };
    p.reset();
    (void)keep;
    return *it;
}
#endif

int ok_safe_cases(std::shared_ptr<std::vector<int>> param_p, Holder& param_h) {
    int acc = 0;

    // Guaranteed upcast dynamic_pointer_cast Derived -> Base keeps allocation alive.
    auto a_up = std::make_shared<Derived>();
    auto b_up = std::dynamic_pointer_cast<Base>(a_up);
    auto it_up = a_up->v.begin();
    a_up.reset();
    acc += *it_up;
    (void)b_up;

    // Direct Codex repro: by-value capture keeps shared_ptr allocation alive.
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = p1->begin();
    auto keep1 = [p1] { return p1->size(); };
    p1.reset();
    acc += *it1;
    (void)keep1;

    // Implicit [=] capture.
    auto p2 = std::make_shared<std::vector<int>>(1, 42);
    auto it2 = p2->begin();
    auto keep2 = [=] { return p2->size(); };
    p2.reset();
    acc += *it2;
    (void)keep2;

    // Init-capture by value [q = p].
    auto p3 = std::make_shared<std::vector<int>>(1, 42);
    auto it3 = p3->begin();
    auto keep3 = [q3 = p3] { return q3->size(); };
    p3.reset();
    acc += *it3;
    (void)keep3;

    // Init-capture moving unique_ptr keeps allocation alive while closure lives.
    auto u4 = std::make_unique<std::vector<int>>(1, 42);
    auto it4 = u4->begin();
    auto keep4 = [u4 = std::move(u4)] { return u4->size(); };
    acc += *it4;
    (void)keep4;

    // Copying closure preserves shared ownership after copy leaves inner scope.
    auto p5 = std::make_shared<std::vector<int>>(1, 42);
    auto it5 = p5->begin();
    auto keep5 = [p5] { return p5->size(); };
    {
        auto copy5 = keep5;
        p5.reset();
        (void)copy5;
    }
    acc += *it5;
    (void)keep5;

    // Capturing struct holding shared_ptr by value (local and parameter).
    auto p6 = std::make_shared<std::vector<int>>(1, 42);
    Holder h6{p6};
    auto it6 = h6.p->begin();
    auto keep6 = [h6] { return h6.p->size(); };
    p6.reset();
    h6.p.reset();
    acc += *it6;
    (void)keep6;

    auto it6b = param_h.p->begin();
    auto keep6b = [param_h] { return param_h.p->size(); };
    param_h.p.reset();
    acc += *it6b;
    (void)keep6b;

    // Capturing vector of shared_ptr by value.
    auto p7 = std::make_shared<std::vector<int>>(1, 42);
    auto it7 = p7->begin();
    std::vector<std::shared_ptr<std::vector<int>>> vec7{p7};
    auto keep7 = [vec7] { return vec7[0]->size(); };
    vec7.clear();
    p7.reset();
    acc += *it7;
    (void)keep7;

    // std::function storing value-capturing lambda.
    auto p8 = std::make_shared<std::vector<int>>(1, 42);
    auto it8 = p8->begin();
    std::function<std::size_t()> fn8 = [p8] { return p8->size(); };
    p8.reset();
    acc += *it8;
    (void)fn8;

    // std::optional storing moved closure.
    auto p9 = std::make_shared<std::vector<int>>(1, 42);
    auto it9 = p9->begin();
    auto keep9 = [p9] { return p9->size(); };
    std::optional<decltype(keep9)> opt9;
    opt9.emplace(std::move(keep9));
    p9.reset();
    acc += *it9;
    (void)opt9;

    // Lifetime-extended const ref to lambda.
    auto p10 = std::make_shared<std::vector<int>>(1, 42);
    auto it10 = p10->begin();
    const auto& keep10 = [p10] { return p10->size(); };
    p10.reset();
    acc += *it10;
    (void)keep10;

    // Parameter shared_ptr captured by value.
    auto it11 = param_p->begin();
    auto keep11 = [param_p] { return param_p->size(); };
    param_p.reset();
    acc += *it11;
    (void)keep11;

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <memory>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        cases = [
            '-DTEST_DYNAMIC_CAST_LVALUE_RESET_BAD',
            '-DTEST_DYNAMIC_CAST_LVALUE_ALIAS_CLEAR_BAD',
            '-DTEST_DYNAMIC_CAST_RVALUE_B_RESET_BAD',
            '-DTEST_DYNAMIC_CAST_RVALUE_A_RESET_BAD',
            '-DTEST_DYNAMIC_CAST_CONTAINER_RESET_BAD',
            '-DTEST_LAMBDA_SCOPE_EXIT_SHARED_BAD',
            '-DTEST_LAMBDA_SCOPE_EXIT_UNIQUE_BAD',
            '-DTEST_LAMBDA_BY_REF_CAPTURE_BAD',
            '-DTEST_LAMBDA_DISCARDED_TEMP_SHARED_BAD',
            '-DTEST_LAMBDA_DISCARDED_TEMP_UNIQUE_BAD',
            '-DTEST_LAMBDA_IIFE_UNIQUE_BAD',
            '-DTEST_LAMBDA_MOVED_CLOSURE_SCOPE_EXIT_BAD',
            '-DTEST_LAMBDA_STD_FUNCTION_RESET_BAD',
            '-DTEST_LAMBDA_WEAK_PTR_CAPTURE_BAD',
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
    def test_round41_temp_smart_ptr_dtor_and_weak_ptr_lock(self):
        src = self.root / 'r41_temp_smart_ptr_weak_lock.cc'
        src.write_text('''#include <memory>
#include <utility>
#include <vector>

struct Holder {
    std::shared_ptr<std::vector<int>> sp;
};

struct CustomUniqueBox {
    std::unique_ptr<std::vector<int>> u;
    explicit CustomUniqueBox(std::unique_ptr<std::vector<int>> p) : u(std::move(p)) {}
};

struct WeakBox {
    std::weak_ptr<std::vector<int>> w;
};

struct Base {
    std::vector<int> v{1, 2, 3};
    virtual ~Base() = default;
};

struct Derived : Base {};

void consume_int(int);
std::shared_ptr<std::vector<int>> get_cached_shared();
std::unique_ptr<std::vector<int>> make_custom_unique();

#ifdef TEST_TEMP_SHARED_MOVE_REPRO_BAD
int bad_temp_shared_move_repro() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = std::shared_ptr<std::vector<int>>(std::move(p))->begin();
    return *it;
}
#endif

#ifdef TEST_TEMP_UNIQUE_MOVE_BAD
int bad_temp_unique_move() {
    auto u = std::make_unique<std::vector<int>>(1, 42);
    auto it = std::unique_ptr<std::vector<int>>(std::move(u))->begin();
    return *it;
}
#endif

#ifdef TEST_TEMP_MAKE_SHARED_BAD
int bad_temp_make_shared() {
    auto it = std::make_shared<std::vector<int>>(1, 42)->begin();
    return *it;
}
#endif

#ifdef TEST_TEMP_MAKE_UNIQUE_BAD
int bad_temp_make_unique() {
    auto it = std::make_unique<std::vector<int>>(1, 42)->begin();
    return *it;
}
#endif

#ifdef TEST_TEMP_STATIC_CAST_BAD
int bad_temp_static_cast() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = std::static_pointer_cast<std::vector<int>>(std::move(p))->begin();
    return *it;
}
#endif

#ifdef TEST_TEMP_EXCHANGE_BAD
int bad_temp_exchange() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = std::exchange(p, nullptr)->begin();
    return *it;
}
#endif

#ifdef TEST_TEMP_MAKE_UNIQUE_DATA_BAD
int bad_temp_make_unique_data() {
    auto p_raw = std::make_unique<std::vector<int>>(1, 42)->data();
    return *p_raw;
}
#endif

#ifdef TEST_TEMP_ASSIGN_DATA_BAD
int bad_temp_assign_data() {
    auto u = std::make_unique<std::vector<int>>(1, 42);
    int* q = nullptr;
    q = std::unique_ptr<std::vector<int>>(std::move(u))->data();
    return *q;
}
#endif

#ifdef TEST_TEMP_SHORT_CIRCUIT_BAD
int bad_temp_short_circuit(bool cond) {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    if (cond && std::shared_ptr<std::vector<int>>(std::move(p))->empty()) {}
    return *it;
}
#endif

#ifdef TEST_TEMP_COMPOSITE_HOLDER_BAD
int bad_temp_composite_holder() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = Holder{std::move(p)}.sp->begin();
    return *it;
}
#endif

#ifdef TEST_WEAK_LOCK_REPRO_BAD
int bad_weak_lock_repro() {
    auto a = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w = a;
    auto b = w.lock();
    auto it = b->begin();
    a->clear();
    return *it;
}
#endif

#ifdef TEST_WEAK_LOCK_B_CLEAR_A_ITER_BAD
int bad_weak_lock_b_clear_a_iter() {
    auto a = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w(a);
    auto b = w.lock();
    auto it = a->begin();
    b->clear();
    return *it;
}
#endif

#ifdef TEST_WEAK_LOCK_A_RESET_BAD
int bad_weak_lock_a_reset() {
    auto a = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w = a;
    auto b = w.lock();
    auto it = b->begin();
    a.reset();
    return *it;
}
#endif

#ifdef TEST_WEAK_DOES_NOT_KEEP_ALIVE_BAD
int bad_weak_does_not_keep_alive() {
    auto a = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w = a;
    auto it = a->begin();
    a.reset();
    (void)w;
    return *it;
}
#endif

#ifdef TEST_WEAK_COPY_MOVE_SWAP_EXCHANGE_BAD
int bad_weak_copy_move_swap_exchange() {
    auto a = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w;
    w = a;
    auto w2 = w;
    auto w3 = std::move(w2);
    std::weak_ptr<std::vector<int>> w4;
    w4.swap(w3);
    auto old = std::exchange(w4, {});
    auto b = old.lock();
    auto it = b->begin();
    a->clear();
    return *it;
}
#endif

#ifdef TEST_WEAK_ALIASING_LOCK_BAD
int bad_weak_aliasing_lock() {
    std::vector<int> v{1, 2, 3};
    auto owner = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias(owner, &v);
    std::weak_ptr<std::vector<int>> w = alias;
    auto b = w.lock();
    auto it = b->begin();
    v.clear();
    return *it;
}
#endif

#ifdef TEST_WEAK_STRUCT_AND_VECTOR_BAD
int bad_weak_struct_and_vector() {
    auto a = std::make_shared<std::vector<int>>(1, 42);
    WeakBox box{a};
    auto b = box.w.lock();
    auto it = b->begin();
    a->clear();
    return *it;
}
#endif

int ok_round41_safe_cases(bool cond) {
    int acc = 0;

    // Copied shared_ptr temporary leaves `p` owning the vector.
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = std::shared_ptr<std::vector<int>>(p1)->begin();
    acc += *it1;

    // Copy-elided into `q`.
    auto p2 = std::make_shared<std::vector<int>>(1, 42);
    auto q2 = std::shared_ptr<std::vector<int>>(std::move(p2));
    auto it2 = q2->begin();
    acc += *it2;

    // Lifetime-extended const reference.
    const auto& q3 = std::make_shared<std::vector<int>>(1, 42);
    auto it3 = q3->begin();
    acc += *it3;

    // Dereference before full-expression ends.
    int x4 = *std::make_shared<std::vector<int>>(1, 42)->begin();
    acc += x4;
    consume_int(*std::make_shared<std::vector<int>>(1, 42)->begin());

    // By-value constructor parameter consumes temporary cleanly.
    auto u5 = std::make_unique<std::vector<int>>(1, 42);
    auto it5 = u5->begin();
    CustomUniqueBox box5(std::move(u5));
    acc += *it5;
    (void)box5;

    // Move-assignment from temporary consumes temporary.
    std::unique_ptr<std::vector<int>> u6;
    u6 = std::make_unique<std::vector<int>>(1, 42);
    auto it6 = u6->begin();
    acc += *it6;

    // Short-circuiting with copied shared_ptr temporary.
    auto p7 = std::make_shared<std::vector<int>>(1, 42);
    auto it7 = p7->begin();
    if (cond && std::shared_ptr<std::vector<int>>(p7)->empty()) {}
    acc += *it7;

    // Opaque shared_ptr getter and released unique_ptr temporary.
    auto it8 = get_cached_shared()->begin();
    acc += *it8;
    auto* raw9 = std::make_unique<std::vector<int>>(1, 42).release();
    acc += raw9->front();

    // Default-constructed / reset / empty-assigned weak_ptr does not alias `a`.
    auto a10 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w10;
    if (auto b10 = w10.lock()) {
        auto it10 = b10->begin();
        a10->clear();
        acc += *it10;
    }
    auto a11 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w11 = a11;
    w11.reset();
    if (auto b11 = w11.lock()) {
        auto it11 = b11->begin();
        a11->clear();
        acc += *it11;
    }
    auto a12 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w12 = a12;
    w12 = {};
    if (auto b12 = w12.lock()) {
        auto it12 = b12->begin();
        a12->clear();
        acc += *it12;
    }

    // Temporary w.lock()->begin() while `a13` remains alive.
    auto a13 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w13 = a13;
    auto it13 = w13.lock()->begin();
    acc += *it13;

    // Resetting/destroying weak_ptr never invalidates `a14`'s iterator.
    auto a14 = std::make_shared<std::vector<int>>(1, 42);
    auto it14 = a14->begin();
    {
        std::weak_ptr<std::vector<int>> w14 = a14;
        w14.reset();
    }
    acc += *it14;

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <memory>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        cases = [
            '-DTEST_TEMP_SHARED_MOVE_REPRO_BAD',
            '-DTEST_TEMP_UNIQUE_MOVE_BAD',
            '-DTEST_TEMP_MAKE_SHARED_BAD',
            '-DTEST_TEMP_MAKE_UNIQUE_BAD',
            '-DTEST_TEMP_STATIC_CAST_BAD',
            '-DTEST_TEMP_EXCHANGE_BAD',
            '-DTEST_TEMP_MAKE_UNIQUE_DATA_BAD',
            '-DTEST_TEMP_ASSIGN_DATA_BAD',
            '-DTEST_TEMP_SHORT_CIRCUIT_BAD',
            '-DTEST_TEMP_COMPOSITE_HOLDER_BAD',
            '-DTEST_WEAK_LOCK_REPRO_BAD',
            '-DTEST_WEAK_LOCK_B_CLEAR_A_ITER_BAD',
            '-DTEST_WEAK_LOCK_A_RESET_BAD',
            '-DTEST_WEAK_DOES_NOT_KEEP_ALIVE_BAD',
            '-DTEST_WEAK_COPY_MOVE_SWAP_EXCHANGE_BAD',
            '-DTEST_WEAK_ALIASING_LOCK_BAD',
            '-DTEST_WEAK_STRUCT_AND_VECTOR_BAD',
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
    def test_round42_live_temp_shared_ptr_ownership_real_stl(self):
        src = self.root / 'r42_temp_shared_ptr_ownership.cc'
        src.write_text(r'''
#include <array>
#include <cstddef>
#include <memory>
#include <optional>
#include <tuple>
#include <utility>
#include <variant>
#include <vector>

struct CastBase {
    std::vector<int> v{42};
    virtual ~CastBase() = default;
};

struct CastDerived : CastBase {};

struct Holder {
    std::shared_ptr<std::vector<int>> sp;
};

struct PairHolder {
    std::shared_ptr<std::vector<int>> a;
    std::shared_ptr<std::vector<int>> b;
};

struct NestedHolder {
    PairHolder inner;
};

struct Resettable {
    std::shared_ptr<std::vector<int>> a;
    void drop();
    int peek() const;
};

struct DropBox {
    explicit DropBox(std::shared_ptr<std::vector<int>>) {}
    ~DropBox() {}
};

void take_shared(std::shared_ptr<std::vector<int>>);
void opaque_lref(std::shared_ptr<std::vector<int>>&);
void opaque_rref(std::shared_ptr<std::vector<int>>&&);
void opaque_cref(const std::shared_ptr<std::vector<int>>&);

int bad_cases(bool cond, std::size_t n) {
    int acc = 0;

#ifdef TEST_AFTER_SEMICOLON_DIRECT_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (std::shared_ptr<std::vector<int>>(p), p.reset());
        acc += *it;
    }
#endif

#ifdef TEST_AFTER_SEMICOLON_TWO_TEMPS_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (std::shared_ptr<std::vector<int>>(p), std::shared_ptr<std::vector<int>>(p), p.reset());
        acc += *it;
    }
#endif

#ifdef TEST_AFTER_SEMICOLON_HOLDER_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (Holder{p}, p.reset());
        acc += *it;
    }
#endif

#ifdef TEST_AFTER_SEMICOLON_LAMBDA_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        ([p] {}, p.reset());
        acc += *it;
    }
#endif

#ifdef TEST_AFTER_SEMICOLON_VECTOR_INIT_LIST_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (std::vector<std::shared_ptr<std::vector<int>>>{p}, p.reset());
        acc += *it;
    }
#endif

#ifdef TEST_CONDITIONAL_TERNARY_TEMP_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = ((cond ? (void)std::shared_ptr<std::vector<int>>(p) : (void)0), (p.reset(), *it));
        acc += v;
    }
#endif

#ifdef TEST_CONDITIONAL_SHORT_CIRCUIT_TEMP_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = ((cond && (std::shared_ptr<std::vector<int>>(p), true)), (p.reset(), *it));
        acc += v;
    }
#endif

#ifdef TEST_DYNAMIC_CAST_TEMP_BAD
    {
        auto p = std::make_shared<CastBase>();
        auto it = p->v.begin();
        int v = (std::dynamic_pointer_cast<CastDerived>(p), (p.reset(), *it));
        acc += v;
    }
#endif

#ifdef TEST_WEAK_LOCK_TEMP_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        std::weak_ptr<std::vector<int>> w = p;
        auto it = p->begin();
        int v = (w.lock(), (p.reset(), *it));
        acc += v;
    }
#endif

#ifdef TEST_CONSUMED_BY_VALUE_TEMP_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = (take_shared(std::shared_ptr<std::vector<int>>(p)), (p.reset(), *it));
        acc += v;
    }
#endif

#ifdef TEST_TEMP_RESET_SELF_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = (std::shared_ptr<std::vector<int>>(std::move(p)).reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_TEMP_OPTIONAL_RESET_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = (std::optional<std::shared_ptr<std::vector<int>>>(std::move(p)).reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_TEMP_VECTOR_MOVE_CLEAR_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> vec;
        vec.push_back(std::move(p));
        int v = (std::vector<std::shared_ptr<std::vector<int>>>(std::move(vec)).clear(), *it);
        acc += v;
    }
#endif

#ifdef TEST_TEMP_VECTOR_FILL_COUNT_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = (std::vector<std::shared_ptr<std::vector<int>>>(n, p), (p.reset(), *it));
        acc += v;
    }
#endif

#ifdef TEST_TEMP_DROP_BOX_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = (DropBox(p), (p.reset(), *it));
        acc += v;
    }
#endif

#ifdef TEST_OPT_ARROW_RESET_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = (std::optional<std::shared_ptr<std::vector<int>>>(p)->reset(), p.reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_OPT_STAR_RESET_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = ((*std::optional<std::shared_ptr<std::vector<int>>>(p)).reset(), p.reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_OPT_VALUE_RESET_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = (std::optional<std::shared_ptr<std::vector<int>>>(p).value().reset(), p.reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_ARRAY_SUBSCRIPT_RESET_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = (std::array<std::shared_ptr<std::vector<int>>, 1>{p}[0].reset(), p.reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_ARRAY_FRONT_ASSIGN_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = ((std::array<std::shared_ptr<std::vector<int>>, 1>{p}.front() = nullptr), p.reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_NESTED_HOLDER_RESET_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = (NestedHolder{PairHolder{p, nullptr}}.inner.a.reset(), p.reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_OPT_SWAP_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::optional<std::shared_ptr<std::vector<int>>> empty_opt;
        int v = (std::optional<std::shared_ptr<std::vector<int>>>(p).swap(empty_opt),
                 empty_opt.reset(), p.reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_VEC_SWAP_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> v;
        v.push_back(p);
        std::vector<std::shared_ptr<std::vector<int>>> empty_vec;
        int res = (std::vector<std::shared_ptr<std::vector<int>>>(std::move(v)).swap(empty_vec),
                   empty_vec.clear(), p.reset(), *it);
        acc += res;
    }
#endif

#ifdef TEST_HOLDER_FIELD_SWAP_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::shared_ptr<std::vector<int>> empty;
        int v = (Holder{p}.sp.swap(empty), empty.reset(), p.reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_STD_SWAP_ARRAY_ELEM_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::shared_ptr<std::vector<int>> empty;
        int v = (std::swap(empty, std::array<std::shared_ptr<std::vector<int>>, 1>{p}[0]),
                 empty.reset(), p.reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_STD_EXCHANGE_ARRAY_ELEM_RESET_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = (std::exchange(std::array<std::shared_ptr<std::vector<int>>, 1>{p}[0], nullptr).reset(),
                 p.reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_OPT_ASSIGN_NULLOPT_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = ((std::optional<std::shared_ptr<std::vector<int>>>(p) = std::nullopt), p.reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_VARIANT_ASSIGN_INT_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = ((std::variant<int, std::shared_ptr<std::vector<int>>>(p) = 0), p.reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_PAIR_ASSIGN_EMPTY_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = ((std::pair<std::shared_ptr<std::vector<int>>, int>(p, 0) = {}), p.reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_RESETTABLE_ASSIGN_EMPTY_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = ((Resettable{p} = {}), p.reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_RESETTABLE_DROP_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = (Resettable{p}.drop(), p.reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_MUTABLE_LAMBDA_CALL_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = ([p]() mutable { p.reset(); }(), p.reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_OPAQUE_LREF_ARRAY_ELEM_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = (opaque_lref(std::array<std::shared_ptr<std::vector<int>>, 1>{p}[0]), p.reset(), *it);
        acc += v;
    }
#endif

#ifdef TEST_OPAQUE_RREF_OPT_DEREF_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        int v = (opaque_rref(*std::optional<std::shared_ptr<std::vector<int>>>(p)), p.reset(), *it);
        acc += v;
    }
#endif

    (void)cond;
    (void)n;
    return acc;
}

int ok_cases(bool cond, std::shared_ptr<std::vector<int>> param_p) {
    int acc = 0;

    // Exact Codex P2 repro: live temporary shared_ptr keeps vector alive across p.reset().
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = p1->begin();
    int v1 = (std::shared_ptr<std::vector<int>>(p1), (p1.reset(), *it1));
    acc += v1;

    // Parameter shared_ptr kept alive by temporary copy.
    auto it2 = param_p->begin();
    int v2 = (std::shared_ptr<std::vector<int>>(param_p), (param_p.reset(), *it2));
    acc += v2;

    // Two live temporaries.
    auto p3 = std::make_shared<std::vector<int>>(1, 42);
    auto it3 = p3->begin();
    int v3 = (std::shared_ptr<std::vector<int>>(p3), std::shared_ptr<std::vector<int>>(p3),
              (p3.reset(), *it3));
    acc += v3;

    // Composite temporaries: aggregate, std::pair, std::tuple, std::array, lambda,
    // std::optional, std::vector initializer_list, and std::exchange.
    auto p4 = std::make_shared<std::vector<int>>(1, 42);
    auto it4 = p4->begin();
    int v4 = ((void)Holder{p4}, (p4.reset(), *it4));
    acc += v4;

    auto p5 = std::make_shared<std::vector<int>>(1, 42);
    auto it5 = p5->begin();
    int v5 = (std::pair{p5, 0}, (p5.reset(), *it5));
    acc += v5;

    auto p6 = std::make_shared<std::vector<int>>(1, 42);
    auto it6 = p6->begin();
    int v6 = (std::tuple{p6, 0}, (p6.reset(), *it6));
    acc += v6;

    auto p7 = std::make_shared<std::vector<int>>(1, 42);
    auto it7 = p7->begin();
    int v7 = ((void)std::array<std::shared_ptr<std::vector<int>>, 1>{p7}, (p7.reset(), *it7));
    acc += v7;

    auto p8 = std::make_shared<std::vector<int>>(1, 42);
    auto it8 = p8->begin();
    int v8 = ((void)[p8] {}, (p8.reset(), *it8));
    acc += v8;

    auto p9 = std::make_shared<std::vector<int>>(1, 42);
    auto it9 = p9->begin();
    int v9 = (std::optional<std::shared_ptr<std::vector<int>>>(p9), (p9.reset(), *it9));
    acc += v9;

    auto p10 = std::make_shared<std::vector<int>>(1, 42);
    auto it10 = p10->begin();
    int v10 = (std::vector<std::shared_ptr<std::vector<int>>>{p10}, (p10.reset(), *it10));
    acc += v10;

    auto p11 = std::make_shared<std::vector<int>>(1, 42);
    auto it11 = p11->begin();
    int v11 = ((void)std::exchange(p11, nullptr), *it11);
    acc += v11;

    auto p12 = std::make_shared<std::vector<int>>(1, 42);
    auto it12 = p12->begin();
    int v12 = cond ? (std::shared_ptr<std::vector<int>>(p12), (p12.reset(), *it12)) : 0;
    acc += v12;

    auto p13 = std::make_shared<std::vector<int>>(1, 42);
    auto it13 = p13->begin();
    int v13 = (PairHolder{p13, p13}.a.reset(), (p13.reset(), *it13));
    acc += v13;

    // std::initializer_list backing array holds a shared_ptr copy until the semicolon,
    // so clearing the temporary vector still keeps the pointee alive until full-expr end.
    auto p14 = std::make_shared<std::vector<int>>(1, 42);
    auto it14 = p14->begin();
    int v14 = (std::vector<std::shared_ptr<std::vector<int>>>{std::move(p14)}.clear(), *it14);
    acc += v14;

    // Const accessors, const-ref observer, and swapping sole owner into live optional stay clean.
    auto p15 = std::make_shared<std::vector<int>>(1, 42);
    auto it15 = p15->begin();
    int v15 = ((void)Resettable{p15}.peek(), (p15.reset(), *it15));
    acc += v15;

    auto p16 = std::make_shared<std::vector<int>>(1, 42);
    auto it16 = p16->begin();
    int v16 = (opaque_cref(std::array<std::shared_ptr<std::vector<int>>, 1>{p16}[0]),
               (p16.reset(), *it16));
    acc += v16;

    auto p17 = std::make_shared<std::vector<int>>(1, 42);
    auto it17 = p17->begin();
    std::optional<std::shared_ptr<std::vector<int>>> dst_opt17;
    std::optional<std::shared_ptr<std::vector<int>>>(std::move(p17)).swap(dst_opt17);
    acc += *it17;

    auto p18 = std::make_shared<std::vector<int>>(1, 42);
    auto it18 = p18->begin();
    int v18 = ((void)std::optional<std::shared_ptr<std::vector<int>>>(p18).has_value(),
               (p18.reset(), *it18));
    acc += v18;

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <memory>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        cases = [
            '-DTEST_AFTER_SEMICOLON_DIRECT_BAD',
            '-DTEST_AFTER_SEMICOLON_TWO_TEMPS_BAD',
            '-DTEST_AFTER_SEMICOLON_HOLDER_BAD',
            '-DTEST_AFTER_SEMICOLON_LAMBDA_BAD',
            '-DTEST_AFTER_SEMICOLON_VECTOR_INIT_LIST_BAD',
            '-DTEST_CONDITIONAL_TERNARY_TEMP_BAD',
            '-DTEST_CONDITIONAL_SHORT_CIRCUIT_TEMP_BAD',
            '-DTEST_DYNAMIC_CAST_TEMP_BAD',
            '-DTEST_WEAK_LOCK_TEMP_BAD',
            '-DTEST_CONSUMED_BY_VALUE_TEMP_BAD',
            '-DTEST_TEMP_RESET_SELF_BAD',
            '-DTEST_TEMP_OPTIONAL_RESET_BAD',
            '-DTEST_TEMP_VECTOR_MOVE_CLEAR_BAD',
            '-DTEST_TEMP_VECTOR_FILL_COUNT_BAD',
            '-DTEST_TEMP_DROP_BOX_BAD',
            '-DTEST_OPT_ARROW_RESET_BAD',
            '-DTEST_OPT_STAR_RESET_BAD',
            '-DTEST_OPT_VALUE_RESET_BAD',
            '-DTEST_ARRAY_SUBSCRIPT_RESET_BAD',
            '-DTEST_ARRAY_FRONT_ASSIGN_BAD',
            '-DTEST_NESTED_HOLDER_RESET_BAD',
            '-DTEST_OPT_SWAP_BAD',
            '-DTEST_VEC_SWAP_BAD',
            '-DTEST_HOLDER_FIELD_SWAP_BAD',
            '-DTEST_STD_SWAP_ARRAY_ELEM_BAD',
            '-DTEST_STD_EXCHANGE_ARRAY_ELEM_RESET_BAD',
            '-DTEST_OPT_ASSIGN_NULLOPT_BAD',
            '-DTEST_VARIANT_ASSIGN_INT_BAD',
            '-DTEST_PAIR_ASSIGN_EMPTY_BAD',
            '-DTEST_RESETTABLE_ASSIGN_EMPTY_BAD',
            '-DTEST_RESETTABLE_DROP_BAD',
            '-DTEST_MUTABLE_LAMBDA_CALL_BAD',
            '-DTEST_OPAQUE_LREF_ARRAY_ELEM_BAD',
            '-DTEST_OPAQUE_RREF_OPT_DEREF_BAD',
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
    def test_round43_named_callable_and_wrapper_mutation_real_stl(self):
        src = self.root / 'r43_named_callable_mutation_real_stl.cc'
        src.write_text(r'''
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

struct Resettable {
    std::shared_ptr<std::vector<int>> sp;
    void drop() { sp.reset(); }
    int peek() const { return sp ? static_cast<int>(sp->size()) : 0; }
};

void opaque_drop_ref(Resettable&);
void opaque_drop_ptr(Resettable*);
void opaque_peek_cref(const Resettable&);
void opaque_peek_cptr(const Resettable*);

struct MutFunctor {
    std::shared_ptr<std::vector<int>> sp;
    void operator()() { sp.reset(); }
};

struct ConstFunctor {
    std::shared_ptr<std::vector<int>> sp;
    int operator()() const { return sp ? static_cast<int>(sp->size()) : 0; }
};

struct ExplicitThisBox {
    std::shared_ptr<std::vector<int>> sp;
    void drop_this(this ExplicitThisBox& self) { self.sp.reset(); }
    int peek_this(this const ExplicitThisBox& self) {
        return self.sp ? static_cast<int>(self.sp->size()) : 0;
    }
};

#ifdef TEST_MUTABLE_LAMBDA_CALL_BAD
int bad_mutable_lambda_call() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = [p]() mutable { p.reset(); };
    p.reset();
    keep();
    return *it;
}
#endif

#ifdef TEST_MUTABLE_LAMBDA_BEFORE_RESET_BAD
int bad_mutable_lambda_before_reset() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = [p]() mutable { p.reset(); };
    keep();
    p.reset();
    return *it;
}
#endif

#ifdef TEST_MUTABLE_LAMBDA_OPERATOR_CALL_BAD
int bad_mutable_lambda_operator_call() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = [p]() mutable { p.reset(); };
    p.reset();
    keep.operator()();
    return *it;
}
#endif

#ifdef TEST_MUTABLE_LAMBDA_STD_INVOKE_BAD
int bad_mutable_lambda_std_invoke() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = [p]() mutable { p.reset(); };
    p.reset();
    std::invoke(keep);
    return *it;
}
#endif

#ifdef TEST_MUTABLE_LAMBDA_STD_INVOKE_R_BAD
int bad_mutable_lambda_std_invoke_r() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = [p]() mutable { p.reset(); };
    p.reset();
    std::invoke_r<void>(keep);
    return *it;
}
#endif

#ifdef TEST_MUTABLE_LAMBDA_STD_REF_BAD
int bad_mutable_lambda_std_ref() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = [p]() mutable { p.reset(); };
    p.reset();
    std::ref(keep)();
    return *it;
}
#endif

#ifdef TEST_MUTABLE_LAMBDA_STD_APPLY_BAD
int bad_mutable_lambda_std_apply() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = [p]() mutable { p.reset(); };
    p.reset();
    std::apply(keep, std::tuple<>{});
    return *it;
}
#endif

#ifdef TEST_GENERIC_MUTABLE_LAMBDA_STD_FUNCTION_BAD
int bad_generic_mutable_lambda_std_function() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::function<void(int)> fn = [p](auto x) mutable {
        (void)x;
        p.reset();
    };
    p.reset();
    fn(1);
    return *it;
}
#endif

#ifdef TEST_MOVE_ONLY_FUNCTION_MUTABLE_BAD
#if defined(__cpp_lib_move_only_function)
int bad_move_only_function_mutable() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::move_only_function<void()> fn = [p]() mutable { p.reset(); };
    p.reset();
    fn();
    return *it;
}
#endif
#endif

#ifdef TEST_DEDUCING_THIS_MUT_LAMBDA_BAD
int bad_deducing_this_mut_lambda() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = [p](this auto& self) {
        (void)self;
        p.reset();
    };
    p.reset();
    keep();
    return *it;
}
#endif

#ifdef TEST_DEDUCING_THIS_EXPLICIT_OP_CALL_BAD
int bad_deducing_this_explicit_op_call() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = [p](this auto&& self) {
        (void)self;
        p.reset();
    };
    p.reset();
    keep.operator()();
    return *it;
}
#endif

#ifdef TEST_DEDUCING_THIS_BY_VAL_MOVE_BAD
int bad_deducing_this_by_val_move() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = [p](this auto self) {
        (void)self;
        p.reset();
    };
    p.reset();
    std::move(keep)();
    return *it;
}
#endif

#ifdef TEST_STD_FUNCTION_MUTABLE_LAMBDA_BAD
int bad_std_function_mutable_lambda() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::function<void()> fn = [p]() mutable { p.reset(); };
    p.reset();
    fn();
    return *it;
}
#endif

#ifdef TEST_STD_FUNCTION_ASSIGN_MUTABLE_BAD
int bad_std_function_assign_mutable() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::function<void()> fn;
    fn = [p]() mutable { p.reset(); };
    p.reset();
    std::invoke(fn);
    return *it;
}
#endif

#ifdef TEST_STD_FUNCTION_MUT_FUNCTOR_BAD
int bad_std_function_mut_functor() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::function<void()> fn = MutFunctor{p};
    p.reset();
    fn();
    return *it;
}
#endif

#ifdef TEST_STD_FUNCTION_IN_VECTOR_BAD
int bad_std_function_in_vector() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::function<void()>> cbs;
    cbs.push_back([p]() mutable { p.reset(); });
    p.reset();
    cbs[0]();
    return *it;
}
#endif

#ifdef TEST_CONST_LAMBDA_WRAPPING_MUT_STD_FUNCTION_BAD
int bad_const_lambda_wrapping_mut_std_function() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::function<void()> inner = [p]() mutable { p.reset(); };
    auto outer = [inner = std::move(inner)] { inner(); };
    p.reset();
    outer();
    return *it;
}
#endif

#ifdef TEST_NAMED_RESETTABLE_DROP_BAD
int bad_named_resettable_drop() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    Resettable r{p};
    p.reset();
    r.drop();
    return *it;
}
#endif

#ifdef TEST_NAMED_RESETTABLE_PMF_INVOKE_BAD
int bad_named_resettable_pmf_invoke() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    Resettable r{p};
    p.reset();
    std::invoke(&Resettable::drop, r);
    return *it;
}
#endif

#ifdef TEST_NAMED_EXPLICIT_THIS_DROP_BAD
int bad_named_explicit_this_drop() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    ExplicitThisBox box{p};
    p.reset();
    box.drop_this();
    return *it;
}
#endif

#ifdef TEST_NAMED_MUT_FUNCTOR_BAD
int bad_named_mut_functor() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    MutFunctor f{p};
    p.reset();
    f();
    return *it;
}
#endif

#ifdef TEST_OPTIONAL_MUTABLE_LAMBDA_BAD
int bad_optional_mutable_lambda() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = [p]() mutable { p.reset(); };
    std::optional<decltype(keep)> opt(std::move(keep));
    p.reset();
    (*opt)();
    return *it;
}
#endif

#ifdef TEST_MAP_INSERT_OR_ASSIGN_OVERWRITE_BAD
int bad_map_insert_or_assign_overwrite() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::map<int, std::shared_ptr<std::vector<int>>> m;
    m.emplace(0, p);
    p.reset();
    m.insert_or_assign(0, nullptr);
    return *it;
}
#endif

#ifdef TEST_OPTIONAL_STD_FUNCTION_CTOR_BAD
int bad_optional_std_function_ctor() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::optional<std::function<void()>> ofn([p]() mutable { p.reset(); });
    p.reset();
    (*ofn)();
    return *it;
}
#endif

#ifdef TEST_OPTIONAL_STD_FUNCTION_EMPLACE_BAD
int bad_optional_std_function_emplace() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::optional<std::function<void()>> ofn;
    ofn.emplace([p]() mutable { p.reset(); });
    p.reset();
    (*ofn)();
    return *it;
}
#endif

#ifdef TEST_VECTOR_STD_FUNCTION_EMPLACE_BACK_BAD
int bad_vector_std_function_emplace_back() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::function<void()>> v;
    v.emplace_back([p]() mutable { p.reset(); });
    p.reset();
    v[0]();
    return *it;
}
#endif

#ifdef TEST_INVOKE_REF_LAMBDA_ARG_BAD
int bad_invoke_ref_lambda_arg() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = [p]() mutable { p.reset(); };
    auto invoke_ref = [](auto& f) { f(); };
    p.reset();
    invoke_ref(keep);
    return *it;
}
#endif

#ifdef TEST_STD_FUNCTION_STD_REF_BAD
int bad_std_function_std_ref() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = [p]() mutable { p.reset(); };
    std::function<void()> fn = std::ref(keep);
    p.reset();
    fn();
    return *it;
}
#endif

#ifdef TEST_LOCAL_REF_WRAPPER_CALL_BAD
int bad_local_ref_wrapper_call() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = [p]() mutable { p.reset(); };
    auto rw = std::ref(keep);
    p.reset();
    rw();
    return *it;
}
#endif

#ifdef TEST_OPAQUE_DROP_REF_BAD
int bad_opaque_drop_ref() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    Resettable r{p};
    p.reset();
    opaque_drop_ref(r);
    return *it;
}
#endif

#ifdef TEST_OPAQUE_DROP_PTR_BAD
int bad_opaque_drop_ptr() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    Resettable r{p};
    p.reset();
    opaque_drop_ptr(&r);
    return *it;
}
#endif

int ok_named_callable_and_wrapper_safe() {
    int acc = 0;

    // Named const lambda invoked directly, via operator(), std::invoke, std::invoke_r, std::cref.
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = p1->begin();
    auto keep1 = [p1] { return p1->size(); };
    p1.reset();
    (void)keep1();
    (void)keep1.operator()();
    (void)std::invoke(keep1);
    (void)std::invoke_r<std::size_t>(keep1);
    (void)std::cref(keep1)();
    acc += *it1;

    // Uninvoked named mutable lambda.
    auto p2 = std::make_shared<std::vector<int>>(1, 42);
    auto it2 = p2->begin();
    auto keep2 = [p2]() mutable { p2.reset(); };
    p2.reset();
    acc += *it2;
    (void)keep2;

    // Invoked named mutable lambda while another live shared_ptr q3 owns the pointee.
    auto p3 = std::make_shared<std::vector<int>>(1, 42);
    auto q3 = p3;
    auto it3 = p3->begin();
    auto keep3 = [p3]() mutable { p3.reset(); };
    p3.reset();
    keep3();
    acc += *it3;
    (void)q3;

    // Named struct with const method (direct, std::invoke, PMF).
    auto p4 = std::make_shared<std::vector<int>>(1, 42);
    auto it4 = p4->begin();
    Resettable r4{p4};
    p4.reset();
    (void)r4.peek();
    (void)std::invoke(&Resettable::peek, r4);
    (void)(r4.*(&Resettable::peek))();
    acc += *it4;

    // Named std::function wrapping a const lambda or const functor.
    auto p5 = std::make_shared<std::vector<int>>(1, 42);
    auto it5 = p5->begin();
    std::function<std::size_t()> fn5 = [p5] { return p5->size(); };
    p5.reset();
    (void)fn5();
    (void)std::invoke(fn5);
    acc += *it5;

    auto p6 = std::make_shared<std::vector<int>>(1, 42);
    auto it6 = p6->begin();
    std::function<int()> fn6 = ConstFunctor{p6};
    p6.reset();
    (void)fn6();
    acc += *it6;

    // Uninvoked std::function wrapping a mutable lambda.
    auto p7 = std::make_shared<std::vector<int>>(1, 42);
    auto it7 = p7->begin();
    std::function<void()> fn7 = [p7]() mutable { p7.reset(); };
    p7.reset();
    acc += *it7;
    (void)fn7;

    // C++23 deducing-this const lambda, by-value self on lvalue, and explicit-this const method.
    auto p8 = std::make_shared<std::vector<int>>(1, 42);
    auto it8 = p8->begin();
    auto keep8 = [p8](this const auto& self) {
        (void)self;
        return p8->size();
    };
    p8.reset();
    (void)keep8();
    (void)std::invoke(keep8);
    acc += *it8;

    auto p9 = std::make_shared<std::vector<int>>(1, 42);
    auto it9 = p9->begin();
    auto keep9 = [p9](this auto self) {
        (void)self;
        p9.reset();
    };
    p9.reset();
    keep9();
    std::invoke(keep9);
    acc += *it9;

    auto p10 = std::make_shared<std::vector<int>>(1, 42);
    auto it10 = p10->begin();
    ExplicitThisBox box10{p10};
    p10.reset();
    (void)box10.peek_this();
    acc += *it10;

    // Two copies of a mutable lambda: invoking only the first keeps the second owning p11.
    auto p11 = std::make_shared<std::vector<int>>(1, 42);
    auto it11 = p11->begin();
    auto k11a = [p11]() mutable { p11.reset(); };
    auto k11b = k11a;
    p11.reset();
    k11a();
    acc += *it11;
    (void)k11b;

    // std::apply with const lambda and generic const lambda in std::function.
    auto p12 = std::make_shared<std::vector<int>>(1, 42);
    auto it12 = p12->begin();
    auto keep12 = [p12] { return p12->size(); };
    p12.reset();
    (void)std::apply(keep12, std::tuple<>{});
    acc += *it12;

    auto p13 = std::make_shared<std::vector<int>>(1, 42);
    auto it13 = p13->begin();
    std::function<std::size_t(int)> fn13 = [p13](auto x) {
        (void)x;
        return p13->size();
    };
    p13.reset();
    (void)fn13(1);
    acc += *it13;

#if defined(__cpp_lib_move_only_function)
    auto p14 = std::make_shared<std::vector<int>>(1, 42);
    auto it14 = p14->begin();
    std::move_only_function<std::size_t()> mfn14 = [p14] { return p14->size(); };
    p14.reset();
    (void)mfn14();
    acc += *it14;
#endif

    // Different key insert_or_assign preserves existing key's shared_ptr.
    auto p15 = std::make_shared<std::vector<int>>(1, 42);
    auto it15 = p15->begin();
    std::unordered_map<int, std::shared_ptr<std::vector<int>>> m15;
    m15.try_emplace(1, p15);
    p15.reset();
    m15.insert_or_assign(2, nullptr);
    acc += *it15;

    // In-place const lambdas inside optional<function> and vector<function>.
    auto p16 = std::make_shared<std::vector<int>>(1, 42);
    auto it16 = p16->begin();
    std::optional<std::function<std::size_t()>> ofn16([p16] { return p16->size(); });
    p16.reset();
    (void)(*ofn16)();
    acc += *it16;

    auto p17 = std::make_shared<std::vector<int>>(1, 42);
    auto it17 = p17->begin();
    std::vector<std::function<std::size_t()>> vfn17;
    vfn17.emplace_back([p17] { return p17->size(); });
    p17.reset();
    (void)vfn17[0]();
    acc += *it17;

    // std::ref into std::function (uninvoked mutable, or invoked const) + const observers.
    auto p18 = std::make_shared<std::vector<int>>(1, 42);
    auto it18 = p18->begin();
    auto keep18 = [p18]() mutable { p18.reset(); };
    std::function<void()> fn18 = std::ref(keep18);
    p18.reset();
    acc += *it18;
    (void)fn18;

    auto p19 = std::make_shared<std::vector<int>>(1, 42);
    auto it19 = p19->begin();
    auto keep19 = [p19] { return p19->size(); };
    std::function<std::size_t()> fn19 = std::ref(keep19);
    p19.reset();
    (void)fn19();
    acc += *it19;

    auto p20 = std::make_shared<std::vector<int>>(1, 42);
    auto it20 = p20->begin();
    Resettable r20{p20};
    p20.reset();
    opaque_peek_cref(r20);
    opaque_peek_cptr(&r20);
    std::invoke(opaque_peek_cref, r20);
    acc += *it20;

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <functional>\n#include <memory>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        cases = [
            '-DTEST_MUTABLE_LAMBDA_CALL_BAD',
            '-DTEST_MUTABLE_LAMBDA_BEFORE_RESET_BAD',
            '-DTEST_MUTABLE_LAMBDA_OPERATOR_CALL_BAD',
            '-DTEST_MUTABLE_LAMBDA_STD_INVOKE_BAD',
            '-DTEST_MUTABLE_LAMBDA_STD_INVOKE_R_BAD',
            '-DTEST_MUTABLE_LAMBDA_STD_REF_BAD',
            '-DTEST_MUTABLE_LAMBDA_STD_APPLY_BAD',
            '-DTEST_GENERIC_MUTABLE_LAMBDA_STD_FUNCTION_BAD',
            '-DTEST_DEDUCING_THIS_MUT_LAMBDA_BAD',
            '-DTEST_DEDUCING_THIS_EXPLICIT_OP_CALL_BAD',
            '-DTEST_DEDUCING_THIS_BY_VAL_MOVE_BAD',
            '-DTEST_STD_FUNCTION_MUTABLE_LAMBDA_BAD',
            '-DTEST_STD_FUNCTION_ASSIGN_MUTABLE_BAD',
            '-DTEST_STD_FUNCTION_MUT_FUNCTOR_BAD',
            '-DTEST_STD_FUNCTION_IN_VECTOR_BAD',
            '-DTEST_CONST_LAMBDA_WRAPPING_MUT_STD_FUNCTION_BAD',
            '-DTEST_NAMED_RESETTABLE_DROP_BAD',
            '-DTEST_NAMED_RESETTABLE_PMF_INVOKE_BAD',
            '-DTEST_NAMED_EXPLICIT_THIS_DROP_BAD',
            '-DTEST_NAMED_MUT_FUNCTOR_BAD',
            '-DTEST_OPTIONAL_MUTABLE_LAMBDA_BAD',
            '-DTEST_MAP_INSERT_OR_ASSIGN_OVERWRITE_BAD',
            '-DTEST_OPTIONAL_STD_FUNCTION_CTOR_BAD',
            '-DTEST_OPTIONAL_STD_FUNCTION_EMPLACE_BAD',
            '-DTEST_VECTOR_STD_FUNCTION_EMPLACE_BACK_BAD',
            '-DTEST_INVOKE_REF_LAMBDA_ARG_BAD',
            '-DTEST_STD_FUNCTION_STD_REF_BAD',
            '-DTEST_LOCAL_REF_WRAPPER_CALL_BAD',
            '-DTEST_OPAQUE_DROP_REF_BAD',
            '-DTEST_OPAQUE_DROP_PTR_BAD',
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            mof_probe = subprocess.run(
                ['clang++', '-std=c++23', *stdlib_flags, '-fsyntax-only', '-x', 'c++', '-'],
                input='#include <functional>\nstd::move_only_function<void()> f;\n',
                text=True,
                capture_output=True,
            )
            stdlib_cases = list(cases)
            if mof_probe.returncode == 0:
                stdlib_cases.append('-DTEST_MOVE_ONLY_FUNCTION_MUTABLE_BAD')
            for define in stdlib_cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
    def test_round44_partial_destruction_and_shared_from_this_real_stl(self):
        src = self.root / 'r44_partial_destr_and_esft.cc'
        src.write_text(r'''
#include <deque>
#include <list>
#include <map>
#include <memory>
#include <unordered_map>
#include <vector>

struct SpBox {
    std::shared_ptr<std::vector<int>> sp;
};

struct Item : std::enable_shared_from_this<Item> {
    std::vector<int> values{42};
};

struct DerivedItem : Item {};

struct ItemWithSp : std::enable_shared_from_this<ItemWithSp> {
    std::shared_ptr<std::vector<int>> sp;
};

struct WrapperItem {
    Item item;
};

int bad_cases(int runtime_k) {
    int acc = 0;

#ifdef TEST_VECTOR_EXACT_POP_BACK_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        owners[0] = p;
        owners.pop_back();
        auto it = p->begin();
        p.reset();
        acc += *it;
    }
#endif

#ifdef TEST_VECTOR_EXACT_IT_BEFORE_POP_BACK_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        owners[0] = p;
        auto it = owners[0]->begin();
        owners.pop_back();
        p.reset();
        acc += *it;
    }
#endif

#ifdef TEST_VECTOR_NESTED_SUBOBJ_POP_BACK_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        std::vector<SpBox> owners(1);
        owners[0].sp = p;
        owners.pop_back();
        auto it = p->begin();
        p.reset();
        acc += *it;
    }
#endif

#ifdef TEST_VECTOR_EXACT_ERASE_IT_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        owners[0] = p;
        owners.erase(owners.begin());
        auto it = p->begin();
        p.reset();
        acc += *it;
    }
#endif

#ifdef TEST_VECTOR_EXACT_RESIZE_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        owners[0] = p;
        owners.resize(1);
        auto it = p->begin();
        p.reset();
        acc += *it;
    }
#endif

#ifdef TEST_STD_ERASE_EXACT_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        owners[0] = p;
        std::erase(owners, p);
        auto it = p->begin();
        p.reset();
        acc += *it;
    }
#endif

#ifdef TEST_STD_ERASE_IF_EXACT_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        owners[0] = p;
        std::erase_if(owners, [](const auto&) { return true; });
        auto it = p->begin();
        p.reset();
        acc += *it;
    }
#endif

#ifdef TEST_DEQUE_EXACT_POP_FRONT_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        std::deque<std::shared_ptr<std::vector<int>>> dq(1);
        dq[0] = p;
        dq.pop_front();
        auto it = p->begin();
        p.reset();
        acc += *it;
    }
#endif

#ifdef TEST_MAP_EXACT_ERASE_KEY_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        std::map<int, std::shared_ptr<std::vector<int>>> m;
        m[0] = p;
        m.erase(0);
        auto it = p->begin();
        p.reset();
        acc += *it;
    }
#endif

#ifdef TEST_MAP_RUNTIME_ERASE_KEY_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        std::map<int, std::shared_ptr<std::vector<int>>> m;
        m[0] = p;
        m.erase(runtime_k);
        auto it = p->begin();
        p.reset();
        acc += *it;
    }
#endif

#ifdef TEST_MAP_EXTRACT_KEY_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        std::map<int, std::shared_ptr<std::vector<int>>> m;
        m[0] = p;
        (void)m.extract(0);
        auto it = p->begin();
        p.reset();
        acc += *it;
    }
#endif

#ifdef TEST_UNORDERED_MAP_ERASE_KEY_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        std::unordered_map<int, std::shared_ptr<std::vector<int>>> um;
        um[0] = p;
        um.erase(0);
        auto it = p->begin();
        p.reset();
        acc += *it;
    }
#endif

#ifdef TEST_LIST_POP_FRONT_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        std::list<std::shared_ptr<std::vector<int>>> lst;
        lst.push_back(p);
        lst.pop_front();
        auto it = p->begin();
        p.reset();
        acc += *it;
    }
#endif

#ifdef TEST_MAP_MERGE_CLEAR_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        std::map<int, std::shared_ptr<std::vector<int>>> m1, m2;
        m2[0] = p;
        m1.merge(m2);
        m1.clear();
        auto it = p->begin();
        p.reset();
        acc += *it;
    }
#endif

#ifdef TEST_LIST_PARTIAL_SPLICE_CLEAR_BAD
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        std::list<std::shared_ptr<std::vector<int>>> l1, l2;
        l2.push_back(p);
        l1.splice(l1.end(), l2, l2.begin());
        l1.clear();
        auto it = p->begin();
        p.reset();
        acc += *it;
    }
#endif

#ifdef TEST_ESFT_A_CLEAR_B_IT_BAD
    {
        auto a = std::make_shared<Item>();
        auto b = a->shared_from_this();
        auto it = b->values.begin();
        a->values.clear();
        acc += *it;
    }
#endif

#ifdef TEST_ESFT_B_CLEAR_A_IT_BAD
    {
        auto a = std::make_shared<Item>();
        auto b = a->shared_from_this();
        auto it = a->values.begin();
        b->values.clear();
        acc += *it;
    }
#endif

#ifdef TEST_ESFT_BOTH_RESET_BAD
    {
        auto a = std::make_shared<Item>();
        auto b = a->shared_from_this();
        auto it = a->values.begin();
        a.reset();
        b.reset();
        acc += *it;
    }
#endif

#ifdef TEST_ESFT_DEREF_RECEIVER_BAD
    {
        auto a = std::make_shared<Item>();
        auto b = (*a).shared_from_this();
        auto it = b->values.begin();
        a->values.clear();
        acc += *it;
    }
#endif

#ifdef TEST_ESFT_GET_RECEIVER_BAD
    {
        auto a = std::make_shared<Item>();
        auto b = a.get()->shared_from_this();
        auto it = b->values.begin();
        a->values.clear();
        acc += *it;
    }
#endif

#ifdef TEST_ESFT_RAW_PTR_ALIAS_BAD
    {
        auto a = std::make_shared<Item>();
        Item* raw = a.get();
        auto b = raw->shared_from_this();
        auto it = b->values.begin();
        a->values.clear();
        acc += *it;
    }
#endif

#ifdef TEST_ESFT_REF_ALIAS_BAD
    {
        auto a = std::make_shared<Item>();
        Item& ref = *a;
        auto b = ref.shared_from_this();
        auto it = b->values.begin();
        a->values.clear();
        acc += *it;
    }
#endif

#ifdef TEST_ESFT_CONST_OVERLOAD_BAD
    {
        auto a = std::make_shared<Item>();
        const Item& cref = *a;
        auto b = cref.shared_from_this();
        auto it = b->values.begin();
        a->values.clear();
        acc += *it;
    }
#endif

#ifdef TEST_ESFT_WEAK_FROM_THIS_LOCK_BAD
    {
        auto a = std::make_shared<Item>();
        auto w = a->weak_from_this();
        auto b = w.lock();
        auto it = b->values.begin();
        a->values.clear();
        acc += *it;
    }
#endif

#ifdef TEST_ESFT_WEAK_FROM_THIS_CHAINED_LOCK_BAD
    {
        auto a = std::make_shared<Item>();
        auto b = a->weak_from_this().lock();
        auto it = b->values.begin();
        a->values.clear();
        acc += *it;
    }
#endif

#ifdef TEST_ESFT_WEAK_FROM_THIS_NO_OWN_BAD
    {
        auto a = std::make_shared<Item>();
        auto w = a->weak_from_this();
        auto it = a->values.begin();
        a.reset();
        acc += *it;
        (void)w;
    }
#endif

#ifdef TEST_ESFT_DERIVED_ITEM_BAD
    {
        auto a = std::make_shared<DerivedItem>();
        auto b = a->shared_from_this();
        auto it = b->values.begin();
        a->values.clear();
        acc += *it;
    }
#endif

#ifdef TEST_ESFT_ALIASING_OWNER_RESET_BAD
    {
        auto owner = std::make_shared<std::vector<int>>(1, 7);
        auto real_item = std::make_shared<Item>();
        std::shared_ptr<Item> alias(owner, real_item.get());
        auto b = alias->shared_from_this();
        auto it = owner->begin();
        alias.reset();
        owner.reset();
        acc += *it;
        (void)b;
    }
#endif

#ifdef TEST_ESFT_ALIASING_REAL_CLEAR_BAD
    {
        auto owner = std::make_shared<std::vector<int>>(1, 7);
        auto real_item = std::make_shared<Item>();
        std::shared_ptr<Item> alias(owner, real_item.get());
        auto b = alias->shared_from_this();
        auto it = b->values.begin();
        real_item->values.clear();
        acc += *it;
    }
#endif

    return acc;
}

int ok_cases(std::map<int, std::shared_ptr<std::vector<int>>>& param_map) {
    int acc = 0;

    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    std::map<int, std::shared_ptr<std::vector<int>>> m1;
    m1[0] = p1;
    m1.erase(1);
    auto it1 = p1->begin();
    p1.reset();
    acc += *it1;

    auto p2 = std::make_shared<std::vector<int>>(1, 42);
    std::unordered_map<int, std::shared_ptr<std::vector<int>>> um2;
    um2[0] = p2;
    um2.erase(1);
    auto it2 = p2->begin();
    p2.reset();
    acc += *it2;

    auto p3 = std::make_shared<std::vector<int>>(1, 42);
    std::map<int, std::shared_ptr<std::vector<int>>> m3;
    m3[0] = p3;
    m3[1] = p3;
    m3.erase(0);
    auto it3 = p3->begin();
    p3.reset();
    acc += *it3;

    auto itp = param_map[0]->begin();
    param_map.erase(1);
    acc += *itp;

    auto a1 = std::make_shared<Item>();
    auto b1 = a1->shared_from_this();
    auto ia1 = a1->values.begin();
    a1.reset();
    acc += *ia1;
    (void)b1;

    auto a2 = std::make_shared<Item>();
    Item* raw2 = a2.get();
    auto b2 = raw2->shared_from_this();
    auto ia2 = a2->values.begin();
    a2.reset();
    acc += *ia2;
    (void)b2;

    auto a3 = std::make_shared<Item>();
    Item& ref3 = *a3;
    auto b3 = ref3.shared_from_this();
    auto ia3 = a3->values.begin();
    a3.reset();
    acc += *ia3;
    (void)b3;

    auto a4 = std::make_shared<Item>();
    const Item& cref4 = *a4;
    auto b4 = cref4.shared_from_this();
    auto ia4 = a4->values.begin();
    a4.reset();
    acc += *ia4;
    (void)b4;

    auto owner5 = std::make_shared<int>(7);
    auto real5 = std::make_shared<Item>();
    std::shared_ptr<Item> alias5(owner5, real5.get());
    auto b5 = alias5->shared_from_this();
    auto ia5 = real5->values.begin();
    real5.reset();
    acc += *ia5;
    (void)b5;

    auto v6 = std::make_shared<std::vector<int>>(1, 42);
    ItemWithSp local6;
    local6.sp = v6;
    auto b6 = local6.shared_from_this();
    auto iv6 = v6->begin();
    v6.reset();
    acc += *iv6;
    (void)b6;

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <memory>\n#include <map>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        cases = [
            '-DTEST_VECTOR_EXACT_POP_BACK_BAD',
            '-DTEST_VECTOR_EXACT_IT_BEFORE_POP_BACK_BAD',
            '-DTEST_VECTOR_NESTED_SUBOBJ_POP_BACK_BAD',
            '-DTEST_VECTOR_EXACT_ERASE_IT_BAD',
            '-DTEST_VECTOR_EXACT_RESIZE_BAD',
            '-DTEST_STD_ERASE_EXACT_BAD',
            '-DTEST_STD_ERASE_IF_EXACT_BAD',
            '-DTEST_DEQUE_EXACT_POP_FRONT_BAD',
            '-DTEST_MAP_EXACT_ERASE_KEY_BAD',
            '-DTEST_MAP_RUNTIME_ERASE_KEY_BAD',
            '-DTEST_MAP_EXTRACT_KEY_BAD',
            '-DTEST_UNORDERED_MAP_ERASE_KEY_BAD',
            '-DTEST_LIST_POP_FRONT_BAD',
            '-DTEST_MAP_MERGE_CLEAR_BAD',
            '-DTEST_LIST_PARTIAL_SPLICE_CLEAR_BAD',
            '-DTEST_ESFT_A_CLEAR_B_IT_BAD',
            '-DTEST_ESFT_B_CLEAR_A_IT_BAD',
            '-DTEST_ESFT_BOTH_RESET_BAD',
            '-DTEST_ESFT_DEREF_RECEIVER_BAD',
            '-DTEST_ESFT_GET_RECEIVER_BAD',
            '-DTEST_ESFT_RAW_PTR_ALIAS_BAD',
            '-DTEST_ESFT_REF_ALIAS_BAD',
            '-DTEST_ESFT_CONST_OVERLOAD_BAD',
            '-DTEST_ESFT_WEAK_FROM_THIS_LOCK_BAD',
            '-DTEST_ESFT_WEAK_FROM_THIS_CHAINED_LOCK_BAD',
            '-DTEST_ESFT_WEAK_FROM_THIS_NO_OWN_BAD',
            '-DTEST_ESFT_DERIVED_ITEM_BAD',
            '-DTEST_ESFT_ALIASING_OWNER_RESET_BAD',
            '-DTEST_ESFT_ALIASING_REAL_CLEAR_BAD',
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
    def test_round45_insert_or_assign_nested_storage_real_stl(self):
        src = self.root / 'r45_insert_or_assign_nested_storage.cc'
        src.write_text(r'''
#include <array>
#include <map>
#include <span>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

struct NestedVec {
    std::vector<int> v{42};
};

enum class Key { A = 0, B = 1 };

int bad_cases(int runtime_k, int runtime_j) {
    int acc = 0;

#ifdef TEST_MAP_VECTOR_BEGIN_BAD
    {
        std::map<int, std::vector<int>> m;
        m[0] = {42};
        auto it = m[0].begin();
        m.insert_or_assign(0, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_UMAP_VECTOR_BEGIN_BAD
    {
        std::unordered_map<int, std::vector<int>> m;
        m[0] = {42};
        auto it = m[0].begin();
        m.insert_or_assign(0, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_UMAP_VECTOR_DATA_BAD
    {
        std::unordered_map<int, std::vector<int>> m;
        m[0] = {42};
        int* p = m[0].data();
        m.insert_or_assign(0, std::vector<int>{});
        acc += *p;
    }
#endif

#ifdef TEST_MAP_HINT_OVERLOAD_BAD
    {
        std::map<int, std::vector<int>> m;
        m[0] = {42};
        auto it = m[0].begin();
        m.insert_or_assign(m.begin(), 0, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_UMAP_HINT_OVERLOAD_BAD
    {
        std::unordered_map<int, std::vector<int>> m;
        m[0] = {42};
        int* p = m[0].data();
        m.insert_or_assign(m.begin(), 0, std::vector<int>{});
        acc += *p;
    }
#endif

#ifdef TEST_MAP_STRING_VIEW_BAD
    {
        std::map<int, std::string> m;
        m[0] = "hello world longer than sso buffer";
        std::string_view sv = m[0];
        m.insert_or_assign(0, std::string("new"));
        acc += static_cast<int>(sv.size());
    }
#endif

#ifdef TEST_MAP_NESTED_STRUCT_BAD
    {
        std::map<int, NestedVec> m;
        m[0] = NestedVec{{42}};
        auto it = m[0].v.begin();
        m.insert_or_assign(0, NestedVec{});
        acc += *it;
    }
#endif

#ifdef TEST_MAP_AT_BEGIN_BAD
    {
        std::map<int, std::vector<int>> m;
        m[0] = {42};
        auto it = m.at(0).begin();
        m.insert_or_assign(0, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_MAP_FIND_SECOND_BEGIN_BAD
    {
        std::map<int, std::vector<int>> m;
        m[0] = {42};
        auto it = m.find(0)->second.begin();
        m.insert_or_assign(0, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_MAP_STORED_FIND_ITER_SECOND_BAD
    {
        std::map<int, std::vector<int>> m;
        m[0] = {42};
        auto map_it = m.find(0);
        auto it = map_it->second.begin();
        m.insert_or_assign(0, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_MAP_ELEM_REF_BAD
    {
        std::map<int, std::vector<int>> m;
        m[0] = {42};
        int& r = m[0][0];
        m.insert_or_assign(0, std::vector<int>{});
        acc += r;
    }
#endif

#ifdef TEST_MAP_SPAN_BAD
    {
        std::map<int, std::vector<int>> m;
        m[0] = {42};
        std::span<int> sp(m[0]);
        m.insert_or_assign(0, std::vector<int>{});
        acc += sp[0];
    }
#endif

#ifdef TEST_MAP_RUNTIME_KEY_CONST_ALIAS_BAD
    {
        std::map<int, std::vector<int>> m;
        m[0] = {42};
        auto it = m[0].begin();
        m.insert_or_assign(runtime_k, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_MAP_RUNTIME_KEY_RUNTIME_ALIAS_BAD
    {
        std::map<int, std::vector<int>> m;
        m[runtime_j] = {42};
        auto it = m[runtime_j].begin();
        m.insert_or_assign(runtime_k, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_MAP_STRING_KEY_BAD
    {
        std::map<std::string, std::vector<int>> m;
        m["a"] = {42};
        auto it = m["a"].begin();
        m.insert_or_assign("a", std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_MAP_ENUM_KEY_BAD
    {
        std::map<Key, std::vector<int>> m;
        m[Key::A] = {42};
        auto it = m[Key::A].begin();
        m.insert_or_assign(Key::A, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_MAP_ARRAY_NESTED_VECTOR_BAD
    {
        std::map<int, std::array<std::vector<int>, 2>> m;
        m[0][0] = {42};
        auto it = m[0][0].begin();
        m.insert_or_assign(0, std::array<std::vector<int>, 2>{});
        acc += *it;
    }
#endif

    return acc;
}

int ok_cases(int runtime_k) {
    int acc = 0;

    // 1. Distinct constant keys on std::map and std::unordered_map.
    std::map<int, std::vector<int>> m1;
    m1[0] = {42};
    auto it1a = m1[0].begin();
    int* p1a = m1[0].data();
    auto it1b = m1.at(0).begin();
    auto it1c = m1.find(0)->second.begin();
    m1.insert_or_assign(1, std::vector<int>{});
    m1.insert_or_assign(m1.begin(), 2, std::vector<int>{});
    acc += *it1a + *p1a + *it1b + *it1c;

    std::unordered_map<int, std::vector<int>> um2;
    um2[0] = {42};
    auto it2a = um2[0].begin();
    int* p2a = um2[0].data();
    auto it2b = um2.find(0)->second.begin();
    um2.insert_or_assign(1, std::vector<int>{});
    um2.insert_or_assign(um2.begin(), 2, std::vector<int>{});
    acc += *it2a + *p2a + *it2b;

    // 2. Distinct enum constant key, string, nested struct.
    std::map<Key, std::vector<int>> m3;
    m3[Key::A] = {42};
    auto it3 = m3[Key::A].begin();
    m3.insert_or_assign(Key::B, std::vector<int>{});
    acc += *it3;

    std::map<int, std::string> m4;
    m4[0] = "hello";
    std::string_view sv4 = m4[0];
    m4.insert_or_assign(1, std::string("world"));
    acc += static_cast<int>(sv4.size());

    std::map<int, NestedVec> m5;
    m5[0] = NestedVec{{42}};
    auto it5 = m5[0].v.begin();
    m5.insert_or_assign(1, NestedVec{});
    acc += *it5;

    // 3. try_emplace does not overwrite an existing key.
    std::map<int, std::vector<int>> m6;
    m6[0] = {42};
    auto it6 = m6[0].begin();
    m6.try_emplace(0, std::vector<int>{});
    acc += *it6;

    std::unordered_map<int, std::vector<int>> um6;
    um6[0] = {42};
    auto it6u = um6[0].begin();
    int* p6u = um6[0].data();
    um6.try_emplace(0, std::vector<int>{});
    acc += *it6u + *p6u;

    // 4. Reference/pointer to mapped vector object itself & outer std::map iterator survive.
    std::map<int, std::vector<int>> m7;
    m7[0] = {42};
    auto outer_it7 = m7.begin();
    std::vector<int>& ref7 = m7[0];
    std::vector<int>* ptr7 = &m7[0];
    m7.insert_or_assign(0, std::vector<int>{1});
    m7.insert_or_assign(runtime_k, std::vector<int>{2});
    acc += static_cast<int>(ref7.size() + ptr7->size() + outer_it7->second.size());

    std::unordered_map<int, std::vector<int>> um7;
    um7[0] = {42};
    std::vector<int>& uref7 = um7[0];
    std::vector<int>* uptr7 = &um7[0];
    um7.insert_or_assign(0, std::vector<int>{1});
    acc += static_cast<int>(uref7.size() + uptr7->size());

    // 5. Non-owning mapped types & inline std::array buffers.
    std::vector<int> ext_vec{7};
    std::map<int, std::vector<int>*> m8;
    m8[0] = &ext_vec;
    auto it8 = m8[0]->begin();
    m8.insert_or_assign(0, nullptr);
    acc += *it8;

    std::string ext_str = "hello";
    std::map<int, std::string_view> m9;
    m9[0] = ext_str;
    auto it9 = m9[0].begin();
    m9.insert_or_assign(0, std::string_view{});
    acc += static_cast<int>(*it9);

    std::map<int, std::array<int, 2>> m10;
    m10[0] = {1, 2};
    int* p10 = m10[0].data();
    m10.insert_or_assign(0, std::array<int, 2>{3, 4});
    acc += *p10;

    std::map<int, std::array<std::vector<int>, 2>> m11;
    m11[0][0] = {42};
    auto mid_it11 = m11[0].begin();
    m11.insert_or_assign(0, std::array<std::vector<int>, 2>{});
    acc += static_cast<int>(mid_it11->size());

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <map>\n#include <unordered_map>\n#include <vector>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        cases = [
            '-DTEST_MAP_VECTOR_BEGIN_BAD',
            '-DTEST_UMAP_VECTOR_BEGIN_BAD',
            '-DTEST_UMAP_VECTOR_DATA_BAD',
            '-DTEST_MAP_HINT_OVERLOAD_BAD',
            '-DTEST_UMAP_HINT_OVERLOAD_BAD',
            '-DTEST_MAP_STRING_VIEW_BAD',
            '-DTEST_MAP_NESTED_STRUCT_BAD',
            '-DTEST_MAP_AT_BEGIN_BAD',
            '-DTEST_MAP_FIND_SECOND_BEGIN_BAD',
            '-DTEST_MAP_STORED_FIND_ITER_SECOND_BAD',
            '-DTEST_MAP_ELEM_REF_BAD',
            '-DTEST_MAP_SPAN_BAD',
            '-DTEST_MAP_RUNTIME_KEY_CONST_ALIAS_BAD',
            '-DTEST_MAP_RUNTIME_KEY_RUNTIME_ALIAS_BAD',
            '-DTEST_MAP_STRING_KEY_BAD',
            '-DTEST_MAP_ENUM_KEY_BAD',
            '-DTEST_MAP_ARRAY_NESTED_VECTOR_BAD',
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
    def test_round46_assigning_algorithms_nested_storage_real_stl(self):
        src = self.root / 'r46_assigning_algorithms_nested_storage.cc'
        src.write_text(r'''
#include <algorithm>
#include <array>
#include <deque>
#include <iterator>
#include <list>
#include <memory>
#include <numeric>
#include <ranges>
#include <span>
#include <string>
#include <string_view>
#include <vector>

struct NestedVec {
    std::vector<int> v{42};
};

struct UniqueHolder {
    std::unique_ptr<int> p;
};

int bad_cases(std::vector<std::unique_ptr<int>>& param_ups) {
    int acc = 0;

#ifdef TEST_CODEX_FILL_N_REPRO
    {
        std::vector<std::vector<int>> v{{42}};
        auto it = v[0].begin();
        std::fill_n(v.begin(), 1, std::vector<int>(v[0].capacity() + 1));
        acc += *it;
    }
#endif

#ifdef TEST_FILL_BAD
    {
        std::vector<std::vector<int>> v{{42}};
        auto it = v[0].begin();
        std::fill(v.begin(), v.end(), std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_GENERATE_BAD
    {
        std::vector<std::vector<int>> v{{42}};
        auto it = v[0].begin();
        std::generate(v.begin(), v.end(), [] { return std::vector<int>{}; });
        acc += *it;
    }
#endif

#ifdef TEST_GENERATE_N_BAD
    {
        std::vector<std::vector<int>> v{{42}};
        auto it = v[0].begin();
        std::generate_n(v.begin(), 1, [] { return std::vector<int>{}; });
        acc += *it;
    }
#endif

#ifdef TEST_COPY_DST_BAD
    {
        std::vector<std::vector<int>> src{{7}};
        std::vector<std::vector<int>> dst{{42}};
        auto it = dst[0].begin();
        std::copy(src.begin(), src.end(), dst.begin());
        acc += *it;
    }
#endif

#ifdef TEST_COPY_N_DST_BAD
    {
        std::vector<std::vector<int>> src{{7}};
        std::vector<std::vector<int>> dst{{42}};
        auto it = dst[0].begin();
        std::copy_n(src.begin(), 1, dst.begin());
        acc += *it;
    }
#endif

#ifdef TEST_MOVE_DST_BAD
    {
        std::vector<std::vector<int>> src{{7}};
        std::vector<std::vector<int>> dst{{42}};
        auto it = dst[0].begin();
        std::move(src.begin(), src.end(), dst.begin());
        acc += *it;
    }
#endif

#ifdef TEST_MOVE_SRC_BAD
    {
        std::vector<std::vector<int>> src{{7}};
        std::vector<std::vector<int>> dst{{42}};
        auto it = src[0].begin();
        std::move(src.begin(), src.end(), dst.begin());
        acc += *it;
    }
#endif

#ifdef TEST_MOVE_UNIQUE_PTR_THEN_DST_CLEAR_BAD
    {
        std::vector<std::unique_ptr<int>> src;
        src.push_back(std::make_unique<int>(7));
        std::vector<std::unique_ptr<int>> dst(1);
        int* p = src[0].get();
        std::move(src.begin(), src.end(), dst.begin());
        dst.clear();
        acc += *p;
    }
#endif

#ifdef TEST_TRANSFORM_UNARY_BAD
    {
        std::vector<std::vector<int>> src{{7}};
        std::vector<std::vector<int>> dst{{42}};
        auto it = dst[0].begin();
        std::transform(src.begin(), src.end(), dst.begin(),
                       [](const std::vector<int>& x) { return x; });
        acc += *it;
    }
#endif

#ifdef TEST_TRANSFORM_BINARY_BAD
    {
        std::vector<std::vector<int>> src{{7}};
        std::vector<std::vector<int>> dst{{42}};
        auto it = dst[0].begin();
        std::transform(src.begin(), src.end(), src.begin(), dst.begin(),
                       [](const std::vector<int>& a, const std::vector<int>&) { return a; });
        acc += *it;
    }
#endif

#ifdef TEST_REPLACE_BAD
    {
        std::vector<std::vector<int>> v{{42}};
        auto it = v[0].begin();
        std::replace(v.begin(), v.end(), std::vector<int>{42}, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_REMOVE_BAD
    {
        std::vector<std::vector<int>> v{{42}, {7}};
        auto it = v[0].begin();
        (void)std::remove(v.begin(), v.end(), std::vector<int>{42});
        acc += *it;
    }
#endif

#ifdef TEST_SHIFT_LEFT_BAD
    {
        std::vector<std::vector<int>> v{{42}, {7}};
        auto it = v[0].begin();
        (void)std::shift_left(v.begin(), v.end(), 1);
        acc += *it;
    }
#endif

#ifdef TEST_RANGES_FILL_BAD
    {
        std::vector<std::vector<int>> v{{42}};
        auto it = v[0].begin();
        std::ranges::fill(v, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_RANGES_FILL_SPAN_BAD
    {
        std::vector<std::vector<int>> v{{42}};
        auto it = v[0].begin();
        std::span<std::vector<int>> sp(v);
        std::ranges::fill(sp, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_RANGES_COPY_BAD
    {
        std::vector<std::vector<int>> src{{7}};
        std::vector<std::vector<int>> dst{{42}};
        auto it = dst[0].begin();
        std::ranges::copy(src, dst.begin());
        acc += *it;
    }
#endif

#ifdef TEST_RANGES_TRANSFORM_UNARY_BAD
    {
        std::vector<std::vector<int>> src{{7}};
        std::vector<std::vector<int>> dst{{42}};
        auto it = dst[0].begin();
        std::ranges::transform(src, dst.begin(),
                               [](const std::vector<int>& x) { return x; });
        acc += *it;
    }
#endif

#ifdef TEST_RANGES_TRANSFORM_BINARY_BAD
    {
        std::vector<std::vector<int>> src{{7}};
        std::vector<std::vector<int>> dst{{42}};
        auto it = dst[0].begin();
        std::ranges::transform(src, src, dst.begin(),
                               [](const std::vector<int>& a, const std::vector<int>&) {
                                   return a;
                               });
        acc += *it;
    }
#endif

#ifdef TEST_STORED_ITER_BAD
    {
        std::vector<std::vector<int>> v{{42}};
        auto it = v[0].begin();
        auto out = v.begin();
        std::fill_n(out, 1, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_DEQUE_BAD
    {
        std::deque<std::vector<int>> d{{42}};
        auto it = d[0].begin();
        std::fill_n(d.begin(), 1, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_LIST_BAD
    {
        std::list<std::vector<int>> l{{42}};
        auto it = l.front().begin();
        std::fill(l.begin(), l.end(), std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_ARRAY_BAD
    {
        std::array<std::vector<int>, 2> a{{{42}, {7}}};
        auto it = a[0].begin();
        std::fill_n(a.begin(), 1, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_C_ARRAY_BAD
    {
        std::vector<int> a[2] = {{42}, {7}};
        auto it = a[0].begin();
        std::fill_n(a, 1, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_STRING_VIEW_BAD
    {
        std::vector<std::string> v{"hello world longer than sso buffer"};
        std::string_view sv = v[0];
        std::fill_n(v.begin(), 1, std::string("replaced"));
        acc += static_cast<int>(sv.size());
    }
#endif

#ifdef TEST_NESTED_STRUCT_BAD
    {
        std::vector<NestedVec> v{NestedVec{{42}}};
        auto it = v[0].v.begin();
        std::fill_n(v.begin(), 1, NestedVec{});
        acc += *it;
    }
#endif

#ifdef TEST_UNIQUE_PTR_LOCAL_BAD
    {
        std::vector<std::unique_ptr<int>> v;
        v.push_back(std::make_unique<int>(42));
        int* p = v[0].get();
        std::fill_n(v.begin(), 1, nullptr);
        acc += *p;
    }
#endif

#ifdef TEST_UNIQUE_PTR_PARAM_BAD
    {
        int* p = param_ups[0].get();
        std::generate_n(param_ups.begin(), 1, [] { return std::make_unique<int>(99); });
        acc += *p;
    }
#endif

#ifdef TEST_SHARED_PTR_NO_KEEP_BAD
    {
        std::vector<std::shared_ptr<int>> v;
        v.push_back(std::make_shared<int>(42));
        int* p = v[0].get();
        std::fill_n(v.begin(), 1, nullptr);
        acc += *p;
    }
#endif

#ifdef TEST_BACK_INSERTER_VECTOR_BAD
    {
        std::vector<int> v{1, 2};
        auto it = v.begin();
        std::fill_n(std::back_inserter(v), 1, 9);
        acc += *it;
    }
#endif

#ifdef TEST_ITER_ARROW_BEGIN_BAD
    {
        std::vector<std::vector<int>> v{{42}};
        auto outer = v.begin();
        auto inner = outer->begin();
        std::fill_n(v.begin(), 1, std::vector<int>{});
        acc += *inner;
    }
#endif

#ifdef TEST_DATA_PTR_AND_ADDR_OF_ELEM_BAD
    {
        std::vector<std::vector<int>> v{{42}};
        auto it = v[0].begin();
        std::fill_n(&v[0], 1, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_RBEGIN_AND_REVERSE_ITER_BAD
    {
        std::vector<std::vector<int>> v{{42}};
        auto it = v[0].begin();
        std::fill_n(v.rbegin(), 1, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_RANGES_SUBRANGE_FILL_BAD
    {
        std::vector<std::vector<int>> v{{42}};
        auto it = v[0].begin();
        std::ranges::subrange sr(v.begin(), v.end());
        std::ranges::fill(sr, std::vector<int>{});
        acc += *it;
    }
#endif

#ifdef TEST_RANGES_MOVE_DST_BAD
    {
        std::vector<std::vector<int>> src{{7}};
        std::vector<std::vector<int>> dst{{42}};
        auto it = dst[0].begin();
        std::ranges::move(src, dst.begin());
        acc += *it;
    }
#endif

#ifdef TEST_RANGES_REMOVE_BAD
    {
        std::vector<std::vector<int>> v{{42}, {7}};
        auto it = v[0].begin();
        (void)std::ranges::remove(v, std::vector<int>{42});
        acc += *it;
    }
#endif

#ifdef TEST_COPY_MOVE_ITER_SRC_BAD
    {
        std::vector<std::vector<int>> src{{7}};
        std::vector<std::vector<int>> dst{{42}};
        auto it = src[0].begin();
        std::copy(std::make_move_iterator(src.begin()), std::make_move_iterator(src.end()),
                  dst.begin());
        acc += *it;
    }
#endif

#ifdef TEST_UNIQUE_PTR_DATA_PTR_BAD
    {
        std::vector<std::unique_ptr<int>> v;
        v.push_back(std::make_unique<int>(42));
        int* p = v[0].get();
        std::fill_n(v.data(), 1, nullptr);
        acc += *p;
    }
#endif

    return acc;
}

int ok_cases(std::vector<std::shared_ptr<int>>& param_sps) {
    int acc = 0;

    // 1. Primitive elements: fill_n / fill / generate_n / ranges::fill / remove.
    std::vector<int> vi{1, 2};
    auto it_vi = vi.begin();
    int& ref_vi = vi[0];
    std::fill_n(vi.begin(), 1, 9);
    std::fill(vi.begin(), vi.end(), 8);
    std::generate_n(vi.begin(), 1, [] { return 7; });
    std::ranges::fill(vi, 6);
    (void)std::remove(vi.begin(), vi.end(), 6);
    acc += *it_vi + ref_vi;

    // 2. Outer container iterators and element references/pointers survive inner overwrite.
    std::vector<std::vector<int>> vv{{42}};
    auto outer = vv.begin();
    std::vector<int>& elem_ref = vv[0];
    std::vector<int>* elem_ptr = &vv[0];
    std::fill_n(vv.begin(), 1, std::vector<int>(vv[0].capacity() + 1));
    std::ranges::fill(vv, std::vector<int>{1, 2});
    acc += static_cast<int>(outer->size() + elem_ref.size() + elem_ptr->size());

    // 3. Outer iterator on vector<unique_ptr<int>> survives.
    std::vector<std::unique_ptr<int>> ups;
    ups.push_back(std::make_unique<int>(42));
    auto up_outer = ups.begin();
    std::fill_n(ups.begin(), 1, nullptr);
    acc += (*up_outer == nullptr ? 1 : 0);

    // 4. shared_ptr element kept alive by external owner survives overwrite.
    std::vector<std::shared_ptr<int>> sps;
    sps.push_back(std::make_shared<int>(42));
    auto keep1 = sps[0];
    int* sp_p1 = sps[0].get();
    std::fill_n(sps.begin(), 1, nullptr);
    std::fill_n(sps.data(), 1, nullptr);
    acc += *sp_p1;
    (void)keep1;

    auto keep2 = param_sps[0];
    int* sp_p2 = param_sps[0].get();
    std::fill_n(param_sps.begin(), 1, nullptr);
    acc += *sp_p2;
    (void)keep2;

    // 5. std::move of unique_ptr keeps pointee alive while dst is still alive.
    std::vector<std::unique_ptr<int>> msrc;
    msrc.push_back(std::make_unique<int>(7));
    std::vector<std::unique_ptr<int>> mdst(1);
    int* mp = msrc[0].get();
    std::move(msrc.begin(), msrc.end(), mdst.begin());
    acc += *mp;

    // 6. Read-only algorithms and std::copy source range do NOT invalidate nested storage.
    std::vector<std::vector<int>> src{{42}};
    std::vector<std::vector<int>> dst{{99}};
    auto src_it = src[0].begin();
    (void)std::find(src.begin(), src.end(), std::vector<int>{42});
    (void)std::count(src.begin(), src.end(), std::vector<int>{42});
    (void)std::all_of(src.begin(), src.end(),
                      [](const std::vector<int>& x) { return !x.empty(); });
    std::copy(src.begin(), src.end(), dst.begin());
    std::ranges::copy(src, dst.begin());
    std::transform(src.begin(), src.end(), dst.begin(),
                   [](const std::vector<int>& x) { return x; });
    acc += *src_it;

    // 7. Pure reordering algorithms (sort/reverse) preserve unique_ptr pointees.
    std::vector<std::unique_ptr<int>> sort_ups;
    sort_ups.push_back(std::make_unique<int>(2));
    sort_ups.push_back(std::make_unique<int>(1));
    int* sp_sort = sort_ups[0].get();
    std::reverse(sort_ups.begin(), sort_ups.end());
    acc += *sp_sort;

    // 8. Non-owning elements and inline std::array buffers survive.
    std::vector<int> ext_v{7};
    std::vector<std::vector<int>*> ptrs{&ext_v};
    auto ptr_it = ptrs[0]->begin();
    std::fill_n(ptrs.begin(), 1, nullptr);
    acc += *ptr_it;

    std::string ext_s = "hello";
    std::vector<std::string_view> svs{ext_s};
    auto sv_it = svs[0].begin();
    std::fill_n(svs.begin(), 1, std::string_view{});
    acc += static_cast<int>(*sv_it);

    std::vector<std::array<int, 2>> arrs{{1, 2}};
    int* arr_p = arrs[0].data();
    std::fill_n(arrs.begin(), 1, std::array<int, 2>{3, 4});
    acc += *arr_p;

    std::vector<std::array<std::vector<int>, 2>> arr_vv(1);
    arr_vv[0][0] = {42};
    auto mid_it = arr_vv[0].begin();
    std::fill_n(arr_vv.begin(), 1, std::array<std::vector<int>, 2>{});
    acc += static_cast<int>(mid_it->size());

    // 9. std::back_inserter on std::list preserves existing iterators.
    std::list<int> li{1};
    auto li_it = li.begin();
    std::fill_n(std::back_inserter(li), 1, 2);
    acc += *li_it;

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <algorithm>\n#include <ranges>\n#include <vector>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        cases = [
            '-DTEST_CODEX_FILL_N_REPRO',
            '-DTEST_FILL_BAD',
            '-DTEST_GENERATE_BAD',
            '-DTEST_GENERATE_N_BAD',
            '-DTEST_COPY_DST_BAD',
            '-DTEST_COPY_N_DST_BAD',
            '-DTEST_MOVE_DST_BAD',
            '-DTEST_MOVE_SRC_BAD',
            '-DTEST_MOVE_UNIQUE_PTR_THEN_DST_CLEAR_BAD',
            '-DTEST_TRANSFORM_UNARY_BAD',
            '-DTEST_TRANSFORM_BINARY_BAD',
            '-DTEST_REPLACE_BAD',
            '-DTEST_REMOVE_BAD',
            '-DTEST_SHIFT_LEFT_BAD',
            '-DTEST_RANGES_FILL_BAD',
            '-DTEST_RANGES_FILL_SPAN_BAD',
            '-DTEST_RANGES_COPY_BAD',
            '-DTEST_RANGES_TRANSFORM_UNARY_BAD',
            '-DTEST_RANGES_TRANSFORM_BINARY_BAD',
            '-DTEST_STORED_ITER_BAD',
            '-DTEST_DEQUE_BAD',
            '-DTEST_LIST_BAD',
            '-DTEST_ARRAY_BAD',
            '-DTEST_C_ARRAY_BAD',
            '-DTEST_STRING_VIEW_BAD',
            '-DTEST_NESTED_STRUCT_BAD',
            '-DTEST_UNIQUE_PTR_LOCAL_BAD',
            '-DTEST_UNIQUE_PTR_PARAM_BAD',
            '-DTEST_SHARED_PTR_NO_KEEP_BAD',
            '-DTEST_BACK_INSERTER_VECTOR_BAD',
            '-DTEST_ITER_ARROW_BEGIN_BAD',
            '-DTEST_DATA_PTR_AND_ADDR_OF_ELEM_BAD',
            '-DTEST_RBEGIN_AND_REVERSE_ITER_BAD',
            '-DTEST_RANGES_SUBRANGE_FILL_BAD',
            '-DTEST_RANGES_MOVE_DST_BAD',
            '-DTEST_RANGES_REMOVE_BAD',
            '-DTEST_COPY_MOVE_ITER_SRC_BAD',
            '-DTEST_UNIQUE_PTR_DATA_PTR_BAD',
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
    def test_lifetime_ext_stdlib_assigning_algorithm_callback_captures(self):
        src = self.root / 'lifetime_ext_algo_callbacks.cc'
        src.write_text(r'''
#include <algorithm>
#include <array>
#include <deque>
#include <functional>
#include <iterator>
#include <list>
#include <memory>
#include <ranges>
#include <span>
#include <string>
#include <string_view>
#include <vector>
#include <version>
#if defined(__cpp_lib_execution)
#include <execution>
#endif

struct CbBox {
    std::function<int()> cb;
    int tag = 0;
    bool operator==(const CbBox& o) const { return tag == o.tag; }
};

struct TwoCbBox {
    std::function<int()> bad;
    std::function<int()> good;
};

static std::array<std::function<int()>, 2> g_arr;
static std::vector<std::function<int()>> g_vec;

#if defined(TEST_CODEX_FILL_REPRO)
std::function<int()> bad_codex_fill() {
    int x = 42;
    std::array<std::function<int()>, 1> callbacks;
    std::fill(callbacks.begin(), callbacks.end(), [&x] { return x; });
    return callbacks[0];
}
#endif

#if defined(TEST_FILL_N_BAD)
std::function<int()> bad_fill_n() {
    int x = 42;
    std::array<std::function<int()>, 2> callbacks;
    std::fill_n(callbacks.begin(), 1, [&x] { return x; });
    return callbacks[0];
}
#endif

#if defined(TEST_RANGES_FILL_BAD)
std::function<int()> bad_ranges_fill() {
    int x = 42;
    std::array<std::function<int()>, 1> callbacks;
    std::ranges::fill(callbacks, [&x] { return x; });
    return callbacks[0];
}
#endif

#if defined(TEST_EXEC_SEQ_FILL_BAD) && defined(__cpp_lib_execution)
std::function<int()> bad_exec_seq_fill() {
    int x = 42;
    std::array<std::function<int()>, 1> callbacks;
    std::fill(std::execution::seq, callbacks.begin(), callbacks.end(), [&x] { return x; });
    return callbacks[0];
}
#endif

#if defined(TEST_REPLACE_BAD)
std::function<int()> bad_replace_box() {
    int x = 42;
    CbBox old_b{{}, 0};
    CbBox new_b;
    new_b.cb = [&x] { return x; };
    new_b.tag = 1;
    std::array<CbBox, 2> boxes;
    std::replace(boxes.begin(), boxes.end(), old_b, new_b);
    return boxes[1].cb;
}
#endif

#if defined(TEST_REPLACE_IF_BAD)
std::function<int()> bad_replace_if() {
    int x = 42;
    std::array<std::function<int()>, 2> callbacks;
    std::replace_if(callbacks.begin(), callbacks.end(),
                    [](const std::function<int()>& f) { return !f; },
                    [&x] { return x; });
    return callbacks[0];
}
#endif

#if defined(TEST_COPY_LOCAL_BAD)
std::function<int()> bad_copy_local() {
    int x = 42;
    std::array<std::function<int()>, 1> src;
    std::fill(src.begin(), src.end(), [&x] { return x; });
    std::array<std::function<int()>, 1> dst;
    std::copy(src.begin(), src.end(), dst.begin());
    return dst[0];
}
#endif

#if defined(TEST_MOVE_BACK_INSERTER_BAD)
std::function<int()> bad_move_back_inserter() {
    int x = 42;
    std::array<std::function<int()>, 1> src;
    src[0] = [&x] { return x; };
    std::vector<std::function<int()>> dst;
    std::move(src.begin(), src.end(), std::back_inserter(dst));
    return dst[0];
}
#endif

#if defined(TEST_COPY_MOVE_ITER_BAD)
std::function<int()> bad_copy_move_iter() {
    int x = 42;
    std::array<std::function<int()>, 1> src;
    src[0] = [&x] { return x; };
    std::array<std::function<int()>, 1> dst;
    std::copy(std::make_move_iterator(src.begin()),
              std::make_move_iterator(src.end()), dst.begin());
    return dst[0];
}
#endif

#if defined(TEST_GENERATE_CAPTURED_CB_BAD)
std::function<int()> bad_generate_cb() {
    int x = 42;
    std::function<int()> cb;
    cb = [&x] { return x; };
    std::array<std::function<int()>, 1> callbacks;
    std::generate(callbacks.begin(), callbacks.end(), [&cb] { return cb; });
    return callbacks[0];
}
#endif

#if defined(TEST_TRANSFORM_PASSTHROUGH_BAD)
std::function<int()> bad_transform_passthrough() {
    int x = 42;
    std::array<std::function<int()>, 1> src;
    src[0] = [&x] { return x; };
    std::array<std::function<int()>, 1> dst;
    std::transform(src.begin(), src.end(), dst.begin(), [](const auto& f) { return f; });
    return dst[0];
}
#endif

#if defined(TEST_RANGES_TRANSFORM_IDENTITY_BAD)
std::function<int()> bad_ranges_transform_identity() {
    int x = 42;
    std::array<std::function<int()>, 1> src;
    src[0] = [&x] { return x; };
    std::array<std::function<int()>, 1> dst;
    std::ranges::transform(src, dst.begin(), std::identity{});
    return dst[0];
}
#endif

#if defined(TEST_OUT_PARAM_BACK_INSERTER_BAD)
void bad_out_param_back_inserter(std::vector<std::function<int()>>& out) {
    int x = 42;
    std::fill_n(std::back_inserter(out), 1, [&x] { return x; });
}
#endif

#if defined(TEST_GLOBAL_FILL_BAD)
void bad_global_fill() {
    int x = 42;
    std::fill(g_arr.begin(), g_arr.end(), [&x] { return x; });
}
#endif

#if defined(TEST_GLOBAL_COPY_BAD)
void bad_global_copy() {
    int x = 42;
    std::array<std::function<int()>, 1> src;
    std::fill(src.begin(), src.end(), [&x] { return x; });
    std::copy(src.begin(), src.end(), std::back_inserter(g_vec));
}
#endif

#if defined(TEST_SPAN_PARAM_FILL_BAD)
void bad_span_param_fill(std::span<std::function<int()>> sp) {
    int x = 42;
    std::ranges::fill(sp, [&x] { return x; });
}
#endif

#if defined(TEST_INNER_SCOPE_CALL_BAD)
int bad_inner_scope_call() {
    std::array<std::function<int()>, 1> callbacks;
    {
        int x = 42;
        std::fill(callbacks.begin(), callbacks.end(), [&x] { return x; });
    }
    return callbacks[0]();
}
#endif

#if defined(TEST_VECTOR_FILL_BAD)
std::function<int()> bad_vector_fill() {
    int x = 42;
    std::vector<std::function<int()>> callbacks(1);
    std::fill(callbacks.begin(), callbacks.end(), [&x] { return x; });
    return callbacks[0];
}
#endif

#if defined(TEST_DEQUE_FRONT_INSERTER_BAD)
std::function<int()> bad_deque_front_inserter() {
    int x = 42;
    std::deque<std::function<int()>> callbacks;
    std::fill_n(std::front_inserter(callbacks), 1, [&x] { return x; });
    return callbacks.front();
}
#endif

#if defined(TEST_LIST_DEREF_BAD)
std::function<int()> bad_list_deref() {
    int x = 42;
    std::list<std::function<int()>> callbacks(1);
    std::fill(callbacks.begin(), callbacks.end(), [&x] { return x; });
    return *callbacks.begin();
}
#endif

#if defined(TEST_C_ARRAY_FILL_BAD)
std::function<int()> bad_c_array_fill() {
    int x = 42;
    std::function<int()> callbacks[2];
    std::fill(callbacks, callbacks + 2, [&x] { return x; });
    return callbacks[1];
}
#endif

#if defined(TEST_LOCAL_PTR_FILL_CAPTURE_BAD)
auto bad_local_ptr_fill_capture() {
    int x = 42;
    std::array<int*, 1> ptrs;
    std::fill(ptrs.begin(), ptrs.end(), &x);
    return [p = ptrs[0]] { return *p; };
}
#endif

std::function<int()> ok_clean_callback_algorithms(int param,
                                                  int* ext_ptr,
                                                  std::vector<std::function<int()>>& out_vec) {
    int x = 42;
    std::array<std::function<int()>, 2> a1;
    std::fill(a1.begin(), a1.end(), [x, param, ext_ptr] { return x + param + *ext_ptr; });
    std::fill(out_vec.begin(), out_vec.end(), [x] { return x; });
    std::fill_n(std::back_inserter(out_vec), 1, [] { return 7; });

    std::array<std::function<int()>, 2> local_cbs;
    std::fill(local_cbs.begin(), local_cbs.end(), [&x] { return x; });
    std::vector<std::function<int()>> local_vec(1);
    std::copy_n(local_cbs.begin(), 1, local_vec.begin());
    int sum = local_cbs[0]() + local_vec[0]();

    std::array<std::function<int()>, 2> overwritten;
    std::fill(overwritten.begin(), overwritten.end(), [&x] { return x; });
    std::fill(overwritten.begin(), overwritten.end(), [] { return 7; });

    std::array<std::function<int()>, 2> ranges_overwritten;
    std::ranges::fill(ranges_overwritten, [&x] { return x; });
    std::ranges::fill(ranges_overwritten, [] { return 9; });

    std::array<std::function<int()>, 2> partial;
    partial[1] = [] { return 3; };
    std::fill_n(partial.begin(), 1, [&x] { return x; });

    TwoCbBox proto;
    proto.bad = [&x] { return x; };
    proto.good = [] { return 5; };
    std::array<TwoCbBox, 2> boxes;
    std::fill(boxes.begin(), boxes.end(), proto);

    std::array<std::function<int()>, 1> refilled;
    {
        int inner = 10;
        std::fill(refilled.begin(), refilled.end(), [&inner] { return inner; });
    }
    std::fill(refilled.begin(), refilled.end(), [] { return 11; });
    sum += refilled[0]();

    std::array<std::function<int()>, 1> looped;
    for (int i = 0; i < 2; ++i) {
        int lv = i;
        std::fill(looped.begin(), looped.end(), [&lv] { return lv; });
        sum += looped[0]();
    }

    std::array<std::function<int()>, 1> gen_safe;
    std::generate(gen_safe.begin(), gen_safe.end(), [&x] {
        int v = x;
        return [v] { return v; };
    });

    std::array<std::function<int()>, 1> tx_safe;
    std::transform(local_cbs.begin(), local_cbs.begin() + 1, tx_safe.begin(),
                   [](const std::function<int()>& f) {
                       int v = f();
                       return [v] { return v; };
                   });

    (void)sum;
    (void)overwritten;
    (void)ranges_overwritten;
    (void)partial;
    (void)boxes;
    (void)gen_safe;
    return tx_safe[0];
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <algorithm>\n#include <ranges>\n#include <functional>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        esc_msg = 'escaping lambda captures local variable or this by reference'
        base_cases = [
            '-DTEST_CODEX_FILL_REPRO',
            '-DTEST_FILL_N_BAD',
            '-DTEST_RANGES_FILL_BAD',
            '-DTEST_REPLACE_BAD',
            '-DTEST_REPLACE_IF_BAD',
            '-DTEST_COPY_LOCAL_BAD',
            '-DTEST_MOVE_BACK_INSERTER_BAD',
            '-DTEST_COPY_MOVE_ITER_BAD',
            '-DTEST_GENERATE_CAPTURED_CB_BAD',
            '-DTEST_TRANSFORM_PASSTHROUGH_BAD',
            '-DTEST_RANGES_TRANSFORM_IDENTITY_BAD',
            '-DTEST_OUT_PARAM_BACK_INSERTER_BAD',
            '-DTEST_GLOBAL_FILL_BAD',
            '-DTEST_GLOBAL_COPY_BAD',
            '-DTEST_SPAN_PARAM_FILL_BAD',
            '-DTEST_INNER_SCOPE_CALL_BAD',
            '-DTEST_VECTOR_FILL_BAD',
            '-DTEST_DEQUE_FRONT_INSERTER_BAD',
            '-DTEST_LIST_DEREF_BAD',
            '-DTEST_C_ARRAY_FILL_BAD',
            '-DTEST_LOCAL_PTR_FILL_CAPTURE_BAD',
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            exec_probe = subprocess.run(
                ['clang++', '-std=c++23', *stdlib_flags, '-fsyntax-only', '-x', 'c++', '-'],
                input='#include <algorithm>\n#include <array>\n#include <execution>\n'
                      '#include <functional>\n'
                      'void f() { std::array<int, 1> a; std::fill(std::execution::seq, a.begin(), a.end(), 1); }\n',
                text=True,
                capture_output=True,
            )
            cases = list(base_cases)
            if exec_probe.returncode == 0:
                cases.append('-DTEST_EXEC_SEQ_FILL_BAD')
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(esc_msg, out)
    def test_round48_shared_ptr_non_moving_algorithms_real_stl(self):
        src = self.root / 'r48_shared_ptr_non_moving_algorithms.cc'
        src.write_text(r'''
#include <algorithm>
#include <array>
#include <cstddef>
#include <functional>
#include <iterator>
#include <memory>
#include <ranges>
#include <utility>
#include <vector>

struct SpBox {
    std::shared_ptr<std::vector<int>> sp;
    bool operator==(const SpBox& o) const { return sp == o.sp; }
};

void opaque_mutate(std::vector<std::shared_ptr<std::vector<int>>>& v);

#if defined(TEST_EMPTY_VEC_FILL_BAD)
int bad_empty_vec_fill() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> owners;
    std::fill(owners.begin(), owners.end(), p);
    p.reset();
    return *it;
}
#endif

#if defined(TEST_RUNTIME_SIZED_FILL_BAD)
int bad_runtime_sized_fill(std::size_t n) {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> owners(n);
    std::fill(owners.begin(), owners.end(), p);
    p.reset();
    return *it;
}
#endif

#if defined(TEST_FILL_N_ZERO_BAD)
int bad_fill_n_zero() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> owners(1);
    std::fill_n(owners.begin(), 0, p);
    p.reset();
    return *it;
}
#endif

#if defined(TEST_FILL_THEN_CLEAR_BAD)
int bad_fill_then_clear() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> owners(1);
    std::fill(owners.begin(), owners.end(), p);
    p.reset();
    owners.clear();
    return *it;
}
#endif

#if defined(TEST_FILL_THEN_OVERWRITE_NULL_BAD)
int bad_fill_then_overwrite_null() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> owners(1);
    std::fill(owners.begin(), owners.end(), p);
    p.reset();
    std::fill(owners.begin(), owners.end(), nullptr);
    return *it;
}
#endif

#if defined(TEST_FILL_THEN_ELEM_RESET_BAD)
int bad_fill_then_elem_reset() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> owners(1);
    std::fill(owners.begin(), owners.end(), p);
    p.reset();
    owners[0].reset();
    return *it;
}
#endif

#if defined(TEST_FILL_INNER_SCOPE_DIES_BAD)
int bad_fill_inner_scope_dies() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    {
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
    }
    return *it;
}
#endif

#if defined(TEST_CONDITIONAL_REPLACE_BAD)
int bad_conditional_replace() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> owners(1);
    std::replace(owners.begin(), owners.end(), std::shared_ptr<std::vector<int>>{}, p);
    p.reset();
    return *it;
}
#endif

#if defined(TEST_CONDITIONAL_COPY_IF_BAD)
int bad_conditional_copy_if() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> src{p};
    p.reset();
    std::vector<std::shared_ptr<std::vector<int>>> dst(1);
    std::copy_if(src.begin(), src.end(), dst.begin(),
                 [](const auto&) { return true; });
    src.clear();
    return *it;
}
#endif

#if defined(TEST_ONE_ARM_BRANCH_NONEMPTY_BAD)
int bad_one_arm_branch(bool cond) {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> owners;
    if (cond) {
        owners.push_back(nullptr);
    }
    std::fill(owners.begin(), owners.end(), p);
    p.reset();
    return *it;
}
#endif

#if defined(TEST_OPAQUE_MUTATE_BEFORE_FILL_BAD)
int bad_opaque_mutate_before_fill() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> owners(1);
    opaque_mutate(owners);
    std::fill(owners.begin(), owners.end(), p);
    p.reset();
    return *it;
}
#endif

#if defined(TEST_COPY_N_MISSES_SECOND_ELEM_BAD)
int bad_copy_n_misses_second_elem() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> src(2);
    src.push_back(p);
    p.reset();
    std::vector<std::shared_ptr<std::vector<int>>> dst(1);
    std::copy_n(src.begin(), 1, dst.begin());
    src.clear();
    return *it;
}
#endif

#if defined(TEST_COPY_BACK_INSERTER_THEN_CLEAR_BAD)
int bad_copy_back_inserter_then_clear() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> src{p};
    p.reset();
    std::vector<std::shared_ptr<std::vector<int>>> dst;
    std::copy(src.begin(), src.end(), std::back_inserter(dst));
    src.clear();
    dst.clear();
    return *it;
}
#endif

#if defined(TEST_RANGES_UNINITIALIZED_COPY_EMPTY_DST_BAD)
int bad_ranges_uninit_copy_empty_dst() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> src{p};
    p.reset();
    std::vector<std::shared_ptr<std::vector<int>>> dst;
    std::ranges::uninitialized_copy(src, dst);
    src.clear();
    return *it;
}
#endif

#if defined(TEST_PARTIAL_SELF_COPY_INITLIST_BAD)
int bad_partial_self_copy_initlist() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> owners = {nullptr, p};
    std::copy(owners.begin(), owners.begin() + 1, owners.begin() + 1);
    p.reset();
    return *it;
}
#endif

#if defined(TEST_PARTIAL_SELF_COPY_VEC_EXACT_BAD)
int bad_partial_self_copy_vec_exact() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> owners(2);
    owners[1] = p;
    std::copy(owners.begin(), owners.begin() + 1, owners.begin() + 1);
    p.reset();
    return *it;
}
#endif

#if defined(TEST_PARTIAL_SELF_COPY_N_VEC_EXACT_BAD)
int bad_partial_self_copy_n_vec_exact() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> owners(2);
    owners[1] = p;
    std::copy_n(owners.begin(), 1, owners.begin() + 1);
    p.reset();
    return *it;
}
#endif

#if defined(TEST_PARTIAL_SELF_COPY_ARRAY_BAD)
int bad_partial_self_copy_array() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::array<std::shared_ptr<std::vector<int>>, 2> owners = {nullptr, p};
    std::copy(owners.begin(), owners.begin() + 1, owners.begin() + 1);
    p.reset();
    return *it;
}
#endif

#if defined(TEST_PARTIAL_SELF_COPY_N_ARRAY_BAD)
int bad_partial_self_copy_n_array() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::array<std::shared_ptr<std::vector<int>>, 2> owners = {nullptr, p};
    std::copy_n(owners.begin(), 1, owners.begin() + 1);
    p.reset();
    return *it;
}
#endif

#if defined(TEST_PARTIAL_SUBRANGE_COPY_WILDCARD_BAD)
int bad_partial_subrange_copy_wildcard() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> src = {nullptr, p};
    p.reset();
    std::vector<std::shared_ptr<std::vector<int>>> dst(1);
    std::copy(src.begin(), src.begin() + 1, dst.begin());
    src.clear();
    return *it;
}
#endif

int ok_codex_repro_and_valid_cases(bool cond) {
    int acc = 0;

    // Exact Codex reproducer.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        acc += *it;
    }

    // Initializer-list non-empty vector `{nullptr}` + std::fill.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners{nullptr};
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        acc += *it;
    }

    // push_back(nullptr) / resize(1) / both-arm nonempty + std::fill.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners;
        owners.push_back(nullptr);
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners;
        owners.resize(1);
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners;
        if (cond) {
            owners.push_back(nullptr);
        } else {
            owners.resize(2);
        }
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        acc += *it;
    }

    // fill_n(..., 1, p), back_inserter, ranges::fill, uninitialized_fill_n.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::fill_n(owners.begin(), 1, p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners;
        std::fill_n(std::back_inserter(owners), 1, p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::ranges::fill(owners, p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::uninitialized_fill_n(owners.begin(), 1, p);
        p.reset();
        acc += *it;
    }

    // std::array + std::fill and .fill(p) + size-2 partial reset.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::array<std::shared_ptr<std::vector<int>>, 1> owners;
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::array<std::shared_ptr<std::vector<int>>, 1> owners;
        owners.fill(p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(2);
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        owners[0].reset();
        acc += *it;
    }

    // std::copy (regular & back_inserter), std::copy_backward, std::copy_n, std::ranges::copy.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src{p};
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        std::copy(src.begin(), src.end(), dst.begin());
        src.clear();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src{p};
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst;
        std::copy(src.begin(), src.end(), std::back_inserter(dst));
        src.clear();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src{p};
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        std::copy_backward(src.begin(), src.end(), dst.end());
        src.clear();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src{p};
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        std::copy_n(src.begin(), 1, dst.begin());
        src.clear();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src{p};
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst;
        std::ranges::copy(src, std::back_inserter(dst));
        src.clear();
        acc += *it;
    }

    // generate, generate_n, transform, ranges::transform(std::identity{}).
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::generate(owners.begin(), owners.end(), [&p] { return p; });
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src{p};
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        std::transform(src.begin(), src.end(), dst.begin(), [](const auto& sp) { return sp; });
        src.clear();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src{p};
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        std::ranges::transform(src, dst.begin(), std::identity{});
        src.clear();
        acc += *it;
    }

    // Struct holding shared_ptr filled into nonempty vector.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<SpBox> owners(1);
        std::fill(owners.begin(), owners.end(), SpBox{p});
        p.reset();
        acc += *it;
    }

    // Full-container self-copy preserves existing sole shared owner.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners = {p};
        p.reset();
        std::copy(owners.begin(), owners.end(), owners.begin());
        acc += *it;
    }

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <algorithm>\n#include <memory>\n#include <ranges>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        cases = [
            '-DTEST_EMPTY_VEC_FILL_BAD',
            '-DTEST_RUNTIME_SIZED_FILL_BAD',
            '-DTEST_FILL_N_ZERO_BAD',
            '-DTEST_FILL_THEN_CLEAR_BAD',
            '-DTEST_FILL_THEN_OVERWRITE_NULL_BAD',
            '-DTEST_FILL_THEN_ELEM_RESET_BAD',
            '-DTEST_FILL_INNER_SCOPE_DIES_BAD',
            '-DTEST_CONDITIONAL_REPLACE_BAD',
            '-DTEST_CONDITIONAL_COPY_IF_BAD',
            '-DTEST_ONE_ARM_BRANCH_NONEMPTY_BAD',
            '-DTEST_OPAQUE_MUTATE_BEFORE_FILL_BAD',
            '-DTEST_COPY_N_MISSES_SECOND_ELEM_BAD',
            '-DTEST_COPY_BACK_INSERTER_THEN_CLEAR_BAD',
            '-DTEST_RANGES_UNINITIALIZED_COPY_EMPTY_DST_BAD',
            '-DTEST_PARTIAL_SELF_COPY_INITLIST_BAD',
            '-DTEST_PARTIAL_SELF_COPY_VEC_EXACT_BAD',
            '-DTEST_PARTIAL_SELF_COPY_N_VEC_EXACT_BAD',
            '-DTEST_PARTIAL_SELF_COPY_ARRAY_BAD',
            '-DTEST_PARTIAL_SELF_COPY_N_ARRAY_BAD',
            '-DTEST_PARTIAL_SUBRANGE_COPY_WILDCARD_BAD',
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
    def test_lifetime_ext_r49_join_self_fill_and_empty_ranges(self) -> None:
        src = self.root / 'r49_join_self_fill_empty.cc'
        src.write_text(r'''
#include <algorithm>
#include <array>
#include <cstddef>
#include <functional>
#include <iterator>
#include <memory>
#include <numeric>
#include <ranges>
#include <span>
#include <vector>

struct Holder {
    std::vector<std::shared_ptr<std::vector<int>>> owners;
};

struct DualHolder {
    std::vector<std::shared_ptr<std::vector<int>>> a;
    std::vector<std::shared_ptr<std::vector<int>>> b;
};

extern std::size_t ext_get_idx();

#ifdef TEST_MEMBER_JOIN_ONE_ARM_BAD
int test_member_join_one_arm_bad(bool cond) {
    Holder h;
    if (cond) h.owners.push_back(nullptr);
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::fill(h.owners.begin(), h.owners.end(), p);
    p.reset();
    return *it;
}
#endif

#ifdef TEST_DUAL_MEMBER_JOIN_SIBLING_BAD
int test_dual_member_join_sibling_bad(bool cond) {
    DualHolder h;
    h.a.resize(1);
    if (cond) h.b.resize(1);
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::fill(h.b.begin(), h.b.end(), p);
    p.reset();
    return *it;
}
#endif

#ifdef TEST_SELF_FILL_NULL_OVERWRITE_BAD
int test_self_fill_null_overwrite_bad() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    std::array<std::shared_ptr<std::vector<int>>, 2> owners{nullptr, p};
    p.reset();
    auto it = owners[1]->begin();
    std::fill(owners.begin(), owners.end(), owners[0]);
    return *it;
}
#endif

#ifdef TEST_ARRAY_SELF_FILL_NULL_BAD
int test_array_self_fill_null_bad() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    std::array<std::shared_ptr<std::vector<int>>, 2> owners{nullptr, p};
    p.reset();
    auto it = owners[1]->begin();
    owners.fill(owners[0]);
    return *it;
}
#endif

#ifdef TEST_SELF_FILL_THEN_RESET_BAD
int test_self_fill_then_reset_bad() {
    std::array<std::shared_ptr<std::vector<int>>, 1> owners{
        std::make_shared<std::vector<int>>(1, 42)};
    auto it = owners[0]->begin();
    std::fill(owners.begin(), owners.end(), owners[0]);
    owners[0].reset();
    return *it;
}
#endif

#ifdef TEST_SELF_FILL_THEN_CLEAR_BAD
int test_self_fill_then_clear_bad() {
    std::vector<std::shared_ptr<std::vector<int>>> owners = {
        std::make_shared<std::vector<int>>(1, 42)};
    auto it = owners[0]->begin();
    std::fill(owners.begin(), owners.end(), owners[0]);
    owners.clear();
    return *it;
}
#endif

#ifdef TEST_SELF_ASSIGN_ZERO_BAD
int test_self_assign_zero_bad() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    std::vector<std::shared_ptr<std::vector<int>>> owners = {p};
    p.reset();
    auto it = owners[0]->begin();
    owners.assign(0, owners[0]);
    return *it;
}
#endif

#ifdef TEST_SELF_ASSIGN_RUNTIME_BAD
int test_self_assign_runtime_bad(std::size_t n) {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    std::vector<std::shared_ptr<std::vector<int>>> owners = {p};
    p.reset();
    auto it = owners[0]->begin();
    owners.assign(n, owners[0]);
    return *it;
}
#endif

#ifdef TEST_DISTINCT_IT_VARS_BAD
int test_distinct_it_vars_bad() {
    std::vector<std::vector<int>> v{{42}};
    auto it = v[0].begin();
    auto it1 = v.begin();
    auto it2 = v.begin();
    std::fill(it1, it2, std::vector<int>{});
    return *it;
}
#endif

#ifdef TEST_SIDE_EFFECT_IT_BAD
int test_side_effect_it_bad() {
    std::vector<std::vector<int>> v{{42}, {43}};
    auto it = v[0].begin();
    std::fill(v.begin() + ext_get_idx(), v.begin() + ext_get_idx(), std::vector<int>{});
    return *it;
}
#endif

#ifdef TEST_NONEMPTY_ESCAPING_FILL_BAD
void test_nonempty_escaping_fill_bad(std::vector<std::function<int()>>& out) {
    int x = 42;
    std::fill(out.begin(), out.end(), [&x] { return x; });
}
#endif

#ifdef TEST_NONEMPTY_BACK_INSERTER_COPY_BAD
int test_nonempty_back_inserter_copy_bad() {
    std::vector<int> src{1};
    std::vector<int> dst{2};
    auto it = dst.begin();
    std::copy(src.begin(), src.end(), std::back_inserter(dst));
    return *it;
}
#endif

int ok_cases(bool cond,
             std::array<std::shared_ptr<std::vector<int>>, 1>& param_arr,
             std::vector<std::shared_ptr<std::vector<int>>>& param_vec,
             std::vector<std::function<int()>>& escaping_cbs) {
    int acc = 0;

    // 1. Member & element container size facts retained across CFG join.
    {
        Holder h;
        if (cond) {
            h.owners.push_back(nullptr);
        } else {
            h.owners.push_back(nullptr);
            h.owners.push_back(nullptr);
        }
        auto p = std::make_shared<std::vector<int>>(1, 1);
        auto it = p->begin();
        std::fill(h.owners.begin(), h.owners.end(), p);
        p.reset();
        acc += *it;
    }
    {
        DualHolder h;
        h.a.resize(1);
        h.b.resize(2);
        if (cond) {
            h.a.push_back(nullptr);
        } else {
            h.b.push_back(nullptr);
        }
        auto p1 = std::make_shared<std::vector<int>>(1, 2);
        auto p2 = std::make_shared<std::vector<int>>(1, 3);
        auto it1 = p1->begin();
        auto it2 = p2->begin();
        std::fill(h.a.begin(), h.a.end(), p1);
        std::fill(h.b.begin(), h.b.end(), p2);
        p1.reset();
        p2.reset();
        acc += *it1 + *it2;
    }
    {
        std::array<std::vector<std::shared_ptr<std::vector<int>>>, 2> buckets;
        if (cond) {
            buckets[0].resize(1);
        } else {
            buckets[0].resize(2);
        }
        auto p = std::make_shared<std::vector<int>>(1, 4);
        auto it = p->begin();
        std::fill(buckets[0].begin(), buckets[0].end(), p);
        p.reset();
        acc += *it;
    }

    // 2. Self-referential shared-pointer fills, assigns, and partial self-copies.
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners{
            std::make_shared<std::vector<int>>(1, 10)};
        auto it = owners[0]->begin();
        std::fill(owners.begin(), owners.end(), owners[0]);
        acc += *it;
    }
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners{
            std::make_shared<std::vector<int>>(1, 11)};
        auto it = owners[0]->begin();
        std::fill_n(owners.begin(), 1, owners[0]);
        acc += *it;
    }
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners{
            std::make_shared<std::vector<int>>(1, 12)};
        auto it = owners[0]->begin();
        std::ranges::fill(owners, owners[0]);
        acc += *it;
    }
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners{
            std::make_shared<std::vector<int>>(1, 13)};
        auto it = owners[0]->begin();
        owners.fill(owners[0]);
        acc += *it;
    }
    {
        auto it = param_arr[0]->begin();
        param_arr.fill(param_arr[0]);
        acc += *it;
    }
    {
        auto it = param_vec[0]->begin();
        std::fill(param_vec.begin(), param_vec.end(), param_vec[0]);
        acc += *it;
    }
    {
        std::vector<std::shared_ptr<std::vector<int>>> owners = {
            std::make_shared<std::vector<int>>(1, 14)};
        auto it = owners[0]->begin();
        std::fill(owners.begin(), owners.end(), owners[0]);
        std::fill(owners.begin(), owners.end(), *owners.begin());
        std::fill(owners.begin(), owners.end(), owners.front());
        std::fill(owners.begin(), owners.end(), owners.back());
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 15);
        std::vector<std::shared_ptr<std::vector<int>>> owners(2);
        owners[0] = p;
        p.reset();
        auto it = owners[0]->begin();
        std::fill(owners.begin(), owners.end(), owners[0]);
        owners[0].reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 16);
        std::vector<std::shared_ptr<std::vector<int>>> owners = {p};
        p.reset();
        auto it = owners[0]->begin();
        owners.assign(1, owners[0]);
        owners.assign({owners[0]});
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 17);
        std::array<std::shared_ptr<std::vector<int>>, 2> owners{p, nullptr};
        p.reset();
        auto it = owners[0]->begin();
        std::copy(owners.begin(), owners.begin() + 1, owners.begin() + 1);
        acc += *it;
    }

    // 3. Provably empty iterator/range no-ops across algorithms and capture propagation.
    {
        std::vector<std::vector<int>> v{{42}};
        auto it = v[0].begin();
        auto vit = v.begin();
        std::fill(v.begin(), v.begin(), std::vector<int>{});
        std::fill(v.end(), v.end(), std::vector<int>{});
        std::fill(v.rbegin(), v.rbegin(), std::vector<int>{});
        std::fill(v.data(), v.data(), std::vector<int>{});
        std::fill(vit, vit, std::vector<int>{});
        std::fill(v.begin() + 1, std::next(v.begin(), 1), std::vector<int>{});
        std::fill(v.begin(), v.begin() + 0, std::vector<int>{});
        std::fill(&v[0], &v[0], std::vector<int>{});
        std::ranges::fill(v.begin(), v.begin(), std::vector<int>{});
        std::generate(v.begin(), v.begin(), [] { return std::vector<int>{}; });
        std::replace(v.begin(), v.begin(), std::vector<int>{}, std::vector<int>{});
        (void)std::remove(v.begin(), v.begin(), std::vector<int>{});
        std::destroy(v.begin(), v.begin());
        std::destroy_n(v.begin(), 0);
        acc += *it;
    }
    {
        std::vector<std::vector<int>> src{{1}};
        std::vector<std::vector<int>> dst{{2}};
        auto sit = src[0].begin();
        auto dit = dst[0].begin();
        auto d_outer = dst.begin();
        std::copy(src.begin(), src.begin(), dst.begin());
        std::copy(src.begin(), src.begin(), std::back_inserter(dst));
        std::move(src.begin(), src.begin(), dst.begin());
        std::transform(src.begin(), src.begin(), dst.begin(),
                       [](const std::vector<int>& x) { return x; });

        std::vector<std::vector<int>> empty_src;
        std::copy(empty_src.begin(), empty_src.end(), std::back_inserter(dst));
        std::array<std::vector<int>, 0> empty_arr{};
        std::ranges::copy(empty_arr, std::back_inserter(dst));
        std::span<std::vector<int>, 0> empty_span{};
        std::ranges::copy(empty_span, std::back_inserter(dst));

        acc += *sit + *dit + (*d_outer)[0];
    }
    {
        int x = 99;
        std::function<int()> cb;
        cb = [&x] { return x; };
        std::fill(escaping_cbs.begin(), escaping_cbs.begin(), [&x] { return x; });
        std::array<std::function<int()>, 0> a0{};
        a0.fill(cb);
        std::ranges::fill(a0, [&x] { return x; });
        std::span<std::function<int()>, 0> sp0{};
        std::ranges::fill(sp0, [&x] { return x; });
        std::vector<std::function<int()>> empty_v;
        std::fill(empty_v.begin(), empty_v.end(), [&x] { return x; });
    }

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <algorithm>\n#include <memory>\n#include <ranges>\n#include <span>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        esc_msg = 'escaping lambda captures local variable or this by reference'
        cases = [
            ('-DTEST_MEMBER_JOIN_ONE_ARM_BAD', inv_msg),
            ('-DTEST_DUAL_MEMBER_JOIN_SIBLING_BAD', inv_msg),
            ('-DTEST_SELF_FILL_NULL_OVERWRITE_BAD', inv_msg),
            ('-DTEST_ARRAY_SELF_FILL_NULL_BAD', inv_msg),
            ('-DTEST_SELF_FILL_THEN_RESET_BAD', inv_msg),
            ('-DTEST_SELF_FILL_THEN_CLEAR_BAD', inv_msg),
            ('-DTEST_SELF_ASSIGN_ZERO_BAD', inv_msg),
            ('-DTEST_SELF_ASSIGN_RUNTIME_BAD', inv_msg),
            ('-DTEST_DISTINCT_IT_VARS_BAD', inv_msg),
            ('-DTEST_SIDE_EFFECT_IT_BAD', inv_msg),
            ('-DTEST_NONEMPTY_ESCAPING_FILL_BAD', esc_msg),
            ('-DTEST_NONEMPTY_BACK_INSERTER_COPY_BAD', inv_msg),
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define, expected_msg in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(expected_msg, out)
    def test_lifetime_ext_r50_lifetime_extended_temp_storage(self) -> None:
        src = self.root / 'r50_lifetime_extended_temp_storage.cc'
        src.write_text(r'''
#include <array>
#include <functional>
#include <iterator>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

struct Holder {
    std::vector<int> v;
    int x = 0;
};
Holder make_holder();

struct Inner {
    std::vector<int> v;
    int x = 0;
};
struct Outer {
    Inner inner;
};
Outer make_outer();

struct Base {
    std::vector<int> v;
};
struct Derived : Base {};
Derived make_derived();

struct ArrHolder {
    std::vector<int> arr[2];
};
ArrHolder make_arr_holder();

struct SpHolder {
    std::unique_ptr<int> up;
    std::shared_ptr<int> sp;
};
SpHolder make_sp_holder();

struct PairHolder {
    std::pair<std::vector<int>, int> p;
};
PairHolder make_pair_holder();

struct SpPairHolder {
    std::pair<std::unique_ptr<int>, int> p;
};
SpPairHolder make_sp_pair_holder();

struct [[clang::annotate("safecpp.allow_view_field")]] RefHolder {
    std::vector<int>& ref;
};
RefHolder make_ref_holder(std::vector<int>& o);

extern std::vector<int> g_vec;
void side_effect();

int run_cases(std::vector<int>& outer,
              std::string& outer_str,
              const Holder& outer_holder,
              const Outer& outer_nested,
              std::pair<std::vector<int>, int>& outer_pair,
              Inner& outer_inner,
              std::pair<std::unique_ptr<int>, int>& outer_sp_pair,
              std::unique_ptr<int>& outer_up,
              bool cond) {
    int acc = 0;

#ifdef TEST_VEC_LREF_BAD
    {
        const int* p = nullptr;
        {
            const auto& v = std::vector<int>{42};
            p = v.data();
        }
        acc += *p;
    }
#endif

#ifdef TEST_VEC_RREF_BAD
    {
        const int* p = nullptr;
        {
            auto&& v = std::vector<int>{42};
            p = v.data();
        }
        acc += *p;
    }
#endif

#ifdef TEST_VEC_BEGIN_BAD
    {
        std::vector<int>::const_iterator it;
        {
            const auto& v = std::vector<int>{42};
            it = v.begin();
        }
        acc += *it;
    }
#endif

#ifdef TEST_VEC_SPAN_BAD
    {
        std::span<const int> sp;
        {
            const auto& v = std::vector<int>{42};
            sp = std::span(v);
        }
        acc += sp[0];
    }
#endif

#ifdef TEST_STR_SV_BAD
    {
        std::string_view sv;
        {
            const auto& s = std::string("hello world long string");
            sv = s;
        }
        acc += sv[0];
    }
#endif

#ifdef TEST_STD_ARRAY_BAD
    {
        const int* p = nullptr;
        {
            const auto& arr = std::array<int, 2>{1, 2};
            p = arr.data();
        }
        acc += *p;
    }
#endif

#ifdef TEST_C_ARRAY_STD_DATA_BAD
    {
        const int* p = nullptr;
        {
            const int (&arr)[2] = {1, 2};
            p = std::data(arr);
        }
        acc += *p;
    }
#endif

#ifdef TEST_STRUCT_MEMBER_BAD
    {
        const int* p = nullptr;
        {
            const auto& obj = Holder{{42}, 1};
            p = obj.v.data();
        }
        acc += *p;
    }
#endif

#ifdef TEST_SUBOBJECT_MEMBER_BAD
    {
        const int* p = nullptr;
        {
            const auto& sub = make_holder().v;
            p = sub.data();
        }
        acc += *p;
    }
#endif

#ifdef TEST_DERIVED_TO_BASE_BAD
    {
        const int* p = nullptr;
        {
            const Base& b = make_derived();
            p = b.v.data();
        }
        acc += *p;
    }
#endif

#ifdef TEST_SUBOBJECT_ARRAY_ELEM_BAD
    {
        const int* p = nullptr;
        {
            const auto& elem = make_arr_holder().arr[0];
            p = elem.data();
        }
        acc += *p;
    }
#endif

#ifdef TEST_SUBOBJECT_UNIQUE_PTR_BAD
    {
        const int* p = nullptr;
        {
            const auto& up = make_sp_holder().up;
            p = up.get();
        }
        acc += *p;
    }
#endif

#ifdef TEST_DECOMP_SUBOBJECT_BAD
    {
        const int* p = nullptr;
        {
            const auto& [a, b] = make_outer().inner;
            p = a.data();
        }
        acc += *p;
    }
#endif

#ifdef TEST_PARTIAL_COND_EXT_BAD
    {
        const int* p = nullptr;
        {
            auto&& v = cond ? std::move(outer) : make_holder().v;
            p = v.data();
        }
        acc += *p;
    }
#endif

#ifdef TEST_PARTIAL_COND_DECOMP_PAIR_BAD
    {
        const int* p = nullptr;
        {
            auto&& [a, b] = cond ? std::move(outer_pair) : make_pair_holder().p;
            p = a.data();
        }
        acc += *p;
    }
#endif

#ifdef TEST_PARTIAL_COND_DECOMP_STRUCT_BAD
    {
        const int* p = nullptr;
        {
            auto&& [v, x] = cond ? std::move(outer_inner) : make_outer().inner;
            p = v.data();
        }
        acc += *p;
    }
#endif

#ifdef TEST_PARTIAL_COND_DECOMP_CB_BAD
    {
        std::function<int()> cb;
        {
            auto&& [a, b] = cond ? std::move(outer_pair) : make_pair_holder().p;
            cb = [&a]() { return a[0]; };
        }
        acc += cb();
    }
#endif

#ifdef TEST_PARTIAL_COND_DECOMP_INIT_CB_BAD
    {
        std::function<int()> cb;
        {
            auto&& [a, b] = cond ? std::move(outer_pair) : make_pair_holder().p;
            cb = [p = a.data()]() { return *p; };
        }
        acc += cb();
    }
#endif

#ifdef TEST_CB_CAP_EXT_TEMP_BAD
    {
        std::function<int()> cb;
        {
            const auto& v = std::vector<int>{42};
            cb = [p = v.data()]() { return *p; };
        }
        acc += cb();
    }
#endif

#ifdef TEST_EXT_PAIR_ITER_MUTATED_BAD
    {
        const auto& pr = std::pair<std::vector<int>::iterator, int>{outer.begin(), 1};
        outer.push_back(99);
        acc += *pr.first;
    }
#endif

    // Negative controls (all must remain clean).
    {
        std::vector<int> local_outer{42};
        const int* p = nullptr;
        {
            const auto& ref = local_outer;
            p = ref.data();
        }
        acc += *p;
    }
    {
        const int* p = nullptr;
        {
            const auto& ref = outer;
            p = ref.data();
        }
        acc += *p;
    }
    {
        const int* p = nullptr;
        {
            auto&& ref = std::move(outer);
            p = ref.data();
        }
        acc += *p;
    }
    {
        const int* p = nullptr;
        {
            const auto& ref = g_vec;
            p = ref.data();
        }
        acc += *p;
    }
    {
        const int* p = nullptr;
        {
            const auto& ref = outer_holder.v;
            p = ref.data();
        }
        acc += *p;
    }
    {
        const auto& v = std::vector<int>{42};
        const int* p = v.data();
        acc += *p;
    }
    {
        const char* p = nullptr;
        {
            const auto& sv = std::string_view(outer_str);
            p = sv.data();
        }
        acc += *p;
    }
    {
        const int* p = nullptr;
        {
            const auto& sp = std::span(outer);
            p = sp.data();
        }
        acc += *p;
    }
    {
        const auto& v_copy = std::vector<int>(outer.begin(), outer.end());
        outer.push_back(99);
        acc += v_copy[0];
    }
    {
        const int* p = nullptr;
        {
            const auto& h = RefHolder{outer};
            p = h.ref.data();
        }
        acc += *p;
    }
    {
        const int* p = nullptr;
        {
            const auto& hr = make_ref_holder(outer).ref;
            p = hr.data();
        }
        acc += *p;
    }
    {
        const int* p = nullptr;
        {
            const auto& [a, b] = outer_nested.inner;
            p = a.data();
        }
        acc += *p;
    }
    {
        const int* p = nullptr;
        {
            const auto& [a, b] = std::pair<std::vector<int>&, int>{outer, 1};
            p = a.data();
        }
        acc += *p;
    }
    {
        std::shared_ptr<int> keep;
        const int* p = nullptr;
        {
            const auto& sp = std::make_shared<int>(42);
            keep = sp;
            p = sp.get();
        }
        acc += *p;
    }
    {
        const int* q = outer.data();
        {
            auto&& v = cond ? std::move(outer) : make_holder().v;
            (void)v;
        }
        acc += *q;
    }
    {
        const int* q = outer_up.get();
        {
            auto&& up = cond ? std::move(outer_up) : make_sp_holder().up;
            (void)up;
        }
        acc += *q;
    }
    {
        const int* q = outer_pair.first.data();
        {
            auto&& [a, b] = cond ? std::move(outer_pair) : make_pair_holder().p;
            (void)a;
        }
        acc += *q;
    }
    {
        const int* q = outer_inner.v.data();
        {
            auto&& [v, x] = cond ? std::move(outer_inner) : make_outer().inner;
            (void)v;
        }
        acc += *q;
    }
    {
        const int* q = outer_sp_pair.first.get();
        {
            auto&& [sp, n] = cond ? std::move(outer_sp_pair) : make_sp_pair_holder().p;
            (void)sp;
        }
        acc += *q;
    }
    {
        std::function<int()> cb;
        {
            auto& [a, b] = outer_pair;
            cb = [&a]() { return a[0]; };
        }
        acc += cb();
    }
    {
        std::function<int()> cb;
        {
            const auto& ref = outer;
            cb = [&]() { return ref[0]; };
        }
        acc += cb();
    }

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <array>\n#include <memory>\n#include <span>\n#include <string_view>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        esc_msg = 'escaping lambda captures local variable or this by reference'
        cases = [
            ('-DTEST_VEC_LREF_BAD', inv_msg),
            ('-DTEST_VEC_RREF_BAD', inv_msg),
            ('-DTEST_VEC_BEGIN_BAD', inv_msg),
            ('-DTEST_VEC_SPAN_BAD', inv_msg),
            ('-DTEST_STR_SV_BAD', inv_msg),
            ('-DTEST_STD_ARRAY_BAD', inv_msg),
            ('-DTEST_C_ARRAY_STD_DATA_BAD', inv_msg),
            ('-DTEST_STRUCT_MEMBER_BAD', inv_msg),
            ('-DTEST_SUBOBJECT_MEMBER_BAD', inv_msg),
            ('-DTEST_DERIVED_TO_BASE_BAD', inv_msg),
            ('-DTEST_SUBOBJECT_ARRAY_ELEM_BAD', inv_msg),
            ('-DTEST_SUBOBJECT_UNIQUE_PTR_BAD', inv_msg),
            ('-DTEST_DECOMP_SUBOBJECT_BAD', inv_msg),
            ('-DTEST_PARTIAL_COND_EXT_BAD', inv_msg),
            ('-DTEST_PARTIAL_COND_DECOMP_PAIR_BAD', inv_msg),
            ('-DTEST_PARTIAL_COND_DECOMP_STRUCT_BAD', inv_msg),
            ('-DTEST_PARTIAL_COND_DECOMP_CB_BAD', esc_msg),
            ('-DTEST_PARTIAL_COND_DECOMP_INIT_CB_BAD', esc_msg),
            ('-DTEST_CB_CAP_EXT_TEMP_BAD', esc_msg),
            ('-DTEST_EXT_PAIR_ITER_MUTATED_BAD', inv_msg),
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define, expected_msg in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(expected_msg, out)
    def test_lifetime_ext_stdlib_permutation_algorithms(self):
        src = self.root / 'lifetime_ext_permutations.cc'
        src.write_text('''#include <algorithm>
#include <array>
#include <functional>
#include <list>
#include <memory>
#include <random>
#include <ranges>
#include <string>
#include <string_view>
#include <vector>

struct Box {
    std::vector<int> inner;
    std::vector<int> other;
};

struct StrAndVec {
    std::vector<int> vec;
    std::string str;
};

void sink_sv(std::string_view);

#ifdef TEST_CODEX_REVERSE_REPRO_BAD
int bad_codex_reverse_repro() {
    std::vector<std::vector<int>> v{{42}, {7}};
    auto it = v[0].begin();
    std::reverse(v.begin(), v.end());
    v[1].reserve(v[1].capacity() + 1);
    return *it;
}
#endif

#ifdef TEST_SORT_BAD
int bad_sort() {
    std::vector<std::vector<int>> v{{42}, {7}};
    auto it = v[0].begin();
    std::sort(v.begin(), v.end());
    v[1].reserve(v[1].capacity() + 1);
    return *it;
}
#endif

#ifdef TEST_STABLE_SORT_BAD
int bad_stable_sort() {
    std::vector<std::vector<int>> v{{42}, {7}};
    auto it = v[0].begin();
    std::stable_sort(v.begin(), v.end());
    v[1].clear();
    return *it;
}
#endif

#ifdef TEST_ROTATE_BAD
int bad_rotate() {
    std::vector<std::vector<int>> v{{42}, {7}};
    auto it = v[0].begin();
    std::rotate(v.begin(), v.begin() + 1, v.end());
    v[1].reserve(v[1].capacity() + 1);
    return *it;
}
#endif

#ifdef TEST_PARTIAL_SORT_BAD
int bad_partial_sort() {
    std::vector<std::vector<int>> v{{42}, {7}};
    auto it = v[0].begin();
    std::partial_sort(v.begin(), v.begin() + 1, v.end());
    v[1].reserve(v[1].capacity() + 1);
    return *it;
}
#endif

#ifdef TEST_NTH_ELEMENT_BAD
int bad_nth_element() {
    std::vector<std::vector<int>> v{{42}, {7}};
    auto it = v[0].begin();
    std::nth_element(v.begin(), v.begin() + 1, v.end());
    v[1].reserve(v[1].capacity() + 1);
    return *it;
}
#endif

#ifdef TEST_PARTITION_BAD
int bad_partition() {
    std::vector<std::vector<int>> v{{42}, {7}};
    auto it = v[0].begin();
    std::partition(v.begin(), v.end(), [](const auto& x) { return x[0] < 10; });
    v[1].reserve(v[1].capacity() + 1);
    return *it;
}
#endif

#ifdef TEST_NEXT_PERM_BAD
int bad_next_perm() {
    std::vector<std::vector<int>> v{{7}, {42}};
    auto it = v[0].begin();
    std::next_permutation(v.begin(), v.end());
    v[1].reserve(v[1].capacity() + 1);
    return *it;
}
#endif

#ifdef TEST_HEAP_BAD
int bad_heap() {
    std::vector<std::vector<int>> v{{7}, {42}};
    auto it = v[0].begin();
    std::make_heap(v.begin(), v.end());
    std::pop_heap(v.begin(), v.end());
    v[1].reserve(v[1].capacity() + 1);
    return *it;
}
#endif

#ifdef TEST_SHUFFLE_BAD
int bad_shuffle() {
    std::vector<std::vector<int>> v{{42}, {7}};
    auto it = v[0].begin();
    std::mt19937 rng(1);
    std::shuffle(v.begin(), v.end(), rng);
    v[1].reserve(v[1].capacity() + 1);
    return *it;
}
#endif

#ifdef TEST_RANGES_REVERSE_BAD
int bad_ranges_reverse() {
    std::vector<std::vector<int>> v{{42}, {7}};
    auto it = v[0].begin();
    std::ranges::reverse(v);
    v[1].reserve(v[1].capacity() + 1);
    return *it;
}
#endif

#ifdef TEST_RANGES_SORT_BAD
int bad_ranges_sort() {
    std::vector<std::vector<int>> v{{42}, {7}};
    auto it = v[0].begin();
    std::ranges::sort(v);
    v[1].reserve(v[1].capacity() + 1);
    return *it;
}
#endif

#ifdef TEST_RANGES_ROTATE_BAD
int bad_ranges_rotate() {
    std::vector<std::vector<int>> v{{42}, {7}};
    auto it = v[0].begin();
    std::ranges::rotate(v, v.begin() + 1);
    v[1].reserve(v[1].capacity() + 1);
    return *it;
}
#endif

#ifdef TEST_SWAP_RANGES_SAME_BAD
int bad_swap_ranges_same() {
    std::vector<std::vector<int>> v{{42}, {7}};
    auto it = v[0].begin();
    std::swap_ranges(v.begin(), v.begin() + 1, v.begin() + 1);
    v[1].reserve(v[1].capacity() + 1);
    return *it;
}
#endif

#ifdef TEST_SWAP_RANGES_DISTINCT_BAD
int bad_swap_ranges_distinct() {
    std::vector<std::vector<int>> v1{{42}};
    std::vector<std::vector<int>> v2{{7}};
    auto it = v1[0].begin();
    std::swap_ranges(v1.begin(), v1.end(), v2.begin());
    v2[0].reserve(v2[0].capacity() + 1);
    return *it;
}
#endif

#ifdef TEST_SWAP_RANGES_SCOPE_EXIT_BAD
int bad_swap_ranges_scope_exit() {
    std::vector<std::vector<int>> v1{{42}};
    auto it = v1[0].begin();
    {
        std::vector<std::vector<int>> v2{{7}};
        std::ranges::swap_ranges(v1, v2);
    }
    return *it;
}
#endif

#ifdef TEST_NESTED_BOX_BAD
int bad_nested_box() {
    std::vector<Box> v{{{42}, {1}}, {{7}, {2}}};
    auto it = v[0].inner.begin();
    std::reverse(v.begin(), v.end());
    v[1].inner.reserve(v[1].inner.capacity() + 1);
    return *it;
}
#endif

#ifdef TEST_STD_ARRAY_BAD
int bad_std_array() {
    std::array<std::vector<int>, 2> a{{{42}, {7}}};
    auto it = a[0].begin();
    std::reverse(a.begin(), a.end());
    a[1].reserve(a[1].capacity() + 1);
    return *it;
}
#endif

#ifdef TEST_STRING_SSO_BAD
void bad_string_sso() {
    std::vector<std::string> v{"hi", "yo"};
    std::string_view sv = v[0];
    std::reverse(v.begin(), v.end());
    sink_sv(sv);
}
#endif

#ifdef TEST_SHARED_PTR_REVERSE_RESET_BAD
int bad_shared_ptr_reverse_reset() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    std::vector<std::shared_ptr<std::vector<int>>> owners;
    owners.push_back(p);
    owners.push_back(std::make_shared<std::vector<int>>(1, 7));
    auto it = p->begin();
    p.reset();
    std::reverse(owners.begin(), owners.end());
    owners[1].reset();
    return *it;
}
#endif

#ifdef TEST_SHARED_PTR_ITER_SWAP_RESET_BAD
int bad_shared_ptr_iter_swap_reset() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    std::vector<std::shared_ptr<std::vector<int>>> owners1;
    std::vector<std::shared_ptr<std::vector<int>>> owners2;
    owners1.push_back(p);
    owners2.push_back(std::make_shared<std::vector<int>>(1, 7));
    auto it = p->begin();
    p.reset();
    std::iter_swap(owners1.begin(), owners2.begin());
    owners2[0].reset();
    return *it;
}
#endif

#ifdef TEST_CALLBACK_ARRAY_REVERSE_BAD
std::function<int()> bad_callback_array_reverse() {
    int x = 42;
    std::array<std::function<int()>, 2> cbs;
    cbs[0] = [&x] { return x; };
    cbs[1] = [] { return 1; };
    std::reverse(cbs.begin(), cbs.end());
    return cbs[1];
}
#endif

#ifdef TEST_CALLBACK_ARRAY_ITER_SWAP_BAD
std::function<int()> bad_callback_array_iter_swap() {
    int x = 42;
    std::array<std::function<int()>, 2> cbs;
    cbs[0] = [&x] { return x; };
    cbs[1] = [] { return 1; };
    std::ranges::iter_swap(cbs.begin(), cbs.begin() + 1);
    return cbs[1];
}
#endif

#ifdef TEST_LIST_REVERSE_BAD
int bad_list_reverse() {
    std::list<std::vector<int>> l;
    l.push_back({42});
    l.push_back({7});
    auto it = l.front().begin();
    l.reverse();
    l.back().reserve(l.back().capacity() + 1);
    return *it;
}
#endif

int ok_permutations_all() {
    int acc = 0;

    std::vector<std::vector<int>> v{{42}, {7}};
    auto it = v[0].begin();
    auto outer = v.begin();
    std::reverse(v.begin(), v.end());
    std::sort(v.begin(), v.end());
    std::rotate(v.begin(), v.begin() + 1, v.end());
    std::ranges::reverse(v);
    std::ranges::sort(v);
    acc += *it + static_cast<int>(outer->size());

    std::vector<int> prim{2, 1};
    auto pit = prim.begin();
    std::sort(prim.begin(), prim.end());
    std::ranges::reverse(prim);
    acc += *pit;

    std::vector<std::vector<int>> emp{{42}, {7}};
    auto it_emp = emp[0].begin();
    std::reverse(emp.begin(), emp.begin());
    std::reverse(emp.begin(), emp.begin() + 1);
    std::rotate(emp.begin(), emp.begin(), emp.end());
    emp[1].reserve(emp[1].capacity() + 1);
    acc += *it_emp;

    std::vector<Box> boxes{{{42}, {1}}, {{7}, {2}}};
    auto it_box = boxes[0].inner.begin();
    std::reverse(boxes.begin(), boxes.end());
    boxes[1].other.reserve(boxes[1].other.capacity() + 1);
    acc += *it_box;

    std::vector<StrAndVec> mixed{{{42}, "hi"}, {{7}, "yo"}};
    auto it_mvec = mixed[0].vec.begin();
    std::reverse(mixed.begin(), mixed.end());
    acc += *it_mvec;

    auto p = std::make_shared<std::vector<int>>(1, 42);
    std::vector<std::shared_ptr<std::vector<int>>> owners;
    owners.push_back(p);
    owners.push_back(std::make_shared<std::vector<int>>(1, 7));
    auto it_sp = p->begin();
    std::reverse(owners.begin(), owners.end());
    p.reset();
    acc += *it_sp;

    std::vector<std::vector<int>> s1{{42}};
    auto& slot_ref = s1[0];
    {
        std::vector<std::vector<int>> s2{{7}};
        std::ranges::swap_ranges(s1, s2);
    }
    acc += slot_ref[0];

    std::list<std::string> ls;
    ls.push_back("hi");
    ls.push_back("yo");
    std::string_view sv_ls = ls.front();
    ls.reverse();
    sink_sv(sv_ls);

    int x = 1;
    std::array<std::function<int()>, 2> cbs = {[x] { return x; }, [] { return 2; }};
    std::reverse(cbs.begin(), cbs.end());
    acc += cbs[1]();

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <algorithm>\n#include <ranges>\n#include <vector>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        esc_msg = 'escaping lambda captures local variable or this by reference'
        cases = [
            ('-DTEST_CODEX_REVERSE_REPRO_BAD', inv_msg),
            ('-DTEST_SORT_BAD', inv_msg),
            ('-DTEST_STABLE_SORT_BAD', inv_msg),
            ('-DTEST_ROTATE_BAD', inv_msg),
            ('-DTEST_PARTIAL_SORT_BAD', inv_msg),
            ('-DTEST_NTH_ELEMENT_BAD', inv_msg),
            ('-DTEST_PARTITION_BAD', inv_msg),
            ('-DTEST_NEXT_PERM_BAD', inv_msg),
            ('-DTEST_HEAP_BAD', inv_msg),
            ('-DTEST_SHUFFLE_BAD', inv_msg),
            ('-DTEST_RANGES_REVERSE_BAD', inv_msg),
            ('-DTEST_RANGES_SORT_BAD', inv_msg),
            ('-DTEST_RANGES_ROTATE_BAD', inv_msg),
            ('-DTEST_SWAP_RANGES_SAME_BAD', inv_msg),
            ('-DTEST_SWAP_RANGES_DISTINCT_BAD', inv_msg),
            ('-DTEST_SWAP_RANGES_SCOPE_EXIT_BAD', inv_msg),
            ('-DTEST_NESTED_BOX_BAD', inv_msg),
            ('-DTEST_STD_ARRAY_BAD', inv_msg),
            ('-DTEST_STRING_SSO_BAD', inv_msg),
            ('-DTEST_SHARED_PTR_REVERSE_RESET_BAD', inv_msg),
            ('-DTEST_SHARED_PTR_ITER_SWAP_RESET_BAD', inv_msg),
            ('-DTEST_CALLBACK_ARRAY_REVERSE_BAD', esc_msg),
            ('-DTEST_CALLBACK_ARRAY_ITER_SWAP_BAD', esc_msg),
            ('-DTEST_LIST_REVERSE_BAD', inv_msg),
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define, expected_msg in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(expected_msg, out)
    def test_lifetime_ext_real_stl_permutation_sizes_and_move_states(self):
        src = self.root / 'perm_sizes_and_moves_stl.cc'
        src.write_text('''#include <algorithm>
#include <array>
#include <memory>
#include <ranges>
#include <span>
#include <string>
#include <utility>
#include <vector>

#ifdef TEST_CODEX_FINDING1_REVERSE_SIZE_BAD
int bad_codex_f1() {
    std::vector<std::vector<std::vector<int>>> v(2);
    v[0].clear();
    v[1].push_back(std::vector<int>(1, 42));
    std::reverse(v.begin(), v.end());
    auto it = v[0][0].begin();
    std::fill(v[0].begin(), v[0].end(), std::vector<int>{});
    return *it;
}
#endif

#ifdef TEST_FINDING1_SORT_SIZE_BAD
int bad_f1_sort() {
    std::vector<std::vector<std::vector<int>>> v(2);
    v[0].clear();
    v[1].push_back(std::vector<int>(1, 42));
    std::sort(v.begin(), v.end());
    auto it = v[0][0].begin();
    std::fill(v[0].begin(), v[0].end(), std::vector<int>{});
    return *it;
}
#endif

#ifdef TEST_FINDING1_SWAP_RANGES_SIZE_BAD
int bad_f1_swap_ranges() {
    std::vector<std::vector<std::vector<int>>> a(1);
    std::vector<std::vector<std::vector<int>>> b(1);
    a[0].clear();
    b[0].push_back(std::vector<int>(1, 42));
    std::swap_ranges(a.begin(), a.end(), b.begin());
    auto it = a[0][0].begin();
    std::fill(a[0].begin(), a[0].end(), std::vector<int>{});
    return *it;
}
#endif

#ifdef TEST_FINDING1_ITER_SWAP_SIZE_BAD
int bad_f1_iter_swap() {
    std::vector<std::vector<std::vector<int>>> v(2);
    v[0].clear();
    v[1].push_back(std::vector<int>(1, 42));
    std::iter_swap(v.begin(), v.begin() + 1);
    auto it = v[0][0].begin();
    std::fill(v[0].begin(), v[0].end(), std::vector<int>{});
    return *it;
}
#endif

#ifdef TEST_FINDING1_FILL_SIZE_BAD
int bad_f1_fill() {
    std::vector<std::vector<std::vector<int>>> v(1);
    v[0].clear();
    std::vector<std::vector<int>> nonempty(1, std::vector<int>(1, 42));
    std::fill(v.begin(), v.end(), nonempty);
    auto it = v[0][0].begin();
    std::fill(v[0].begin(), v[0].end(), std::vector<int>{});
    return *it;
}
#endif

#ifdef TEST_CODEX_FINDING2_REVERSE_MOVE_BAD
int bad_codex_f2() {
    std::array<std::unique_ptr<int>, 2> a = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto taken = std::move(a[0]);
    std::reverse(a.begin(), a.end());
    return *a[1];
}
#endif

#ifdef TEST_FINDING2_RANGES_REVERSE_MOVE_BAD
int bad_f2_ranges_reverse() {
    std::array<std::unique_ptr<int>, 2> a = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto taken = std::move(a[0]);
    std::ranges::reverse(a);
    return *a[1];
}
#endif

#ifdef TEST_FINDING2_ITER_SWAP_MOVE_BAD
int bad_f2_iter_swap() {
    std::array<std::unique_ptr<int>, 2> a = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto taken = std::move(a[0]);
    std::iter_swap(a.begin(), a.begin() + 1);
    return *a[1];
}
#endif

#ifdef TEST_FINDING2_SORT_MOVE_BAD
int bad_f2_sort() {
    std::array<std::unique_ptr<int>, 2> a = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto taken = std::move(a[0]);
    std::sort(a.begin(), a.end());
    return *a[1];
}
#endif

#ifdef TEST_FINDING2_PARTITION_MOVE_BAD
int bad_f2_partition() {
    std::array<std::unique_ptr<int>, 2> a = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto taken = std::move(a[0]);
    (void)std::partition(a.begin(), a.end(), [](const std::unique_ptr<int>& p) { return !!p; });
    return *a[1];
}
#endif

#ifdef TEST_FINDING2_SWAP_RANGES_MOVE_BAD
int bad_f2_swap_ranges() {
    std::array<std::unique_ptr<int>, 2> a = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> b = {std::make_unique<int>(3), std::make_unique<int>(4)};
    auto taken = std::move(a[0]);
    std::swap_ranges(a.begin(), a.end(), b.begin());
    return *b[0];
}
#endif

#ifdef TEST_FINDING2_RUNTIME_SUBRANGE_REVERSE_MOVE_BAD
int bad_f2_runtime_subrange(int n) {
    std::array<std::unique_ptr<int>, 3> a = {std::make_unique<int>(1), std::make_unique<int>(2),
                                             std::make_unique<int>(3)};
    auto taken = std::move(a[0]);
    std::reverse(a.begin(), a.begin() + n);
    return *a[1];
}
#endif

#ifdef TEST_FINDING2_SPAN_REVERSE_MOVE_BAD
int bad_f2_span_reverse() {
    std::array<std::unique_ptr<int>, 2> a = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto taken = std::move(a[0]);
    std::span<std::unique_ptr<int>> sp(a);
    std::reverse(sp.begin(), sp.end());
    return *a[1];
}
#endif

#ifdef TEST_FINDING2_MOVE_ALGO_SRC_BAD
int bad_f2_move_algo() {
    std::array<std::unique_ptr<int>, 2> a = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> b = {std::make_unique<int>(3), std::make_unique<int>(4)};
    std::move(a.begin(), a.end(), b.begin());
    return *a[0];
}
#endif

#ifdef TEST_FINDING2_RUNTIME_SRC_COPY_BAD
std::size_t bad_f2_runtime_src_copy(const std::vector<std::string>& src) {
    std::array<std::string, 2> dst = {"hello", "world"};
    auto taken = std::move(dst[0]);
    std::copy(src.begin(), src.end(), dst.begin());
    return dst[0].size();
}
#endif

#ifdef TEST_FINDING2_RUNTIME_SRC_MOVE_BAD
int bad_f2_runtime_src_move(std::vector<std::unique_ptr<int>>& src) {
    std::array<std::unique_ptr<int>, 2> dst = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto taken = std::move(dst[0]);
    std::move(src.begin(), src.end(), dst.begin());
    return *dst[0];
}
#endif

#ifdef TEST_FINDING2_COPY_N_PARTIAL_BAD
std::size_t bad_f2_copy_n_partial(const std::vector<std::string>& src) {
    std::array<std::string, 2> dst = {"a", "b"};
    auto t0 = std::move(dst[0]);
    auto t1 = std::move(dst[1]);
    std::copy_n(src.begin(), 1, dst.begin());
    return dst[0].size() + dst[1].size();
}
#endif

int ok_r52_controls() {
    int acc = 0;

    // Outer container size retained after reverse (shared_ptr fill still sees nonempty vector).
    auto sp = std::make_shared<std::vector<int>>(1, 42);
    std::vector<std::shared_ptr<std::vector<int>>> owners(2);
    std::reverse(owners.begin(), owners.end());
    std::fill(owners.begin(), owners.end(), sp);
    auto it = sp->begin();
    sp.reset();
    acc += *it;

    // Exact Codex Finding 2 clean control: a[0] is valid after reversing a[0] (moved) & a[1] (valid).
    std::array<std::unique_ptr<int>, 2> a = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto t1 = std::move(a[0]);
    std::reverse(a.begin(), a.end());
    acc += *a[0];

    // Exact iter_swap clean control: a[0] is valid after iter_swap(begin, begin+1).
    std::array<std::unique_ptr<int>, 2> b = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto t2 = std::move(b[0]);
    std::iter_swap(b.begin(), b.begin() + 1);
    acc += *b[0];

    // Exact swap_ranges clean controls: a[0], a[1], b[1] are valid.
    std::array<std::unique_ptr<int>, 2> sw1 = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> sw2 = {std::make_unique<int>(3), std::make_unique<int>(4)};
    auto t3 = std::move(sw1[0]);
    std::swap_ranges(sw1.begin(), sw1.end(), sw2.begin());
    acc += *sw1[0] + *sw1[1] + *sw2[1];

    // Clean container with no moved elements across reverse/sort/iter_swap/swap_ranges.
    std::array<std::unique_ptr<int>, 2> c1 = {std::make_unique<int>(5), std::make_unique<int>(6)};
    std::array<std::unique_ptr<int>, 2> c2 = {std::make_unique<int>(7), std::make_unique<int>(8)};
    std::reverse(c1.begin(), c1.end());
    std::sort(c1.begin(), c1.end());
    std::iter_swap(c1.begin(), c1.begin() + 1);
    std::swap_ranges(c1.begin(), c1.end(), c2.begin());
    acc += *c1[0] + *c1[1] + *c2[0] + *c2[1];

    // Re-initialization after sort and via std::fill / std::generate / std::copy.
    std::array<std::unique_ptr<int>, 2> rs = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto t4 = std::move(rs[0]);
    std::sort(rs.begin(), rs.end());
    rs[1] = std::make_unique<int>(11);
    acc += *rs[1];

    std::array<std::shared_ptr<int>, 2> f = {std::make_shared<int>(1), std::make_shared<int>(2)};
    auto t5 = std::move(f[0]);
    std::fill(f.begin(), f.end(), std::make_shared<int>(12));
    acc += *f[0] + *f[1];

    std::array<std::unique_ptr<int>, 2> g = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto t6 = std::move(g[0]);
    std::generate(g.begin(), g.end(), [] { return std::make_unique<int>(13); });
    acc += *g[0] + *g[1];

    std::array<std::shared_ptr<int>, 2> csrc = {std::make_shared<int>(1), std::make_shared<int>(2)};
    std::array<std::shared_ptr<int>, 2> cdst = {std::make_shared<int>(3), std::make_shared<int>(4)};
    auto t7 = std::move(cdst[0]);
    std::copy(csrc.begin(), csrc.end(), cdst.begin());
    acc += *cdst[0] + *cdst[1];

    // copy_n with constant count 1 proves dst[0] is re-initialized even for unknown-size vector.
    std::vector<std::string> runtime_src;
    runtime_src.push_back("ok");
    std::array<std::string, 2> dst_cn = {"x", "y"};
    auto t8 = std::move(dst_cn[0]);
    std::copy_n(runtime_src.begin(), 1, dst_cn.begin());
    acc += static_cast<int>(dst_cn[0].size());

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <algorithm>\n#include <array>\n#include <memory>\n#include <ranges>\n#include <span>\n#include <vector>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        uam_msg = 'use of object after std::move'
        cases = [
            ('-DTEST_CODEX_FINDING1_REVERSE_SIZE_BAD', inv_msg),
            ('-DTEST_FINDING1_SORT_SIZE_BAD', inv_msg),
            ('-DTEST_FINDING1_SWAP_RANGES_SIZE_BAD', inv_msg),
            ('-DTEST_FINDING1_ITER_SWAP_SIZE_BAD', inv_msg),
            ('-DTEST_FINDING1_FILL_SIZE_BAD', inv_msg),
            ('-DTEST_CODEX_FINDING2_REVERSE_MOVE_BAD', uam_msg),
            ('-DTEST_FINDING2_RANGES_REVERSE_MOVE_BAD', uam_msg),
            ('-DTEST_FINDING2_ITER_SWAP_MOVE_BAD', uam_msg),
            ('-DTEST_FINDING2_SORT_MOVE_BAD', uam_msg),
            ('-DTEST_FINDING2_PARTITION_MOVE_BAD', uam_msg),
            ('-DTEST_FINDING2_SWAP_RANGES_MOVE_BAD', uam_msg),
            ('-DTEST_FINDING2_RUNTIME_SUBRANGE_REVERSE_MOVE_BAD', uam_msg),
            ('-DTEST_FINDING2_SPAN_REVERSE_MOVE_BAD', uam_msg),
            ('-DTEST_FINDING2_MOVE_ALGO_SRC_BAD', uam_msg),
            ('-DTEST_FINDING2_RUNTIME_SRC_COPY_BAD', uam_msg),
            ('-DTEST_FINDING2_RUNTIME_SRC_MOVE_BAD', uam_msg),
            ('-DTEST_FINDING2_COPY_N_PARTIAL_BAD', uam_msg),
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define, expected_msg in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(expected_msg, out)
    def test_lifetime_ext_real_stl_reverse_move_ranges(self):
        src = self.root / 'reverse_move_ranges_stl.cc'
        src.write_text('''#include <algorithm>
#include <array>
#include <iterator>
#include <memory>
#include <ranges>
#include <utility>
#include <vector>

#ifdef TEST_CODEX_R53_REV_MOVE_SRC0_BAD
int bad_codex_rev_move_src0() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    std::move(src.rbegin(), src.rend(), dst.begin());
    return *src[0];
}
#endif

#ifdef TEST_CODEX_R53_REV_MOVE_SRC1_BAD
int bad_codex_rev_move_src1() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    std::move(src.rbegin(), src.rend(), dst.begin());
    return *src[1];
}
#endif

#ifdef TEST_R53_PARTIAL_REV_MOVE_BAD
int bad_partial_rev_move() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    std::move(src.rbegin(), src.rbegin() + 1, dst.begin());
    return *src[1];
}
#endif

#ifdef TEST_R53_REV_MOVE_PROPAGATES_MOVED_DST1_BAD
int bad_rev_move_propagates_moved() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    auto taken = std::move(src[0]);
    std::move(src.rbegin(), src.rend(), dst.begin());
    return *dst[0] + *dst[1];
}
#endif

#ifdef TEST_R53_REV_SRC_REV_DST_BAD
int bad_rev_src_rev_dst() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    auto taken = std::move(src[0]);
    std::move(src.rbegin(), src.rend(), dst.rbegin());
    return *dst[1] + *dst[0];
}
#endif

#ifdef TEST_R53_MOVE_BACKWARD_REV_BAD
int bad_move_backward_rev() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    std::move_backward(src.rbegin(), src.rend(), dst.end());
    return *src[0];
}
#endif

#ifdef TEST_R53_MAKE_MOVE_ITER_REV_BAD
int bad_make_move_iter_rev() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    std::copy(std::make_move_iterator(src.rbegin()), std::make_move_iterator(src.rend()),
              dst.begin());
    return *src[0];
}
#endif

#ifdef TEST_R53_MAKE_REV_ITER_BAD
int bad_make_rev_iter() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    std::move(std::make_reverse_iterator(src.end()), std::make_reverse_iterator(src.begin()),
              dst.begin());
    return *src[0];
}
#endif

#ifdef TEST_R53_RANGES_MOVE_REV_BAD
int bad_ranges_move_rev() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    std::ranges::move(src.rbegin(), src.rend(), dst.begin());
    return *src[0];
}
#endif

#ifdef TEST_R53_RANGES_MOVE_BACKWARD_REV_BAD
int bad_ranges_move_backward_rev() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    std::ranges::move_backward(src.rbegin(), src.rend(), dst.end());
    return *src[0];
}
#endif

#ifdef TEST_R53_RANGES_UNINIT_MOVE_REV_BAD
int bad_ranges_uninit_move_rev() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    std::ranges::uninitialized_move(src.rbegin(), src.rend(), dst.begin(), dst.end());
    return *src[0];
}
#endif

#ifdef TEST_R53_RANGES_UNINIT_MOVE_N_REV_BAD
int bad_ranges_uninit_move_n_rev() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    std::ranges::uninitialized_move_n(src.rbegin(), 1, dst.begin(), dst.end());
    return *src[1];
}
#endif

#ifdef TEST_R53_CARR_RBEGIN_MOVE_BAD
int bad_carr_rbegin_move() {
    std::unique_ptr<int> src[2] = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::unique_ptr<int> dst[2];
    std::move(std::rbegin(src), std::rend(src), dst);
    return *src[0];
}
#endif

#ifdef TEST_R53_EXACT_VEC_PARTIAL_REV_MOVE_BAD
int bad_exact_vec_partial_rev_move() {
    std::vector<std::unique_ptr<int>> src;
    src.push_back(std::make_unique<int>(1));
    src.push_back(std::make_unique<int>(2));
    std::vector<std::unique_ptr<int>> dst(2);
    std::move(src.rbegin(), src.rbegin() + 1, dst.begin());
    return *src[0] + *src[1];
}
#endif

#ifdef TEST_R53_WHOLE_MOVED_VEC_SUBSCRIPT_ASSIGN_BAD
void bad_whole_moved_vec_subscript_assign() {
    std::vector<std::unique_ptr<int>> v;
    v.push_back(std::make_unique<int>(1));
    auto v2 = std::move(v);
    v[0] = std::make_unique<int>(2);
    (void)v2;
}
#endif

#ifdef TEST_R53_UNINIT_MOVE_N_REV_BAD
int bad_uninit_move_n_rev() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    std::uninitialized_move_n(src.rbegin(), 1, dst.begin());
    return *src[1];
}
#endif

#ifdef TEST_R53_SWAP_RANGES_REV_BAD
int bad_swap_ranges_rev() {
    std::array<std::unique_ptr<int>, 2> a = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> b = {std::make_unique<int>(3), std::make_unique<int>(4)};
    auto taken = std::move(a[0]);
    std::swap_ranges(a.rbegin(), a.rend(), b.begin());
    return *a[0] + *a[1] + *b[0] + *b[1];
}
#endif

#ifdef TEST_R53_RUNTIME_VEC_REV_MOVE_BAD
int bad_runtime_vec_rev_move(std::size_t n) {
    std::vector<std::unique_ptr<int>> src(n);
    std::vector<std::unique_ptr<int>> dst(n);
    std::move(src.rbegin(), src.rend(), dst.begin());
    return *src[0];
}
#endif

#ifdef TEST_R53_DYNAMIC_OFFSET_MOVE_BAD
int bad_dynamic_offset_move(std::ptrdiff_t i) {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    std::move(src.begin() + i, src.end(), dst.begin());
    return *src[0];
}
#endif

#ifdef TEST_R53_STORED_REV_ITER_MOVE_BAD
int bad_stored_rev_iter_move() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    auto it = src.rbegin();
    std::move(it, src.rend(), dst.begin());
    return *src[0];
}
#endif

int ok_r53_clean_controls(std::size_t n, std::ptrdiff_t i) {
    int acc = 0;

    // Partial reverse move leaves untouched src[0] valid.
    std::array<std::unique_ptr<int>, 2> psrc = {std::make_unique<int>(1),
                                                std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> pdst;
    std::move(psrc.rbegin(), psrc.rbegin() + 1, pdst.begin());
    acc += *psrc[0] + *pdst[0];

    // Partial reverse copy with make_move_iterator leaves untouched src[0] valid.
    std::array<std::unique_ptr<int>, 2> msrc = {std::make_unique<int>(1),
                                                std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> mdst;
    std::copy(std::make_move_iterator(msrc.rbegin()),
              std::make_move_iterator(msrc.rbegin() + 1), mdst.begin());
    acc += *msrc[0] + *mdst[0];

    // Non-moving std::copy(rbegin, rend, dst.begin()) leaves src valid.
    std::array<std::shared_ptr<int>, 2> csrc = {std::make_shared<int>(1),
                                                std::make_shared<int>(2)};
    std::array<std::shared_ptr<int>, 2> cdst;
    std::copy(csrc.rbegin(), csrc.rend(), cdst.begin());
    acc += *csrc[0] + *csrc[1] + *cdst[0] + *cdst[1];

    // Provably empty reverse ranges leave src valid.
    std::array<std::unique_ptr<int>, 2> esrc = {std::make_unique<int>(1),
                                                std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> edst;
    std::move(esrc.rbegin(), esrc.rbegin(), edst.begin());
    std::move(esrc.rend(), esrc.rend(), edst.begin());
    std::uninitialized_move_n(esrc.rbegin(), 0, edst.begin());
    acc += *esrc[0] + *esrc[1];

    // Destination overwritten by valid moved-in elements and re-initialized src[0] are clean.
    std::array<std::unique_ptr<int>, 2> rsrc = {std::make_unique<int>(1),
                                                std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> rdst = {std::make_unique<int>(3),
                                                std::make_unique<int>(4)};
    auto t0 = std::move(rdst[0]);
    std::move(rsrc.rbegin(), rsrc.rend(), rdst.begin());
    acc += *rdst[0] + *rdst[1];
    rsrc[0] = std::make_unique<int>(9);
    acc += *rsrc[0];

    // Propagated valid slot dst[0] stays clean when only src[0] was pre-moved.
    std::array<std::unique_ptr<int>, 2> bsrc = {std::make_unique<int>(1),
                                                std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> bdst;
    auto t1 = std::move(bsrc[0]);
    std::move(bsrc.rbegin(), bsrc.rend(), bdst.begin());
    acc += *bdst[0];

    // Runtime-sized vector: re-init, clear(), and erase() after move are clean.
    std::vector<std::unique_ptr<int>> v1(n);
    std::vector<std::unique_ptr<int>> vdst(n);
    std::move(v1.rbegin(), v1.rend(), vdst.begin());
    v1[0] = std::make_unique<int>(5);
    acc += *v1[0];
    v1.clear();
    v1.push_back(std::make_unique<int>(6));
    acc += *v1[0];

    std::vector<std::unique_ptr<int>> v2(n);
    std::move(v2.begin() + i, v2.end(), vdst.begin());
    v2.erase(v2.begin() + i, v2.end());
    acc += *v2[0];

    // Exact-size local vector partial reverse move leaves untouched v3[0] valid.
    std::vector<std::unique_ptr<int>> v3;
    v3.push_back(std::make_unique<int>(1));
    v3.push_back(std::make_unique<int>(2));
    std::vector<std::unique_ptr<int>> v3_dst(2);
    std::move(v3.rbegin(), v3.rbegin() + 1, v3_dst.begin());
    acc += *v3[0];

    return acc;
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <algorithm>\n#include <array>\n#include <iterator>\n#include <memory>\n#include <ranges>\n#include <vector>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        uam_msg = 'use of object after std::move'
        cases = [
            '-DTEST_CODEX_R53_REV_MOVE_SRC0_BAD',
            '-DTEST_CODEX_R53_REV_MOVE_SRC1_BAD',
            '-DTEST_R53_PARTIAL_REV_MOVE_BAD',
            '-DTEST_R53_REV_MOVE_PROPAGATES_MOVED_DST1_BAD',
            '-DTEST_R53_REV_SRC_REV_DST_BAD',
            '-DTEST_R53_MOVE_BACKWARD_REV_BAD',
            '-DTEST_R53_MAKE_MOVE_ITER_REV_BAD',
            '-DTEST_R53_MAKE_REV_ITER_BAD',
            '-DTEST_R53_RANGES_MOVE_REV_BAD',
            '-DTEST_R53_RANGES_MOVE_BACKWARD_REV_BAD',
            '-DTEST_R53_RANGES_UNINIT_MOVE_REV_BAD',
            '-DTEST_R53_RANGES_UNINIT_MOVE_N_REV_BAD',
            '-DTEST_R53_CARR_RBEGIN_MOVE_BAD',
            '-DTEST_R53_EXACT_VEC_PARTIAL_REV_MOVE_BAD',
            '-DTEST_R53_WHOLE_MOVED_VEC_SUBSCRIPT_ASSIGN_BAD',
            '-DTEST_R53_UNINIT_MOVE_N_REV_BAD',
            '-DTEST_R53_SWAP_RANGES_REV_BAD',
            '-DTEST_R53_RUNTIME_VEC_REV_MOVE_BAD',
            '-DTEST_R53_DYNAMIC_OFFSET_MOVE_BAD',
            '-DTEST_R53_STORED_REV_ITER_MOVE_BAD',
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(uam_msg, out)
    def test_lifetime_ext_real_stl_bind_wrappers_and_negative_algo_counts(self):
        src = self.root / 'real_stl_bind_and_neg_count.cc'
        src.write_text('''#include <algorithm>
#include <array>
#include <cstddef>
#include <functional>
#include <memory>
#include <ranges>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

int add_val(int a, int b) { return a + b; }
int add_ref(int& a, int b) { return a + b; }
int read_cref(const int& a, int b) { return a + b; }
int add_ptr(int* p) { return *p; }
int use_sv(std::string_view sv) { return static_cast<int>(sv.size()); }
int use_arr(int* p) { return p[0]; }
int g_val = 7;

struct Obj {
    int v = 1;
    int method(int y) const { return v + y; }
#ifdef TEST_R54_BIND_THIS_BAD
    auto bad_this() {
        return std::bind_front(&Obj::method, this);
    }
#endif
};

#ifdef TEST_R54_CODEX_BIND_FRONT_DIRECT_BAD
auto bad_case() {
    int x = 42;
    return std::bind_front([&x] { return x; });
}
#endif

#ifdef TEST_R54_CODEX_BIND_FRONT_LOCAL_BAD
auto bad_case() {
    int x = 42;
    auto f = std::bind_front([&x] { return x; });
    return f;
}
#endif

#ifdef TEST_R54_BIND_BACK_BAD
auto bad_case() {
    int x = 42;
    return std::bind_back([&x](int y) { return x + y; }, 1);
}
#endif

#ifdef TEST_R54_BIND_BAD
auto bad_case() {
    int x = 42;
    return std::bind([&x] { return x; });
}
#endif

#ifdef TEST_R54_NOT_FN_BAD
auto bad_case() {
    int x = 42;
    auto f = std::not_fn([&x] { return x > 0; });
    return f;
}
#endif

#ifdef TEST_R54_NESTED_BIND_BAD
auto bad_case() {
    int x = 42;
    auto f = std::bind_front([&x](int a, int b) { return x + a + b; }, 1);
    auto g = std::bind_back(f, 2);
    return g;
}
#endif

#ifdef TEST_R54_BIND_MOVE_BAD
auto bad_case() {
    int x = 42;
    auto f = std::bind_front([&x] { return x; });
    return std::move(f);
}
#endif

#ifdef TEST_R54_BIND_STD_FUNCTION_BAD
std::function<int()> bad_case() {
    int x = 42;
    auto f = std::bind([&x] { return x; });
    return f;
}
#endif

#ifdef TEST_R54_BIND_FRONT_STD_FUNCTION_BAD
std::function<int()> bad_case() {
    int x = 42;
    auto f = std::bind_front([&x] { return x; });
    return f;
}
#endif

#ifdef TEST_R54_BIND_STD_REF_BAD
auto bad_case() {
    int x = 42;
    return std::bind_front(add_ref, std::ref(x));
}
#endif

#ifdef TEST_R54_BIND_PTR_BAD
auto bad_case() {
    int x = 42;
    auto f = std::bind_front(add_ptr, &x);
    return f;
}
#endif

#ifdef TEST_R54_BIND_SV_BAD
auto bad_case() {
    std::string s = "hello";
    return std::bind_front(use_sv, std::string_view(s));
}
#endif

#ifdef TEST_R54_BIND_MEMBER_LOCAL_BAD
auto bad_case() {
    Obj o{5};
    return std::bind_front(&Obj::method, &o);
}
#endif

#ifdef TEST_R54_BIND_MEM_FN_LOCAL_REF_BAD
auto bad_case() {
    Obj o{5};
    auto f = std::bind_front(std::mem_fn(&Obj::method), std::ref(o));
    return f;
}
#endif

#ifdef TEST_R54_BIND_LOCAL_ARRAY_BAD
auto bad_case() {
    int arr[4] = {1, 2, 3, 4};
    return std::bind_front(use_arr, arr);
}
#endif

#ifdef TEST_R54_BIND_PLACEHOLDER_REF_BAD
auto bad_case() {
    int x = 42;
    return std::bind(add_ref, std::ref(x), std::placeholders::_1);
}
#endif

#ifdef TEST_R54_BIND_EXPIRED_SCOPE_BAD
int bad_case() {
    std::function<int()> f = std::bind(add_ptr, &g_val);
    {
        int x = 42;
        f = std::bind(add_ptr, &x);
    }
    return f();
}
#endif

#ifdef TEST_R54_BIND_FRONT_EXPIRED_SCOPE_BAD
int bad_case() {
    auto f = std::bind_front(add_ptr, &g_val);
    {
        int x = 42;
        f = std::bind_front(add_ptr, &x);
    }
    return f();
}
#endif

#ifdef TEST_R54_FILL_N_POS_BAD
int bad_case() {
    std::vector<std::vector<int>> v{{42}};
    auto it = v[0].begin();
    std::fill_n(v.begin(), 1, std::vector<int>{});
    return *it;
}
#endif

#ifdef TEST_R54_FILL_N_RUNTIME_BAD
int bad_case(int n) {
    std::vector<std::vector<int>> v{{42}};
    auto it = v[0].begin();
    std::fill_n(v.begin(), n, std::vector<int>{});
    return *it;
}
#endif

#ifdef TEST_R54_FILL_N_SIZE_T_NEG_BAD
int bad_case() {
    std::vector<std::vector<int>> v{{42}};
    auto it = v[0].begin();
    std::fill_n(v.begin(), static_cast<std::size_t>(-1), std::vector<int>{});
    return *it;
}
#endif

#ifdef TEST_R54_FILL_N_EXPLICIT_SIZE_T_BAD
int bad_case() {
    std::vector<std::vector<int>> v{{42}};
    auto it = v[0].begin();
    std::fill_n<decltype(v.begin()), std::size_t>(v.begin(), -1, std::vector<int>{});
    return *it;
}
#endif

#ifdef TEST_R54_UNINIT_MOVE_N_POS_BAD
int bad_case() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    std::uninitialized_move_n(src.begin(), 1, dst.begin());
    return *src[0];
}
#endif

#ifdef TEST_R54_UNINIT_MOVE_N_SIZE_T_NEG_BAD
int bad_case() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    std::uninitialized_move_n(src.begin(), static_cast<std::size_t>(-1), dst.begin());
    return *src[0];
}
#endif

#ifdef TEST_R54_RANGES_FILL_N_POS_BAD
int bad_case() {
    std::vector<std::vector<int>> v{{42}};
    auto it = v[0].begin();
    std::ranges::fill_n(v.begin(), 1, std::vector<int>{});
    return *it;
}
#endif

// Clean 0-FP controls for both Finding A and Finding B.
auto ok_bind_controls(int& ref_param, int* ptr_param, std::string_view sv_param, Obj& obj_param) {
    static int s_val = 9;
    int x = 42;
    auto b1 = std::bind_front([x] { return x; });
    auto b2 = std::bind_front(add_val, x);
    auto b3 = std::bind_front(add_ref, std::ref(ref_param));
    auto rw = std::ref(ref_param);
    auto b4 = std::bind_front(add_ref, std::ref(rw));
    auto b5 = std::bind_front(add_ptr, ptr_param);
    auto b6 = std::bind_front(use_sv, sv_param);
    auto b7 = std::bind_front(add_ref, std::ref(s_val));
    auto b8 = std::bind_front(add_ptr, &g_val);
    auto b9 = std::bind_front(std::mem_fn(&Obj::method), std::ref(obj_param));
    auto b10 = std::bind_front(add_ptr, &x);
    b10 = std::bind_front(add_ptr, &g_val);
    return std::make_tuple(b1, b2, b3, b4, b5, b6, b7, b8, b9, b10);
}

int ok_local_only_bind_and_neg_counts() {
    int x = 42;
    auto local_f = std::bind_front([&x] { return x; });
    auto local_r = std::bind_front(add_ref, std::ref(x));
    (void)local_f;
    (void)local_r;
    auto local_bf = std::bind([&x] { return x; });
    auto local_br = std::bind(add_ref, std::ref(x), 1);
    int acc = local_bf() + local_br();

    // Exact Codex Finding B reproducer and siblings across *_n / ranges::*_n.
    constexpr int neg_k = -3;
    std::vector<std::vector<int>> v{{42}, {99}};
    auto it = v[0].begin();
    std::fill_n(v.begin(), -1, std::vector<int>{});
    std::fill_n(v.begin(), neg_k, std::vector<int>{});
    std::ranges::fill_n(v.begin(), -1, std::vector<int>{});
    std::generate_n(v.begin(), -1, [] { return std::vector<int>{}; });
    std::ranges::generate_n(v.begin(), -2, [] { return std::vector<int>{}; });
    std::uninitialized_fill_n(v.begin(), -1, std::vector<int>{});
    std::ranges::uninitialized_fill_n(v.begin(), -1, std::vector<int>{});
    std::destroy_n(v.begin(), -1);
    std::ranges::destroy_n(v.begin(), -1);
    std::uninitialized_default_construct_n(v.begin(), -1);
    std::ranges::uninitialized_default_construct_n(v.begin(), -1);
    std::uninitialized_value_construct_n(v.begin(), -1);
    std::ranges::uninitialized_value_construct_n(v.begin(), -1);
    std::shift_left(v.begin(), v.end(), -1);
    std::shift_right(v.begin(), v.end(), -1);

    std::vector<std::vector<int>> src{{1}, {2}};
    std::copy_n(src.begin(), -1, v.begin());
    std::ranges::copy_n(src.begin(), -1, v.begin());
    std::uninitialized_copy_n(src.begin(), -1, v.begin());
    std::ranges::uninitialized_copy_n(src.begin(), -1, v.begin(), v.end());

    std::array<std::unique_ptr<int>, 2> msrc = {std::make_unique<int>(1),
                                                std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> mdst = {std::make_unique<int>(3),
                                                std::make_unique<int>(4)};
    std::uninitialized_move_n(msrc.begin(), -1, mdst.begin());
    std::ranges::uninitialized_move_n(msrc.begin(), -2, mdst.begin(), mdst.end());

    return acc + *it + *msrc[0] + *msrc[1] + *mdst[0];
}
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <algorithm>\n#include <functional>\n#include <memory>\n#include <ranges>\n#include <vector>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        esc_msg = 'escaping lambda captures local variable or this by reference'
        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        uam_msg = 'use of object after std::move'
        cases = [
            ('-DTEST_R54_CODEX_BIND_FRONT_DIRECT_BAD', esc_msg),
            ('-DTEST_R54_CODEX_BIND_FRONT_LOCAL_BAD', esc_msg),
            ('-DTEST_R54_BIND_BACK_BAD', esc_msg),
            ('-DTEST_R54_BIND_BAD', esc_msg),
            ('-DTEST_R54_NOT_FN_BAD', esc_msg),
            ('-DTEST_R54_NESTED_BIND_BAD', esc_msg),
            ('-DTEST_R54_BIND_MOVE_BAD', esc_msg),
            ('-DTEST_R54_BIND_STD_FUNCTION_BAD', esc_msg),
            ('-DTEST_R54_BIND_STD_REF_BAD', esc_msg),
            ('-DTEST_R54_BIND_PTR_BAD', esc_msg),
            ('-DTEST_R54_BIND_SV_BAD', esc_msg),
            ('-DTEST_R54_BIND_MEMBER_LOCAL_BAD', esc_msg),
            ('-DTEST_R54_BIND_MEM_FN_LOCAL_REF_BAD', esc_msg),
            ('-DTEST_R54_BIND_LOCAL_ARRAY_BAD', esc_msg),
            ('-DTEST_R54_BIND_PLACEHOLDER_REF_BAD', esc_msg),
            ('-DTEST_R54_BIND_THIS_BAD', esc_msg),
            ('-DTEST_R54_BIND_EXPIRED_SCOPE_BAD', esc_msg),
            ('-DTEST_R54_FILL_N_POS_BAD', inv_msg),
            ('-DTEST_R54_FILL_N_RUNTIME_BAD', inv_msg),
            ('-DTEST_R54_FILL_N_SIZE_T_NEG_BAD', inv_msg),
            ('-DTEST_R54_FILL_N_EXPLICIT_SIZE_T_BAD', inv_msg),
            ('-DTEST_R54_UNINIT_MOVE_N_POS_BAD', uam_msg),
            ('-DTEST_R54_UNINIT_MOVE_N_SIZE_T_NEG_BAD', uam_msg),
            ('-DTEST_R54_RANGES_FILL_N_POS_BAD', inv_msg),
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            for define, expected_msg in cases:
                with self.subTest(stdlib=label, define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(expected_msg, out)
            # Also exercise std::bind_front invocation and std::function conversion under C++20
            # (avoiding GCC 14 libstdc++'s C++23 deducing-this forward_like issue with Clang).
            for define in ('-DTEST_R54_BIND_FRONT_STD_FUNCTION_BAD',
                           '-DTEST_R54_BIND_FRONT_EXPIRED_SCOPE_BAD'):
                with self.subTest(stdlib=label, std='c++20', define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++20', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(esc_msg, out)
    def test_lifetime_ext_real_stl_bind_wrapper_smart_ptr_ownership(self):
        src = self.root / 'real_stl_bind_smart_ptr.cc'
        src.write_text('''#include <functional>
#include <memory>
#include <tuple>
#include <utility>
#include <vector>

struct SharedHolder {
    std::shared_ptr<std::vector<int>> sp;
};

// Exact Codex P2 reproducer + clean 0-FP controls across bind_front / bind_back / bind / not_fn.
int ok_codex_repro_and_controls() {
    // Exact Codex reproducer.
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = std::bind_front([](const auto& owner) { return owner->size(); }, p);
    p.reset();
    (void)keep;

    // bind_back (C++23) and bind with placeholder.
#if __cplusplus >= 202302L
    auto pb = std::make_shared<std::vector<int>>(1, 10);
    auto it_b = pb->begin();
    auto keep_b = std::bind_back([](int, const auto& owner) { return owner->size(); }, pb);
    pb.reset();
    (void)keep_b;
#else
    auto pb = std::make_shared<std::vector<int>>(1, 10);
    auto it_b = pb->begin();
#endif

    auto p_bind = std::make_shared<std::vector<int>>(1, 11);
    auto it_bind = p_bind->begin();
    auto keep_bind = std::bind([](int, const auto& owner) { return owner->size(); },
                               std::placeholders::_1, p_bind);
    p_bind.reset();
    (void)keep_bind;

    // Lambda capturing shared_ptr by value wrapped in bind_front and not_fn.
    auto p_lam = std::make_shared<std::vector<int>>(1, 12);
    auto it_lam = p_lam->begin();
    auto keep_lam = std::bind_front([p_lam]() { return p_lam->size(); });
    p_lam.reset();
    (void)keep_lam;

    auto p_not = std::make_shared<std::vector<int>>(1, 13);
    auto it_not = p_not->begin();
    auto keep_not = std::not_fn([p_not]() { return p_not->empty(); });
    p_not.reset();
    (void)keep_not;

    // Bound via std::move(shared_ptr) and std::move(unique_ptr).
    auto p_mv = std::make_shared<std::vector<int>>(1, 14);
    auto it_mv = p_mv->begin();
    auto keep_mv = std::bind_front([](const auto& owner) { return owner->size(); },
                                   std::move(p_mv));
    (void)keep_mv;

    auto up = std::make_unique<std::vector<int>>(1, 15);
    auto it_up = up->begin();
    auto keep_up = std::bind_front([](const auto& owner) { return owner->size(); },
                                   std::move(up));
    (void)keep_up;

    // Nested bind wrappers + copy/move of bind wrapper.
    auto fn = [](const auto& owner) { return owner->size(); };
    auto p_nest = std::make_shared<std::vector<int>>(1, 16);
    auto it_nest = p_nest->begin();
    auto keep_nest = std::bind_front(std::bind_front(fn, p_nest));
    p_nest.reset();
    (void)keep_nest;

    auto p_cp = std::make_shared<std::vector<int>>(1, 17);
    auto it_cp = p_cp->begin();
    auto keep_cp1 = std::bind_front(fn, p_cp);
    auto keep_cp2 = keep_cp1;
    p_cp.reset();
    {
        auto keep_cp3 = std::move(keep_cp2);
        (void)keep_cp3;
    }
    (void)keep_cp1;

    // Storing into std::function (direct and via std::bind / std::not_fn).
    auto p_fn = std::make_shared<std::vector<int>>(1, 18);
    auto it_fn = p_fn->begin();
    std::function<std::size_t()> f_bind = std::bind(fn, p_fn);
    p_fn.reset();
    (void)f_bind;

    auto p_nfn = std::make_shared<std::vector<int>>(1, 19);
    auto it_nfn = p_nfn->begin();
    std::function<bool()> f_nfn = std::not_fn([p_nfn]() { return p_nfn->empty(); });
    p_nfn.reset();
    (void)f_nfn;

    // Holder struct moved into bind_front + make_pair wrapping bind_front.
    auto p_h = std::make_shared<std::vector<int>>(1, 20);
    auto it_h = p_h->begin();
    SharedHolder h{p_h};
    auto keep_h = std::bind_front([](const SharedHolder& x) { return x.sp->size(); },
                                  std::move(h));
    p_h.reset();
    (void)keep_h;

    auto p_pr = std::make_shared<std::vector<int>>(1, 21);
    auto it_pr = p_pr->begin();
    auto pr = std::make_pair(std::bind_front(fn, std::move(p_pr)), 1);
    (void)pr;

    // Reassignment keeping the new owner alive.
    auto p_re1 = std::make_shared<std::vector<int>>(1, 22);
    auto p_re2 = std::make_shared<std::vector<int>>(1, 23);
    auto it_re2 = p_re2->begin();
    auto keep_re = std::bind_front(fn, p_re1);
    keep_re = std::bind_front(fn, p_re2);
    p_re2.reset();
    (void)keep_re;

    // Calling const std::bind with const-ref lambda preserves ownership.
    auto p_c = std::make_shared<std::vector<int>>(1, 24);
    auto it_c = p_c->begin();
    const auto keep_c = std::bind(fn, p_c);
    p_c.reset();
    (void)keep_c();

#if __cplusplus < 202302L
    // Exercise std::function wrapping bind_front and const bind_front invocation in C++20.
    auto p_f20 = std::make_shared<std::vector<int>>(1, 25);
    auto it_f20 = p_f20->begin();
    std::function<std::size_t()> f20 = std::bind_front(fn, p_f20);
    p_f20.reset();
    (void)f20;

    auto p_c20 = std::make_shared<std::vector<int>>(1, 26);
    auto it_c20 = p_c20->begin();
    const auto keep_c20 = std::bind_front(fn, p_c20);
    p_c20.reset();
    (void)keep_c20();
    return *it + *it_b + *it_bind + *it_lam + *it_not + *it_mv + *it_up + *it_nest + *it_cp +
           *it_fn + *it_nfn + *it_h + *it_pr + *it_re2 + *it_c + *it_f20 + *it_c20;
#else
    return *it + *it_b + *it_bind + *it_lam + *it_not + *it_mv + *it_up + *it_nest + *it_cp +
           *it_fn + *it_nfn + *it_h + *it_pr + *it_re2 + *it_c;
#endif
}

#ifdef TEST_R55_REF_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = std::bind_front([](const auto& owner) { return owner->size(); }, std::ref(p));
    p.reset();
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R55_CREF_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = std::bind_front([](const auto& owner) { return owner->size(); }, std::cref(p));
    p.reset();
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R55_ADDR_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = std::bind_front([](const auto* owner) { return (*owner)->size(); }, &p);
    p.reset();
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R55_REF_LAMBDA_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = std::bind_front([&p]() { return p->size(); });
    p.reset();
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R55_WEAK_PTR_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::weak_ptr<std::vector<int>> wp = p;
    auto keep = std::bind_front([](const auto&) { return 0; }, wp);
    p.reset();
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R55_SCOPE_EXIT_SHARED_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    {
        auto keep = std::bind_front([](const auto& owner) { return owner->size(); }, p);
        p.reset();
        (void)keep;
    }
    return *it;
}
#endif

#ifdef TEST_R55_SCOPE_EXIT_UNIQUE_BAD
int bad_case() {
    auto up = std::make_unique<std::vector<int>>(1, 42);
    auto it = up->begin();
    {
        auto keep = std::bind_front([](const auto& owner) { return owner->size(); },
                                    std::move(up));
        (void)keep;
    }
    return *it;
}
#endif

#ifdef TEST_R55_REASSIGN_BAD
int bad_case() {
    auto fn = [](const auto& owner) { return owner->size(); };
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto other = std::make_shared<std::vector<int>>(1, 99);
    auto it = p->begin();
    auto keep = std::bind_front(fn, p);
    p.reset();
    keep = std::bind_front(fn, other);
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R55_STD_FUNC_RESET_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::function<std::size_t()> f =
        std::bind([](const auto& owner) { return owner->size(); }, p);
    p.reset();
    f = nullptr;
    return *it;
}
#endif

#ifdef TEST_R55_DISCARD_LVALUE_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    (void)std::bind_front([](const auto& owner) { return owner->size(); }, p);
    p.reset();
    return *it;
}
#endif

#ifdef TEST_R55_DISCARD_MOVED_SHARED_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    (void)std::bind_front([](const auto& owner) { return owner->size(); }, std::move(p));
    return *it;
}
#endif

#ifdef TEST_R55_DISCARD_MOVED_UNIQUE_BAD
int bad_case() {
    auto up = std::make_unique<std::vector<int>>(1, 42);
    auto it = up->begin();
    (void)std::bind_front([](const auto& owner) { return owner->size(); }, std::move(up));
    return *it;
}
#endif

#ifdef TEST_R55_MOVED_OUT_KEEP_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = std::bind_front([](const auto& owner) { return owner->size(); }, p);
    {
        auto keep2 = std::move(keep);
        p.reset();
        (void)keep2;
    }
    return *it;
}
#endif

#ifdef TEST_R55_MUTATING_BIND_CALL_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = std::bind([](std::shared_ptr<std::vector<int>>& owner) { owner.reset(); }, p);
    p.reset();
    keep();
    return *it;
}
#endif

#ifdef TEST_R55_MUTATING_REF_LAMBDA_CALL_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto lam = [p]() mutable { p.reset(); };
    auto keep = std::bind(std::ref(lam));
    p.reset();
    keep();
    return *it;
}
#endif

#ifdef TEST_R55_USE_AFTER_MOVE_BAD
std::size_t bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto keep = std::bind_front([](const auto& owner) { return owner->size(); }, std::move(p));
    (void)keep;
    return p->size();
}
#endif

#ifdef TEST_R55_C20_BIND_FRONT_FUNC_RESET_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::function<std::size_t()> f =
        std::bind_front([](const auto& owner) { return owner->size(); }, p);
    p.reset();
    f = nullptr;
    return *it;
}
#endif

#ifdef TEST_R55_C20_BIND_FRONT_MUT_CALL_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep =
        std::bind_front([](std::shared_ptr<std::vector<int>>& owner) { owner.reset(); }, p);
    p.reset();
    keep();
    return *it;
}
#endif
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <functional>\n#include <memory>\n#include <vector>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        uam_msg = 'use of object after std::move'
        cases_c23 = [
            ('-DTEST_R55_REF_BAD', inv_msg),
            ('-DTEST_R55_CREF_BAD', inv_msg),
            ('-DTEST_R55_ADDR_BAD', inv_msg),
            ('-DTEST_R55_REF_LAMBDA_BAD', inv_msg),
            ('-DTEST_R55_WEAK_PTR_BAD', inv_msg),
            ('-DTEST_R55_SCOPE_EXIT_SHARED_BAD', inv_msg),
            ('-DTEST_R55_SCOPE_EXIT_UNIQUE_BAD', inv_msg),
            ('-DTEST_R55_REASSIGN_BAD', inv_msg),
            ('-DTEST_R55_STD_FUNC_RESET_BAD', inv_msg),
            ('-DTEST_R55_DISCARD_LVALUE_BAD', inv_msg),
            ('-DTEST_R55_DISCARD_MOVED_SHARED_BAD', inv_msg),
            ('-DTEST_R55_DISCARD_MOVED_UNIQUE_BAD', inv_msg),
            ('-DTEST_R55_MOVED_OUT_KEEP_BAD', inv_msg),
            ('-DTEST_R55_MUTATING_BIND_CALL_BAD', inv_msg),
            ('-DTEST_R55_MUTATING_REF_LAMBDA_CALL_BAD', inv_msg),
            ('-DTEST_R55_USE_AFTER_MOVE_BAD', uam_msg),
        ]
        cases_c20 = [
            ('-DTEST_R55_C20_BIND_FRONT_FUNC_RESET_BAD', inv_msg),
            ('-DTEST_R55_C20_BIND_FRONT_MUT_CALL_BAD', inv_msg),
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, std='c++23', case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            with self.subTest(stdlib=label, std='c++20', case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++20', *stdlib_flags)
            for define, expected_msg in cases_c23:
                with self.subTest(stdlib=label, std='c++23', define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(expected_msg, out)
            for define, expected_msg in cases_c20:
                with self.subTest(stdlib=label, std='c++20', define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++20', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(expected_msg, out)
    def test_lifetime_ext_round56_decayed_bound_array_real_stl(self):
        # Round 56: built-in array arguments decay to raw pointers in forwarding wrappers
        # (`std::bind_front`, `std::bind`, `std::bind_back`, `std::make_pair`, `std::make_tuple`,
        # `std::any`), whereas `std::array`, by-value struct copies, and by-value lambda array
        # captures still copy and retain ownership.
        # Note: keep `_Bind_front::operator()` / `_Bind_back::operator()` non-instantiated under
        # `-std=c++23` for Ubuntu GCC 14 libstdc++ `forward_like` Clang C++23 compatibility.
        src = self.root / 'r56_decayed_bound_array.cc'
        src.write_text('''
#include <any>
#include <array>
#include <functional>
#include <memory>
#include <tuple>
#include <utility>
#include <vector>

struct R56Box {
    std::shared_ptr<std::vector<int>> owners[1];
};

int ok_round56_safe_cases() {
    int acc = 0;

    // 0-FP control: std::array is a class type copied by value into bind_front/bind/pair/tuple/any.
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto keep = std::bind_front([](const auto&) {}, owners);
        owners[0].reset();
        (void)keep;
        acc += *it;
    }
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto keep = std::bind([](const auto&) {}, owners);
        owners[0].reset();
        (void)keep;
        acc += *it;
    }
#if __cplusplus >= 202302L
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto keep = std::bind_back([](const auto&) {}, owners);
        owners[0].reset();
        (void)keep;
        acc += *it;
    }
#endif
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto pr = std::make_pair(owners, 1);
        owners[0].reset();
        (void)pr;
        acc += *it;
    }
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto tup = std::make_tuple(owners);
        owners[0].reset();
        (void)tup;
        acc += *it;
    }
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        std::any a = owners;
        owners[0].reset();
        (void)a;
        acc += *it;
    }

    // 0-FP control: struct containing built-in array copied by value retains ownership.
    {
        R56Box box{{std::make_shared<std::vector<int>>(1, 42)}};
        auto it = box.owners[0]->begin();
        auto keep = std::bind_front([](const auto&) {}, box);
        box.owners[0].reset();
        (void)keep;
        acc += *it;
    }

    // 0-FP control: lambda capturing built-in array by value retains ownership.
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto keep = std::bind_front([owners]() { return owners[0]->size(); });
        owners[0].reset();
        (void)keep;
        acc += *it;
    }

    // 0-FP control: std::move(owners) on built-in array decays to pointer without moving elements.
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto keep = std::bind_front([](auto*) {}, std::move(owners));
        (void)keep;
        acc += *it;
    }
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        (void)std::bind_front([](auto*) {}, std::move(owners));
        acc += *it;
    }
    {
        std::unique_ptr<std::vector<int>> uowners[1] = {
            std::make_unique<std::vector<int>>(1, 42)};
        auto it = uowners[0]->begin();
        auto keep = std::bind_front([](auto*) {}, std::move(uowners));
        (void)keep;
        acc += *it;
    }

    return acc;
}

#ifdef TEST_R56_CODEX_REPRO_BIND_FRONT_BAD
int bad_case() {
    std::shared_ptr<std::vector<int>> owners[1] = {
        std::make_shared<std::vector<int>>(1, 42)};
    auto it = owners[0]->begin();
    auto keep = std::bind_front([](auto*) {}, owners);
    owners[0].reset();
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R56_BIND_BAD
int bad_case() {
    std::shared_ptr<std::vector<int>> owners[1] = {
        std::make_shared<std::vector<int>>(1, 42)};
    auto it = owners[0]->begin();
    auto keep = std::bind([](auto*) {}, owners);
    owners[0].reset();
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R56_BIND_BACK_BAD
int bad_case() {
    std::shared_ptr<std::vector<int>> owners[1] = {
        std::make_shared<std::vector<int>>(1, 42)};
    auto it = owners[0]->begin();
    auto keep = std::bind_back([](auto*) {}, owners);
    owners[0].reset();
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R56_MAKE_PAIR_BAD
int bad_case() {
    std::shared_ptr<std::vector<int>> owners[1] = {
        std::make_shared<std::vector<int>>(1, 42)};
    auto it = owners[0]->begin();
    auto pr = std::make_pair(owners, 1);
    owners[0].reset();
    (void)pr;
    return *it;
}
#endif

#ifdef TEST_R56_MAKE_TUPLE_BAD
int bad_case() {
    std::shared_ptr<std::vector<int>> owners[1] = {
        std::make_shared<std::vector<int>>(1, 42)};
    auto it = owners[0]->begin();
    auto tup = std::make_tuple(owners);
    owners[0].reset();
    (void)tup;
    return *it;
}
#endif

#ifdef TEST_R56_MOVE_ARRAY_BIND_FRONT_BAD
int bad_case() {
    std::shared_ptr<std::vector<int>> owners[1] = {
        std::make_shared<std::vector<int>>(1, 42)};
    auto it = owners[0]->begin();
    auto keep = std::bind_front([](auto*) {}, std::move(owners));
    owners[0].reset();
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R56_NESTED_BIND_FRONT_BAD
int bad_case() {
    std::shared_ptr<std::vector<int>> owners[1] = {
        std::make_shared<std::vector<int>>(1, 42)};
    auto it = owners[0]->begin();
    auto keep = std::bind_front(std::bind_front([](auto*) {}, owners));
    owners[0].reset();
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R56_TEMP_BIND_FRONT_IN_MAKE_PAIR_BAD
int bad_case() {
    std::shared_ptr<std::vector<int>> owners[1] = {
        std::make_shared<std::vector<int>>(1, 42)};
    auto it = owners[0]->begin();
    auto pr = std::make_pair(std::bind_front([](auto*) {}, owners), 1);
    owners[0].reset();
    (void)pr;
    return *it;
}
#endif

#ifdef TEST_R56_TEMP_BIND_IN_STD_FUNCTION_BAD
int bad_case(std::shared_ptr<std::vector<int>> (&owners)[1]) {
    owners[0] = std::make_shared<std::vector<int>>(1, 42);
    auto it = owners[0]->begin();
    std::function<void()> f = std::bind([](auto*) {}, owners);
    owners[0].reset();
    (void)f;
    return *it;
}
#endif

#ifdef TEST_R56_C20_TEMP_BIND_FRONT_IN_STD_FUNCTION_BAD
int bad_case(std::shared_ptr<std::vector<int>> (&owners)[1]) {
    owners[0] = std::make_shared<std::vector<int>>(1, 42);
    auto it = owners[0]->begin();
    std::function<void()> f = std::bind_front([](auto*) {}, owners);
    owners[0].reset();
    (void)f;
    return *it;
}
#endif

#ifdef TEST_R56_UNIQUE_PTR_ARRAY_BAD
int bad_case() {
    std::unique_ptr<std::vector<int>> owners[1] = {
        std::make_unique<std::vector<int>>(1, 42)};
    auto it = owners[0]->begin();
    auto keep = std::bind_front([](auto*) {}, owners);
    owners[0].reset();
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R56_UNIQUE_PTR_MOVE_ARRAY_BAD
int bad_case() {
    std::unique_ptr<std::vector<int>> owners[1] = {
        std::make_unique<std::vector<int>>(1, 42)};
    auto it = owners[0]->begin();
    auto keep = std::bind_front([](auto*) {}, std::move(owners));
    owners[0].reset();
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R56_ANY_CTOR_BAD
int bad_case() {
    std::shared_ptr<std::vector<int>> owners[1] = {
        std::make_shared<std::vector<int>>(1, 42)};
    auto it = owners[0]->begin();
    std::any a = owners;
    owners[0].reset();
    (void)a;
    return *it;
}
#endif

#ifdef TEST_R56_ANY_ASSIGN_BAD
int bad_case() {
    std::shared_ptr<std::vector<int>> owners[1] = {
        std::make_shared<std::vector<int>>(1, 42)};
    auto it = owners[0]->begin();
    std::any a;
    a = owners;
    owners[0].reset();
    (void)a;
    return *it;
}
#endif

#ifdef TEST_R56_MULTIDIM_ARRAY_BAD
int bad_case() {
    std::shared_ptr<std::vector<int>> owners[1][1] = {
        {std::make_shared<std::vector<int>>(1, 42)}};
    auto it = owners[0][0]->begin();
    auto keep = std::bind_front([](auto*) {}, owners);
    owners[0][0].reset();
    (void)keep;
    return *it;
}
#endif
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <any>\n#include <array>\n#include <functional>\n#include <memory>\n#include <tuple>\n#include <utility>\n#include <vector>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        cases_c23 = [
            '-DTEST_R56_CODEX_REPRO_BIND_FRONT_BAD',
            '-DTEST_R56_BIND_BAD',
            '-DTEST_R56_BIND_BACK_BAD',
            '-DTEST_R56_MAKE_PAIR_BAD',
            '-DTEST_R56_MAKE_TUPLE_BAD',
            '-DTEST_R56_MOVE_ARRAY_BIND_FRONT_BAD',
            '-DTEST_R56_NESTED_BIND_FRONT_BAD',
            '-DTEST_R56_TEMP_BIND_FRONT_IN_MAKE_PAIR_BAD',
            '-DTEST_R56_TEMP_BIND_IN_STD_FUNCTION_BAD',
            '-DTEST_R56_UNIQUE_PTR_ARRAY_BAD',
            '-DTEST_R56_UNIQUE_PTR_MOVE_ARRAY_BAD',
            '-DTEST_R56_ANY_CTOR_BAD',
            '-DTEST_R56_ANY_ASSIGN_BAD',
            '-DTEST_R56_MULTIDIM_ARRAY_BAD',
        ]
        cases_c20 = [
            '-DTEST_R56_C20_TEMP_BIND_FRONT_IN_STD_FUNCTION_BAD',
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, std='c++23', case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            with self.subTest(stdlib=label, std='c++20', case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++20', *stdlib_flags)
            for define in cases_c23:
                with self.subTest(stdlib=label, std='c++23', define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
            for define in cases_c20:
                with self.subTest(stdlib=label, std='c++20', define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++20', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
    def test_lifetime_ext_r57_for_each_callable_capture_and_ownership(self):
        src = self.root / 'lifetime_ext_r57_for_each.cc'
        src.write_text('''#include <algorithm>
#include <functional>
#include <memory>
#include <tuple>
#include <utility>
#include <vector>

int r57_g_val = 7;

int r57_add_ref(int& a, int b) { return a + b; }

// --- 0-FP controls ---
auto ok_by_value_capture() {
    int x = 42;
    std::vector<int> v{1};
    auto fn = std::for_each(v.begin(), v.end(), [x](int) { return x; });
    return fn;
}

auto ok_ref_param_and_static_global(std::vector<int>& v, int& param) {
    static int s_val = 9;
    auto f1 = std::for_each(v.begin(), v.end(), [&param](int) { return param; });
    auto f2 = std::for_each(v.begin(), v.end(), [&](int) { return s_val + r57_g_val; });
    return std::make_pair(f1, f2);
}

int ok_discarded_and_local_non_escaping() {
    int x = 1;
    std::vector<int> v{1, 2};
    std::for_each(v.begin(), v.end(), [&x](int i) { x += i; });
    auto fn = std::for_each(v.begin(), v.end(), [&x](int i) { x += i; return x; });
    auto [it, rfn] = std::ranges::for_each(v, [&x](int i) { x += i; return x; });
    (void)it;
    return fn(1) + rfn(2);
}

auto ok_for_each_n_returns_iterator(std::vector<int>& param_v) {
    int x = 1;
    return std::for_each_n(param_v.begin(), 1, [&x](int i) { x += i; });
}

auto ok_ranges_for_each_return_iterator_only(std::vector<int>& param_v) {
    int x = 1;
    auto [it1, fn1] = std::ranges::for_each(param_v, [](int) {});
    (void)fn1;
    auto [it2, fn2] = std::ranges::for_each(param_v, [&x](int i) { x += i; });
    (void)fn2;
    auto it3 = std::ranges::for_each(param_v, [&x](int i) { x += i; }).in;
    return std::make_tuple(it1, it2, it3);
}

auto ok_ranges_for_each_ref_projection_only(std::vector<int>& param_v) {
    int x = 1;
    return std::ranges::for_each(param_v, [](int) {}, [&x](int i) { return i + x; });
}

int ok_smart_ptr_ownership_retained() {
    std::vector<int> v{1};
    int acc = 0;
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(v.begin(), v.end(), [p](int) {});
        p.reset();
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_unique<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(v.begin(), v.end(), [u = std::move(p)](int) {});
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto [vit, keep] = std::ranges::for_each(v, [p](int) {});
        (void)vit;
        p.reset();
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::ranges::for_each(v, [p](int) {}).fun;
        p.reset();
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto [vit, keep] = std::ranges::for_each_n(v.begin(), 1, [p](int) {});
        (void)vit;
        p.reset();
        (void)keep;
        acc += *it;
    }
    return acc;
}

// --- Positive (0-FN) cases: escaping lambda ---
#ifdef TEST_R57_CODEX_DIRECT_BAD
auto bad_case() {
    int x = 42;
    std::vector<int> v{1};
    return std::for_each(v.begin(), v.end(), [&x](int) { return x; });
}
#endif

#ifdef TEST_R57_LOCAL_ASSIGNED_BAD
auto bad_case() {
    int x = 42;
    std::vector<int> v{1};
    auto fn = std::for_each(v.begin(), v.end(), [&x](int) { return x; });
    return fn;
}
#endif

#ifdef TEST_R57_NESTED_FOR_EACH_BAD
auto bad_case() {
    int x = 42;
    std::vector<int> v{1};
    return std::for_each(v.begin(), v.end(),
                         std::for_each(v.begin(), v.end(), [&x](int) { return x; }));
}
#endif

#ifdef TEST_R57_BIND_IN_FOR_EACH_BAD
auto bad_case() {
    int x = 42;
    std::vector<int> v{1};
    auto fn = std::for_each(v.begin(), v.end(),
                            std::bind(r57_add_ref, std::ref(x), std::placeholders::_1));
    return fn;
}
#endif

#ifdef TEST_R57_C20_BIND_FRONT_IN_FOR_EACH_BAD
auto bad_case() {
    int x = 42;
    std::vector<int> v{1};
    return std::for_each(v.begin(), v.end(), std::bind_front(r57_add_ref, std::ref(x)));
}
#endif

#ifdef TEST_R57_EXPIRED_SCOPE_BAD
int bad_case() {
    std::vector<int> v{1};
    std::function<int(int)> cb;
    {
        int x = 42;
        cb = std::for_each(v.begin(), v.end(), [&x](int) { return x; });
    }
    return cb(1);
}
#endif

#ifdef TEST_R57_RANGES_DIRECT_BAD
auto bad_case(std::vector<int>& v) {
    int x = 42;
    return std::ranges::for_each(v, [&x](int) { return x; });
}
#endif

#ifdef TEST_R57_RANGES_DOT_FUN_BAD
auto bad_case(std::vector<int>& v) {
    int x = 42;
    return std::ranges::for_each(v, [&x](int) { return x; }).fun;
}
#endif

#ifdef TEST_R57_RANGES_LOCAL_DOT_FUN_BAD
auto bad_case(std::vector<int>& v) {
    int x = 42;
    auto r = std::ranges::for_each(v, [&x](int) { return x; });
    return r.fun;
}
#endif

#ifdef TEST_R57_RANGES_SB_BAD
auto bad_case(std::vector<int>& v) {
    int x = 42;
    auto [it, fn] = std::ranges::for_each(v, [&x](int) { return x; });
    (void)it;
    return fn;
}
#endif

#ifdef TEST_R57_RANGES_ITER_PAIR_BAD
auto bad_case(std::vector<int>& v) {
    int x = 42;
    return std::ranges::for_each(v.begin(), v.end(), [&x](int) { return x; }).fun;
}
#endif

#ifdef TEST_R57_RANGES_FOR_EACH_N_DIRECT_BAD
auto bad_case(std::vector<int>& v) {
    int x = 42;
    return std::ranges::for_each_n(v.begin(), 1, [&x](int) { return x; });
}
#endif

#ifdef TEST_R57_RANGES_FOR_EACH_N_SB_BAD
auto bad_case(std::vector<int>& v) {
    int x = 42;
    auto [it, fn] = std::ranges::for_each_n(v.begin(), 1, [&x](int) { return x; });
    (void)it;
    return fn;
}
#endif

// --- Positive (0-FN) cases: smart-pointer invalidation ---
#ifdef TEST_R57_SP_DISCARDED_BAD
int bad_case() {
    std::vector<int> v{1};
    auto p = std::make_unique<std::vector<int>>(1, 42);
    auto it = p->begin();
    (void)std::for_each(v.begin(), v.end(), [u = std::move(p)](int) {});
    return *it;
}
#endif

#ifdef TEST_R57_SP_MUTABLE_RESET_BAD
int bad_case() {
    std::vector<int> v{1};
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = std::for_each(v.begin(), v.end(), [p](int) mutable { p.reset(); });
    p.reset();
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R57_SP_RANGES_IN_ONLY_BAD
int bad_case() {
    std::vector<int> v{1};
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto vit = std::ranges::for_each(v, [sp = std::move(p)](int) {}).in;
    (void)vit;
    return *it;
}
#endif
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <algorithm>\n#include <functional>\n#include <memory>\n#include <tuple>\n#include <utility>\n#include <vector>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        esc_msg = 'escaping lambda captures local variable or this by reference'
        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        esc_cases_c23 = [
            '-DTEST_R57_CODEX_DIRECT_BAD',
            '-DTEST_R57_LOCAL_ASSIGNED_BAD',
            '-DTEST_R57_NESTED_FOR_EACH_BAD',
            '-DTEST_R57_BIND_IN_FOR_EACH_BAD',
            '-DTEST_R57_EXPIRED_SCOPE_BAD',
            '-DTEST_R57_RANGES_DIRECT_BAD',
            '-DTEST_R57_RANGES_DOT_FUN_BAD',
            '-DTEST_R57_RANGES_LOCAL_DOT_FUN_BAD',
            '-DTEST_R57_RANGES_SB_BAD',
            '-DTEST_R57_RANGES_ITER_PAIR_BAD',
            '-DTEST_R57_RANGES_FOR_EACH_N_DIRECT_BAD',
            '-DTEST_R57_RANGES_FOR_EACH_N_SB_BAD',
        ]
        esc_cases_c20 = [
            '-DTEST_R57_C20_BIND_FRONT_IN_FOR_EACH_BAD',
        ]
        inv_cases_c23 = [
            '-DTEST_R57_SP_DISCARDED_BAD',
            '-DTEST_R57_SP_MUTABLE_RESET_BAD',
            '-DTEST_R57_SP_RANGES_IN_ONLY_BAD',
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, std='c++23', case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            with self.subTest(stdlib=label, std='c++20', case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++20', *stdlib_flags)
            for define in esc_cases_c23:
                with self.subTest(stdlib=label, std='c++23', define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(esc_msg, out)
            for define in esc_cases_c20:
                with self.subTest(stdlib=label, std='c++20', define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++20', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(esc_msg, out)
            for define in inv_cases_c23:
                with self.subTest(stdlib=label, std='c++23', define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
    def test_lifetime_ext_round58_for_each_mutable_callback_invalidation_real_stl(self):
        # Round 58: invalidate pointees potentially destroyed by mutable callbacks invoked in
        # `std::for_each`, `std::ranges::for_each`, `std::ranges::for_each_n`, `std::for_each_n`,
        # execution-policy `std::for_each`, and non-retaining algorithms (`count_if`, `copy_if`,
        # `transform`), while preserving 0 FP when another shared owner remains live, when the
        # callable is non-mutating, or when the range is provably empty.
        # Note: keep `_Bind_front::operator()` / `_Bind_back::operator()` non-instantiated under
        # `-std=c++23` for Ubuntu GCC 14 libstdc++ `forward_like` Clang C++23 compatibility.
        src = self.root / 'r58_for_each_mut_cb_invalidation.cc'
        src.write_text('''
#include <algorithm>
#include <functional>
#include <memory>
#include <utility>
#include <vector>
#ifdef TEST_R58_EXEC_POLICY_BAD
#include <execution>
#endif

struct R58Resetter {
    std::shared_ptr<std::vector<int>> q;
    void operator()(int) { q.reset(); }
};

struct R58UniqueResetter {
    std::unique_ptr<std::vector<int>> q;
    void operator()(int) { q.reset(); }
};

struct R58ConstReader {
    std::shared_ptr<std::vector<int>> q;
    void operator()(int) const { (void)q->size(); }
};

// --- Negative (0-FP) cases ---
int ok_r58_safe_cases() {
    std::vector<int> input{1};
    std::vector<int> empty;
    std::vector<int> out(1);
    int acc = 0;

    // 1. Copied shared_ptr into mutable lambda while p stays alive.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(input.begin(), input.end(), [q = p](int) mutable { q.reset(); });
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto [vit, keep] = std::ranges::for_each(input, [q = p](int) mutable { q.reset(); });
        (void)vit;
        (void)keep;
        acc += *it;
    }

    // 2. Non-mutating lambda / const functor / non-mutating std::function moving last owner.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep =
            std::for_each(input.begin(), input.end(), [q = std::move(p)](int) { (void)q->size(); });
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(input.begin(), input.end(), R58ConstReader{std::move(p)});
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::function<void(int)> fn = [q = std::move(p)](int) { (void)q->size(); };
        auto keep = std::for_each(input.begin(), input.end(), std::move(fn));
        (void)keep;
        acc += *it;
    }

    // 3. Provably empty ranges never invoke mutable callback.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(empty.begin(), empty.end(),
                                  [q = std::move(p)](int) mutable { q.reset(); });
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(input.begin(), input.begin(),
                                  [q = std::move(p)](int) mutable { q.reset(); });
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(empty.begin(), empty.end(), [q = p](int) mutable { q.reset(); });
        p.reset();
        (void)keep;
        acc += *it;
    }
    {
        auto up = std::make_unique<std::vector<int>>(1, 42);
        auto it = up->begin();
        auto keep = std::for_each(empty.begin(), empty.end(),
                                  [q = std::move(up)](int) mutable { q.reset(); });
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto [vit, keep] =
            std::ranges::for_each(empty, [q = std::move(p)](int) mutable { q.reset(); });
        (void)vit;
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep =
            std::ranges::for_each(empty, [q = std::move(p)](int) mutable { q.reset(); }).fun;
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto [vit, keep] = std::ranges::for_each_n(input.begin(), 0,
                                                   [q = std::move(p)](int) mutable { q.reset(); });
        (void)vit;
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto [vit, keep] = std::ranges::for_each_n(input.begin(), -1,
                                                   [q = std::move(p)](int) mutable { q.reset(); });
        (void)vit;
        (void)keep;
        acc += *it;
    }

    // 4. Local named mutable lambda passed by lvalue copy (fn stays alive).
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto fn = [q = std::move(p)](int) mutable { q.reset(); };
        auto keep = std::for_each(input.begin(), input.end(), fn);
        (void)keep;
        acc += *it;
    }

    // 5. Non-mutating [&p] capture and empty-range [&p] reset.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::for_each(input.begin(), input.end(), [&p](int) { (void)p->size(); });
        (void)std::ranges::for_each(input, [&p](int) { (void)p->size(); });
        (void)std::for_each(empty.begin(), empty.end(), [&p](int) { p.reset(); });
        acc += *it;
    }

    // 6. std::ref(fn) on provably empty range.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto fn = [q = std::move(p)](int) mutable { q.reset(); };
        (void)std::for_each(empty.begin(), empty.end(), std::ref(fn));
        (void)std::ranges::for_each(empty, std::ref(fn));
        acc += *it;
    }

    // 7. Other algorithms with copied shared_ptr while p stays alive.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::count_if(input.begin(), input.end(),
                            [q = p](int) mutable { q.reset(); return true; });
        (void)std::copy_if(input.begin(), input.end(), out.begin(),
                           [q = p](int) mutable { q.reset(); return true; });
        (void)std::transform(input.begin(), input.end(), out.begin(),
                             [q = p](int x) mutable { q.reset(); return x; });
        acc += *it;
    }

    return acc;
}

// --- Positive (0-FN) cases ---
#ifdef TEST_R58_CODEX_REPRO_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    auto keep = std::for_each(input.begin(), input.end(),
                              [q = std::move(p)](int) mutable { q.reset(); });
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R58_RANGES_RESULT_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    auto r = std::ranges::for_each(input, [q = std::move(p)](int) mutable { q.reset(); });
    (void)r;
    return *it;
}
#endif

#ifdef TEST_R58_RANGES_SB_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    auto [vit, keep] = std::ranges::for_each(input, [q = std::move(p)](int) mutable { q.reset(); });
    (void)vit;
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R58_RANGES_DOT_FUN_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    auto keep = std::ranges::for_each(input, [q = std::move(p)](int) mutable { q.reset(); }).fun;
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R58_RANGES_FOR_EACH_N_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    auto [vit, keep] = std::ranges::for_each_n(input.begin(), 1,
                                               [q = std::move(p)](int) mutable { q.reset(); });
    (void)vit;
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R58_NAMED_MOVED_LAMBDA_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    auto fn = [q = std::move(p)](int) mutable { q.reset(); };
    auto keep = std::for_each(input.begin(), input.end(), std::move(fn));
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R58_MUTABLE_FUNCTOR_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    auto keep = std::for_each(input.begin(), input.end(), R58Resetter{std::move(p)});
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R58_RANGES_MUTABLE_FUNCTOR_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    auto [vit, keep] = std::ranges::for_each(input, R58Resetter{std::move(p)});
    (void)vit;
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R58_UNIQUE_PTR_LAMBDA_BAD
int bad_case() {
    auto up = std::make_unique<std::vector<int>>(1, 42);
    auto it = up->begin();
    std::vector<int> input{1};
    auto keep = std::for_each(input.begin(), input.end(),
                              [q = std::move(up)](int) mutable { q.reset(); });
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R58_UNIQUE_PTR_FUNCTOR_BAD
int bad_case() {
    auto up = std::make_unique<std::vector<int>>(1, 42);
    auto it = up->begin();
    std::vector<int> input{1};
    auto keep = std::for_each(input.begin(), input.end(), R58UniqueResetter{std::move(up)});
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R58_COPY_THEN_RESET_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    auto keep = std::for_each(input.begin(), input.end(), [q = p](int) mutable { q.reset(); });
    int ok = *it;
    p.reset();
    (void)keep;
    return ok + *it;
}
#endif

#ifdef TEST_R58_STD_FUNCTION_MUT_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    std::function<void(int)> fn = [q = std::move(p)](int) mutable { q.reset(); };
    auto keep = std::for_each(input.begin(), input.end(), std::move(fn));
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R58_STD_REF_RANGES_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    auto fn = [q = std::move(p)](int) mutable { q.reset(); };
    auto keep = std::ranges::for_each(input, std::ref(fn));
    (void)keep;
    return *it;
}
#endif

#ifdef TEST_R58_BY_REF_CAPTURE_RESET_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    (void)std::for_each(input.begin(), input.end(), [&p](int) { p.reset(); });
    return *it;
}
#endif

#ifdef TEST_R58_FOR_EACH_N_NON_RANGES_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    (void)std::for_each_n(input.begin(), 1, [q = std::move(p)](int) mutable { q.reset(); });
    return *it;
}
#endif

#ifdef TEST_R58_EXEC_POLICY_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    std::for_each(std::execution::seq, input.begin(), input.end(),
                  [q = std::move(p)](int) mutable { q.reset(); });
    return *it;
}
#endif

#ifdef TEST_R58_COUNT_IF_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    (void)std::count_if(input.begin(), input.end(),
                        [q = std::move(p)](int) mutable { q.reset(); return true; });
    return *it;
}
#endif

#ifdef TEST_R58_COPY_IF_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1}, out(1);
    (void)std::copy_if(input.begin(), input.end(), out.begin(),
                       [q = std::move(p)](int) mutable { q.reset(); return true; });
    return *it;
}
#endif

#ifdef TEST_R58_TRANSFORM_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1}, out(1);
    (void)std::transform(input.begin(), input.end(), out.begin(),
                         [q = std::move(p)](int x) mutable { q.reset(); return x; });
    return *it;
}
#endif

#ifdef TEST_R58_C20_BIND_FRONT_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    auto keep = std::for_each(
        input.begin(), input.end(),
        std::bind_front([](std::shared_ptr<std::vector<int>>& q, int) { q.reset(); },
                        std::move(p)));
    (void)keep;
    return *it;
}
#endif
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <algorithm>\n#include <functional>\n#include <memory>\n#include <utility>\n#include <vector>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        cases_c23 = [
            '-DTEST_R58_CODEX_REPRO_BAD',
            '-DTEST_R58_RANGES_RESULT_BAD',
            '-DTEST_R58_RANGES_SB_BAD',
            '-DTEST_R58_RANGES_DOT_FUN_BAD',
            '-DTEST_R58_RANGES_FOR_EACH_N_BAD',
            '-DTEST_R58_NAMED_MOVED_LAMBDA_BAD',
            '-DTEST_R58_MUTABLE_FUNCTOR_BAD',
            '-DTEST_R58_RANGES_MUTABLE_FUNCTOR_BAD',
            '-DTEST_R58_UNIQUE_PTR_LAMBDA_BAD',
            '-DTEST_R58_UNIQUE_PTR_FUNCTOR_BAD',
            '-DTEST_R58_COPY_THEN_RESET_BAD',
            '-DTEST_R58_STD_FUNCTION_MUT_BAD',
            '-DTEST_R58_STD_REF_RANGES_BAD',
            '-DTEST_R58_BY_REF_CAPTURE_RESET_BAD',
            '-DTEST_R58_FOR_EACH_N_NON_RANGES_BAD',
            '-DTEST_R58_COUNT_IF_BAD',
            '-DTEST_R58_COPY_IF_BAD',
            '-DTEST_R58_TRANSFORM_BAD',
        ]
        cases_c20 = [
            '-DTEST_R58_C20_BIND_FRONT_BAD',
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, std='c++23', case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            with self.subTest(stdlib=label, std='c++20', case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++20', *stdlib_flags)
            for define in cases_c23:
                with self.subTest(stdlib=label, std='c++23', define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
            for define in cases_c20:
                with self.subTest(stdlib=label, std='c++20', define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++20', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
            if not stdlib_flags:
                with self.subTest(stdlib=label, std='c++23', define='-DTEST_R58_EXEC_POLICY_BAD'):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23',
                        '-DTEST_R58_EXEC_POLICY_BAD'
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
    def test_lifetime_ext_real_stl_r59_algorithm_by_ref_capture_mutation(self):
        src = self.root / 'r59_algo_by_ref_capture_mutation.cc'
        src.write_text('''
#include <algorithm>
#include <array>
#include <functional>
#include <list>
#include <memory>
#include <numeric>
#include <ranges>
#include <tuple>
#include <utility>
#include <vector>

// --- Negative (0-FP) controls ---
int safe_cases(std::shared_ptr<std::vector<int>>& param_p) {
    std::vector<int> input{1, 2};
    std::vector<int> empty;
    std::vector<int> out(2);
    int acc = 0;

    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::count_if(input.begin(), input.end(), [&p](int) {
            auto deferred = [&p] { p.reset(); };
            (void)deferred;
            return true;
        });
        acc += *it;
    }

    // 1. Read-only [&p] predicates across algorithms, ranges CPOs (including proj), invoke/apply.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::count_if(input.begin(), input.end(), [&p](int) { return p->size() > 0; });
        (void)std::find_if(input.begin(), input.end(), [&p](int) { return p != nullptr; });
        (void)std::any_of(input.begin(), input.end(), [&p](int) { return p->size() == 1; });
        (void)std::all_of(input.begin(), input.end(), [&p](int) { return p->size() > 0; });
        (void)std::none_of(input.begin(), input.end(), [&p](int) { return p->empty(); });
        (void)std::transform(input.begin(), input.end(), out.begin(),
                             [&p](int x) { return x + static_cast<int>(p->size()); });
        std::sort(input.begin(), input.end(),
                  [&p](int a, int b) { return a + static_cast<int>(p->size()) < b; });
        (void)std::accumulate(input.begin(), input.end(), 0,
                              [&p](int s, int x) { return s + x + static_cast<int>(p->size()); });
        (void)std::ranges::count_if(input, [&p](int) { return p->size() > 0; });
        (void)std::ranges::transform(input, out.begin(), [](int x) { return x; },
                                     [&p](int x) { return x + static_cast<int>(p->size()); });
        (void)std::erase_if(out, [&p](int) { return p->empty(); });
        (void)std::invoke([&p]() { return p->size(); });
        std::apply([&p](int) { (void)p->size(); }, std::make_tuple(1));
        acc += *it;
    }

    // 2. Surviving shared_ptr p2 keeps pointee alive when [&p] resets p.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto p2 = p;
        auto it = p->begin();
        (void)std::count_if(input.begin(), input.end(), [&p](int) { p.reset(); return true; });
        (void)std::ranges::count_if(input, [&p](int) { p.reset(); return true; });
        (void)std::invoke([&p]() { p.reset(); });
        (void)p2;
        acc += *it;
    }

    // 3. Provably empty ranges (empty, begin..begin, generate_n 0/-1, erase_if empty).
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::count_if(empty.begin(), empty.end(), [&p](int) { p.reset(); return true; });
        (void)std::count_if(input.begin(), input.begin(), [&p](int) { p.reset(); return true; });
        (void)std::find_if(empty.begin(), empty.end(), [&p](int) { p.reset(); return true; });
        (void)std::transform(empty.begin(), empty.end(), out.begin(),
                             [&p](int x) { p.reset(); return x; });
        (void)std::transform(input.begin(), input.begin(), out.begin(),
                             [&p](int x) { p.reset(); return x; });
        std::generate(empty.begin(), empty.end(), [&p]() { p.reset(); return 1; });
        (void)std::generate_n(out.begin(), 0, [&p]() { p.reset(); return 1; });
        (void)std::generate_n(out.begin(), -1, [&p]() { p.reset(); return 1; });
        std::sort(empty.begin(), empty.end(), [&p](int a, int b) { p.reset(); return a < b; });
        (void)std::accumulate(empty.begin(), empty.end(), 0,
                              [&p](int s, int x) { p.reset(); return s + x; });
        (void)std::ranges::count_if(empty, [&p](int) { p.reset(); return true; });
        (void)std::ranges::count_if(input.begin(), input.begin(),
                                    [&p](int) { p.reset(); return true; });
        (void)std::ranges::transform(empty, out.begin(), [](int x) { return x; },
                                     [&p](int x) { p.reset(); return x; });
        (void)std::ranges::for_each(empty, [](int) {}, [&p](int x) { p.reset(); return x; });
        (void)std::erase_if(empty, [&p](int) { p.reset(); return true; });
        acc += *it;
    }

    // 4. std::ref(mut_fn) on provably empty range.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto fn = [q = std::move(p)](int) mutable { q.reset(); return true; };
        (void)std::count_if(empty.begin(), empty.end(), std::ref(fn));
        (void)std::ranges::count_if(empty, std::ref(fn));
        acc += *it;
    }

    // 5. Wrapper factory construction without invocation (bind_front, not_fn, std::function).
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto w1 = std::bind_front([&p](int) { p.reset(); return true; });
        auto w2 = std::not_fn([&p](int) { p.reset(); return true; });
        (void)w1;
        (void)w2;
        acc += *it;
    }
    {
        auto pit = param_p->begin();
        std::function<bool(int)> w3 = [&param_p](int) { param_p.reset(); return true; };
        (void)w3;
        acc += *pit;
    }

    // 6. Data/value lambdas in std::fill / std::replace_if are stored, not invoked.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::function<void()>> cbs(1);
        std::fill(cbs.begin(), cbs.end(), [&p]() { p.reset(); });
        std::replace_if(cbs.begin(), cbs.end(), [](const std::function<void()>&) { return true; },
                        [&p]() { p.reset(); });
        acc += *it;
    }

    // 7. Read-only [&v] and iterator-stable list::push_back.
    {
        std::vector<int> v{10, 20};
        auto vit = v.begin();
        (void)std::count_if(input.begin(), input.end(), [&v](int) { return !v.empty(); });
        acc += *vit;

        std::list<int> lst{10, 20};
        auto lit = lst.begin();
        (void)std::count_if(input.begin(), input.end(),
                            [&lst](int x) { lst.push_back(x); return true; });
        acc += *lit;
    }

    return acc;
}

// --- Positive (0-FN) cases ---
#ifdef TEST_CAPTURED_ELEMENT_RESET
int bad_case() {
    std::array<std::shared_ptr<std::vector<int>>, 1> owners{
        std::make_shared<std::vector<int>>(1, 42)};
    auto it = owners[0]->begin();
    std::vector<int> input{1};
    (void)std::count_if(input.begin(), input.end(),
                        [&owners](int) { owners[0].reset(); return true; });
    return *it;
}
#endif

#ifdef TEST_R59_CODEX_COUNT_IF_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    (void)std::count_if(input.begin(), input.end(), [&p](int) { p.reset(); return true; });
    return *it;
}
#endif

#ifdef TEST_R59_FIND_IF_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    (void)std::find_if(input.begin(), input.end(), [&p](int) { p.reset(); return true; });
    return *it;
}
#endif

#ifdef TEST_R59_ANY_OF_IMPLICIT_REF_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    (void)std::any_of(input.begin(), input.end(), [&](int) { p.reset(); return true; });
    return *it;
}
#endif

#ifdef TEST_R59_ALL_OF_INIT_REF_UNIQUE_BAD
int bad_case() {
    auto up = std::make_unique<std::vector<int>>(1, 42);
    auto it = up->begin();
    std::vector<int> input{1};
    (void)std::all_of(input.begin(), input.end(), [&r = up](int) { r.reset(); return true; });
    return *it;
}
#endif

#ifdef TEST_R59_NONE_OF_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    (void)std::none_of(input.begin(), input.end(), [&p](int) { p.reset(); return false; });
    return *it;
}
#endif

#ifdef TEST_R59_TRANSFORM_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1}, out(1);
    (void)std::transform(input.begin(), input.end(), out.begin(),
                         [&p](int x) { p.reset(); return x; });
    return *it;
}
#endif

#ifdef TEST_R59_COPY_IF_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1}, out(1);
    (void)std::copy_if(input.begin(), input.end(), out.begin(),
                       [&p](int) { p.reset(); return true; });
    return *it;
}
#endif

#ifdef TEST_R59_REMOVE_IF_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    (void)std::remove_if(input.begin(), input.end(), [&p](int) { p.reset(); return true; });
    return *it;
}
#endif

#ifdef TEST_R59_GENERATE_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> out(1);
    std::generate(out.begin(), out.end(), [&p]() { p.reset(); return 1; });
    return *it;
}
#endif

#ifdef TEST_R59_GENERATE_N_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> out(1);
    (void)std::generate_n(out.begin(), 1, [&p]() { p.reset(); return 1; });
    return *it;
}
#endif

#ifdef TEST_R59_SORT_COMP_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{2, 1};
    std::sort(input.begin(), input.end(), [&p](int a, int b) { p.reset(); return a < b; });
    return *it;
}
#endif

#ifdef TEST_R59_ACCUMULATE_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    (void)std::accumulate(input.begin(), input.end(), 0,
                          [&p](int s, int x) { p.reset(); return s + x; });
    return *it;
}
#endif

#ifdef TEST_R59_PARTITION_SINGLE_ELEM_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> one{1};
    (void)std::partition(one.begin(), one.end(), [&p](int) { p.reset(); return true; });
    return *it;
}
#endif

#ifdef TEST_R59_ERASE_IF_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> work{1};
    (void)std::erase_if(work, [&p](int) { p.reset(); return false; });
    return *it;
}
#endif

#ifdef TEST_R59_RANGES_COUNT_IF_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    (void)std::ranges::count_if(input, [&p](int) { p.reset(); return true; });
    return *it;
}
#endif

#ifdef TEST_R59_RANGES_FIND_IF_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    (void)std::ranges::find_if(input, [&p](int) { p.reset(); return true; });
    return *it;
}
#endif

#ifdef TEST_R59_RANGES_ANY_OF_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    (void)std::ranges::any_of(input, [&p](int) { p.reset(); return true; });
    return *it;
}
#endif

#ifdef TEST_R59_RANGES_TRANSFORM_PROJ_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1}, out(1);
    (void)std::ranges::transform(input, out.begin(), [](int x) { return x; },
                                 [&p](int x) { p.reset(); return x; });
    return *it;
}
#endif

#ifdef TEST_R59_RANGES_FOR_EACH_PROJ_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    (void)std::ranges::for_each(input, [](int) {}, [&p](int x) { p.reset(); return x; });
    return *it;
}
#endif

#ifdef TEST_R59_NAMED_LAMBDA_AND_REF_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    auto fn = [&p](int) { p.reset(); return true; };
    (void)std::count_if(input.begin(), input.end(), std::ref(fn));
    return *it;
}
#endif

#ifdef TEST_R59_NOT_FN_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    (void)std::count_if(input.begin(), input.end(),
                        std::not_fn([&p](int) { p.reset(); return false; }));
    return *it;
}
#endif

#ifdef TEST_R59_INVOKE_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::invoke([&p]() { p.reset(); });
    return *it;
}
#endif

#ifdef TEST_R59_APPLY_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::apply([&p](int) { p.reset(); }, std::make_tuple(1));
    return *it;
}
#endif

#ifdef TEST_R59_SHARED_COPY_THEN_RESET_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto p2 = p;
    auto it = p->begin();
    std::vector<int> input{1};
    (void)std::count_if(input.begin(), input.end(), [&p](int) { p.reset(); return true; });
    int ok = *it;
    p2.reset();
    return ok + *it;
}
#endif

#ifdef TEST_R59_POINTEE_CLEAR_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto p2 = p;
    auto it = p->begin();
    std::vector<int> input{1};
    (void)std::count_if(input.begin(), input.end(), [&p](int) { p->clear(); return true; });
    (void)p2;
    return *it;
}
#endif

#ifdef TEST_R59_CONTAINER_CLEAR_BAD
int bad_case() {
    std::vector<int> v{1, 2};
    auto it = v.begin();
    std::vector<int> input{1};
    (void)std::count_if(input.begin(), input.end(), [&v](int) { v.clear(); return true; });
    return *it;
}
#endif

#ifdef TEST_R59_C20_BIND_FRONT_BAD
int bad_case() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<int> input{1};
    auto w = std::bind_front([&p](int) { p.reset(); return true; });
    (void)std::count_if(input.begin(), input.end(), w);
    return *it;
}
#endif
''')
        stdlibs = [[]]
        libcxx_probe = subprocess.run(
            ['clang++', '-std=c++23', '-stdlib=libc++', '-fsyntax-only', '-x', 'c++', '-'],
            input='#include <algorithm>\n#include <functional>\n#include <memory>\n#include <numeric>\n#include <ranges>\n#include <vector>\n',
            text=True,
            capture_output=True,
        )
        if libcxx_probe.returncode == 0:
            stdlibs.append(['-stdlib=libc++'])

        inv_msg = 'use of iterator, pointer, or view invalidated by container mutation'
        cases_c23 = [
            '-DTEST_CAPTURED_ELEMENT_RESET',
            '-DTEST_R59_CODEX_COUNT_IF_BAD',
            '-DTEST_R59_FIND_IF_BAD',
            '-DTEST_R59_ANY_OF_IMPLICIT_REF_BAD',
            '-DTEST_R59_ALL_OF_INIT_REF_UNIQUE_BAD',
            '-DTEST_R59_NONE_OF_BAD',
            '-DTEST_R59_TRANSFORM_BAD',
            '-DTEST_R59_COPY_IF_BAD',
            '-DTEST_R59_REMOVE_IF_BAD',
            '-DTEST_R59_GENERATE_BAD',
            '-DTEST_R59_GENERATE_N_BAD',
            '-DTEST_R59_SORT_COMP_BAD',
            '-DTEST_R59_ACCUMULATE_BAD',
            '-DTEST_R59_PARTITION_SINGLE_ELEM_BAD',
            '-DTEST_R59_ERASE_IF_BAD',
            '-DTEST_R59_RANGES_COUNT_IF_BAD',
            '-DTEST_R59_RANGES_FIND_IF_BAD',
            '-DTEST_R59_RANGES_ANY_OF_BAD',
            '-DTEST_R59_RANGES_TRANSFORM_PROJ_BAD',
            '-DTEST_R59_RANGES_FOR_EACH_PROJ_BAD',
            '-DTEST_R59_NAMED_LAMBDA_AND_REF_BAD',
            '-DTEST_R59_NOT_FN_BAD',
            '-DTEST_R59_INVOKE_BAD',
            '-DTEST_R59_APPLY_BAD',
            '-DTEST_R59_SHARED_COPY_THEN_RESET_BAD',
            '-DTEST_R59_POINTEE_CLEAR_BAD',
            '-DTEST_R59_CONTAINER_CLEAR_BAD',
        ]
        cases_c20 = [
            '-DTEST_R59_C20_BIND_FRONT_BAD',
        ]
        for stdlib_flags in stdlibs:
            label = stdlib_flags[0] if stdlib_flags else 'libstdc++'
            with self.subTest(stdlib=label, std='c++23', case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags)
            with self.subTest(stdlib=label, std='c++20', case='negative'):
                self.run_cli(0, '--checks', 'lifetime-ext', src, '--', '-std=c++20', *stdlib_flags)
            for define in cases_c23:
                with self.subTest(stdlib=label, std='c++23', define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++23', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)
            for define in cases_c20:
                with self.subTest(stdlib=label, std='c++20', define=define):
                    out = self.run_cli(
                        1, '--checks', 'lifetime-ext', src, '--', '-std=c++20', *stdlib_flags,
                        define
                    )
                    self.assertIn('lifetime-ext=1', out)
                    self.assertIn(inv_msg, out)

    def test_concurrency_signal_handler_virtual_dispatch(self):
        src = self.root / 'signal_virtual.cc'
        src.write_text('''#include <cstdio>
#include "safecpp/concurrency.h"
struct Base { virtual void run() {} };
struct Derived : Base { void run() override { std::puts("unsafe"); } };
Derived derived;
Base& receiver = derived;
SAFECPP_SIGNAL_HANDLER void handler(int) { receiver.run(); }
''')
        result = self.run_cli(1, '--checks', 'concurrency', src)
        self.assertIn('call to non-async-signal-safe operation inside signal handler', result)

    def test_concurrency_signal_forwarded_callback_arguments(self):
        cases = {
            'direct_unsafe': (1, '''void forward(int (*cb)(const char*)) { cb("unsafe"); }
SAFECPP_SIGNAL_HANDLER void handler(int) { forward(&std::puts); }
'''),
            'safe': (0, '''int safe_callback(const char*) { return 0; }
void forward(int (*cb)(const char*)) { cb("safe"); }
SAFECPP_SIGNAL_HANDLER void handler(int) { forward(&safe_callback); }
'''),
            'unused': (0, '''void ignore(int (*cb)(const char*)) { (void)cb; }
SAFECPP_SIGNAL_HANDLER void handler(int) { ignore(&std::puts); }
'''),
            'local_alias': (1, '''void forward(int (*cb)(const char*)) { cb("alias"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &std::puts;
    forward(cb);
}
'''),
            'overwrite': (0, '''int safe_callback(const char*) { return 0; }
void forward(int (*cb)(const char*)) { cb("overwritten"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &std::puts;
    cb = &safe_callback;
    forward(cb);
}
'''),
            'function_reference_unsafe': (1, '''void forward(int (&cb)(const char*)) { cb("ref"); }
SAFECPP_SIGNAL_HANDLER void handler(int) { forward(std::puts); }
'''),
            'function_reference_safe': (0, '''int safe_callback(const char*) { return 0; }
void forward(int (&cb)(const char*)) { cb("ref"); }
SAFECPP_SIGNAL_HANDLER void handler(int) { forward(safe_callback); }
'''),
            'function_reference_two_hops': (1, '''void second(int (&cb)(const char*)) { cb("ref"); }
void first(int (&cb)(const char*)) { second(cb); }
SAFECPP_SIGNAL_HANDLER void handler(int) { first(std::puts); }
'''),
            'two_hops': (1, '''void forward1(int (*cb)(const char*)) { cb("unsafe"); }
void forward2(int (*cb)(const char*)) { forward1(cb); }
SAFECPP_SIGNAL_HANDLER void handler(int) { forward2(&std::puts); }
'''),
            'lambda_capture_unsafe': (1, '''SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &std::puts;
    [cb] { cb("lambda"); }();
}
'''),
            'lambda_capture_safe': (0, '''int safe_callback(const char*) { return 0; }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &safe_callback;
    [cb] { cb("lambda"); }();
}
'''),
            'lambda_capture_named_snapshot': (1, '''
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &std::puts;
    auto make = [cb] { cb("lambda"); };
    cb = nullptr;
    make();
}
'''),
            'lambda_capture_named_unsafe': (1, '''int safe_callback(const char*) { return 0; }
using P = int (*)(const char*);
SAFECPP_SIGNAL_HANDLER void handler(int) {
    P cb = &safe_callback;
    auto make = [&cb] { cb("lambda"); };
    cb = &std::puts;
    make();
}
'''),
            'lambda_capture_named_snapshot_safe': (0, '''int safe_callback(const char*) { return 0; }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &safe_callback;
    auto make = [cb] { cb("lambda"); };
    cb = &std::puts;
    make();
}
'''),
            'lambda_capture_immediate_overwrite_safe': (0, '''int safe_callback(const char*) { return 0; }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    [cb = &std::puts]() mutable { cb = &safe_callback; cb("lambda"); }();
}
'''),
            'lambda_capture_init_unsafe': (1, '''SAFECPP_SIGNAL_HANDLER void handler(int) {
    [cb = &std::puts] { cb("lambda"); }();
}
'''),
            'lambda_capture_unused': (0, '''SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &std::puts;
    [cb] { (void)cb; }();
}
'''),
            'bind_placeholder': (1, '''#include <functional>
void forward(int, int (*cb)(const char*)) { cb("bind"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto bound = std::bind(&forward, 1, std::placeholders::_2);
    bound(0, &std::puts);
}
'''),
            'bind_back_stored': (1, '''
void forward(int, int (*cb)(const char*)) { cb("back"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &std::puts;
    auto bound = std::bind_back(&forward, cb);
    bound(1);
}
'''),
            'bind_front_unsafe_snapshot': (1, '''#include <functional>
void forward(int (*cb)(const char*)) { cb("bind"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &std::puts;
    auto bound = std::bind_front(&forward, cb);
    cb = nullptr;
    bound();
}
'''),
            'bind_front_safe_snapshot': (0, '''#include <functional>
int safe_callback(const char*) { return 0; }
void forward(int (*cb)(const char*)) { cb("bind"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &safe_callback;
    auto bound = std::bind_front(&forward, cb);
    cb = &std::puts;
    bound();
}
'''),
            'bind_front_assignment_safe': (0, '''#include <functional>
using F = int (*)(const char*);
int safe_callback(const char*) { return 0; }
void forward(F cb) { cb("assign"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto bound = std::bind_front(&forward, &std::puts);
    bound = std::bind_front(&forward, &safe_callback);
    bound();
}
'''),
            'bind_front_assignment_unsafe': (1, '''#include <functional>
using F = int (*)(const char*);
int safe_callback(const char*) { return 0; }
void forward(F cb) { cb("assign"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto bound = std::bind_front(&forward, &safe_callback);
    bound = std::bind_front(&forward, &std::puts);
    bound();
}
'''),
            'bind_front_ref_assignment_safe': (0, '''#include <functional>
using F = int (*)(const char*);
int safe_callback(const char*) { return 0; }
void forward(F cb) { cb("assign"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &std::puts;
    auto bound = std::bind_front(&forward, std::ref(cb));
    cb = &safe_callback;
    bound();
}
'''),
            'bind_front_ref_assignment_unsafe': (1, '''#include <functional>
using F = int (*)(const char*);
int safe_callback(const char*) { return 0; }
void forward(F cb) { cb("assign"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &safe_callback;
    auto bound = std::bind_front(&forward, std::ref(cb));
    cb = &std::puts;
    bound();
}
'''),
            'bind_front_unsafe': (1, '''#include <functional>
void forward(int (*cb)(const char*)) { cb("bind"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto bound = std::bind_front(&forward, &std::puts);
    bound();
}
'''),
            'bind_front_safe': (0, '''#include <functional>
int safe_callback(const char*) { return 0; }
void forward(int (*cb)(const char*)) { cb("bind"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto bound = std::bind_front(&forward, &safe_callback);
    bound();
}
'''),
            'std_invoke': (1, '''#include <functional>
void forward(int (*cb)(const char*)) { cb("invoke"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    std::invoke(&forward, &std::puts);
}
'''),
            'std_invoke_bound_unsafe': (1, '''#include <functional>
void forward(int (*cb)(const char*)) { cb("invoke-bound"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto bound = std::bind_front(&forward, &std::puts);
    std::invoke(bound);
}
'''),
            'std_invoke_bound_safe': (0, '''#include <functional>
int safe_callback(const char*) { return 0; }
void forward(int (*cb)(const char*)) { cb("invoke-bound"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto bound = std::bind_front(&forward, &safe_callback);
    std::invoke(bound);
}
'''),
            'std_invoke_bound_live_ref': (1, '''#include <functional>
int safe_callback(const char*) { return 0; }
void forward(int (*cb)(const char*)) { cb("invoke-ref"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &safe_callback;
    auto bound = std::bind_front(&forward, std::ref(cb));
    cb = &std::puts;
    std::invoke(bound);
}
'''),
            'std_invoke_bound_mixed': (1, '''#include <functional>
void forward(int, int (*cb)(const char*)) { cb("invoke-bound"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto bound = std::bind_front(&forward, 1);
    std::invoke(bound, &std::puts);
}
'''),
            'std_invoke_r_bound': (1, '''#include <functional>
void forward(int (*cb)(const char*)) { cb("invoke-r-bound"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto bound = std::bind(&forward, &std::puts);
    std::invoke_r<void>(bound);
}
'''),
            'apply_temporary': (1, '''#include <tuple>
void forward(int (*cb)(const char*)) { cb("apply"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    std::apply(&forward, std::tuple{&std::puts});
}
'''),
            'apply_make_tuple': (1, '''#include <tuple>
void forward(int (*cb)(const char*)) { cb("make"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    std::apply(&forward, std::make_tuple(&std::puts));
}
'''),
            'apply_snapshot': (1, '''#include <tuple>
int safe_callback(const char*) { return 0; }
void forward(int (*cb)(const char*)) { cb("snapshot"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &std::puts;
    const auto saved = std::make_tuple(cb);
    cb = &safe_callback;
    std::apply(&forward, saved);
}
'''),
            'apply_snapshot_reverse': (0, '''#include <tuple>
int safe_callback(const char*) { return 0; }
void forward(int (*cb)(const char*)) { cb("snapshot"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &std::puts;
    cb = &safe_callback;
    const auto saved = std::make_tuple(cb);
    cb = &std::puts;
    std::apply(&forward, saved);
}
'''),
            'apply_tie': (1, '''#include <tuple>
int safe_callback(const char*) { return 0; }
void forward(int (*cb)(const char*)) { cb("tie"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &safe_callback;
    const auto saved = std::tie(cb);
    cb = &std::puts;
    std::apply(&forward, saved);
}
'''),
            'apply_empty_snapshot': (0, '''#include <tuple>
using Callback = int (*)(const char*);
void forward(Callback cb) { if (cb) cb("empty"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    Callback cb = nullptr;
    const auto saved = std::make_tuple(cb);
    cb = &std::puts;
    std::apply(&forward, saved);
}
'''),
            'apply_snapshot_copy_safe': (0, '''#include <tuple>
int safe_callback(const char*) { return 0; }
void forward(int (*cb)(const char*)) { cb("copy"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &safe_callback;
    const auto first = std::make_tuple(cb);
    cb = &std::puts;
    const auto second = first;
    std::apply(&forward, second);
}
'''),
            'apply_moved_snapshot': (1, '''#include <tuple>
int safe_callback(const char*) { return 0; }
void forward(int (*cb)(const char*)) { cb("moved"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &std::puts;
    const auto saved = std::make_tuple(cb);
    cb = &safe_callback;
    std::apply(&forward, std::move(saved));
}
'''),
            'apply_snapshot_copy_unsafe': (1, '''#include <tuple>
int safe_callback(const char*) { return 0; }
void forward(int (*cb)(const char*)) { cb("copy"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &std::puts;
    const auto first = std::make_tuple(cb);
    cb = &safe_callback;
    const auto second = first;
    std::apply(&forward, second);
}
'''),
            'apply_safe': (0, '''#include <tuple>
int safe_callback(const char*) { return 0; }
void forward(int (*cb)(const char*)) { cb("safe"); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    std::apply(&forward, std::tuple{&safe_callback});
}
'''),
            'apply_multiple': (1, '''#include <tuple>
int safe_callback(const char*) { return 0; }
void forward(int (*first)(const char*), int (*second)(const char*)) {
    second("multiple");
}
SAFECPP_SIGNAL_HANDLER void handler(int) {
    std::apply(&forward, std::tuple{&safe_callback, &std::puts});
}
'''),
        }
        for name, (status, body) in cases.items():
            with self.subTest(case=name):
                src = self.root / f'signal_forwarded_{name}.cc'
                header = '#include <cstdio>\n#include "safecpp/concurrency.h"\n'
                if name == 'bind_back_stored':
                    header += '''#if defined(__clang__) && defined(_GLIBCXX_RELEASE) && _GLIBCXX_RELEASE == 14
namespace std { template<class F, class B> struct bind_back_result { void operator()(int) const; };
template<class F, class B> bind_back_result<F, B> bind_back(F, B); }
#else
#include <functional>
#endif
'''
                src.write_text(header + body)
                if name == 'std_invoke_r_bound' or name == 'bind_back_stored':
                    extra = ('--std', 'c++23')
                elif name.startswith('bind_front_') or name.startswith('std_invoke_bound_'):
                    extra = ('--std', 'c++20')
                else:
                    extra = ()
                result = self.run_cli(status, '--checks', 'concurrency', *extra, src)
                if status:
                    self.assertIn('call to non-async-signal-safe operation inside signal handler', result)

    def test_concurrency_signal_lambda_reference_callback_arguments(self):
        cases = {
            'immediate_unsafe': (1, '''using P = int (*)(const char*);
SAFECPP_SIGNAL_HANDLER void handler(int) { P cb = &std::puts; [&cb] { cb("ref"); }(); }
'''),
            'named_unsafe': (1, '''using P = int (*)(const char*);
SAFECPP_SIGNAL_HANDLER void handler(int) { P cb = &std::puts; auto f = [&cb] { cb("ref"); }; f(); }
'''),
            'named_safe': (0, '''using P = int (*)(const char*);
int safe(const char*) { return 0; }
SAFECPP_SIGNAL_HANDLER void handler(int) { P cb = &std::puts; auto f = [&cb] { cb("ref"); }; cb = &safe; f(); }
'''),
            'immediate_safe': (0, '''using P = int (*)(const char*);
int safe(const char*) { return 0; }
SAFECPP_SIGNAL_HANDLER void handler(int) { P cb = &safe; [&cb] { cb("ref"); }(); }
'''),
            'reference_alias_unsafe': (1, '''using P = int (*)(const char*);
SAFECPP_SIGNAL_HANDLER void handler(int) { P cb = &std::puts; P& alias = cb; [&alias] { alias("ref"); }(); }
'''),
            'reference_assignment_safe': (0, '''using P = int (*)(const char*);
int safe(const char*) { return 0; }
SAFECPP_SIGNAL_HANDLER void handler(int) { P cb = &std::puts; auto set = [&cb] { cb = &safe; }; set(); [&cb] { cb("ref"); }(); }
'''),
        }
        for name, (status, body) in cases.items():
            with self.subTest(case=name):
                src = self.root / f'signal_lambda_reference_{name}.cc'
                src.write_text('#include <cstdio>\n#include "safecpp/concurrency.h"\n' + body)
                result = self.run_cli(status, '--checks', 'concurrency', src)
                if status:
                    self.assertIn('call to non-async-signal-safe operation inside signal handler', result)

    def test_concurrency_signal_invoke_lambda_callback_arguments(self):
        cases = {
            'immediate': (1, '''SAFECPP_SIGNAL_HANDLER void handler(int) {
    std::invoke([cb = &std::puts] { cb("invoke"); });
}
'''),
            'named': (1, '''SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto f = [cb = &std::puts] { cb("invoke"); };
    std::invoke(f);
}
'''),
            'reference': (1, '''using P = int (*)(const char*);
SAFECPP_SIGNAL_HANDLER void handler(int) {
    P cb = &std::puts;
    auto f = [&cb] { cb("invoke"); };
    std::invoke(f);
}
'''),
            'safe': (0, '''int safe(const char*) { return 0; }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    std::invoke([cb = &safe] { cb("invoke"); });
}
'''),
            'invoke_r': (1, '''SAFECPP_SIGNAL_HANDLER void handler(int) {
    std::invoke_r<int>([cb = &std::puts] { return cb("invoke"); });
}
'''),
            'apply': (1, '''#include <tuple>
SAFECPP_SIGNAL_HANDLER void handler(int) {
    std::apply([cb = &std::puts] { cb("apply"); }, std::tuple<>{});
}
'''),
        }
        for name, (status, body) in cases.items():
            with self.subTest(case=name):
                src = self.root / f'signal_invoke_lambda_{name}.cc'
                src.write_text('#include <cstdio>\n#include <functional>\n#include "safecpp/concurrency.h"\n' + body)
                result = self.run_cli(status, '--std', 'c++23', '--checks', 'concurrency', src)
                if status:
                    self.assertIn('call to non-async-signal-safe operation inside signal handler', result)

    def test_concurrency_signal_constructor_callback_arguments(self):
        cases = {
            'unsafe': (1, '''struct Run { Run(int (*cb)(const char*)) { cb("ctor"); } };
SAFECPP_SIGNAL_HANDLER void handler(int) { Run run(&std::puts); }
'''),
            'safe': (0, '''int safe_callback(const char*) { return 0; }
struct Run { Run(int (*cb)(const char*)) { cb("ctor"); } };
SAFECPP_SIGNAL_HANDLER void handler(int) { Run run(&safe_callback); }
'''),
            'unused': (0, '''struct Run { Run(int (*cb)(const char*)) { (void)cb; } };
SAFECPP_SIGNAL_HANDLER void handler(int) { Run run(&std::puts); }
'''),
            'overwrite': (0, '''int safe_callback(const char*) { return 0; }
struct Run { Run(int (*cb)(const char*)) { cb("ctor"); } };
SAFECPP_SIGNAL_HANDLER void handler(int) {
    auto cb = &std::puts;
    cb = &safe_callback;
    Run run(cb);
}
'''),
            'initializer': (1, '''struct Run { int n; Run(int (*cb)(const char*)) : n(cb("ctor")) {} };
SAFECPP_SIGNAL_HANDLER void handler(int) { Run run(&std::puts); }
'''),
            'nested_initializer': (1, '''struct Body { Body(int (*cb)(const char*)) { cb("nested"); } };
struct Run { Body body; Run(int (*cb)(const char*)) : body(cb) {} };
SAFECPP_SIGNAL_HANDLER void handler(int) { Run run(&std::puts); }
'''),
            'intermediary': (1, '''struct Body { Body(int (*cb)(const char*)) { cb("intermediary"); } };
void helper(int (*cb)(const char*)) { Body body(cb); }
SAFECPP_SIGNAL_HANDLER void handler(int) { helper(&std::puts); }
'''),
            'inherited_unsafe': (1, '''struct Base { Base(int (*cb)(const char*)) { cb("inherited"); } };
struct Derived : Base { using Base::Base; };
SAFECPP_SIGNAL_HANDLER void handler(int) { Derived value(&std::puts); }
'''),
            'inherited_safe': (0, '''int safe_callback(const char*) { return 0; }
struct Base { Base(int (*cb)(const char*)) { cb("inherited"); } };
struct Derived : Base { using Base::Base; };
SAFECPP_SIGNAL_HANDLER void handler(int) { Derived value(&safe_callback); }
'''),
            'inherited_function_reference': (1, '''struct Base { Base(int (&cb)(const char*)) { cb("inherited-ref"); } };
struct Derived : Base { using Base::Base; };
SAFECPP_SIGNAL_HANDLER void handler(int) { Derived value(std::puts); }
'''),
            'inherited_out_of_line': (1, '''struct Base {
    Base(int value, int (*cb)(const char*));
};
Base::Base(int value, int (*cb)(const char*)) { if (value) cb("inherited"); }
struct Derived : Base { using Base::Base; };
SAFECPP_SIGNAL_HANDLER void handler(int) { Derived value(1, &std::puts); }
'''),
            'inherited_virtual_base_field': (1, '''struct Base { Base(int (*cb)(const char*)) { (void)cb; } };
struct Mid : virtual Base { using Base::Base; int n = std::puts("field"); };
struct Derived : Mid { using Mid::Mid; };
SAFECPP_SIGNAL_HANDLER void handler(int) { Derived value(&std::puts); }
'''),
        }
        for name, (status, body) in cases.items():
            with self.subTest(case=name):
                src = self.root / f'signal_constructor_{name}.cc'
                src.write_text('#include <cstdio>\n#include "safecpp/concurrency.h"\n' + body)
                result = self.run_cli(status, '--checks', 'concurrency', src)
                if status:
                    self.assertIn('call to non-async-signal-safe operation inside signal handler', result)

    def test_concurrency_shared_ptr_aliasing_constructor_stack_provenance(self):
        bad = self.root / 'shared_ptr_aliasing_detached.cc'
        bad.write_text('''#include <memory>
#include <thread>
#include "safecpp/concurrency.h"
void launch() {
    auto owner = std::make_shared<int>();
    int local = 0;
    std::thread([](std::shared_ptr<int> p) { ++*p; },
                std::shared_ptr<int>(owner, &local)).detach();
}
''')
        result = self.run_cli(1, '--checks', 'concurrency', bad)
        self.assertIn('stack address or local reference passed across thread boundary', result)

        safe = self.root / 'shared_ptr_owner_control.cc'
        safe.write_text('''#include <memory>
#include <thread>
#include "safecpp/concurrency.h"
void launch() {
    auto owner = std::make_shared<int>();
    std::thread([](std::shared_ptr<int> p) { ++*p; }, owner).join();
}
''')
        self.run_cli(0, '--checks', 'concurrency', safe)

        heap_member = self.root / 'shared_ptr_aliasing_heap_member.cc'
        heap_member.write_text('''#include <memory>
#include <thread>
#include "safecpp/concurrency.h"
struct Holder { int value = 0; };
void launch() {
    auto owner = std::make_shared<Holder>();
    std::thread([](std::shared_ptr<int> p) { ++*p; },
                std::shared_ptr<int>(owner, &owner->value)).detach();
}
''')
        self.run_cli(0, '--checks', 'concurrency', heap_member)

        named = self.root / 'shared_ptr_aliasing_named_reassignment.cc'
        named.write_text('''#include <memory>
#include <thread>
#include "safecpp/concurrency.h"
void launch(bool bad) {
    auto owner = std::make_shared<int>();
    int local = 0;
    std::shared_ptr<int> p = owner;
    p = bad ? std::shared_ptr<int>(owner, &local) : owner;
    std::thread([](std::shared_ptr<int> q) { ++*q; }, p).detach();
}
''')
        result = self.run_cli(1, '--checks', 'concurrency', named)
        self.assertIn('stack address or local reference passed across thread boundary', result)

        reset = self.root / 'shared_ptr_aliasing_reset.cc'
        reset.write_text('''#include <memory>
#include <thread>
#include "safecpp/concurrency.h"
void launch() {
    auto owner = std::make_shared<int>();
    int local = 0;
    std::shared_ptr<int> p(owner, &local);
    p.reset();
    std::thread([](std::shared_ptr<int>) {}, p).detach();
    p = owner;
    std::thread([](std::shared_ptr<int> q) { ++*q; }, p).detach();
}
''')
        self.run_cli(0, '--checks', 'concurrency', reset)

        reset_arg = self.root / 'shared_ptr_reset_argument_safe.cc'
        reset_arg.write_text('''#include <memory>
#include <thread>
#include "safecpp/concurrency.h"
void launch() {
    auto owner = std::make_shared<int>();
    int local = 0;
    std::shared_ptr<int> p(owner, &local);
    p.reset(new int(1));
    std::thread([](std::shared_ptr<int> q) { ++*q; }, p).detach();
}
''')
        self.run_cli(0, '--checks', 'concurrency', reset_arg)

        conditional = self.root / 'shared_ptr_aliasing_conditional_safe.cc'
        conditional.write_text('''#include <memory>
#include <thread>
#include "safecpp/concurrency.h"
void launch() {
    auto owner = std::make_shared<int>();
    int local = 0;
    std::shared_ptr<int> p = false ? std::shared_ptr<int>(owner, &local) : owner;
    std::thread([](std::shared_ptr<int> q) { ++*q; }, p).detach();
}
''')
        self.run_cli(0, '--checks', 'concurrency', conditional)

    def test_concurrency_async_get_exception_state_propagation(self):
        cases = {
            'unsafe': (1, '''
#include <future>
std::future<void> bad_get(std::future<void> f) {
    int local = 0;
    try {
        f.get();
    } catch (...) {
        return std::async(std::launch::async, [&local] { ++local; });
    }
    return {};
}
'''),
            'safe': (0, '''
#include <future>
std::future<void> safe_get(std::future<void> f) {
    try {
        f.get();
    } catch (...) {
        return std::async(std::launch::async, [] {});
    }
    return {};
}
'''),
            'consumed': (0, '''
#include <future>
std::future<void> consumed() {
    int local = 0;
    auto x = std::async(std::launch::async, [&local] { ++local; });
    try {
        x.get();
    } catch (...) {
        return x;
    }
    return {};
}
'''),
        }
        for name, (status, body) in cases.items():
            with self.subTest(case=name):
                src = self.root / f'async_get_exception_{name}.cc'
                src.write_text(body)
                result = self.run_cli(status, '--std', 'c++23', '--checks', 'concurrency', src)
                if status:
                    self.assertIn('stack address or local reference passed across thread boundary', result)

    def test_concurrency_async_wait_preserves_nontrivial_dtor_borrow(self):
        src = self.root / 'async_wait_dtor_borrow.cc'
        src.write_text('''#include <future>
#include "safecpp/concurrency.h"
struct Cleanup { int* p; ~Cleanup() { ++*p; } };
void bad_wait_then_destroy() {
    std::future<void> f;
    {
        int local = 0;
        Cleanup c{&local};
        f = std::async(std::launch::async, [c] {});
        f.wait();
    }
    f = {};
}
''')
        result = self.run_cli(1, '--checks', 'concurrency', src)
        self.assertIn('stack address or local reference passed across thread boundary', result)

    def test_concurrency_async_wait_nontrivial_capture_execution_borrow_is_safe(self):
        src = self.root / 'async_wait_nontrivial_capture_execution_safe.cc'
        src.write_text('''#include <future>
#include "safecpp/concurrency.h"
struct T { ~T() {} };
void safe() {
    std::future<void> f;
    { int local = 0; T t;
      f = std::async(std::launch::async, [t, &local] { ++local; });
      f.wait(); }
}
''')
        self.run_cli(0, '--checks', 'concurrency', src)

    def test_concurrency_async_conditional_wait_join_and_skip(self):
        safe_src = self.root / 'async_conditional_wait_safe.cc'
        safe_src.write_text('''#include <future>
#include "safecpp/concurrency.h"
struct T { ~T() {} };
void safe(bool condition) {
    std::future<void> f;
    { int local = 0; T t;
      if (condition) f = std::async(std::launch::async, [t, &local] { ++local; });
      else f = std::async(std::launch::async, [t, &local] { ++local; });
      f.wait(); }
}
''')
        self.run_cli(0, '--checks', 'concurrency', safe_src)

        unsafe_src = self.root / 'async_conditional_wait_unsafe.cc'
        unsafe_src.write_text(safe_src.read_text().replace(
            'void safe(bool condition)', 'void unsafe(bool condition)').replace(
            '      f.wait(); }', '      if (condition) f.wait(); }\n    f = {};'))
        result = self.run_cli(1, '--checks', 'concurrency', unsafe_src)
        self.assertIn('stack address or local reference passed across thread boundary', result)

    def test_concurrency_async_completed_execution_only_borrows_are_safe(self):
        src = self.root / 'async_wait_execution_only.cc'
        src.write_text('''#include <future>
#include "safecpp/concurrency.h"
struct Cleanup { int* p; ~Cleanup() { ++*p; } };
void safe_wait() {
    std::future<void> f;
    {
        int local = 0;
        f = std::async(std::launch::async, [&local] { (void)local; });
        f.wait();
    }
    f = {};
}
void safe_unique_get() {
    std::future<void> f;
    int local = 0;
    Cleanup c{&local};
    f = std::async(std::launch::async, [c] {});
    f.get();
}
''')
        self.run_cli(0, '--checks', 'concurrency', src)

    def test_concurrency_async_shared_get_retain_dtor_borrow(self):
        src = self.root / 'async_shared_conditional_dtor_borrow.cc'
        src.write_text('''#include <future>
#include "safecpp/concurrency.h"
struct Cleanup { int* p; ~Cleanup() { ++*p; } };
void bad_shared_get() {
    std::shared_future<void> f;
    { int local = 0; Cleanup c{&local};
      f = std::async(std::launch::async, [c] {}).share(); f.get(); }
    f = {};
}
''')
        result = self.run_cli(1, '--checks', 'concurrency', src)
        self.assertIn('stack address or local reference passed across thread boundary', result)

    def test_concurrency_async_conditional_wait_retain_dtor_borrow(self):
        src = self.root / 'async_conditional_dtor_borrow.cc'
        src.write_text('''#include <future>
#include "safecpp/concurrency.h"
struct Cleanup { int* p; ~Cleanup() { ++*p; } };
void bad_conditional_wait(bool should_wait) {
    std::future<void> f;
    { int local = 0; Cleanup c{&local};
      f = std::async(std::launch::async, [c] {});
      if (should_wait) f.wait(); }
    f = {};
}
''')
        result = self.run_cli(1, '--checks', 'concurrency', src)
        self.assertIn('stack address or local reference passed across thread boundary', result)

    def test_concurrency_async_nontrivial_stored_argument_retain_dtor_borrow(self):
        src = self.root / 'async_argument_dtor_borrow.cc'
        src.write_text('''#include <future>
#include "safecpp/concurrency.h"
struct Cleanup { int* p; ~Cleanup() { ++*p; } };
void bad_argument() {
    std::future<void> f;
    { int local = 0; Cleanup c{&local};
      f = std::async(std::launch::async, [](Cleanup) {}, c); }
    f = {};
}
''')
        result = self.run_cli(1, '--checks', 'concurrency', src)
        self.assertIn('stack address or local reference passed across thread boundary', result)

    def test_concurrency_signal_quick_exit_callback_safety(self):
        cases = {
            'none': (0, '''SAFECPP_SIGNAL_HANDLER void handler(int) {
    std::quick_exit(0);
}
'''),
            'safe': (0, '''void callback() {}
void register_callback() { std::at_quick_exit(callback); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    std::quick_exit(0);
}
'''),
            'unsafe': (1, '''void helper() { std::puts("unsafe"); }
void callback() { helper(); }
void register_callback() { std::at_quick_exit(callback); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    std::quick_exit(0);
}
'''),
            'unknown': (1, '''void (*callback)() = nullptr;
void register_callback() { std::at_quick_exit(callback); }
SAFECPP_SIGNAL_HANDLER void handler(int) {
    std::quick_exit(0);
}
'''),
        }
        for name, (status, body) in cases.items():
            with self.subTest(case=name):
                src = self.root / f'quick_exit_{name}.cc'
                src.write_text('#include <cstdio>\n#include <cstdlib>\n#include "safecpp/concurrency.h"\n' + body)
                result = self.run_cli(status, '--checks', 'concurrency', src)
                if status:
                    self.assertIn('call to non-async-signal-safe operation inside signal handler', result)

    def test_concurrency_signal_quick_exit_constexpr_alias(self):
        src = self.root / 'quick_exit_constexpr_alias.cc'
        src.write_text('''#include <cstdlib>
#include "safecpp/concurrency.h"
void safe_callback() {}
constexpr auto alias = &safe_callback;
void register_callback() { std::at_quick_exit(alias); }
SAFECPP_SIGNAL_HANDLER void handler(int) { std::quick_exit(0); }
''')
        self.run_cli(0, '--checks', 'concurrency', src)

    def test_concurrency_signal_quick_exit_unknown_conditional(self):
        src = self.root / 'quick_exit_unknown_conditional.cc'
        src.write_text('''#include <cstdio>
#include <cstdlib>
#include "safecpp/concurrency.h"
void safe_callback() {}
void (*get_unknown())() { return nullptr; }
void register_callback(bool select) {
    std::at_quick_exit(select ? safe_callback : get_unknown());
}
SAFECPP_SIGNAL_HANDLER void handler(int) { std::quick_exit(0); }
''')
        result = self.run_cli(1, '--checks', 'concurrency', src)
        self.assertIn('call to non-async-signal-safe operation inside signal handler', result)

    def test_concurrency_signal_quick_exit_constant_conditional(self):
        src = self.root / 'quick_exit_constant_conditional.cc'
        src.write_text('''#include <cstdlib>
#include "safecpp/concurrency.h"
void safe_callback() {}
void (*opaque)() = nullptr;
void register_callback() {
    std::at_quick_exit(true ? safe_callback : opaque);
}
SAFECPP_SIGNAL_HANDLER void handler(int) { std::quick_exit(0); }
''')
        self.run_cli(0, '--checks', 'concurrency', src)

    def test_concurrency_signal_virtual_exact_safe_only(self):
        src = self.root / 'signal_virtual_safe.cc'
        src.write_text('''#include <cstdio>
#include "safecpp/concurrency.h"
struct Base { virtual void run() { std::puts("base unsafe"); } };
struct Safe : Base { void run() override {} };
SAFECPP_SIGNAL_HANDLER void handler(int) {
    Safe value;
    static_cast<Base&>(value).run();
    void (Base::*pmf)() = &Base::run;
    (value.*pmf)();
}
''')
        self.run_cli(0, '--checks', 'concurrency', src)

    def test_concurrency_signal_virtual_final_and_qualified_are_checked(self):
        cases = {
            'final': 'Final value; value.run();',
            'qualified': 'Base value; value.Base::run();',
            'ordinary': 'Base value; value.run();',
        }
        for name, statement in cases.items():
            with self.subTest(case=name):
                src = self.root / f'signal_virtual_{name}.cc'
                src.write_text(f'''#include <cstdio>
#include "safecpp/concurrency.h"
struct Base {{ virtual void run() {{ std::puts("base unsafe"); }} }};
struct Final final : Base {{ void run() final {{ std::puts("final unsafe"); }} }};
SAFECPP_SIGNAL_HANDLER void handler(int) {{
    {statement}
}}
''')
                result = self.run_cli(1, '--checks', 'concurrency', src)
                self.assertIn('call to non-async-signal-safe operation inside signal handler', result)

    def test_concurrency_signal_virtual_ambiguous_diamond_is_conservative(self):
        src = self.root / 'signal_virtual_diamond.cc'
        src.write_text('''#include <cstdio>
#include "safecpp/concurrency.h"
struct Base { virtual void run() {} };
struct Left : Base { void run() override {} };
struct Right : Base { void run() override { std::puts("unsafe"); } };
struct Diamond : Left, Right {};
Diamond value;
SAFECPP_SIGNAL_HANDLER void handler(int) {
    static_cast<Base&>(static_cast<Right&>(value)).run();
}
''')
        result = self.run_cli(1, '--checks', 'concurrency', src)
        self.assertIn('call to non-async-signal-safe operation inside signal handler', result)

if __name__ == '__main__':
    unittest.main(argv=sys.argv[:1])
