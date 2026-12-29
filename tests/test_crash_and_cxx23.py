#!/usr/bin/env python3
"""Crash-safety (RecoveryExpr, malformed ASTs, incomplete types, deep nesting)
and C++23 syntax regression tests for safecpp across LLVM upgrades."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

CLI = sys.argv[1:] if __name__ == '__main__' else []

CRASH_MARKERS = (
    'PLEASE submit a bug report',
    'Stack dump:',
    'Assertion `',
    'Segmentation fault',
    'AddressSanitizer',
    'UndefinedBehaviorSanitizer',
)


@unittest.skipUnless(CLI, 'requires the built plugin and launcher supplied by CTest')
class CrashSafetyAndCxx23(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def run_cli_raw(self, *args):
        res = subprocess.run([*CLI, *args], cwd=self.root, capture_output=True, text=True)
        self.assertGreaterEqual(res.returncode, 0, f'process killed by signal {-res.returncode}:\n{res.stderr}')
        self.assertLess(res.returncode, 128, f'process terminated abnormally ({res.returncode}):\n{res.stderr}')
        for marker in CRASH_MARKERS:
            self.assertNotIn(marker, res.stderr, f'crash marker {marker!r} found:\n{res.stderr}')
        return res

    def test_recovery_and_malformed_inputs_never_crash(self):
        cases = {
            'recovery_calls.cc': '''
#include "safecpp/linear_type.h"
#include "safecpp/complete_reset.h"
#include "safecpp/sensitive_context.h"
struct SAFECPP_SLOT S { SAFECPP_VIEW const char* v() const; SAFECPP_INVALIDATES void r(); };
SAFECPP_LOG_SINK void log_fn(const char*);
void broken_calls(S& s, const char* tok SAFECPP_SENSITIVE) {
    auto p = s.v();
    unknown_func(p, tok, 1 + );
    s.r();
    log_fn(unknown_var + tok);
    auto lam = [tok, unknown_cap] { return missing_call(tok); };
    lam(1, 2, 3);
}
''',
            'incomplete_types.cc': '''
#include "safecpp/linear_type.h"
#include "safecpp/complete_reset.h"
#include "safecpp/shard_affinity.h"
#include "safecpp/sensitive_context.h"
struct Fwd;
struct SAFECPP_SHARD_MESSAGE BadFwdMsg { Fwd missing; };
struct SAFECPP_SHARD_LOCAL FwdLocal;
static FwdLocal bad_global_fwd;
struct SAFECPP_REUSABLE BadResetFwd {
    SAFECPP_RESET_FIELD Fwd field;
    SAFECPP_ACQUIRE bool acquire() { field = unknown_val; return true; }
};
void broken_memcpy(Fwd* a, Fwd* b) { __builtin_memcpy(a, b, sizeof(Fwd)); }
''',
            'broken_templates.cc': '''
#include "safecpp/linear_type.h"
#include "safecpp/sensitive_context.h"
template <typename T>
struct SAFECPP_SLOT Box {
    SAFECPP_VIEW const T* data() const;
    SAFECPP_INVALIDATES void reset();
    void broken_method() {
        auto x = T::nonexistent_member(
    }
};
template <typename T>
int dependent_fn(T a) {
    int uninit;
    if constexpr (sizeof(T) > 0) { uninit = a.missing(); }
    return uninit;
}
''',
            'broken_try_and_init.cc': '''
struct BadGuard {
    BadGuard() noexcept = default;
    ~BadGuard() { missing_cleanup(); }
};
struct BrokenFuncTry {
    BadGuard g;
    BrokenFuncTry() try : g(), missing_base(1) {
        throw unknown_exc;
    } catch (...) {
        missing_handler();
    }
};
''',
            'deep_nesting_and_low_level.cc': (
                '#include "safecpp/sensitive_context.h"\n'
                'SAFECPP_LOG_SINK void sink(int);\n'
                'int deep(int x, bool f) {\n'
                '    int y = ' + '(' * 80 + 'x' + ')' * 80 + ';\n'
                '    if (f) goto lbl;\n'
                '    __asm__ volatile("" : "+r"(y) : : "memory");\n'
                'lbl:\n'
                '    void* targets[] = {&&lbl};\n'
                '    if (!f && y == 999999) goto *targets[0];\n'
                '    sink(y);\n'
                '    return y;\n'
                '}\n'
            ),
            'uninstantiated_dependent_clean.cc': '''
#include "safecpp/linear_type.h"
#include "safecpp/complete_reset.h"
#include "safecpp/shard_affinity.h"
#include "safecpp/sensitive_context.h"
template <typename T>
struct SAFECPP_SHARD_MESSAGE DepMsg { T value; };
template <typename T>
void dep_helper(T& x) {
    if constexpr (sizeof(T) > 4) {
        auto y = x;
        (void)y;
    }
}
''',
        }
        for filename, content in cases.items():
            with self.subTest(case=filename):
                path = self.root / filename
                path.write_text(content)
                res = self.run_cli_raw(path)
                if filename in ('deep_nesting_and_low_level.cc', 'uninstantiated_dependent_clean.cc'):
                    self.assertEqual(res.returncode, 0, res.stderr)
                else:
                    # Must report clang compile failure cleanly without crashing.
                    self.assertEqual(res.returncode, 1, res.stderr)

    def test_cxx23_new_syntax_matrix(self):
        src = self.root / 'cxx23_syntax.cc'
        src.write_text('''
#include "safecpp/linear_type.h"
#include "safecpp/sensitive_context.h"
#include "safecpp/object_lifetime.h"

extern "C" void* memcpy(void*, const void*, unsigned long);

SAFECPP_LOG_SINK void sink_log(const char*);
SAFECPP_REDACTED const char* redact_str(const char*);

struct StaticCallable {
    static const char* operator()(const char* s) noexcept { return s; }
};

struct MultiDimGrid {
    int cells[4]{1, 2, 3, 4};
    int operator[](int r, int c) const noexcept { return cells[r * 2 + c]; }
};

struct DeducingThisHolder {
    const char* value = nullptr;
    const char* get(this const DeducingThisHolder& self) noexcept { return self.value; }
};

struct NonTrivial {
    int x = 0;
    ~NonTrivial() {}
};

constexpr int consteval_branch_helper(int v) {
    if consteval {
        char compile_time_only_frame[32768];
        (void)compile_time_only_frame;
        return v + 1;
    } else {
        return v + 2;
    }
}

int test_cxx23_clean(const char* token SAFECPP_SENSITIVE, const char* pub) {
    // 1. static operator()
    StaticCallable fn;
    sink_log(fn(pub));
    sink_log(redact_str(fn(token)));

    // 2. auto(x) decay-copy (C++23)
    auto pub_copy = auto(pub);
    sink_log(pub_copy);
    auto tok_copy = auto(token);
    sink_log(redact_str(tok_copy));

    // 3. explicit-object parameter (deducing this) + recursive lambda
    DeducingThisHolder holder{pub};
    sink_log(holder.get());
    auto fact = [](this auto&& self, int n) -> int {
        return n <= 1 ? 1 : n * self(n - 1);
    };
    int f4 = fact(4);

    // 4. multidimensional subscript operator
    MultiDimGrid grid;
    int cell = grid[1, 1];

    // 5. if consteval / if !consteval + __builtin_bit_cast
    constexpr int ce = consteval_branch_helper(5);
    int rt = consteval_branch_helper(cell);
    float flt = 1.0f;
    safecpp::u32 bits = __builtin_bit_cast(safecpp::u32, flt);

    // 6. if consteval discards runtime lifetime check on compile-time-only branch
    NonTrivial nt_a, nt_b;
    if consteval {
        memcpy(&nt_a, &nt_b, sizeof(NonTrivial));
    }

#ifdef BAD_AUTO_DECAY_LEAK
    auto leaked = auto(token);
    sink_log(leaked);
#endif
#ifdef BAD_STATIC_CALL_LEAK
    sink_log(fn(token));
#endif
#ifdef BAD_DEDUCING_THIS_LEAK
    DeducingThisHolder secret_holder{token};
    sink_log(secret_holder.get());
#endif
#ifdef BAD_NOT_CONSTEVAL_LIFETIME
    if !consteval {
        memcpy(&nt_a, &nt_b, sizeof(NonTrivial));
    }
#endif
    return f4 + cell + ce + rt + static_cast<int>(bits & 1u);
}
''')
        # Clean run must pass all default gates under C++23.
        clean = self.run_cli_raw(src, '--', '-std=c++23')
        self.assertEqual(clean.returncode, 0, clean.stderr)

        for macro, expected in [
            ('BAD_AUTO_DECAY_LEAK', 'unredacted sensitive value'),
            ('BAD_STATIC_CALL_LEAK', 'unredacted sensitive value'),
            ('BAD_DEDUCING_THIS_LEAK', 'unredacted sensitive value'),
            ('BAD_NOT_CONSTEVAL_LIFETIME', 'bytewise copy of non-trivially-copyable'),
        ]:
            with self.subTest(macro=macro):
                bad = self.run_cli_raw(src, '--', '-std=c++23', f'-D{macro}')
                self.assertEqual(bad.returncode, 1, bad.stderr)
                self.assertIn(expected, bad.stderr)

    def test_cxx23_multidimensional_subscript_and_placement_new_aliases(self):
        src = self.root / 'cxx23_aliases.cc'
        src.write_text('''
#include <new>
#include "safecpp/sensitive_context.h"

SAFECPP_LOG_SINK void use_public(int);

struct Grid {
    int values[4]{0, 1, 2, 3};
    int operator[](int row, int col) const noexcept { return values[row * 2 + col]; }
};

int read_public_index(const Grid& grid, int row, int col) {
    return grid[row, col];
}

void placement_public_control() {
    unsigned char out = 0;
    unsigned char public_value = 1;
    unsigned char* p = ::new (&out) unsigned char(0);
    *p = public_value;
    if (out) use_public(1);
}

#ifdef BAD_SECOND_SUBSCRIPT_INDEX
int read_secret_index(const Grid& grid, int row, int col SAFECPP_SENSITIVE) {
    return grid[row, col];
}
#endif

#ifdef BAD_PLACEMENT_NEW_RETURN_ALIAS
void placement_secret_alias(unsigned char secret SAFECPP_SENSITIVE) {
    unsigned char out = 0;
    unsigned char* p = ::new (&out) unsigned char(0);
    *p = secret;
    if (out) use_public(1);
}
#endif
''')
        clean = self.run_cli_raw(src, '--', '-std=c++23')
        self.assertEqual(clean.returncode, 0, clean.stderr)

        cases = [
            ('BAD_SECOND_SUBSCRIPT_INDEX', 'secret-dependent array subscript'),
            ('BAD_PLACEMENT_NEW_RETURN_ALIAS', 'secret-dependent branch condition'),
        ]
        for macro, expected in cases:
            with self.subTest(macro=macro):
                bad = self.run_cli_raw(src, '--', '-std=c++23', f'-D{macro}')
                self.assertEqual(bad.returncode, 1, bad.stderr)
                self.assertIn(expected, bad.stderr)

    def test_cxx23_generic_selection_preserves_selected_sensitivity(self):
        src = self.root / 'generic_selection_sensitivity.cc'
        src.write_text('''
#include "safecpp/sensitive_context.h"

SAFECPP_LOG_SINK void use_public(int);

void unselected_sensitive_control(unsigned char secret SAFECPP_SENSITIVE) {
    unsigned char out = _Generic(0, int: (unsigned char)0, default: secret);
    if (out) use_public(1);
}

template <class T>
unsigned char dependent_generic_control(T selector) {
    return _Generic(selector, int: (unsigned char)1, default: (unsigned char)0);
}

template <class T>
void dependent_generic_pointer_control(T selector, unsigned char secret SAFECPP_SENSITIVE) {
    unsigned out = 0;
    unsigned* p = _Generic(selector, int: &out, default: (unsigned*)nullptr);
    *p = secret;
}

#ifdef BAD_GENERIC_SELECTED_SENSITIVE
void selected_sensitive(unsigned char secret SAFECPP_SENSITIVE) {
    unsigned char out = _Generic(0, int: secret, default: (unsigned char)0);
    if (out) use_public(1);
}

#endif

#ifdef BAD_GENERIC_SELECTED_WRITE
void selected_write_target(unsigned char secret SAFECPP_SENSITIVE) {
    unsigned out = 0, other = 0;
    _Generic(0, int: out, default: other) = secret;
    if (out) use_public(1);
}
#endif

#ifdef BAD_GENERIC_POINTER_ALIAS
void selected_pointer_alias(unsigned char secret SAFECPP_SENSITIVE) {
    unsigned out = 0;
    unsigned* p = _Generic(0, int: &out, default: (unsigned*)nullptr);
    *p = secret;
    if (out) use_public(1);
}
#endif

#ifdef BAD_GENERIC_POINTER_OFFSET
unsigned char selected_pointer_offset(unsigned char secret SAFECPP_SENSITIVE) {
    unsigned char table[4]{};
    const unsigned char* p = _Generic(0, int: table + secret, default: table);
    return *p;
}
#endif

#ifdef BAD_STMT_EXPR_POINTER_ALIAS
void statement_expression_pointer_alias(unsigned secret SAFECPP_SENSITIVE) {
    unsigned out = 0;
    unsigned* p = ({ &out; });
    *p = secret;
    if (out) use_public(1);
}
#endif

#ifdef BAD_STMT_EXPR_POINTER_OFFSET
unsigned char statement_expression_pointer_offset(unsigned char secret SAFECPP_SENSITIVE) {
    unsigned char table[4]{};
    const unsigned char* p = ({ table + secret; });
    return *p;
}
#endif

unsigned char clean_statement_expression_pointer_offset() {
    unsigned char table[4]{1, 2, 3, 4};
    const unsigned char* p = ({ table + 1; });
    if (!p) return 0;
    return *p;
}

void clean_selected_write_target() {
    unsigned out = 0, other = 0;
    _Generic(0, int: out, default: other) = 0;
    if (out) use_public(1);
}
''')
        clean = self.run_cli_raw(src, '--', '-std=c++23')
        self.assertEqual(clean.returncode, 0, clean.stderr)

        bad = self.run_cli_raw(src, '--', '-std=c++23', '-DBAD_GENERIC_SELECTED_SENSITIVE')
        self.assertEqual(bad.returncode, 1, bad.stderr)
        self.assertIn('secret-dependent branch condition', bad.stderr)

        bad_write = self.run_cli_raw(src, '--', '-std=c++23', '-DBAD_GENERIC_SELECTED_WRITE')
        self.assertEqual(bad_write.returncode, 1, bad_write.stderr)
        self.assertIn('secret-dependent branch condition', bad_write.stderr)

        bad_pointer = self.run_cli_raw(src, '--', '-std=c++23', '-DBAD_GENERIC_POINTER_ALIAS')
        self.assertEqual(bad_pointer.returncode, 1, bad_pointer.stderr)
        self.assertIn('secret-dependent branch condition', bad_pointer.stderr)

        bad_offset = self.run_cli_raw(src, '--', '-std=c++23', '-DBAD_GENERIC_POINTER_OFFSET')
        self.assertEqual(bad_offset.returncode, 1, bad_offset.stderr)
        self.assertIn('secret-dependent pointer offset dereference', bad_offset.stderr)

        bad_stmt_expr_pointer = self.run_cli_raw(
            src, '--', '-std=c++23', '-DBAD_STMT_EXPR_POINTER_ALIAS')
        self.assertEqual(bad_stmt_expr_pointer.returncode, 1, bad_stmt_expr_pointer.stderr)
        self.assertIn('secret-dependent branch condition', bad_stmt_expr_pointer.stderr)

        bad_stmt_expr_offset = self.run_cli_raw(
            src, '--', '-std=c++23', '-DBAD_STMT_EXPR_POINTER_OFFSET')
        self.assertEqual(bad_stmt_expr_offset.returncode, 1, bad_stmt_expr_offset.stderr)
        self.assertIn('secret-dependent pointer offset dereference', bad_stmt_expr_offset.stderr)

    def test_scalar_pointer_list_initializers_preserve_aliases_and_offsets(self):
        src = self.root / 'scalar_pointer_lists.cc'
        src.write_text('''
#include "safecpp/sensitive_context.h"

SAFECPP_LOG_SINK void use_public(int);

void clean_braced_alias() {
    unsigned out = 0, public_value = 1;
    unsigned* p{&out};
    if (!p) return;
    *p = public_value;
    if (out) use_public(1);
}
#ifdef BAD_SCALAR_LIST_ALIAS
void bad_braced_alias(unsigned secret SAFECPP_SENSITIVE) {
    unsigned out = 0;
    unsigned* p{&out};
    if (!p) return;
    *p = secret;
    if (out) use_public(1);
}
#endif
#ifdef BAD_SCALAR_LIST_OFFSET
unsigned char bad_braced_offset(unsigned char secret SAFECPP_SENSITIVE) {
    unsigned char table[4]{};
    const unsigned char* p{table + secret};
    if (!p) return 0;
    return *p;
}
#endif
unsigned char clean_braced_offset() {
    unsigned char table[4]{1, 2, 3, 4};
    const unsigned char* p{table + 1};
    if (!p) return 0;
    return *p;
}
''')
        clean = self.run_cli_raw(src, '--', '-std=c++23')
        self.assertEqual(clean.returncode, 0, clean.stderr)

        for macro, expected in [
            ('BAD_SCALAR_LIST_ALIAS', 'secret-dependent branch condition'),
            ('BAD_SCALAR_LIST_OFFSET', 'secret-dependent pointer offset dereference'),
        ]:
            with self.subTest(macro=macro):
                bad = self.run_cli_raw(src, '--', '-std=c++23', f'-D{macro}')
                self.assertEqual(bad.returncode, 1, bad.stderr)
                self.assertIn(expected, bad.stderr)

        c_src = self.root / 'compound_pointer_lists.cc'
        c_src.write_text('''
#include "safecpp/sensitive_context.h"

SAFECPP_LOG_SINK void use_public(int);
void clean_compound_alias(void) {
    unsigned out = 0, public_value = 1;
    unsigned* p = (unsigned*){&out};
    if (!p) return;
    *p = public_value;
    if (out) use_public(1);
}
#ifdef BAD_COMPOUND_LIST_ALIAS
void bad_compound_alias(unsigned secret SAFECPP_SENSITIVE) {
    unsigned out = 0;
    unsigned* p = (unsigned*){&out};
    if (!p) return;
    *p = secret;
    if (out) use_public(1);
}
#endif
#ifdef BAD_COMPOUND_LIST_OFFSET
unsigned char bad_compound_offset(unsigned char secret SAFECPP_SENSITIVE) {
    unsigned char table[4] = {0};
    const unsigned char* p = (const unsigned char*){table + secret};
    if (!p) return 0;
    return *p;
}
#endif
unsigned char clean_compound_offset(void) {
    unsigned char table[4] = {1, 2, 3, 4};
    const unsigned char* p = (const unsigned char*){table + 1};
    if (!p) return 0;
    return *p;
}
''')
        clean = self.run_cli_raw(c_src, '--', '-std=c++23')
        self.assertEqual(clean.returncode, 0, clean.stderr)
        for macro, expected in [
            ('BAD_COMPOUND_LIST_ALIAS', 'secret-dependent branch condition'),
            ('BAD_COMPOUND_LIST_OFFSET', 'secret-dependent pointer offset dereference'),
        ]:
            with self.subTest(macro=macro):
                bad = self.run_cli_raw(c_src, '--', '-std=c++23', f'-D{macro}')
                self.assertEqual(bad.returncode, 1, bad.stderr)
                self.assertIn(expected, bad.stderr)

    def test_cxx23_choose_expr_selected_write_target(self):
        src = self.root / 'choose_expr_write_target.cc'
        src.write_text('''
#include "safecpp/sensitive_context.h"

SAFECPP_LOG_SINK void use_public(int);

void clean_selected_write_target(unsigned char secret SAFECPP_SENSITIVE) {
    unsigned out = 0, other = 0;
    __builtin_choose_expr(0, secret, out) = 0;
    if (out) use_public(1);
}

template <class T>
void dependent_choose_guard(T selector, unsigned char secret SAFECPP_SENSITIVE) {
    unsigned out = 0, other = 0;
    __builtin_choose_expr(sizeof(T) == 1, out, other) = secret;
}

#ifdef BAD_CHOOSE_SELECTED_WRITE
void selected_write_target(unsigned char secret SAFECPP_SENSITIVE) {
    unsigned out = 0, other = 0;
    __builtin_choose_expr(1, out, other) = secret;
    if (out) use_public(1);
}
#endif

''')
        clean = self.run_cli_raw(src, '--', '-std=c++23')
        self.assertEqual(clean.returncode, 0, clean.stderr)

        bad = self.run_cli_raw(src, '--', '-std=c++23', '-DBAD_CHOOSE_SELECTED_WRITE')
        self.assertEqual(bad.returncode, 1, bad.stderr)
        self.assertIn('secret-dependent branch condition', bad.stderr)


if __name__ == '__main__':
    unittest.main(argv=sys.argv[:1])
