// Exercised with Clang -verify by safecpp-ptr-arith-gate.
#include <array>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <span>
#include <type_traits>
#include <typeinfo>

// ============================================================================
// 1. Raw pointer additive arithmetic (p + n, n + p, p - n, p += n, p -= n)
// ============================================================================

void raw_ptr_additive_bad(int* p, const char* s, std::ptrdiff_t n) {
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* q1 = p + n;
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* q2 = n + p;
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* q3 = p - n;
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* q4 = p + 0;
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* q5 = p + (-1);
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* q6 = p - 1;
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    p += n;
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    p -= 2;
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int v = *(p + n);
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    const char* s2 = s + 1;
    (void)q1;
    (void)q2;
    (void)q3;
    (void)q4;
    (void)q5;
    (void)q6;
    (void)v;
    (void)s2;
}

std::ptrdiff_t raw_ptr_diff_safe(const int* p1, const int* p2) {
    // Pointer difference yields ptrdiff_t and must NOT be flagged.
    int arr[4] = {1, 2, 3, 4};
    std::ptrdiff_t d1 = p1 - p2;
    std::ptrdiff_t d2 = (arr + 4) - arr;
    return d1 + d2;
}

void decayed_array_additive_cases(int dyn) {
    constexpr int N = 4;
    int arr[N] = {10, 20, 30, 40};

    // Safe: ConstantArrayType decay + constant in [0, N] (including end-pointer arr + N).
    int* a0 = arr + 0;
    int* a1 = arr + 1;
    int* a_end = arr + N;
    int* a_rev = N + arr;
    int* a_paren = (arr) + 4;
    int* a_sizeof = arr + (sizeof(arr) / sizeof(arr[0]));
    int* a_addr0 = &arr[0];

    // Bad: out-of-bounds constant, negative constant, dynamic offset, or subtraction.
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* bad_oob = arr + (N + 1);
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* bad_oob_rev = (N + 1) + arr;
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* bad_neg = arr + (-1);
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* bad_unsigned_wrap = arr + static_cast<std::size_t>(-1);
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* bad_dyn = arr + dyn;
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* bad_dyn_rev = dyn + arr;
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* bad_sub = arr - 1;
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* bad_cast = static_cast<int*>(arr) + 2;
    // Chained addition on decayed pointer is raw pointer arithmetic.
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* bad_chain = (arr + 2) + 1;

    (void)a0;
    (void)a1;
    (void)a_end;
    (void)a_rev;
    (void)a_paren;
    (void)a_sizeof;
    (void)a_addr0;
    (void)bad_oob;
    (void)bad_oob_rev;
    (void)bad_neg;
    (void)bad_unsigned_wrap;
    (void)bad_dyn;
    (void)bad_dyn_rev;
    (void)bad_sub;
    (void)bad_cast;
    (void)bad_chain;
}

// ============================================================================
// 2. Raw pointer increment / decrement (++p, p++, --p, p--)
// ============================================================================

void raw_ptr_inc_dec_bad(int* p, const char* s) {
    // expected-warning@+1 {{raw pointer increment or decrement risks out-of-bounds memory access}}
    ++p;
    // expected-warning@+1 {{raw pointer increment or decrement risks out-of-bounds memory access}}
    p++;
    // expected-warning@+1 {{raw pointer increment or decrement risks out-of-bounds memory access}}
    --p;
    // expected-warning@+1 {{raw pointer increment or decrement risks out-of-bounds memory access}}
    p--;
    // expected-warning@+1 {{raw pointer increment or decrement risks out-of-bounds memory access}}
    char c = *s++;
    (void)c;
}

void non_pointer_inc_dec_safe(int* p, int count) {
    // Incrementing pointee value or integers is safe.
    ++(*p);
    (*p)++;
    --(*p);
    ++count;
    count--;
    (void)count;
}

void range_for_over_array_safe() {
    int arr[4] = {1, 2, 3, 4};
    int sum = 0;
    // Compiler-synthesized ++__begin1 must NOT trigger a false positive.
    for (int x : arr) {
        sum += x;
    }
    (void)sum;
}

void range_for_with_bad_body(int* p) {
    int arr[4] = {1, 2, 3, 4};
    for (int x : arr) {
        (void)x;
        // expected-warning@+1 {{raw pointer increment or decrement risks out-of-bounds memory access}}
        ++p;
    }
}

// ============================================================================
// 3. Raw pointer subscripting (p[i], i[p], decayed array parameter)
// ============================================================================

void raw_ptr_subscript_bad(int* p, int i, int param_arr[4]) {
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    int a = p[i];
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    int b = p[0];
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    int c = p[-1];
    // Reversed subscript i[p]
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    int d = i[p];
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    int e = 0[p];
    // Decayed array parameter is a raw pointer T*
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    int f = param_arr[0];
    (void)a;
    (void)b;
    (void)c;
    (void)d;
    (void)e;
    (void)f;
}

extern int incomplete_ext[];

int incomplete_array_subscript_bad(int i) {
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    return incomplete_ext[i];
}

int ptr_to_array_cases(int (*pa)[4]) {
    // pa itself is a raw pointer to rows, so pa[0] is raw pointer subscripting.
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    int a = pa[0][0];
    // (*pa) has ConstantArrayType int[4]: in-bounds is safe, OOB is caught as constant array OOB.
    int b = (*pa)[0];
    int c = (*pa)[3];
    // expected-warning@+1 {{constant array index out of bounds}}
    int d = (*pa)[4];
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    auto next_row = pa + 1;
    (void)next_row;
    return a + b + c + d;
}

// ============================================================================
// 4. Constant-array subscripting (safe [0..N-1] vs OOB >= N or < 0)
// ============================================================================

void constant_array_subscript_cases(int dyn) {
    constexpr int N = 4;
    int arr[N] = {1, 2, 3, 4};

    // Safe: constant indices in [0, N-1], and dynamic index on ConstantArrayType.
    int s0 = arr[0];
    int s1 = arr[1];
    int s2 = arr[2];
    int s3 = arr[N - 1];
    int s_rev = 2[arr];
    int s_dyn = arr[dyn];

    // Bad: index >= N or index < 0.
    // expected-warning@+1 {{constant array index out of bounds}}
    int b1 = arr[N];
    // expected-warning@+1 {{constant array index out of bounds}}
    int b2 = arr[N + 1];
    // expected-warning@+1 {{constant array index out of bounds}}
    int b3 = arr[-1];
    // expected-warning@+1 {{constant array index out of bounds}}
    int b4 = arr[-10];
    // expected-warning@+1 {{constant array index out of bounds}}
    int b5 = arr[static_cast<std::size_t>(-1)];
    // Reversed OOB subscript on constant array.
    // expected-warning@+1 {{constant array index out of bounds}}
    int b6 = N[arr];
    // expected-warning@+1 {{constant array index out of bounds}}
    int b7 = (-1)[arr];

    // Multi-dimensional constant array.
    int mat[3][4] = {};
    int m_ok = mat[2][3];
    // expected-warning@+1 {{constant array index out of bounds}}
    int m_oob1 = mat[3][0];
    // expected-warning@+1 {{constant array index out of bounds}}
    int m_oob2 = mat[0][4];
    // Both dimensions OOB on one line must produce two warnings.
    // expected-warning@+2 {{constant array index out of bounds}}
    // expected-warning@+1 {{constant array index out of bounds}}
    int m_oob3 = mat[3][4];
    // End pointer on inner constant array row.
    int* m_row_end = mat[1] + 4;
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* m_row_oob = mat[1] + 5;

    // Reference to constant array preserves ConstantArrayType.
    int (&ref)[4] = arr;
    int r_ok = ref[3];
    int* r_end = ref + 4;
    // expected-warning@+1 {{constant array index out of bounds}}
    int r_oob = ref[4];

    // String literal has ConstantArrayType const char[6].
    char c_ok = "hello"[5];
    // expected-warning@+1 {{constant array index out of bounds}}
    char c_oob = "hello"[6];
    // expected-warning@+1 {{constant array index out of bounds}}
    char c_neg = "hello"[-1];

    (void)s0;
    (void)s1;
    (void)s2;
    (void)s3;
    (void)s_rev;
    (void)s_dyn;
    (void)b1;
    (void)b2;
    (void)b3;
    (void)b4;
    (void)b5;
    (void)b6;
    (void)b7;
    (void)m_ok;
    (void)m_oob1;
    (void)m_oob2;
    (void)m_oob3;
    (void)m_row_end;
    (void)m_row_oob;
    (void)r_ok;
    (void)r_end;
    (void)r_oob;
    (void)c_ok;
    (void)c_oob;
    (void)c_neg;
}

// ============================================================================
// 5. Safe C++ abstractions (std::span, std::array, std::begin/std::end)
// ============================================================================

int safe_abstractions(std::span<int> sp, std::size_t idx) {
    std::array<int, 4> a = {1, 2, 3, 4};
    int raw[4] = {5, 6, 7, 8};
    int* b = std::begin(raw);
    int* e = std::end(raw);
    std::ptrdiff_t len = e - b;
    return a[0] + a[3] + sp[idx] + static_cast<int>(len);
}

// ============================================================================
// 6. Templates (including deduplication across multiple instantiations)
// ============================================================================

template <typename T>
T* tmpl_ptr_add(T* p, int n) {
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    return p + n;
}

template <typename T>
T tmpl_ptr_sub(T* p, int i) {
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    return p[i];
}

template <typename T>
void tmpl_inc(T x) {
    // Only warns when instantiated with a pointer type (not int).
    // expected-warning@+1 {{raw pointer increment or decrement risks out-of-bounds memory access}}
    ++x;
    (void)x;
}

template <int K>
int* tmpl_arr_end_safe(int (&arr)[4]) {
    return arr + K;
}

template <int K>
int* tmpl_arr_end_bad(int (&arr)[4]) {
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    return arr + K;
}

template <int K>
int tmpl_arr_idx_safe(int (&arr)[4]) {
    return arr[K];
}

template <int K>
int tmpl_arr_idx_bad(int (&arr)[4]) {
    // expected-warning@+1 {{constant array index out of bounds}}
    return arr[K];
}

void exercise_templates(int* pi, double* pd) {
    // Multiple instantiations of the same template should deduplicate diagnostics.
    (void)tmpl_ptr_add(pi, 1);
    (void)tmpl_ptr_add(pd, 2);
    (void)tmpl_ptr_sub(pi, 0);
    (void)tmpl_ptr_sub(pd, 1);

    tmpl_inc(42);
    tmpl_inc(pi);
    tmpl_inc(pd);

    int arr[4] = {1, 2, 3, 4};
    (void)tmpl_arr_end_safe<0>(arr);
    (void)tmpl_arr_end_safe<4>(arr);
    (void)tmpl_arr_end_bad<5>(arr);
    (void)tmpl_arr_end_bad<-1>(arr);

    (void)tmpl_arr_idx_safe<0>(arr);
    (void)tmpl_arr_idx_safe<3>(arr);
    (void)tmpl_arr_idx_bad<4>(arr);
    (void)tmpl_arr_idx_bad<-1>(arr);
}

// ============================================================================
// 7. Lambdas (non-generic, generic, capturing constant arrays)
// ============================================================================

void exercise_lambdas(int* p, int n) {
    int arr[4] = {1, 2, 3, 4};

    auto lam_add = [](int* ptr, int off) {
        // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
        return ptr + off;
    };
    auto lam_inc = [](int* ptr) {
        // expected-warning@+1 {{raw pointer increment or decrement risks out-of-bounds memory access}}
        ptr++;
        return ptr;
    };
    auto lam_sub = [](int* ptr, int i) {
        // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
        return ptr[i];
    };
    auto lam_generic = [](auto* ptr, int off) {
        // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
        return ptr - off;
    };
    auto lam_arr_safe = [&arr]() {
        int* end = arr + 4;
        (void)end;
        return arr[3];
    };
    auto lam_arr_bad = [&arr]() {
        // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
        int* oob_ptr = arr + 5;
        (void)oob_ptr;
        // expected-warning@+1 {{constant array index out of bounds}}
        return arr[4];
    };

    double d = 0.0;
    (void)lam_add(p, n);
    (void)lam_inc(p);
    (void)lam_sub(p, n);
    (void)lam_generic(p, n);
    (void)lam_generic(&d, n);
    (void)lam_arr_safe();
    (void)lam_arr_bad();
}

// ============================================================================
// 8. Member arrays, nested raw pointer subscripts, enums, and user macros
// ============================================================================

struct Holder {
    int buf[4];
};

enum OffsetEnum { kOffOk = 1, kOffEnd = 4, kOffOob = 5 };

#define USER_PTR_ADD(ptr, off) ((ptr) + (off))

void extra_edge_cases(Holder& h, Holder* hp, int** pp, int* p, int i, int j) {
    // Member constant arrays preserve ConstantArrayType.
    int h_ok = h.buf[3] + hp->buf[0];
    int* h_end1 = h.buf + 4;
    int* h_end2 = hp->buf + kOffEnd;
    // expected-warning@+1 {{constant array index out of bounds}}
    int h_oob1 = h.buf[4];
    // expected-warning@+1 {{constant array index out of bounds}}
    int h_oob2 = hp->buf[-1];
    // expected-warning@+1 {{constant array index out of bounds}}
    int h_oob3 = h.buf[kOffEnd];
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* h_ptr_oob = h.buf + kOffOob;

    // Nested raw pointer subscript on one line produces two warnings (distinct rbracket locs).
    // expected-warning@+2 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    int nested = pp[i][j];

    // Enum offset on raw pointer is still raw pointer arithmetic.
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* pe = p + kOffOk;

    // User macro expansion flags at call site.
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* pm = USER_PTR_ADD(p, 2);

    // Pure integer arithmetic is never flagged.
    int x = i + j;
    x += 1;
    x -= 2;
    ++x;
    x--;

    (void)h_ok;
    (void)h_end1;
    (void)h_end2;
    (void)h_oob1;
    (void)h_oob2;
    (void)h_oob3;
    (void)h_ptr_oob;
    (void)nested;
    (void)pe;
    (void)pm;
    (void)x;
}

// ============================================================================
// 9. Unevaluated operands (sizeof, decltype, alignof, noexcept, requires, etc.)
// ============================================================================

struct PolyBase {
    virtual ~PolyBase() = default;
};

template <typename T>
concept PtrOpsConcept = requires(T ptr) {
    ptr[0];
    ptr + 1;
    ptr - 1;
    ++ptr;
    ptr--;
};

static_assert(PtrOpsConcept<int*>);

template <typename T>
auto unevaluated_trailing_return(T* p) -> decltype(p[0]);

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunevaluated-expression"
#pragma clang diagnostic ignored "-Wsizeof-array-decay"
#pragma clang diagnostic ignored "-Wvla-cxx-extension"

template <typename T>
std::size_t unevaluated_template_sizeof(T* p) {
    using Elem = std::remove_reference_t<decltype(p[0])>;
    static_assert(noexcept(p[0]));
    static_assert(noexcept(p + 1));
    static_assert(noexcept(++p));
    return sizeof(p[0]) + sizeof(Elem) + sizeof(p + 1) + sizeof(++p);
}

void unevaluated_operands_cases(int* p, PolyBase* poly, int i, int n) {
    int arr[4] = {1, 2, 3, 4};

    // Safe (unevaluated): sizeof / alignof / __alignof__ / decltype / __typeof__ /
    // noexcept / requires / non-polymorphic typeid / unevaluated builtins / _Generic.
    std::size_t s1 = sizeof(p[0]);
    std::size_t s2 = sizeof(p[i]);
    std::size_t s3 = sizeof(p + 1);
    std::size_t s4 = sizeof(p - 1);
    std::size_t s5 = sizeof(++p);
    std::size_t s6 = sizeof(p--);
    std::size_t s7 = sizeof(arr[4]);
    std::size_t s8 = sizeof(arr + 5);
    std::size_t s9 = alignof(decltype(p[0]));
    std::size_t s10 = __alignof__(p[0]);
    std::size_t s11 = __alignof__(p + 1);

    using SubType = decltype(p[0]);
    using AddType = decltype(p + 1);
    using IncType = decltype(++p);
    using OobType = decltype(arr[4]);
    using TypeOfSub = __typeof__(p[0]);
    using TypeOfAdd = __typeof__(p + 1);
    std::remove_reference_t<SubType> val = 0;
    AddType q = nullptr;
    IncType inc_ref = q;
    std::remove_reference_t<OobType> oob_val = 0;
    TypeOfSub tos = 0;
    TypeOfAdd toa = nullptr;

    bool n1 = noexcept(p[0]);
    bool n2 = noexcept(p + 1);
    bool n3 = noexcept(++p);
    bool n4 = noexcept(arr[4]);
    bool req1 = requires(int* rp) {
        rp[0];
        rp + 1;
        ++rp;
    };
    bool req2 = requires {
        p[0];
        p + 1;
        ++p;
        arr[4];
    };

    const std::type_info& ti_nonpoly = typeid(p[0]);
    const std::type_info& ti_type = typeid(decltype(p[0]));
    bool bc = __builtin_constant_p(p[0]);
    int gen_safe = _Generic(p[0], int: 1, default: p[1]);
    std::size_t tmpl_s = unevaluated_template_sizeof(p);

    // Bad (evaluated): must still diagnose evaluated expressions alongside unevaluated ones.
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    std::size_t mixed_sizeof = sizeof(p[0]) + static_cast<std::size_t>(p[1]);
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    decltype(p[0]) mixed_decltype = p[1];
    // Outer arr[sizeof(p[0])] is evaluated (and OOB for sizeof(int) == 4); inner sizeof(p[0]) is not.
    // expected-warning@+1 {{constant array index out of bounds}}
    int arr_with_sizeof_idx = arr[sizeof(p[0])];
    // typeid on a polymorphic glvalue IS potentially evaluated.
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    const std::type_info& ti_poly = typeid(poly[0]);
    // Selected _Generic association IS evaluated.
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    int gen_bad = _Generic(p[0], int: p[1], default: 0);
    // sizeof on a VLA expression or VLA type bound IS evaluated.
    int (*vla_ptr)[n] = nullptr;
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    std::size_t vla_expr_sz = sizeof(vla_ptr[0]);
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    std::size_t vla_type_sz = sizeof(int[p[0]]);

    (void)s1;
    (void)s2;
    (void)s3;
    (void)s4;
    (void)s5;
    (void)s6;
    (void)s7;
    (void)s8;
    (void)s9;
    (void)s10;
    (void)s11;
    (void)val;
    (void)q;
    (void)inc_ref;
    (void)oob_val;
    (void)tos;
    (void)toa;
    (void)n1;
    (void)n2;
    (void)n3;
    (void)n4;
    (void)req1;
    (void)req2;
    (void)ti_nonpoly;
    (void)ti_type;
    (void)bc;
    (void)gen_safe;
    (void)tmpl_s;
    (void)mixed_sizeof;
    (void)mixed_decltype;
    (void)arr_with_sizeof_idx;
    (void)ti_poly;
    (void)gen_bad;
    (void)vla_expr_sz;
    (void)vla_type_sz;
}

using DecltypeLambdaAccess = decltype([](int* p) {
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    return p[0];
});

using DecltypeGenericLambdaAccess = decltype([](auto p) {
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    return p[0];
});

using DecltypeGenericLambdaSafe = decltype([](auto s) { return s[0]; });

void unevaluated_lambda_cases(int* p, std::span<int> sp) {
    int r1 = DecltypeLambdaAccess{}(p);
    int r2 = DecltypeGenericLambdaAccess{}(p);
    int r3 = DecltypeGenericLambdaSafe{}(sp);

    // Local decltype lambda body must still be checked.
    using LocalAccess = decltype([](int* q) {
        // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
        return q[0];
    });
    int r4 = LocalAccess{}(p);

    // Local generic lambda inside decltype instantiated later.
    using LocalGenAccess = decltype([](auto q) {
        // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
        return q + 1;
    });
    int* r5 = LocalGenAccess{}(p);

    // sizeof([](int* q) { return q + 1; }) must check the lambda body.
    std::size_t sz_lam = sizeof([](int* q) {
        // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
        return q + 1;
    });

    // noexcept([](int* q) { return ++q; }) must check the lambda body.
    bool noex_lam = noexcept([](int* q) {
        // expected-warning@+1 {{raw pointer increment or decrement risks out-of-bounds memory access}}
        return ++q;
    });

    // Nested unevaluated operand inside a lambda inside decltype stays suppressed.
    using NestedUnevalLam = decltype([](int* q) { return sizeof(q[0]); });
    std::size_t r6 = NestedUnevalLam{}(p);

    // Init-capture stays in the outer unevaluated context (suppressed), while the
    // lambda body is checked; trailing return decltype stays suppressed.
    using CapAndTrailingLam = decltype([x = p[0]](int* q) -> decltype(q[0]) {
        (void)x;
        // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
        return q[1];
    });
    std::size_t cap_sz = sizeof(CapAndTrailingLam);

    // Evaluated init-capture is still diagnosed.
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    auto eval_cap_lam = [x = p[0]]() { return x; };
    int r7 = eval_cap_lam();

    (void)r1;
    (void)r2;
    (void)r3;
    (void)r4;
    (void)r5;
    (void)sz_lam;
    (void)noex_lam;
    (void)r6;
    (void)cap_sz;
    (void)r7;
}

#pragma clang diagnostic pop

// ============================================================================
// 10. One-past-the-end address idiom (&a[N]) vs invalid accesses
// ============================================================================

struct ElemWithField {
    int x;
};

struct CustomAddrOf {
    CustomAddrOf* operator&() { return this; }
};

template <int K>
int* tmpl_addr_end_safe(int (&arr)[4]) {
    return &arr[K];
}

template <int K>
int* tmpl_addr_end_bad(int (&arr)[4]) {
    // expected-warning@+1 {{constant array index out of bounds}}
    return &arr[K];
}

void one_past_address_cases(Holder& h, Holder* hp, int* p) {
    int a[4] = {1, 2, 3, 4};
    const int ca[4] = {1, 2, 3, 4};
    int (&ref)[4] = a;
    int mat[3][4] = {};
    int (*pa)[4] = &a;
    ElemWithField elems[4] = {};
    CustomAddrOf custom[4] = {};

    // Safe: taking the address of the one-past-the-end element of a constant array.
    int* e1 = &a[4];
    int* e2 = &(a[4]);
    int* e3 = &((a[4]));
    int* e4 = &4[a];
    int* e5 = &a[0];
    int* e6 = &a[3];
    const int* ce = &ca[4];
    int* re = &ref[4];
    int* he = &h.buf[4];
    int* hpe = &(hp->buf[4]);
    int (*row_end)[4] = &mat[3];
    int* col_end = &mat[0][4];
    int* pa_end = &(*pa)[4];
    const char* str_end = &"hello"[6];
    int* tmpl_ok = tmpl_addr_end_safe<4>(a);
    std::ptrdiff_t dist = &a[4] - &a[0];

    // Bad: actual element access at extent, > extent, negative index, raw pointer,
    // nested OOB, member access on one-past, overloaded operator&, or further ptr ops.
    // expected-warning@+1 {{constant array index out of bounds}}
    int access_end = a[4];
    // expected-warning@+1 {{constant array index out of bounds}}
    int access_paren = (a[4]);
    // expected-warning@+1 {{constant array index out of bounds}}
    int* bad_past1 = &a[5];
    // expected-warning@+1 {{constant array index out of bounds}}
    int* bad_past2 = &(a[5]);
    // expected-warning@+1 {{constant array index out of bounds}}
    int* bad_past_rev = &5[a];
    // expected-warning@+1 {{constant array index out of bounds}}
    int* bad_neg1 = &a[-1];
    // expected-warning@+1 {{constant array index out of bounds}}
    int* bad_neg2 = &(a[-1]);
    // expected-warning@+1 {{constant array index out of bounds}}
    int* bad_unsigned = &a[static_cast<std::size_t>(-1)];
    // expected-warning@+1 {{constant array index out of bounds}}
    const char* bad_str = &"hello"[7];
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    int* bad_raw1 = &p[0];
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    int* bad_raw2 = &(p[0]);
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    int* bad_raw3 = &p[4];
    // expected-warning@+1 {{constant array index out of bounds}}
    int* bad_nested_idx = &a[a[4]];
    // expected-warning@+1 {{constant array index out of bounds}}
    int* bad_outer_row = &mat[3][0];
    // expected-warning@+1 {{constant array index out of bounds}}
    int* bad_member_oob = &(elems[4].x);
    // Overloaded operator& invokes a member function on an OOB object (not UO_AddrOf).
    // expected-warning@+1 {{constant array index out of bounds}}
    CustomAddrOf* bad_overloaded = &custom[4];
    // Forming &a[4] is allowed, but subsequent arithmetic/subscripting on it is still raw pointer usage.
    // expected-warning@+1 {{raw pointer arithmetic risks out-of-bounds memory access; use bounded span or range_int}}
    int* bad_after_add = (&a[4]) + 1;
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    int bad_after_sub = (&a[4])[0];
    int* tmpl_bad1 = tmpl_addr_end_bad<5>(a);
    int* tmpl_bad2 = tmpl_addr_end_bad<-1>(a);

    (void)e1;
    (void)e2;
    (void)e3;
    (void)e4;
    (void)e5;
    (void)e6;
    (void)ce;
    (void)re;
    (void)he;
    (void)hpe;
    (void)row_end;
    (void)col_end;
    (void)pa_end;
    (void)str_end;
    (void)tmpl_ok;
    (void)dist;
    (void)access_end;
    (void)access_paren;
    (void)bad_past1;
    (void)bad_past2;
    (void)bad_past_rev;
    (void)bad_neg1;
    (void)bad_neg2;
    (void)bad_unsigned;
    (void)bad_str;
    (void)bad_raw1;
    (void)bad_raw2;
    (void)bad_raw3;
    (void)bad_nested_idx;
    (void)bad_outer_row;
    (void)bad_member_oob;
    (void)bad_overloaded;
    (void)bad_after_add;
    (void)bad_after_sub;
    (void)tmpl_bad1;
    (void)tmpl_bad2;
}

// ============================================================================
// 11. Generic lambda & template specialization default arguments
// ============================================================================

struct DefaultArgPtrSource {
    static int* data;
};

struct DefaultArgSafeSource {
    static int data[4];
    static int val;
};

consteval int default_arg_consteval_id(int x) { return x; }

template <typename T>
// expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
int tmpl_default_arg_bad(int x = T::data[0]) {
    return x;
}

void generic_lambda_default_arg_cases() {
    // Dependent default arg instantiated on generic lambda call must be diagnosed
    // (and deduplicated across multiple calls / safe+unsafe instantiations).
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    auto get = []<typename T>(int x = T::data[0]) { return x; };
    int r1 = get.operator()<DefaultArgSafeSource>();
    int r2 = get.operator()<DefaultArgPtrSource>();
    int r3 = get.operator()<DefaultArgPtrSource>();

    // Unused dependent default arg (explicit arg supplied, or never called) stays clean.
    auto get_unused_called = []<typename T>(int x = T::data[0]) { return x; };
    int r4 = get_unused_called.operator()<DefaultArgPtrSource>(42);
    auto get_never_called = []<typename T>(int x = T::data[0]) { return x; };
    (void)get_never_called;

    // Valid non-pointer, in-bounds constant array, and one-past address default args stay clean.
    auto get_safe_val = []<typename T>(int x = T::val + 1) { return x; };
    int r5 = get_safe_val.operator()<DefaultArgSafeSource>();
    auto get_safe_arr = []<typename T>(int x = T::data[3]) { return x; };
    int r6 = get_safe_arr.operator()<DefaultArgSafeSource>();
    auto get_safe_end = []<typename T>(int* p = &T::data[4]) { return p; };
    int* r7 = get_safe_end.operator()<DefaultArgSafeSource>();

    // Out-of-bounds constant array in dependent generic lambda default arg is caught.
    // expected-warning@+1 {{constant array index out of bounds}}
    auto get_oob_arr = []<typename T>(int x = T::data[4]) { return x; };
    int r8 = get_oob_arr.operator()<DefaultArgSafeSource>();

    // Abbreviated generic lambda (`auto` param) with dependent default arg.
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    auto get_auto = [](auto tag, int x = decltype(tag)::data[0]) { return x; };
    int r9 = get_auto(DefaultArgPtrSource{});

    // Non-dependent default arg in generic lambda must not be double-reported.
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    auto get_nondep = []<typename T>(int x = DefaultArgPtrSource::data[0]) { return x; };
    int r10 = get_nondep.operator()<int>();
    int r11 = get_nondep.operator()<double>();

    // Generic lambda inside unevaluated decltype with instantiated dependent default arg.
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    using DeclGenDefault = decltype([]<typename T>(int x = T::data[0]) { return x; });
    int r12 = DeclGenDefault{}.operator()<DefaultArgPtrSource>();

    // Unevaluated operand inside instantiated dependent default arg stays suppressed.
    auto get_sizeof = []<typename T>(std::size_t x = sizeof(T::data[0])) { return x; };
    std::size_t r13 = get_sizeof.operator()<DefaultArgPtrSource>();

    // Rewritten consteval default arg alongside dependent raw pointer default arg.
    // expected-warning@+1 {{subscripting raw pointer without bounds; use bounded span or range_int}}
    auto get_consteval = []<typename T>(int a = default_arg_consteval_id(1), int b = T::data[0]) {
        return a + b;
    };
    int r14 = get_consteval.operator()<DefaultArgPtrSource>();

    // Function template with dependent default arg called multiple times (deduplicated).
    int r15 = tmpl_default_arg_bad<DefaultArgPtrSource>();
    int r16 = tmpl_default_arg_bad<DefaultArgPtrSource>();

    (void)r1;
    (void)r2;
    (void)r3;
    (void)r4;
    (void)r5;
    (void)r6;
    (void)r7;
    (void)r8;
    (void)r9;
    (void)r10;
    (void)r11;
    (void)r12;
    (void)r13;
    (void)r14;
    (void)r15;
    (void)r16;
}

