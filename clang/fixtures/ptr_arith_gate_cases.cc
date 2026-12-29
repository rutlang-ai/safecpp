// Exercised with Clang -verify by safecpp-ptr-arith-gate.
#include <array>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <span>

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

