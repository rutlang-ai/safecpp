#include "safecpp/stack_safety.h"
#if __cplusplus >= 202002L && __has_include(<compare>)
#include <compare>
#endif
#if defined(__cpp_exceptions) && __has_include(<typeinfo>)
#include <typeinfo>
#endif
#if __has_include(<new>)
#include <new>
#endif

extern "C" void* alloca(unsigned long);
extern "C" void* _alloca(unsigned long);
extern "C" char* strdupa(const char*);
extern "C" char* strndupa(const char*, unsigned long);

// === Rule A: Dynamic stack allocations (alloca / VLA) ===

void bad_alloca(unsigned long n) {
    void* p = alloca(n);  // expected-warning {{dynamic stack allocation via 'alloca' is prohibited}}
    (void)p;
}

void bad_builtin_alloca(unsigned long n) {
    void* p = __builtin_alloca(n);  // expected-warning {{dynamic stack allocation via '__builtin_alloca' is prohibited}}
    (void)p;
}

void ok_alloca_unevaluated(unsigned long n) {
    (void)sizeof(__builtin_alloca(n));
    using AllocaResult = decltype(__builtin_alloca(n));
    (void)sizeof(AllocaResult);
    (void)noexcept(__builtin_alloca(n));
    (void)__alignof__(__builtin_alloca(n));
}

void bad_alloca_vla_sizeof(unsigned long n) {
    (void)sizeof(int[(__builtin_alloca(n), n)]);  // expected-warning {{dynamic stack allocation via '__builtin_alloca' is prohibited}} expected-warning {{variable-length array (VLA) type in sizeof/alignof is prohibited}}
}

unsigned bad_alloca_vla_expression_sizeof(unsigned long n) {
    int a[n];  // expected-warning {{variable-length array (VLA) 'a' is prohibited}}
    return sizeof(*(__builtin_alloca(n), &a));  // expected-warning {{dynamic stack allocation via '__builtin_alloca' is prohibited}}
}

void bad_builtin_alloca_align(unsigned long n) {
    void* p = __builtin_alloca_with_align(n, 128);  // expected-warning {{dynamic stack allocation via '__builtin_alloca_with_align' is prohibited}}
    (void)p;
}

void bad_underscore_alloca(unsigned long n) {
    void* p = _alloca(n);  // expected-warning {{dynamic stack allocation via '_alloca' is prohibited}}
    (void)p;
}

void bad_strdupa(const char* s) {
    char* p = strdupa(s);  // expected-warning {{dynamic stack allocation via 'strdupa' is prohibited}}
    (void)p;
}

void bad_strndupa(const char* s, unsigned long n) {
    char* p = strndupa(s, n);  // expected-warning {{dynamic stack allocation via 'strndupa' is prohibited}}
    (void)p;
}

void bad_vla_1d(int n) {
    int arr[n];  // expected-warning {{variable-length array (VLA) 'arr' is prohibited}}
    (void)arr;
}

void bad_vla_2d(int n) {
    int mat[4][n];  // expected-warning {{variable-length array (VLA) 'mat' is prohibited}}
    (void)mat;
}

unsigned long bad_vla_sizeof(int n) {
    return sizeof(int[n]);  // expected-warning {{variable-length array (VLA) type in sizeof/alignof is prohibited}}
}

void bad_vla_pointer(int n) {
    int (*p)[n] = nullptr;  // expected-warning {{variable-length array (VLA) 'p' is prohibited}}
    (void)p;
}

struct CustomAllocator {
    void* alloca(unsigned long) { return nullptr; }
};

void ok_member_named_alloca(CustomAllocator& a, unsigned long n) {
    void* p = a.alloca(n);
    int fixed[16]{};
    (void)p;
    (void)fixed;
    (void)sizeof(int[4]);
}

// === Rule B: Oversized stack frames ===

void bad_huge_single_local() {
    char buf[20000]{};  // expected-warning {{local variable 'buf' (20000 bytes) exceeds stack frame limit (16384 bytes)}}
    (void)buf;
}

void bad_huge_cumulative_frame() {  // expected-warning {{stack frame size of 'bad_huge_cumulative_frame' (20000 bytes) exceeds limit (16384 bytes)}}
    char a[10000]{};
    char b[10000]{};
    (void)a;
    (void)b;
}

consteval int ok_consteval_large_frame(int value) {
    char frame[20000]{};
    return value <= 0 ? frame[value & 1] : ok_consteval_large_frame(value - 1);
}

struct ImmediateInvocationLargeArgument {
    char bytes[32768];
};

consteval int immediate_invocation_read(const ImmediateInvocationLargeArgument& value) {
    return value.bytes[0];
}

constexpr int ordinary_constexpr_read(const ImmediateInvocationLargeArgument& value) {
    return value.bytes[0];
}

int ok_immediate_invocation_large_argument() {
    return immediate_invocation_read(ImmediateInvocationLargeArgument{});
}

int bad_ordinary_constexpr_large_argument() {
    return ordinary_constexpr_read(ImmediateInvocationLargeArgument{});  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}

int ok_constexpr_variable_initializer_large_argument() {
    constexpr int value = ordinary_constexpr_read(ImmediateInvocationLargeArgument{});
    return value;
}

int ok_static_assert_large_argument() {
    static_assert(ordinary_constexpr_read(ImmediateInvocationLargeArgument{}) == 0, "");
    return 0;
}

int bad_constexpr_large_local_storage() {
    constexpr ImmediateInvocationLargeArgument value{};  // expected-warning {{local variable 'value' (32768 bytes) exceeds stack frame limit (16384 bytes)}}
    return value.bytes[0];
}

constexpr int bad_constexpr_large_runtime_frame(int value) {
    char frame[20000]{};  // expected-warning {{local variable 'frame' (20000 bytes) exceeds stack frame limit (16384 bytes)}}
    return frame[value & 1];
}

void ok_exact_frame_limit() {
    char buf[16384]{};
    (void)buf;
}

#if defined(__linux__) && defined(__x86_64__)
extern char* stack_safety_escaped_object_size;
extern void stack_safety_pass_object_size_sink(
    void* const __attribute__((pass_object_size(0))), int, int, int, int, int);
extern void stack_safety_pass_dynamic_object_size_sink(
    void* const __attribute__((pass_dynamic_object_size(0))), int, int, int, int, int);
extern void stack_safety_pass_object_size_control(
    void* const __attribute__((pass_object_size(0))), int, int, int, int);
struct StackPassObjectSizeCtor {
    StackPassObjectSizeCtor(void* const __attribute__((pass_object_size(0))),
                            int, int, int, int, int);
};

void bad_pass_object_size_outgoing_arg() {  // expected-warning {{stack frame size of 'bad_pass_object_size_outgoing_arg' (16392 bytes) exceeds limit (16384 bytes)}}
    char bytes[16384];
    stack_safety_escaped_object_size = bytes;
    stack_safety_pass_object_size_sink(bytes, 1, 2, 3, 4, 5);
}

void bad_pass_dynamic_object_size_outgoing_arg() {  // expected-warning {{stack frame size of 'bad_pass_dynamic_object_size_outgoing_arg' (16392 bytes) exceeds limit (16384 bytes)}}
    char bytes[16384];
    stack_safety_escaped_object_size = bytes;
    stack_safety_pass_dynamic_object_size_sink(bytes, 1, 2, 3, 4, 5);
}

void ok_pass_object_size_outgoing_arg_fits_registers() {
    char bytes[16384];
    stack_safety_escaped_object_size = bytes;
    stack_safety_pass_object_size_control(bytes, 1, 2, 3, 4);
}

void bad_pass_object_size_constructor_outgoing_args() {  // expected-warning {{stack frame size of 'bad_pass_object_size_constructor_outgoing_args' (16401 bytes) exceeds limit (16384 bytes)}}
    char bytes[16384];
    stack_safety_escaped_object_size = bytes;
    StackPassObjectSizeCtor object(bytes, 1, 2, 3, 4, 5);
    (void)object;
}
#endif

void ok_non_automatic_large_locals() {
    static char sbuf[65536]{};
    thread_local char tbuf[65536]{};
    extern char ebuf[65536];
    (void)sbuf;
    (void)tbuf;
    (void)ebuf;
}

SAFECPP_ALLOW_LARGE_STACK_FRAME
void ok_opted_out_large_frame() {
    char buf[32768]{};
    (void)buf;
}

#if defined(__linux__) && defined(__x86_64__)
// SysV x86-64 reserves the 176-byte argument register-save area for va_start.
extern void stack_safety_va_sink(const void*);
void bad_variadic_va_start_frame(int n, ...) {  // expected-warning {{stack frame size of 'bad_variadic_va_start_frame' (16436 bytes) exceeds limit (16384 bytes)}}
    char bytes[16224];
    __builtin_va_list ap;
    __builtin_va_start(ap, n);
    stack_safety_va_sink(bytes);
    stack_safety_va_sink(ap);
    __builtin_va_end(ap);
}
void ok_variadic_va_start_at_limit(int n, ...) {
    char bytes[16128];
    __builtin_va_list ap, ap2;
    __builtin_va_start(ap, n);
    __builtin_va_start(ap2, n);
    stack_safety_va_sink(bytes);
    stack_safety_va_sink(ap);
    stack_safety_va_sink(ap2);
    __builtin_va_end(ap);
    __builtin_va_end(ap2);
}
void bad_variadic_va_start_over_limit(int n, ...) {  // expected-warning {{stack frame size of 'bad_variadic_va_start_over_limit' (16404 bytes) exceeds limit (16384 bytes)}}
    char bytes[16192];
    __builtin_va_list ap;
    __builtin_va_start(ap, n);
    stack_safety_va_sink(bytes);
    stack_safety_va_sink(ap);
    __builtin_va_end(ap);
}
void ok_variadic_without_va_start(int n, ...) {
    char bytes[16224];
    stack_safety_va_sink(bytes);
    (void)n;
}
#endif

int ok_reference_to_huge_struct(const char (&ref)[32768]) {
    const char (&alias)[32768] = ref;
    return alias[0];
}

struct HugeByVal {
    char data[20000];
};

struct RecursiveMedByVal {
    char data[4096];
};

void bad_huge_byval_param(HugeByVal big) {  // expected-warning {{parameter 'big' (20000 bytes) exceeds stack frame limit (16384 bytes)}}
    (void)big;
}

void ok_huge_const_ref_param(const HugeByVal& big) {
    (void)big;
}

int bad_recursive_huge_byval_param(int d, RecursiveMedByVal med) {  // expected-warning {{parameter 'med' (4096 bytes) in recursive function 'bad_recursive_huge_byval_param' exceeds recursive stack frame limit (2048 bytes)}}
    if (d <= 0) return med.data[0];
    return bad_recursive_huge_byval_param(d - 1, med) + med.data[0];  // expected-warning {{outgoing argument (4096 bytes) in recursive function 'bad_recursive_huge_byval_param' exceeds recursive stack frame limit (2048 bytes)}}
}

int bad_recursive_large_local(int d) {
    char buf[4096]{};  // expected-warning {{local variable 'buf' (4096 bytes) in recursive function 'bad_recursive_large_local' exceeds recursive stack frame limit (2048 bytes)}}
    if (d <= 0) return buf[0];
    return bad_recursive_large_local(d - 1) + buf[0];
}

int bad_recursive_cumulative_frame(int d) {  // expected-warning {{stack frame size of recursive function 'bad_recursive_cumulative_frame' (2516 bytes) exceeds recursive stack frame limit (2048 bytes)}}
    char a[1500]{};
    char b[1000]{};
    if (d <= 0) return a[0] + b[0];
    return bad_recursive_cumulative_frame(d - 1) + a[0] + b[0];
}

int ok_recursive_exact_limit(int d) {
    char buf[2032]{};
    int p0 = d;
    int p1 = d;
    int p2 = d;
    if (d <= 0) return buf[0] + p0 + p1 + p2;
    return ok_recursive_exact_limit(d - 1) + buf[0] + p0 + p1 + p2;
}

SAFECPP_ALLOW_LARGE_STACK_FRAME
int bad_recursive_opt_out_ignored(int d) {
    char buf[4096]{};  // expected-warning {{local variable 'buf' (4096 bytes) in recursive function 'bad_recursive_opt_out_ignored' exceeds recursive stack frame limit (2048 bytes)}}
    if (d <= 0) return buf[0];
    return bad_recursive_opt_out_ignored(d - 1) + buf[0];
}

// === Immutable member-function pointers still form call-graph edges ===

struct BadRecursivePtrMemArrow {
    void recurse() {
        char frame[4096]{};  // expected-warning {{local variable 'frame' (4096 bytes) in recursive function 'recurse' exceeds recursive stack frame limit (2048 bytes)}}
        void (BadRecursivePtrMemArrow::*const target)() = &BadRecursivePtrMemArrow::recurse;
        (this->*target)();  // expected-warning {{recursive call to 'recurse' has no bounded depth guard or safecpp::recursion_budget descent}}
        (void)frame;
    }
};

struct BadRecursivePtrMemDot {
    void recurse() {
        char frame[4096]{};  // expected-warning {{local variable 'frame' (4096 bytes) in recursive function 'recurse' exceeds recursive stack frame limit (2048 bytes)}}
        void (BadRecursivePtrMemDot::*const target)() = &BadRecursivePtrMemDot::recurse;
        ((*this).*target)();  // expected-warning {{recursive call to 'recurse' has no bounded depth guard or safecpp::recursion_budget descent}}
        (void)frame;
    }
};

struct OkMutablePtrMem {
    void recurse() {
        void (OkMutablePtrMem::*target)() = &OkMutablePtrMem::recurse;
        (this->*target)();
    }
};

struct BaseVirtualPtrMem {
    virtual void recurse() {
        void (BaseVirtualPtrMem::*const target)() = &BaseVirtualPtrMem::recurse;
        (this->*target)();  // expected-warning {{mutually recursive call to 'recurse' participates in an unbounded cycle with 'recurse' (has no bounded depth guard or safecpp::recursion_budget descent)}}
    }
};

struct DerivedVirtualPtrMem : BaseVirtualPtrMem {
    void recurse() override {
        BaseVirtualPtrMem::recurse();  // expected-warning {{mutually recursive call to 'recurse' participates in an unbounded cycle with 'recurse' (has no bounded depth guard or safecpp::recursion_budget descent)}}
    }
};

// Captureless lambda conversion to an immutable function pointer preserves the
// call operator as a possible target.
unsigned bad_const_lambda_pointer_rec();
unsigned bad_const_lambda_pointer_rec() {
    char frame[4096]{};  // expected-warning {{local variable 'frame' (4096 bytes) in recursive function 'bad_const_lambda_pointer_rec' exceeds recursive stack frame limit (2048 bytes)}}
    unsigned (*const target)() = [] { return 1u + bad_const_lambda_pointer_rec(); };  // expected-warning {{mutually recursive call to 'bad_const_lambda_pointer_rec' participates in an unbounded cycle with 'operator()'}}
    return target();  // expected-warning {{mutually recursive call to 'operator()' participates in an unbounded cycle with 'bad_const_lambda_pointer_rec'}}
}
unsigned ok_const_lambda_pointer() {
    unsigned (*const target)() = [] { return 7u; };
    return target();
}

unsigned bad_unary_plus_const_lambda_pointer_rec();
unsigned bad_unary_plus_const_lambda_pointer_rec() {
    char frame[4096]{};  // expected-warning {{local variable 'frame' (4096 bytes) in recursive function 'bad_unary_plus_const_lambda_pointer_rec' exceeds recursive stack frame limit (2048 bytes)}}
    unsigned (*const target)() = +[] { return 1u + bad_unary_plus_const_lambda_pointer_rec(); };  // expected-warning {{mutually recursive call to 'bad_unary_plus_const_lambda_pointer_rec' participates in an unbounded cycle with 'operator()'}}
    return target();  // expected-warning {{mutually recursive call to 'operator()' participates in an unbounded cycle with 'bad_unary_plus_const_lambda_pointer_rec'}}
}
unsigned ok_unary_plus_const_lambda_pointer() {
    unsigned (*const target)() = +[] { return 7u; };
    return target();
}

unsigned bad_generic_lambda_pointer_rec();
unsigned bad_generic_lambda_pointer_rec() {
    char frame[4096]{};  // expected-warning {{local variable 'frame' (4096 bytes) in recursive function 'bad_generic_lambda_pointer_rec' exceeds recursive stack frame limit (2048 bytes)}}
    unsigned (*const target)() = []<class T = void>() {
        return 1u + bad_generic_lambda_pointer_rec();  // expected-warning {{mutually recursive call to 'bad_generic_lambda_pointer_rec' participates in an unbounded cycle with 'operator()'}}
    };
    return target();  // expected-warning {{mutually recursive call to 'operator()' participates in an unbounded cycle with 'bad_generic_lambda_pointer_rec'}}
}
unsigned ok_generic_lambda_pointer() {
    unsigned (*const target)() = []<class T = void>() { return 7u; };
    return target();
}

unsigned bad_conversion_selected_generic_lambda_rec();
unsigned bad_conversion_selected_generic_lambda_rec() {
    char frame[4096]{};  // expected-warning {{local variable 'frame' (4096 bytes) in recursive function 'bad_conversion_selected_generic_lambda_rec' exceeds recursive stack frame limit (2048 bytes)}}
    unsigned (*const target)() = []<class T = void>() {
        return [] { return 1u + bad_conversion_selected_generic_lambda_rec(); }();  // expected-warning {{mutually recursive call to 'operator()' participates in an unbounded cycle with 'operator()'}} expected-warning {{mutually recursive call to 'bad_conversion_selected_generic_lambda_rec' participates in an unbounded cycle with 'operator()'}}
    };
    return target();  // expected-warning {{mutually recursive call to 'operator()' participates in an unbounded cycle with 'bad_conversion_selected_generic_lambda_rec'}}
}
unsigned ok_conversion_selected_generic_lambda() {
    unsigned (*const target)() = []<class T = void>() { return [] { return 7u; }(); };
    return target();
}

unsigned bad_generic_lambda_explicit_member_rec();
unsigned bad_generic_lambda_explicit_member_rec() {
    auto l = []<class T>() {
        return 1u + bad_generic_lambda_explicit_member_rec();  // expected-warning {{mutually recursive call to 'bad_generic_lambda_explicit_member_rec' participates in an unbounded cycle with 'operator()'}}
    };
    return l.template operator()<void>();  // expected-warning {{mutually recursive call to 'operator()' participates in an unbounded cycle with 'bad_generic_lambda_explicit_member_rec'}}
}
unsigned ok_generic_lambda_explicit_member() {
    auto l = []<class T>() { return 7u; };
    return l.template operator()<void>();
}

unsigned bad_generic_lambda_member_pointer_rec() {
    char frame[4096]{};  // expected-warning {{local variable 'frame' (4096 bytes) in recursive function 'bad_generic_lambda_member_pointer_rec' exceeds recursive stack frame limit (2048 bytes)}}
    auto l = []<class T>() {
        return 1u + bad_generic_lambda_member_pointer_rec();  // expected-warning {{mutually recursive call to 'bad_generic_lambda_member_pointer_rec' participates in an unbounded cycle with 'operator()'}}
    };
    auto const target = &decltype(l)::template operator()<void>;
    return (l.*target)() + frame[0];  // expected-warning {{mutually recursive call to 'operator()' participates in an unbounded cycle with 'bad_generic_lambda_member_pointer_rec'}}
}
unsigned ok_generic_lambda_member_pointer() {
    auto l = []<class T>() { return 7u; };
    auto const target = &decltype(l)::template operator()<void>;
    return (l.*target)();
}

int ok_bounded_deducing_this_lambda(int n) {
    auto countdown = [](this auto&& self, int remaining) -> int {
        return remaining <= 0 ? 0 : 1 + self(remaining - 1);
    };
    return countdown(n);
}

struct StackExplicitObjectCall {
    void operator()(this const StackExplicitObjectCall&, HugeByVal);
};
extern HugeByVal stack_explicit_object_global;
void bad_explicit_object_operator_arg() {
    StackExplicitObjectCall callable;
    callable(stack_explicit_object_global);  // expected-warning {{outgoing argument (40000 bytes) exceeds stack frame limit (16384 bytes)}}
}
struct StackExplicitObjectControl {
    void operator()(this const StackExplicitObjectControl&, int);
};
void ok_explicit_object_operator_arg() {
    StackExplicitObjectControl callable;
    callable(1);
}

void bad_direct_generic_lambda_rec();
void bad_direct_generic_lambda_rec() {
    char frame[4096]{};  // expected-warning {{local variable 'frame' (4096 bytes) in recursive function 'bad_direct_generic_lambda_rec' exceeds recursive stack frame limit (2048 bytes)}}
    []<class T = void>() {  // expected-warning {{mutually recursive call to 'operator()' participates in an unbounded cycle with 'bad_direct_generic_lambda_rec'}}
        bad_direct_generic_lambda_rec();  // expected-warning {{mutually recursive call to 'bad_direct_generic_lambda_rec' participates in an unbounded cycle with 'operator()'}}
    }();
    (void)frame;
}

unsigned bad_nested_instantiated_generic_lambda_rec();
unsigned bad_nested_instantiated_generic_lambda_rec() {
    return []<class T = void>() {  // expected-warning {{mutually recursive call to 'operator()' participates in an unbounded cycle with 'bad_nested_instantiated_generic_lambda_rec' (has no bounded depth guard or safecpp::recursion_budget descent)}}
        return [] { return 1u + bad_nested_instantiated_generic_lambda_rec(); }();  // expected-warning {{mutually recursive call to 'operator()' participates in an unbounded cycle with 'operator()' (has no bounded depth guard or safecpp::recursion_budget descent)}} expected-warning {{mutually recursive call to 'bad_nested_instantiated_generic_lambda_rec' participates in an unbounded cycle with 'operator()' (has no bounded depth guard or safecpp::recursion_budget descent)}}
    }();
}
unsigned ok_nested_instantiated_generic_lambda() {
    return []<class T = void>() { return [] { return 7u; }(); }();
}

#if defined(__i386__)
extern char* stack_safety_escaped_i386;
void stack_safety_sink(int, int, int, int, int, int);
void bad_i386_stack_arguments() {  // expected-warning {{stack frame size of 'bad_i386_stack_arguments' (16416 bytes) exceeds limit (16384 bytes)}}
    char b[16368];
    stack_safety_escaped_i386 = b;
    stack_safety_sink(1, 2, 3, 4, 5, 6);
}
void ok_i386_stack_arguments_at_limit() {
    char b[16336];
    stack_safety_escaped_i386 = b;
    stack_safety_sink(1, 2, 3, 4, 5, 6);
}
struct I386MemberCall { void call(); };
extern I386MemberCall* stack_safety_i386_member;
void bad_i386_member_this_argument() {  // expected-warning {{stack frame size of 'bad_i386_member_this_argument' (16388 bytes) exceeds limit (16384 bytes)}}
    char b[16380];
    stack_safety_escaped_i386 = b;
    stack_safety_i386_member->call();
}
void ok_i386_member_this_at_limit() {
    char b[16376];
    stack_safety_escaped_i386 = b;
    stack_safety_i386_member->call();
}
struct I386Functor { void operator()(); };
extern I386Functor* stack_safety_i386_functor;
void bad_i386_operator_this_argument() {  // expected-warning {{stack frame size of 'bad_i386_operator_this_argument' (16388 bytes) exceeds limit (16384 bytes)}}
    char b[16380];
    stack_safety_escaped_i386 = b;
    (*stack_safety_i386_functor)();
}
void ok_i386_operator_this_at_limit() {
    char b[16376];
    stack_safety_escaped_i386 = b;
    (*stack_safety_i386_functor)();
}
struct I386Constructor { explicit I386Constructor(int) {} };
void bad_i386_constructor_hidden_this() {  // expected-warning {{stack frame size of 'bad_i386_constructor_hidden_this' (16385 bytes) exceeds limit (16384 bytes)}}
    char b[16368];
    stack_safety_escaped_i386 = b;
    I386Constructor object(1);
    (void)object;
}
void ok_i386_constructor_hidden_this_at_limit() {
    char b[16364];
    stack_safety_escaped_i386 = b;
    I386Constructor object(1);
    (void)object;
}
struct I386LargeReturn { char bytes[24]; };
extern I386LargeReturn stack_safety_i386_make_large_return();
void bad_i386_sret_argument() {  // expected-warning {{stack frame size of 'bad_i386_sret_argument' (16392 bytes) exceeds limit (16384 bytes)}}
    char b[16360];
    stack_safety_escaped_i386 = b;
    (void)stack_safety_i386_make_large_return();
}
struct I386SmallReturn { int value; };
extern I386SmallReturn stack_safety_i386_make_small_return();
void bad_i386_small_sret_argument() {  // expected-warning {{stack frame size of 'bad_i386_small_sret_argument' (16388 bytes) exceeds limit (16384 bytes)}}
    char b[16376];
    stack_safety_escaped_i386 = b;
    (void)stack_safety_i386_make_small_return();
}
void ok_i386_small_sret_at_limit() {
    char b[16372];
    stack_safety_escaped_i386 = b;
    (void)stack_safety_i386_make_small_return();
}
extern void* stack_safety_i386_allocated;
void bad_i386_new_size_argument() {  // expected-warning {{stack frame size of 'bad_i386_new_size_argument' (16388 bytes) exceeds limit (16384 bytes)}}
    char b[16380];
    stack_safety_escaped_i386 = b;
    stack_safety_i386_allocated = new int;
}
void ok_i386_new_size_at_limit() {
    char b[16376];
    stack_safety_escaped_i386 = b;
    stack_safety_i386_allocated = new int;
}
struct alignas(64) I386AlignedType { int value; };
void bad_i386_new_alignment_argument() {  // expected-warning {{stack frame size of 'bad_i386_new_alignment_argument' (16388 bytes) exceeds limit (16384 bytes)}}
    char b[16364];
    stack_safety_escaped_i386 = b;
    stack_safety_i386_allocated = new I386AlignedType;
}
void ok_i386_new_alignment_at_limit() {
    char b[16360];
    stack_safety_escaped_i386 = b;
    stack_safety_i386_allocated = new I386AlignedType;
}
#endif

#if defined(_WIN64)
extern char* stack_safety_escaped_win64;
extern int* stack_safety_allocated_win64;
void bad_win64_plain_new_shadow_space() {  // expected-warning {{stack frame size of 'bad_win64_plain_new_shadow_space' (16392 bytes) exceeds limit (16384 bytes)}}
    char b[16360];
    stack_safety_escaped_win64 = b;
    stack_safety_allocated_win64 = new int;
}
void ok_win64_plain_new_at_limit() {
    char b[16352];
    stack_safety_escaped_win64 = b;
    stack_safety_allocated_win64 = new int;
}
void bad_win64_delete_shadow_space(int* p) {  // expected-warning {{stack frame size of 'bad_win64_delete_shadow_space' (16400 bytes) exceeds limit (16384 bytes)}}
    char b[16360];
    stack_safety_escaped_win64 = b;
    delete p;
}
void ok_win64_delete_shadow_space_at_limit(int* p) {
    char b[16344];
    stack_safety_escaped_win64 = b;
    delete p;
}
#endif

// An inherited constructor's generated forwarding path calls its base target.
void bad_inherited_ctor_rec();
struct InheritedCtorRecBase {
    explicit InheritedCtorRecBase(int) { bad_inherited_ctor_rec(); }  // expected-warning {{mutually recursive call to 'bad_inherited_ctor_rec' participates in an unbounded cycle with 'InheritedCtorRecBase'}}
};
struct InheritedCtorRec : InheritedCtorRecBase {
    using InheritedCtorRecBase::InheritedCtorRecBase;
};
void bad_inherited_ctor_rec() {
    InheritedCtorRec value(0);  // expected-warning {{mutually recursive call to 'InheritedCtorRecBase' participates in an unbounded cycle with 'bad_inherited_ctor_rec' (has no bounded depth guard or safecpp::recursion_budget descent)}}
}
struct InheritedCtorControlBase {
    explicit InheritedCtorControlBase(int) {}
};
struct InheritedCtorControl : InheritedCtorControlBase {
    using InheritedCtorControlBase::InheritedCtorControlBase;
};
void ok_inherited_ctor_control() { InheritedCtorControl value(0); }

// === Rule C1: Direct recursion with safecpp::recursion_budget ===

int ok_budget_early_return(safecpp::recursion_budget<32> b, int x) {
    safecpp::recursion_budget<32> next;
    if (!b.try_descend(&next)) return x;
    return ok_budget_early_return(next, x + 1);
}

int ok_budget_true_branch(safecpp::depth_budget<16> b, int x) {
    safecpp::depth_budget<16> next;
    if (b.try_descend(&next)) {
        return ok_budget_true_branch(next, x + 1);
    }
    return x;
}

int ok_budget_const_ref(const safecpp::recursion_budget<16>& b, int x) {
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return x;
    return ok_budget_const_ref(next, x + 1) + ok_budget_const_ref(next, x + 2);
}

int ok_budget_const_ptr(const safecpp::recursion_budget<16>* b, int x) {
    safecpp::recursion_budget<16> next;
    if (!b || !b->try_descend(&next)) return x;
    return ok_budget_const_ptr(&next, x + 1);
}

int ok_budget_bool_var(safecpp::recursion_budget<16> b, int x) {
    safecpp::recursion_budget<16> next;
    bool ok = b.try_descend(&next);
    if (!ok) return x;
    return ok_budget_bool_var(next, x + 1);
}

int ok_budget_and_or(safecpp::recursion_budget<16> b, bool flag, int x) {
    safecpp::recursion_budget<16> next;
    if (b.try_descend(&next) && flag) {
        return ok_budget_and_or(next, flag, x + 1);
    }
    safecpp::recursion_budget<16> next2;
    if (!b.try_descend(&next2) || flag) return x;
    return ok_budget_and_or(next2, flag, x + 2);
}

int ok_budget_chained_and_copy(safecpp::recursion_budget<16> b, int x) {
    safecpp::recursion_budget<16> n1;
    safecpp::recursion_budget<16> n2;
    if (!b.try_descend(&n1)) return x;
    if (!n1.try_descend(&n2)) return x;
    auto copy = n2;
    return ok_budget_chained_and_copy(copy, x + 1);
}

int ok_budget_inplace_descend(safecpp::recursion_budget<16> b, int x) {
    if (!b.try_descend(&b)) return x;
    return ok_budget_inplace_descend(b, x + 1);
}

int ok_budget_ternary(safecpp::recursion_budget<16> b, int x) {
    safecpp::recursion_budget<16> next;
    return b.try_descend(&next) ? ok_budget_ternary(next, x + 1) : x;
}

int ok_budget_entry() {
    auto root = safecpp::recursion_budget<32>::root();
    return ok_budget_early_return(root, 0);
}

int ok_budget_in_loop(safecpp::recursion_budget<16> b, int k) {
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    int sum = 0;
    for (int i = 0; i < k; ++i) sum += ok_budget_in_loop(next, k);
    return sum;
}

int bad_budget_unchanged(safecpp::recursion_budget<16> b, int x) {
    if (x > 0) return bad_budget_unchanged(b, x);  // expected-warning {{forwards recursion_budget parameter 'b' unchanged without descending}}
    return x;
}

int bad_budget_unguarded_after_if(safecpp::recursion_budget<16> b, int x) {
    safecpp::recursion_budget<16> next;
    if (b.try_descend(&next)) {
        x += 1;
    }
    return bad_budget_unguarded_after_if(next, x);  // expected-warning {{uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

int bad_budget_false_branch(safecpp::recursion_budget<16> b, int x) {
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) {
        return bad_budget_false_branch(next, x);  // expected-warning {{uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
    }
    return x;
}

int bad_budget_partial_path(safecpp::recursion_budget<16> b, bool flag, int x) {
    safecpp::recursion_budget<16> next;
    if (flag) {
        if (!b.try_descend(&next)) return x;
    }
    return bad_budget_partial_path(next, flag, x);  // expected-warning {{uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

int bad_budget_or_guard(safecpp::recursion_budget<16> b, bool flag, int x) {
    safecpp::recursion_budget<16> next;
    if (b.try_descend(&next) || flag) {
        return bad_budget_or_guard(next, flag, x);  // expected-warning {{uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
    }
    return x;
}

int bad_budget_root_reset(safecpp::recursion_budget<16> b, int x) {
    (void)b;
    return bad_budget_root_reset(safecpp::recursion_budget<16>::root(), x);  // expected-warning {{resets recursion_budget via root()/try_create() instead of descending parameter}}
}

int bad_budget_try_create_reset(safecpp::recursion_budget<16> b, int x) {
    (void)b;
    safecpp::recursion_budget<16> fresh;
    if (!safecpp::recursion_budget<16>::try_create(8, &fresh)) return x;
    return bad_budget_try_create_reset(fresh, x);  // expected-warning {{resets recursion_budget via root()/try_create() instead of descending parameter}}
}

int bad_budget_overwritten_assign(safecpp::recursion_budget<16> b, int x) {
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return x;
    next = safecpp::recursion_budget<16>::root();
    return bad_budget_overwritten_assign(next, x);  // expected-warning {{resets recursion_budget via root()/try_create() instead of descending parameter}}
}

// === Rule C2: Direct recursion with integer depth parameter ===

int ok_int_le_zero(int d) {
    if (d <= 0) return 0;
    return 1 + ok_int_le_zero(d - 1);
}

int ok_int_gt_zero(int d) {
    if (d > 0) return 1 + ok_int_gt_zero(d - 1);
    return 0;
}

int ok_int_ge_one(int d) {
    if (d >= 1) return 1 + ok_int_ge_one(d - 1);
    return 0;
}

int ok_int_lt_one(int d) {
    if (d < 1) return 0;
    return 1 + ok_int_lt_one(d - 1);
}

unsigned ok_uint_eq_zero(unsigned d) {
    if (d == 0) return 0;
    return 1 + ok_uint_eq_zero(d - 1);
}

unsigned ok_uint_not_d(unsigned d) {
    if (!d) return 0;
    return 1 + ok_uint_not_d(d - 1);
}

unsigned bad_uint_short_circuit_mutation(unsigned d) {
    if (d > 0 && d--) return 1 + bad_uint_short_circuit_mutation(d - 1);  // expected-warning {{decrements depth parameter 'd' by 1 without proving 'd >= 1' on all CFG paths}}
    return 0;
}

unsigned bad_uint_static_initializer(unsigned d) {
    if (d == 0) return 0;
    static unsigned next = d - 1;
    return 1 + bad_uint_static_initializer(next);  // expected-warning {{recursive call to 'bad_uint_static_initializer' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_uint_thread_local_initializer(unsigned d) {
    if (d == 0) return 0;
    thread_local unsigned next = d - 1;
    return 1 + bad_uint_thread_local_initializer(next);  // expected-warning {{recursive call to 'bad_uint_thread_local_initializer' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_uint_static_initializer_side_effect(unsigned d) {
    if (d == 0) return 0;
    static unsigned unused = --d;
    return 1 + bad_uint_static_initializer_side_effect(d);  // expected-warning {{recursive call to 'bad_uint_static_initializer_side_effect' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_uint_thread_local_initializer_side_effect(unsigned d) {
    if (d == 0) return 0;
    thread_local unsigned unused = --d;
    return 1 + bad_uint_thread_local_initializer_side_effect(d);  // expected-warning {{recursive call to 'bad_uint_thread_local_initializer_side_effect' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_uint_automatic_initializer_side_effect(unsigned d) {
    if (d == 0) return 0;
    unsigned unused = --d;
    return 1 + ok_uint_automatic_initializer_side_effect(d);
}

int ok_int_neg_then_zero(int d) {
    if (d < 0) return 0;
    if (d == 0) return 0;
    return 1 + ok_int_neg_then_zero(d - 1);
}

int ok_int_lt_or_eq_zero(int d) {
    if (d < 0 || d == 0) return 0;
    return 1 + ok_int_lt_or_eq_zero(d - 1);
}

int ok_int_predec_stmt(int d) {
    if (d <= 0) return 0;
    --d;
    return 1 + ok_int_predec_stmt(d);
}

int ok_int_predec_arg(int d) {
    if (d <= 0) return 0;
    return 1 + ok_int_predec_arg(--d);
}

int ok_int_local_next(int d) {
    if (d <= 0) return 0;
    int next = d - 1;
    return 1 + ok_int_local_next(next);
}

int ok_int_step2_guarded(int d) {
    if (d <= 0) return 0;
    if (d == 1) return 1;
    return 2 + ok_int_step2_guarded(d - 2);
}

int ok_int_div2(int d) {
    if (d <= 0) return 0;
    return 1 + ok_int_div2(d / 2);
}

int ok_int_shr1(int d) {
    if (d <= 0) return 0;
    return 1 + ok_int_shr1(d >> 1);
}

int ok_int_ternary(int d) {
    return d > 0 ? 1 + ok_int_ternary(d - 1) : 0;
}

int ok_int_bool_var(int d) {
    bool has_more = d > 0;
    if (has_more) return 1 + ok_int_bool_var(d - 1);
    return 0;
}

int ok_int_ascending_lt(int depth) {
    if (depth < 16) return 1 + ok_int_ascending_lt(depth + 1);
    return 0;
}

int ok_int_ascending_ge_return(int depth) {
    if (depth >= 16) return 0;
    return 1 + ok_int_ascending_ge_return(depth + 1);
}

int ok_int_ascending_flipped(int depth) {
    if (16 > depth) return 1 + ok_int_ascending_flipped(depth + 1);
    return 0;
}

unsigned ok_uint_switch(unsigned d) {
    switch (d) {
        case 0:
            return 0;
        default:
            return 1 + ok_uint_switch(d - 1);
    }
}

int bad_int_no_guard(int d) {
    return 1 + bad_int_no_guard(d - 1);  // expected-warning {{decrements depth parameter 'd' without proving 'd >= 1' on all CFG paths}}
}

unsigned bad_uint_no_guard(unsigned d) {
    return 1 + bad_uint_no_guard(d - 1);  // expected-warning {{decrements depth parameter 'd' by 1 without proving 'd >= 1' on all CFG paths}}
}

int bad_int_wrong_direction(int d) {
    if (d > 0) return 1 + bad_int_wrong_direction(d + 1);  // expected-warning {{increases depth parameter 'd' without a constant upper bound guard}}
    return 0;
}

int bad_int_unchanged(int d) {
    if (d > 0) return 1 + bad_int_unchanged(d);  // expected-warning {{passes unchanged depth parameter 'd'}}
    return 0;
}

int bad_signed_eq_zero(int d) {
    if (d == 0) return 0;
    return 1 + bad_signed_eq_zero(d - 1);  // expected-warning {{guarded only by '== 0'/'!= 0'; check '<= 0' instead}}
}

unsigned bad_uint_step2_only_gt_zero(unsigned d) {
    if (d == 0) return 0;
    return 2 + bad_uint_step2_only_gt_zero(d - 2);  // expected-warning {{decrements depth parameter 'd' by 2 without proving 'd >= 2' on all CFG paths}}
}

int bad_int_postdec(int d) {
    if (d <= 0) return 0;
    return 1 + bad_int_postdec(d--);  // expected-warning {{passes unchanged depth parameter 'd'}}
}

int bad_int_partial_path(int d, bool flag) {
    if (flag) {
        if (d <= 0) return 0;
    }
    return 1 + bad_int_partial_path(d - 1, flag);  // expected-warning {{decrements depth parameter 'd' without proving 'd >= 1' on all CFG paths}}
}

int bad_int_double_predec(int d) {
    if (d <= 0) return 0;
    int first = bad_int_double_predec(--d);
    return first + bad_int_double_predec(--d);  // expected-warning {{has no bounded depth guard or safecpp::recursion_budget descent}}
}

int bad_int_oscillate_params(int a, int b, bool flag) {
    if (a <= 0 || b <= 0) return 0;
    if (flag) return bad_int_oscillate_params(a - 1, b, flag);  // expected-warning {{does not advance a consistent depth or recursion_budget parameter}}
    return bad_int_oscillate_params(a + 1, b - 1, flag);  // expected-warning {{does not advance a consistent depth or recursion_budget parameter}}
}

// === Rule C3: Mutual recursion (2-cycles and 3-cycles) ===

int ok_even(int n);
int ok_odd(int n) {
    if (n <= 0) return 0;
    return ok_even(n - 1);
}
int ok_even(int n) {
    if (n <= 0) return 1;
    return ok_odd(n - 1);
}

int ok_mut_b_g(int x, safecpp::recursion_budget<16> b);
int ok_mut_b_f(int x, safecpp::recursion_budget<16> b) {
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return x;
    return ok_mut_b_g(x + 1, next);
}
int ok_mut_b_g(int x, safecpp::recursion_budget<16> b) {
    // Forwarding `b` unchanged is safe because `ok_mut_b_f` strictly descends on every cycle.
    return ok_mut_b_f(x, b);
}

int ok_tri_b(int x, safecpp::recursion_budget<16> b);
int ok_tri_c(int x, safecpp::recursion_budget<16> b);
int ok_tri_a(int x, safecpp::recursion_budget<16> b) {
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return x;
    return ok_tri_b(x + 1, next);
}
int ok_tri_b(int x, safecpp::recursion_budget<16> b) {
    return ok_tri_c(x + 1, b);
}
int ok_tri_c(int x, safecpp::recursion_budget<16> b) {
    return ok_tri_a(x, b);
}

int bad_mut_forward_g(safecpp::recursion_budget<16> b);
int bad_mut_forward_f(safecpp::recursion_budget<16> b) {
    return bad_mut_forward_g(b);  // expected-warning {{mutually recursive call to 'bad_mut_forward_g' participates in an unbounded cycle with 'bad_mut_forward_f'}}
}
int bad_mut_forward_g(safecpp::recursion_budget<16> b) {
    return bad_mut_forward_f(b);  // expected-warning {{mutually recursive call to 'bad_mut_forward_f' participates in an unbounded cycle with 'bad_mut_forward_g'}}
}

int bad_mut_oscillate_g(int d);
int bad_mut_oscillate_f(int d) {
    if (d <= 0) return 0;
    return bad_mut_oscillate_g(d - 1);  // expected-warning {{mutually recursive call to 'bad_mut_oscillate_g' participates in an unbounded cycle with 'bad_mut_oscillate_f'}}
}
int bad_mut_oscillate_g(int d) {
    if (d >= 10) return 0;
    return bad_mut_oscillate_f(d + 1);  // expected-warning {{mutually recursive call to 'bad_mut_oscillate_f' participates in an unbounded cycle with 'bad_mut_oscillate_g'}}
}

int bad_tri_b(int x);
int bad_tri_c(int x);
int bad_tri_a(int x) {
    if (x <= 0) return 0;
    return bad_tri_b(x);  // expected-warning {{mutually recursive call to 'bad_tri_b' participates in an unbounded cycle with 'bad_tri_a'}}
}
int bad_tri_b(int x) {
    return bad_tri_c(x);  // expected-warning {{mutually recursive call to 'bad_tri_c' participates in an unbounded cycle with 'bad_tri_b'}}
}
int bad_tri_c(int x) {
    return bad_tri_a(x);  // expected-warning {{mutually recursive call to 'bad_tri_a' participates in an unbounded cycle with 'bad_tri_c'}}
}

// Range-for calls are implicit in the AST and still participate in call cycles.
int bad_range_for_rec();
struct RangeForRec {
    int* begin() {
        bad_range_for_rec();  // expected-warning {{mutually recursive call to 'bad_range_for_rec' participates in an unbounded cycle with 'begin'}}
        return nullptr;
    }
    int* end() { return nullptr; }
};
int bad_range_for_rec() {
    RangeForRec range;
    for (int value : range) return value;  // expected-warning {{mutually recursive call to 'begin' participates in an unbounded cycle with 'bad_range_for_rec'}}
    return 0;
}

// Calls in the C++20 range-for init-statement are part of the same graph.
int bad_range_for_init_rec();
int range_for_init_helper() {
    return bad_range_for_init_rec();  // expected-warning {{mutually recursive call to 'bad_range_for_init_rec' participates in an unbounded cycle with 'range_for_init_helper'}}
}
struct RangeForInitRec {
    int* begin() { return nullptr; }
    int* end() { return nullptr; }
};
int bad_range_for_init_rec() {
    RangeForInitRec range;
    for (range_for_init_helper(); int value : range) return value;  // expected-warning {{mutually recursive call to 'range_for_init_helper' participates in an unbounded cycle with 'bad_range_for_init_rec'}}
    return 0;
}

int bad_range_for_range_init_rec();
RangeForInitRec range_for_initializer() {
    bad_range_for_range_init_rec();  // expected-warning {{mutually recursive call to 'bad_range_for_range_init_rec' participates in an unbounded cycle with 'range_for_initializer'}}
    return {};
}
int bad_range_for_range_init_rec() {
    for (int value : range_for_initializer()) return value;  // expected-warning {{mutually recursive call to 'range_for_initializer' participates in an unbounded cycle with 'bad_range_for_range_init_rec'}}
    return 0;
}

// === Rule C4: Members, overloads, lambdas, templates, annotations, unevaluated ===

struct TreeNode {
    int val = 0;
    TreeNode* left = nullptr;

    int ok_depth(int d) const {
        if (d <= 0 || !left) return val;
        return val + left->ok_depth(d - 1);
    }

    int bad_depth(int d) const {
        if (!left) return val;
        return val + left->bad_depth(d - 1);  // expected-warning {{decrements depth parameter 'd' without proving 'd >= 1' on all CFG paths}}
    }
};

int ok_overload(int d) {
    if (d <= 0) return 0;
    return ok_overload(d - 1);
}
int ok_overload(double x) {
    return static_cast<int>(x);
}

int bad_lambda_mutual(int n);
int bad_lambda_mutual(int n) {
    auto fn = [&](int k) { return bad_lambda_mutual(k); };  // expected-warning {{mutually recursive call to 'bad_lambda_mutual' participates in an unbounded cycle}}
    return fn(n);  // expected-warning {{mutually recursive call to 'operator()' participates in an unbounded cycle}}
}

template <int N>
int ok_constexpr_template_dag() {
    if constexpr (N <= 0) {
        return 0;
    } else {
        return 1 + ok_constexpr_template_dag<N - 1>();
    }
}
int use_constexpr_dag() { return ok_constexpr_template_dag<4>(); }

template <typename T>
T bad_template_recursion(T n) {
    return bad_template_recursion(n - 1);  // expected-warning {{decrements depth parameter 'n' without proving 'n >= 1' on all CFG paths}}
}
int use_bad_template() { return bad_template_recursion(5); }

int ok_unevaluated_sizeof(int n) {
    return static_cast<int>(sizeof(ok_unevaluated_sizeof(n))) + n;
}

SAFECPP_MAX_RECURSION_DEPTH(8)
int bad_annot_budget_mismatch(safecpp::recursion_budget<16> b) {  // expected-warning {{recursion_budget max depth 16 exceeds SAFECPP_MAX_RECURSION_DEPTH(8)}}
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return bad_annot_budget_mismatch(next);
}

SAFECPP_MAX_RECURSION_DEPTH(8)
int bad_annot_ascending_mismatch(int depth) {
    if (depth < 16) return 1 + bad_annot_ascending_mismatch(depth + 1);  // expected-warning {{ascending recursion bound 16 exceeds SAFECPP_MAX_RECURSION_DEPTH(8)}}
    return 0;
}

// === Regression tests for Sol review soundness findings ===

int bad_budget_ref_alias_reset(safecpp::recursion_budget<16> b) {
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    auto& alias = next;
    alias = safecpp::recursion_budget<16>::root();
    return bad_budget_ref_alias_reset(next);  // expected-warning {{invalidated by an earlier mutable alias or pointer escape}}
}

int bad_int_ref_alias_mutate(int d) {
    if (d <= 0) return 0;
    int& alias = d;
    alias += 10;
    return bad_int_ref_alias_mutate(d - 1);  // expected-warning {{has no bounded depth guard or safecpp::recursion_budget descent}}
}

int bad_int_ref_holder_initlist(int d) {
    struct RefHolder {
        int& r;
    };
    if (d <= 0) return 0;
    RefHolder holder{d};
    holder.r += 10;
    return bad_int_ref_holder_initlist(d - 1);  // expected-warning {{has no bounded depth guard or safecpp::recursion_budget descent}}
}

int bad_int_ptr_escape_local(int d) {
    if (d <= 0) return 0;
    int* p = &d;
    *p += 10;
    return bad_int_ptr_escape_local(d - 1);  // expected-warning {{has no bounded depth guard or safecpp::recursion_budget descent}}
}

int bad_int_ptr_escape_assign(int d) {
    if (d <= 0) return 0;
    int* p = nullptr;
    p = &d;
    *p += 10;
    return bad_int_ptr_escape_assign(d - 1);  // expected-warning {{has no bounded depth guard or safecpp::recursion_budget descent}}
}

int bad_int_const_cast_escape(int d) {
    if (d <= 0) return 0;
    const int* cp = &d;
    *const_cast<int*>(cp) += 10;
    return bad_int_const_cast_escape(d - 1);  // expected-warning {{has no bounded depth guard or safecpp::recursion_budget descent}}
}

int bad_budget_ptr_escape(safecpp::recursion_budget<16> b) {
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    safecpp::recursion_budget<16>* p = &next;
    *p = safecpp::recursion_budget<16>::root();
    return bad_budget_ptr_escape(next);  // expected-warning {{invalidated by an earlier mutable alias or pointer escape}}
}

int bad_int_lambda_ref_capture(int d) {
    if (d <= 0) return 0;
    auto bump = [&]() { d += 10; };
    bump();
    return bad_int_lambda_ref_capture(d - 1);  // expected-warning {{has no bounded depth guard or safecpp::recursion_budget descent}}
}

int bad_int_lambda_init_ref_capture(int d) {
    if (d <= 0) return 0;
    auto bump = [&r = d]() { r += 10; };
    bump();
    return bad_int_lambda_init_ref_capture(d - 1);  // expected-warning {{has no bounded depth guard or safecpp::recursion_budget descent}}
}

int bad_budget_lambda_ref_capture(safecpp::recursion_budget<16> b) {
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    auto reset = [&]() { next = safecpp::recursion_budget<16>::root(); };
    reset();
    return bad_budget_lambda_ref_capture(next);  // expected-warning {{invalidated by an earlier mutable alias or pointer escape}}
}

int bad_int_lambda_ptr_init_capture(int d) {
    if (d <= 0) return 0;
    auto bump = [p = &d]() { *p += 10; };
    bump();
    return bad_int_lambda_ptr_init_capture(d - 1);  // expected-warning {{has no bounded depth guard or safecpp::recursion_budget descent}}
}

SAFECPP_BOUNDED_RECURSION
int bad_bounded_recursion_annot(int d) {
    return bad_bounded_recursion_annot(d);  // expected-warning {{function 'bad_bounded_recursion_annot' annotated SAFECPP_BOUNDED_RECURSION has unproven recursive call to 'bad_bounded_recursion_annot' passes unchanged depth parameter 'd'}}
}

SAFECPP_MAX_RECURSION_DEPTH(0)  // expected-warning {{malformed SAFECPP_MAX_RECURSION_DEPTH('0'); expected a positive integer constant}}
void bad_annot_zero() {}

SAFECPP_MAX_RECURSION_DEPTH(abc)  // expected-warning {{malformed SAFECPP_MAX_RECURSION_DEPTH('abc'); expected a positive integer constant}}
void bad_annot_non_numeric() {}

int ok_int_by_value_lambda(int d) {
    if (d <= 0) return 0;
    auto read = [=]() { return d; };
    return read() + ok_int_by_value_lambda(d - 1);
}

// === Regression tests for Codex P2 review findings ===

unsigned bad_narrow_wrap_ascending(unsigned d) {
    if (d < 256) {
        unsigned char n = d;
        n += 1;
        return 1 + bad_narrow_wrap_ascending(n);  // expected-warning {{has no bounded depth guard or safecpp::recursion_budget descent}}
    }
    return 0;
}

unsigned bad_narrow_assign_wrap_ascending(unsigned d) {
    if (d < 256) {
        unsigned char n = 0;
        n = d;
        n += 1;
        return 1 + bad_narrow_assign_wrap_ascending(n);  // expected-warning {{has no bounded depth guard or safecpp::recursion_budget descent}}
    }
    return 0;
}

unsigned ok_narrow_bounded_ascending(unsigned d) {
    if (d < 255) {
        unsigned char n = d;
        n += 1;
        return 1 + ok_narrow_bounded_ascending(n);
    }
    return 0;
}

unsigned bad_narrow_short_wrap_ascending(unsigned d) {
    if (d < 65536) {
        unsigned short n = d;
        n += 1;
        return 1 + bad_narrow_short_wrap_ascending(n);  // expected-warning {{has no bounded depth guard or safecpp::recursion_budget descent}}
    }
    return 0;
}

unsigned ok_narrow_short_bounded_ascending(unsigned d) {
    if (d < 65535) {
        unsigned short n = d;
        n += 1;
        return 1 + ok_narrow_short_bounded_ascending(n);
    }
    return 0;
}

int bad_capture_init_unbounded() {
    auto fn = [x = bad_capture_init_unbounded()] { return x; };  // expected-warning {{recursive call to 'bad_capture_init_unbounded' has no bounded depth guard or safecpp::recursion_budget descent}}
    return fn();
}

int ok_capture_init_bounded(int d) {
    if (d <= 0) return 0;
    auto fn = [x = ok_capture_init_bounded(d - 1)] { return x; };
    return fn();
}

int bad_capture_init_recursive_large_frame(int d) {
    char buf[4096]{};  // expected-warning {{local variable 'buf' (4096 bytes) in recursive function 'bad_capture_init_recursive_large_frame' exceeds recursive stack frame limit (2048 bytes)}}
    if (d <= 0) return buf[0];
    auto fn = [x = bad_capture_init_recursive_large_frame(d - 1)] { return x; };
    return fn() + buf[0];
}

// === Regression tests for round-2 Codex P2 review findings ===

int bad_cmp_signed_vs_unsigned_shr(int d) {
    if (d > 0u) return 1 + bad_cmp_signed_vs_unsigned_shr(d >> 1);  // expected-warning {{shrinks depth parameter 'd' without proving 'd >= 1' on all CFG paths}}
    return 0;
}

int bad_cmp_signed_vs_unsigned_asc(int d) {
    if (d < 10u) return 1 + bad_cmp_signed_vs_unsigned_asc(d + 1);  // expected-warning {{increases depth parameter 'd' without a constant upper bound guard}}
    return 0;
}

int ok_cmp_same_signed_widening(int d) {
    if (d > 0L) return 1 + ok_cmp_same_signed_widening(d >> 1);
    return 0;
}

int bad_budget_ref_alias_before_descend(safecpp::recursion_budget<16> b) {
    safecpp::recursion_budget<16> next;
    auto& alias = next;
    if (!b.try_descend(&next)) return 0;
    alias = safecpp::recursion_budget<16>::root();
    return 1 + bad_budget_ref_alias_before_descend(next);  // expected-warning {{invalidated by an earlier mutable alias or pointer escape}}
}

int bad_int_ptr_before_guard(int d) {
    int* p = &d;
    if (d > 0) {
        *p = 100;
        return 1 + bad_int_ptr_before_guard(d - 1);  // expected-warning {{has no bounded depth guard or safecpp::recursion_budget descent}}
    }
    return 0;
}

int bad_budget_ptr_before_descend(safecpp::recursion_budget<16> b) {
    safecpp::recursion_budget<16> next;
    safecpp::recursion_budget<16>* p = &next;
    if (!b.try_descend(&next)) return 0;
    *p = safecpp::recursion_budget<16>::root();
    return 1 + bad_budget_ptr_before_descend(next);  // expected-warning {{invalidated by an earlier mutable alias or pointer escape}}
}

struct RecDtor {
    ~RecDtor();
};
int bad_dtor_rec() {
    RecDtor s;  // expected-warning {{mutually recursive call to '~RecDtor' participates in an unbounded cycle with 'bad_dtor_rec' (via implicit destructor '~RecDtor' has no bounded depth guard)}}
    return 0;
}
RecDtor::~RecDtor() {
    bad_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_dtor_rec' participates in an unbounded cycle with '~RecDtor'}}
}

struct TempRecDtor {
    ~TempRecDtor();
};
int bad_temp_dtor_rec() {
    (void)TempRecDtor{};  // expected-warning {{mutually recursive call to '~TempRecDtor' participates in an unbounded cycle with 'bad_temp_dtor_rec' (via implicit destructor '~TempRecDtor' has no bounded depth guard)}}
    return 0;
}
TempRecDtor::~TempRecDtor() {
    bad_temp_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_temp_dtor_rec' participates in an unbounded cycle with '~TempRecDtor'}}
}

struct RecDtorLarge {
    ~RecDtorLarge();
};
int bad_dtor_rec_large_frame() {
    char buf[4096]{};  // expected-warning {{local variable 'buf' (4096 bytes) in recursive function 'bad_dtor_rec_large_frame' exceeds recursive stack frame limit (2048 bytes)}}
    RecDtorLarge s;  // expected-warning {{mutually recursive call to '~RecDtorLarge' participates in an unbounded cycle with 'bad_dtor_rec_large_frame'}}
    return buf[0];
}
RecDtorLarge::~RecDtorLarge() {
    bad_dtor_rec_large_frame();  // expected-warning {{mutually recursive call to 'bad_dtor_rec_large_frame' participates in an unbounded cycle with '~RecDtorLarge'}}
}

struct RecDtorInner {
    ~RecDtorInner();
};
struct RecDtorWrapper {
    RecDtorInner inner;
};
int bad_wrapper_dtor_rec() {
    RecDtorWrapper w;  // expected-warning {{mutually recursive call to '~RecDtorInner' participates in an unbounded cycle with 'bad_wrapper_dtor_rec'}}
    return 0;
}
RecDtorInner::~RecDtorInner() {
    bad_wrapper_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_wrapper_dtor_rec' participates in an unbounded cycle with '~RecDtorInner'}}
}

struct CleanDtor {
    ~CleanDtor() {}
};
int ok_nonrec_dtor() {
    CleanDtor c;
    (void)c;
    return 0;
}

// === Regression tests for round-3 Codex P2 review findings ===

unsigned char bad_postfix_narrow_wrap(unsigned char d) {
    if (d <= 200) {
        unsigned n = d;
        n += 128;
        return 1 + bad_postfix_narrow_wrap(n++);  // expected-warning {{implicit narrowing/sign conversion of depth expression}}
    }
    return 0;
}

unsigned char ok_postfix_bounded_narrow(unsigned char d) {
    if (d <= 100) {
        unsigned n = d;
        n += 100;
        return 1 + ok_postfix_bounded_narrow(n++);
    }
    return 0;
}

struct ImplicitBaseRec {
    ImplicitBaseRec();
};
struct ImplicitDerivedRec : ImplicitBaseRec {
    ImplicitDerivedRec() {}  // expected-warning {{mutually recursive call to 'ImplicitBaseRec' participates in an unbounded cycle with 'ImplicitDerivedRec'}}
};
int bad_implicit_base_init_rec() {
    ImplicitDerivedRec d;  // expected-warning {{mutually recursive call to 'ImplicitDerivedRec' participates in an unbounded cycle with 'bad_implicit_base_init_rec'}}
    (void)d;
    return 0;
}
ImplicitBaseRec::ImplicitBaseRec() {
    bad_implicit_base_init_rec();  // expected-warning {{mutually recursive call to 'bad_implicit_base_init_rec' participates in an unbounded cycle with 'ImplicitBaseRec'}}
}

struct CleanImplicitBase {
    CleanImplicitBase() {}
};
struct CleanImplicitDerived : CleanImplicitBase {
    CleanImplicitDerived() {}
};
int ok_nonrec_implicit_base() {
    CleanImplicitDerived d;
    (void)d;
    return 0;
}

struct DeadDtorRec {
    ~DeadDtorRec();
};
int ok_unreachable_dtor_rec() {
    return 0;
    DeadDtorRec s;
}
int ok_unreachable_temp_dtor_rec() {
    return 0;
    (void)DeadDtorRec{};
}
DeadDtorRec::~DeadDtorRec() {
    ok_unreachable_dtor_rec();
    ok_unreachable_temp_dtor_rec();
}

// === Regression tests for round-4 Codex P2 review findings ===

struct DefaultedBaseRec {
    DefaultedBaseRec();
};
struct DefaultedDerivedRec : DefaultedBaseRec {
    DefaultedDerivedRec() = default;
};
int bad_defaulted_ctor_rec() {
    DefaultedDerivedRec d;  // expected-warning {{mutually recursive call to 'DefaultedBaseRec' participates in an unbounded cycle with 'bad_defaulted_ctor_rec' (via defaulted constructor 'DefaultedBaseRec' has no bounded depth guard)}}
    (void)d;
    return 0;
}
DefaultedBaseRec::DefaultedBaseRec() {
    bad_defaulted_ctor_rec();  // expected-warning {{mutually recursive call to 'bad_defaulted_ctor_rec' participates in an unbounded cycle with 'DefaultedBaseRec'}}
}

struct ImplicitWrapperBase {
    ImplicitWrapperBase();
};
struct ImplicitWrapperRec {
    ImplicitWrapperBase m;
};
int bad_implicit_wrapper_ctor_rec() {
    ImplicitWrapperRec w;  // expected-warning {{mutually recursive call to 'ImplicitWrapperBase' participates in an unbounded cycle with 'bad_implicit_wrapper_ctor_rec' (via defaulted constructor 'ImplicitWrapperBase' has no bounded depth guard)}}
    (void)w;
    return 0;
}
ImplicitWrapperBase::ImplicitWrapperBase() {
    bad_implicit_wrapper_ctor_rec();  // expected-warning {{mutually recursive call to 'bad_implicit_wrapper_ctor_rec' participates in an unbounded cycle with 'ImplicitWrapperBase'}}
}

struct CleanDefaultedDerived : CleanImplicitBase {
    CleanDefaultedDerived() = default;
};
int ok_nonrec_defaulted_ctor() {
    CleanDefaultedDerived d;
    (void)d;
    return 0;
}

int ok_unreachable_self_call_frame() {
    char a[3000]{};
    if (false) return ok_unreachable_self_call_frame();
    return static_cast<int>(sizeof(a));
}

SAFECPP_ALLOW_LARGE_STACK_FRAME
int ok_unreachable_self_call_allow_large() {
    char a[20000]{};
    if (false) return ok_unreachable_self_call_allow_large();
    return static_cast<int>(sizeof(a));
}

// === Regression tests for round-5 Codex P2 review findings ===

unsigned bad_const_ptr_assign_const_cast(unsigned d) {
    if (!d) return 0;
    const unsigned* p = nullptr;
    p = &d;
    *const_cast<unsigned*>(p) = 2;
    return 1 + bad_const_ptr_assign_const_cast(d - 1);  // expected-warning {{has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_const_ptr_assign_read(unsigned d) {
    if (!d) return 0;
    const unsigned* p = nullptr;
    p = &d;
    (void)*p;
    return 1 + ok_const_ptr_assign_read(d - 1);
}

struct DeleteRec {
    ~DeleteRec();
};
void bad_delete_dtor_rec() {
    delete new DeleteRec;  // expected-warning {{mutually recursive call to '~DeleteRec' participates in an unbounded cycle with 'bad_delete_dtor_rec' (via implicit destructor '~DeleteRec' has no bounded depth guard)}}
}
DeleteRec::~DeleteRec() {
    bad_delete_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_delete_dtor_rec' participates in an unbounded cycle with '~DeleteRec'}}
}

struct DeleteArrayRec {
    ~DeleteArrayRec();
};
void bad_delete_array_dtor_rec() {
    delete[] new DeleteArrayRec[2];  // expected-warning {{mutually recursive call to '~DeleteArrayRec' participates in an unbounded cycle with 'bad_delete_array_dtor_rec' (via implicit destructor '~DeleteArrayRec' has no bounded depth guard)}}
}
DeleteArrayRec::~DeleteArrayRec() {
    bad_delete_array_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_delete_array_dtor_rec' participates in an unbounded cycle with '~DeleteArrayRec'}}
}

struct DeadDeleteRec {
    ~DeadDeleteRec();
};
void ok_unreachable_delete_dtor_rec() {
    return;
    delete new DeadDeleteRec;
}
DeadDeleteRec::~DeadDeleteRec() {
    ok_unreachable_delete_dtor_rec();
}

// === Regression tests for round-6 Codex P2 review findings ===

#if __cplusplus >= 201703L
int bad_if_constexpr_init_rec() {
    if constexpr (int n = bad_if_constexpr_init_rec(); true)  // expected-warning {{recursive call to 'bad_if_constexpr_init_rec' has no bounded depth guard or safecpp::recursion_budget descent}}
        return n;
}
#endif

int bad_default_arg_rec();
void helper_default_arg(int = bad_default_arg_rec()) {}
int bad_default_arg_rec() {
    helper_default_arg();  // expected-warning {{recursive call to 'bad_default_arg_rec' via default argument calling 'bad_default_arg_rec' has no bounded depth guard}}
    return 0;
}

int ok_unreachable_default_arg_rec();
void helper_dead_default_arg(int = ok_unreachable_default_arg_rec()) {}
int ok_unreachable_default_arg_rec() {
    if (false) helper_dead_default_arg();
    return 0;
}

int bad_nested_default_arg_rec();
void helper_inner_default_arg(int = bad_nested_default_arg_rec()) {}
void helper_outer_default_arg(int = (helper_inner_default_arg(), 0)) {}
int bad_nested_default_arg_rec() {
    helper_outer_default_arg();  // expected-warning {{recursive call to 'bad_nested_default_arg_rec' via default argument calling 'bad_nested_default_arg_rec' has no bounded depth guard}}
    return 0;
}

unsigned bad_const_ptr_join_const_cast(unsigned d, bool c) {
    if (!d) return 0;
    unsigned other = 0;
    const unsigned* p = nullptr;
    if (c)
        p = &d;
    else
        p = &other;
    *const_cast<unsigned*>(p) = 2;
    return 1 + bad_const_ptr_join_const_cast(d - 1, c);  // expected-warning {{has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_split_scc_entry_b();
unsigned ok_split_scc_a(unsigned d) {
    if (false) return ok_split_scc_entry_b();
    if (!d) return 0;
    return 1 + ok_split_scc_a(d - 1);
}
unsigned ok_split_scc_entry_b() {
    return ok_split_scc_a(10);
}

// === Regression tests for round-7 Codex P2 review findings ===

unsigned bad_transitive_const_ref_const_cast(unsigned d) {
    if (!d) return 0;
    const unsigned& a = d;
    const unsigned& b = a;
    const_cast<unsigned&>(b) = 2;
    return 1 + bad_transitive_const_ref_const_cast(d - 1);  // expected-warning {{has no bounded depth guard or safecpp::recursion_budget descent}}
}

int bad_aggregate_default_init_rec();
struct AggDefaultInitRec {
    int n = bad_aggregate_default_init_rec();
};
int bad_aggregate_default_init_rec() {
    AggDefaultInitRec s{};  // expected-warning {{recursive call to 'bad_aggregate_default_init_rec' via default argument calling 'bad_aggregate_default_init_rec' has no bounded depth guard}}
    return s.n;
}

int ok_unreachable_aggregate_default_init_rec();
struct DeadAggDefaultInit {
    int n = ok_unreachable_aggregate_default_init_rec();
};
int ok_unreachable_aggregate_default_init_rec() {
    if (false) {
        DeadAggDefaultInit s{};
        return s.n;
    }
    return 0;
}

int bad_defaulted_copy_assign_rec();
struct CopyAssignMemberRec {
    CopyAssignMemberRec& operator=(const CopyAssignMemberRec&) {
        bad_defaulted_copy_assign_rec();  // expected-warning {{mutually recursive call to 'bad_defaulted_copy_assign_rec' participates in an unbounded cycle with 'operator='}}
        return *this;
    }
};
struct CopyAssignWrapRec {
    CopyAssignMemberRec m;
};
int bad_defaulted_copy_assign_rec() {
    CopyAssignWrapRec a, b;
    a = b;  // expected-warning {{mutually recursive call to 'operator=' participates in an unbounded cycle with 'bad_defaulted_copy_assign_rec' (via defaulted assignment operator 'operator=' has no bounded depth guard)}}
    (void)a;
    return 0;
}

int bad_defaulted_move_assign_rec();
struct MoveAssignMemberRec {
    MoveAssignMemberRec& operator=(MoveAssignMemberRec&&) {
        bad_defaulted_move_assign_rec();  // expected-warning {{mutually recursive call to 'bad_defaulted_move_assign_rec' participates in an unbounded cycle with 'operator='}}
        return *this;
    }
};
struct MoveAssignWrapRec {
    MoveAssignMemberRec m;
};
int bad_defaulted_move_assign_rec() {
    MoveAssignWrapRec a, b;
    a = static_cast<MoveAssignWrapRec&&>(b);  // expected-warning {{mutually recursive call to 'operator=' participates in an unbounded cycle with 'bad_defaulted_move_assign_rec' (via defaulted assignment operator 'operator=' has no bounded depth guard)}}
    (void)a;
    return 0;
}

int ok_unreachable_defaulted_assign_rec();
struct DeadAssignMemberRec {
    DeadAssignMemberRec& operator=(const DeadAssignMemberRec&) {
        ok_unreachable_defaulted_assign_rec();
        return *this;
    }
};
struct DeadAssignWrapRec {
    DeadAssignMemberRec m;
};
int ok_unreachable_defaulted_assign_rec() {
    DeadAssignWrapRec a, b;
    if (false) a = b;
    (void)a;
    return 0;
}

int ok_out_of_line_user_assign_not_expanded();
struct OutOfLineAssignMember {
    OutOfLineAssignMember& operator=(const OutOfLineAssignMember&) {
        ok_out_of_line_user_assign_not_expanded();
        return *this;
    }
};
struct OutOfLineAssignWrap {
    OutOfLineAssignMember m;
    OutOfLineAssignWrap& operator=(const OutOfLineAssignWrap&);
};
int ok_out_of_line_user_assign_not_expanded() {
    OutOfLineAssignWrap a, b;
    a = b;
    (void)a;
    return 0;
}

int bad_array_filler_default_init_rec();
struct ArrayFillerAgg {
    int n = bad_array_filler_default_init_rec();
};
int bad_array_filler_default_init_rec() {
    ArrayFillerAgg arr[2] = {ArrayFillerAgg{1}};  // expected-warning {{recursive call to 'bad_array_filler_default_init_rec' via default argument calling 'bad_array_filler_default_init_rec' has no bounded depth guard}}
    return arr[1].n;
}

int bad_budget_member_assign_reset(safecpp::recursion_budget<16> b) {
    b.operator=(safecpp::recursion_budget<16>::root());
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_budget_member_assign_reset(next);  // expected-warning {{recursive call to 'bad_budget_member_assign_reset' uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

int bad_budget_ptr_member_assign_reset(safecpp::recursion_budget<16> b) {
    (&b)->operator=(safecpp::recursion_budget<16>::root());
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_budget_ptr_member_assign_reset(next);  // expected-warning {{recursive call to 'bad_budget_ptr_member_assign_reset' uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

int ok_budget_member_assign_copy(safecpp::recursion_budget<16> b) {
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    safecpp::recursion_budget<16> copy;
    copy.operator=(next);
    return 1 + ok_budget_member_assign_copy(copy);
}

int ok_budget_member_assign_self(safecpp::recursion_budget<16> b) {
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    b.operator=(next);
    return 1 + ok_budget_member_assign_self(b);
}

unsigned bad_const_ptr_ref_escape_const_cast(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    const unsigned*& a = p;
    *const_cast<unsigned*>(p) = 2;
    (void)a;
    return 1 + bad_const_ptr_ref_escape_const_cast(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_ref_escape_const_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

void mutate_via_const_ptr_ref(const unsigned*& p) {
    *const_cast<unsigned*>(p) = 2;
}

unsigned bad_const_ptr_ref_escape_hidden_cast(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    mutate_via_const_ptr_ref(p);
    return 1 + bad_const_ptr_ref_escape_hidden_cast(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_ref_escape_hidden_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_const_ptr_ref_escape_then_assign(unsigned d) {
    if (!d) return 0;
    const unsigned* p = nullptr;
    const unsigned*& a = p;
    p = &d;
    *const_cast<unsigned*>(a) = 2;
    return 1 + bad_const_ptr_ref_escape_then_assign(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_ref_escape_then_assign' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_const_ptr_addr_escape_const_cast(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    const unsigned** pp = &p;
    *const_cast<unsigned*>(p) = 2;
    (void)pp;
    return 1 + bad_const_ptr_addr_escape_const_cast(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_addr_escape_const_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_const_ptr_rebind_then_cast_other(unsigned d, unsigned other) {
    if (!d) return 0;
    const unsigned* p = &d;
    (void)*p;
    p = &other;
    *const_cast<unsigned*>(p) = 2;
    return 1 + ok_const_ptr_rebind_then_cast_other(d - 1, other);
}

unsigned bad_indirect_fn_ptr_mut_ref(unsigned d, void (*reset)(unsigned&)) {
    if (!d) return 0;
    reset(d);
    return 1 + bad_indirect_fn_ptr_mut_ref(d - 1, reset);  // expected-warning {{recursive call to 'bad_indirect_fn_ptr_mut_ref' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_indirect_fn_ref_mut_ref(unsigned d, void (&reset)(unsigned&)) {
    if (!d) return 0;
    reset(d);
    return 1 + bad_indirect_fn_ref_mut_ref(d - 1, reset);  // expected-warning {{recursive call to 'bad_indirect_fn_ref_mut_ref' has no bounded depth guard or safecpp::recursion_budget descent}}
}

struct IndirectMemHelper {};
unsigned bad_indirect_pmf_mut_ref(unsigned d,
                                  IndirectMemHelper& h,
                                  void (IndirectMemHelper::*pmf)(unsigned&)) {
    if (!d) return 0;
    (h.*pmf)(d);
    return 1 + bad_indirect_pmf_mut_ref(d - 1, h, pmf);  // expected-warning {{recursive call to 'bad_indirect_pmf_mut_ref' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_indirect_fn_ptr_const_ref(unsigned d, void (*observe)(const unsigned&)) {
    if (!d) return 0;
    observe(d);
    return 1 + ok_indirect_fn_ptr_const_ref(d - 1, observe);  // expected-warning {{recursive call to 'ok_indirect_fn_ptr_const_ref' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_indirect_fn_ptr_by_val(unsigned d, void (*observe)(unsigned)) {
    if (!d) return 0;
    observe(d);
    return 1 + ok_indirect_fn_ptr_by_val(d - 1, observe);
}

int bad_budget_ptr_copy_const_cast(const safecpp::recursion_budget<16>* b) {
    const safecpp::recursion_budget<16>* p = b;
    *const_cast<safecpp::recursion_budget<16>*>(p) = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b->try_descend(&next)) return 0;
    return 1 + bad_budget_ptr_copy_const_cast(&next);  // expected-warning {{recursive call to 'bad_budget_ptr_copy_const_cast' uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape}}
}

int bad_budget_ptr_assign_copy_const_cast(const safecpp::recursion_budget<16>* b) {
    const safecpp::recursion_budget<16>* p = nullptr;
    p = b;
    *const_cast<safecpp::recursion_budget<16>*>(p) = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b->try_descend(&next)) return 0;
    return 1 + bad_budget_ptr_assign_copy_const_cast(&next);  // expected-warning {{recursive call to 'bad_budget_ptr_assign_copy_const_cast' uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape}}
}

int bad_budget_ptr_copy_const_cast_reverse(const safecpp::recursion_budget<16>* b) {
    const safecpp::recursion_budget<16>* p = b;
    *const_cast<safecpp::recursion_budget<16>*>(b) = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!p->try_descend(&next)) return 0;
    return 1 + bad_budget_ptr_copy_const_cast_reverse(&next);  // expected-warning {{recursive call to 'bad_budget_ptr_copy_const_cast_reverse' uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape}}
}

int bad_budget_ptr_sibling_const_cast(const safecpp::recursion_budget<16>* b) {
    const safecpp::recursion_budget<16>* p = b;
    const safecpp::recursion_budget<16>* q = b;
    *const_cast<safecpp::recursion_budget<16>*>(p) = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!q->try_descend(&next)) return 0;
    return 1 + bad_budget_ptr_sibling_const_cast(&next);  // expected-warning {{recursive call to 'bad_budget_ptr_sibling_const_cast' uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape}}
}

int ok_budget_ptr_copy_read_only(const safecpp::recursion_budget<16>* b) {
    const safecpp::recursion_budget<16>* p = b;
    safecpp::recursion_budget<16> next;
    if (!p->try_descend(&next)) return 0;
    return 1 + ok_budget_ptr_copy_read_only(&next);
}

unsigned ok_may_join_cast_other_rebind_d(unsigned d, unsigned other, bool c) {
    if (!d) return 0;
    const unsigned* p = nullptr;
    if (c) {
        p = &d;
    } else {
        p = &other;
    }
    *const_cast<unsigned*>(&other) = 2;
    p = &d;
    (void)*p;
    return 1 + ok_may_join_cast_other_rebind_d(d - 1, other, c);
}

unsigned bad_may_join_cast_other_then_cast_p(unsigned d, unsigned other, bool c) {
    if (!d) return 0;
    const unsigned* p = nullptr;
    if (c) {
        p = &d;
    } else {
        p = &other;
    }
    *const_cast<unsigned*>(&other) = 2;
    *const_cast<unsigned*>(p) = 2;
    return 1 + bad_may_join_cast_other_then_cast_p(d - 1, other, c);  // expected-warning {{recursive call to 'bad_may_join_cast_other_then_cast_p' has no bounded depth guard or safecpp::recursion_budget descent}}
}

int bad_rebind_const_budget_ptr_to_root(const safecpp::recursion_budget<16>* b) {
    safecpp::recursion_budget<16> root = safecpp::recursion_budget<16>::root();
    b = &root;
    safecpp::recursion_budget<16> next;
    if (!b->try_descend(&next)) return 0;
    return 1 + bad_rebind_const_budget_ptr_to_root(&next);  // expected-warning {{recursive call to 'bad_rebind_const_budget_ptr_to_root' uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape}}
}

const safecpp::recursion_budget<16>* external_budget_ptr();
int bad_rebind_const_budget_ptr_to_unknown(const safecpp::recursion_budget<16>* b) {
    b = external_budget_ptr();
    safecpp::recursion_budget<16> next;
    if (!b->try_descend(&next)) return 0;
    return 1 + bad_rebind_const_budget_ptr_to_unknown(&next);  // expected-warning {{recursive call to 'bad_rebind_const_budget_ptr_to_unknown' uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape}}
}

int ok_rebind_const_budget_ptr_to_descended(const safecpp::recursion_budget<16>* b) {
    const safecpp::recursion_budget<16>* p = nullptr;
    safecpp::recursion_budget<16> next;
    if (!b->try_descend(&next)) return 0;
    p = &next;
    return 1 + ok_rebind_const_budget_ptr_to_descended(p);
}

int ok_out_of_line_user_ctor_not_expanded();
struct OutOfLineCtorMember {
    OutOfLineCtorMember() { ok_out_of_line_user_ctor_not_expanded(); }
    explicit OutOfLineCtorMember(int) {}
};
struct OutOfLineExternalCtor {
    OutOfLineCtorMember m;
    OutOfLineExternalCtor();
};
int ok_out_of_line_user_ctor_not_expanded() {
    OutOfLineExternalCtor e;
    (void)e;
    return 0;
}

int ok_out_of_line_nested_user_ctor_not_expanded();
struct NestedOutOfLineCtorMember {
    NestedOutOfLineCtorMember() { ok_out_of_line_nested_user_ctor_not_expanded(); }
    explicit NestedOutOfLineCtorMember(int) {}
};
struct NestedOutOfLineExternalCtor {
    NestedOutOfLineCtorMember m;
    NestedOutOfLineExternalCtor();
};
struct NestedDefaultedOuter {
    NestedOutOfLineExternalCtor inner;
    NestedDefaultedOuter() = default;
};
int ok_out_of_line_nested_user_ctor_not_expanded() {
    NestedDefaultedOuter o;
    (void)o;
    return 0;
}

unsigned bad_cond_ref_alias_escape(unsigned d, bool c) {
    if (!d) return 0;
    unsigned other = 0;
    unsigned& a = c ? d : other;
    a = 2;
    return 1 + bad_cond_ref_alias_escape(d - 1, c);  // expected-warning {{recursive call to 'bad_cond_ref_alias_escape' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_cond_assign_escape(unsigned d, bool c) {
    if (!d) return 0;
    unsigned other = 0;
    (c ? d : other) = 2;
    return 1 + bad_cond_assign_escape(d - 1, c);  // expected-warning {{recursive call to 'bad_cond_assign_escape' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_comma_ref_alias_escape(unsigned d) {
    if (!d) return 0;
    unsigned other = 0;
    unsigned& a = (other = 1, d);
    a = 2;
    return 1 + bad_comma_ref_alias_escape(d - 1);  // expected-warning {{recursive call to 'bad_comma_ref_alias_escape' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_cond_const_ref_const_cast(unsigned d, bool c) {
    if (!d) return 0;
    unsigned other = 0;
    const unsigned& r = c ? d : other;
    const_cast<unsigned&>(r) = 2;
    return 1 + bad_cond_const_ref_const_cast(d - 1, c);  // expected-warning {{recursive call to 'bad_cond_const_ref_const_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

int bad_cond_budget_ref_reset(safecpp::recursion_budget<16> b, bool c) {
    safecpp::recursion_budget<16> other;
    safecpp::recursion_budget<16>& a = c ? b : other;
    a = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_cond_budget_ref_reset(next, c);  // expected-warning {{recursive call to 'bad_cond_budget_ref_reset' uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

unsigned ok_cond_const_ref_read_only(unsigned d, bool c) {
    if (!d) return 0;
    unsigned other = 0;
    const unsigned& r = c ? d : other;
    (void)r;
    return 1 + ok_cond_const_ref_read_only(d - 1, c);
}

int bad_default_ctor_member_init_rec();
struct DefaultCtorMemberInitRec {
    int n = bad_default_ctor_member_init_rec();
};
int bad_default_ctor_member_init_rec() {
    DefaultCtorMemberInitRec s;  // expected-warning {{recursive call to 'bad_default_ctor_member_init_rec' via defaulted constructor 'bad_default_ctor_member_init_rec' has no bounded depth guard}}
    return s.n;
}

int bad_explicit_default_ctor_member_init_rec();
struct ExplicitDefaultCtorMemberInitRec {
    int n = bad_explicit_default_ctor_member_init_rec();
    ExplicitDefaultCtorMemberInitRec() = default;
};
int bad_explicit_default_ctor_member_init_rec() {
    ExplicitDefaultCtorMemberInitRec s;  // expected-warning {{recursive call to 'bad_explicit_default_ctor_member_init_rec' via defaulted constructor 'bad_explicit_default_ctor_member_init_rec' has no bounded depth guard}}
    return s.n;
}

int ok_unreachable_default_ctor_member_init_rec();
struct DeadDefaultCtorMemberInit {
    int n = ok_unreachable_default_ctor_member_init_rec();
};
int ok_unreachable_default_ctor_member_init_rec() {
    if (false) {
        DeadDefaultCtorMemberInit s;
        (void)s;
    }
    return 0;
}

unsigned bad_static_cast_ref_alias(unsigned d) {
    if (!d) return 0;
    unsigned& a = static_cast<unsigned&>(d);
    a = 2;
    return 1 + bad_static_cast_ref_alias(d - 1);  // expected-warning {{recursive call to 'bad_static_cast_ref_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_reinterpret_cast_ref_alias(unsigned d) {
    if (!d) return 0;
    unsigned& a = reinterpret_cast<unsigned&>(d);
    a = 2;
    return 1 + bad_reinterpret_cast_ref_alias(d - 1);  // expected-warning {{recursive call to 'bad_reinterpret_cast_ref_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_cstyle_cast_ref_alias(unsigned d) {
    if (!d) return 0;
    unsigned& a = (unsigned&)d;
    a = 2;
    return 1 + bad_cstyle_cast_ref_alias(d - 1);  // expected-warning {{recursive call to 'bad_cstyle_cast_ref_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_static_cast_ptr_alias(unsigned d) {
    if (!d) return 0;
    unsigned* p = static_cast<unsigned*>(&d);
    *p = 2;
    return 1 + bad_static_cast_ptr_alias(d - 1);  // expected-warning {{recursive call to 'bad_static_cast_ptr_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_static_cast_const_ref_then_const_cast(unsigned d) {
    if (!d) return 0;
    const unsigned& r = static_cast<const unsigned&>(d);
    const_cast<unsigned&>(r) = 2;
    return 1 + bad_static_cast_const_ref_then_const_cast(d - 1);  // expected-warning {{recursive call to 'bad_static_cast_const_ref_then_const_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_static_cast_value_copy(unsigned d) {
    if (!d) return 0;
    unsigned x = static_cast<unsigned>(d);
    x = 2;
    (void)x;
    return 1 + ok_static_cast_value_copy(d - 1);
}

int ok_default_ctor_member_init_unreachable_ternary();
struct UnreachableTernaryInit {
    int n = false ? ok_default_ctor_member_init_unreachable_ternary() : 0;
};
int ok_default_ctor_member_init_unreachable_ternary() {
    UnreachableTernaryInit s;
    return s.n;
}

int ok_default_ctor_member_init_unreachable_land();
struct UnreachableLandInit {
    int n = false && ok_default_ctor_member_init_unreachable_land();
};
int ok_default_ctor_member_init_unreachable_land() {
    UnreachableLandInit s;
    return s.n;
}

int ok_default_ctor_member_init_unreachable_lor();
struct UnreachableLorInit {
    int n = true || ok_default_ctor_member_init_unreachable_lor();
};
int ok_default_ctor_member_init_unreachable_lor() {
    UnreachableLorInit s;
    return s.n;
}

int ok_agg_default_init_unreachable_ternary();
struct UnreachableAggTernaryInit {
    int n = false ? ok_agg_default_init_unreachable_ternary() : 0;
};
int ok_agg_default_init_unreachable_ternary() {
    UnreachableAggTernaryInit s{};
    return s.n;
}

int bad_default_ctor_member_init_reachable_ternary();
struct ReachableTernaryInit {
    int n = true ? bad_default_ctor_member_init_reachable_ternary() : 0;
};
int bad_default_ctor_member_init_reachable_ternary() {
    ReachableTernaryInit s;  // expected-warning {{recursive call to 'bad_default_ctor_member_init_reachable_ternary' via defaulted constructor 'bad_default_ctor_member_init_reachable_ternary' has no bounded depth guard}}
    return s.n;
}

extern bool g_stack_safety_runtime_cond;
int bad_default_ctor_member_init_runtime_ternary();
struct RuntimeTernaryInit {
    int n = g_stack_safety_runtime_cond ? bad_default_ctor_member_init_runtime_ternary() : 0;
};
int bad_default_ctor_member_init_runtime_ternary() {
    RuntimeTernaryInit s;  // expected-warning {{recursive call to 'bad_default_ctor_member_init_runtime_ternary' via defaulted constructor 'bad_default_ctor_member_init_runtime_ternary' has no bounded depth guard}}
    return s.n;
}

int bad_default_ctor_member_init_cond_side_effect();
struct CondSideEffectTernaryInit {
    int n = (bad_default_ctor_member_init_cond_side_effect(), false) ? 1 : 0;
};
int bad_default_ctor_member_init_cond_side_effect() {
    CondSideEffectTernaryInit s;  // expected-warning {{recursive call to 'bad_default_ctor_member_init_cond_side_effect' via defaulted constructor 'bad_default_ctor_member_init_cond_side_effect' has no bounded depth guard}}
    return s.n;
}

void bad_inherited_ctor_member_init_rec();
struct InheritedCtorMember {
    InheritedCtorMember() { bad_inherited_ctor_member_init_rec(); }  // expected-warning {{mutually recursive call to 'bad_inherited_ctor_member_init_rec' participates in an unbounded cycle with 'InheritedCtorMember' (has no bounded depth guard or safecpp::recursion_budget descent)}}
};
struct InheritedCtorBase {
    explicit InheritedCtorBase(int) {}
};
struct InheritedCtorDerived : InheritedCtorBase {
    using InheritedCtorBase::InheritedCtorBase;
    InheritedCtorMember member;
};
void bad_inherited_ctor_member_init_rec() {
    InheritedCtorDerived value(0);  // expected-warning {{mutually recursive call to 'InheritedCtorMember' participates in an unbounded cycle with 'bad_inherited_ctor_member_init_rec' (via defaulted constructor 'InheritedCtorMember' has no bounded depth guard)}}
    (void)value;
}

struct InheritedCtorControlMember {
    InheritedCtorControlMember() {}
};
struct InheritedCtorMemberControlBase {
    explicit InheritedCtorMemberControlBase(int) {}
};
struct InheritedCtorMemberControlDerived : InheritedCtorMemberControlBase {
    using InheritedCtorMemberControlBase::InheritedCtorMemberControlBase;
    InheritedCtorControlMember member;
};
void ok_inherited_ctor_member_init_control() {
    InheritedCtorMemberControlDerived value(0);
    (void)value;
}

unsigned bad_const_ptr_compound_add_zero_cast(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    p += 0;
    *const_cast<unsigned*>(p) = 2;
    return 1 + bad_const_ptr_compound_add_zero_cast(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_compound_add_zero_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_const_ptr_inc_dec_cast(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    ++p;
    --p;
    *const_cast<unsigned*>(p) = 2;
    return 1 + bad_const_ptr_inc_dec_cast(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_inc_dec_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_const_ptr_add_expr_cast(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d + 0;
    *const_cast<unsigned*>(p) = 2;
    return 1 + bad_const_ptr_add_expr_cast(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_add_expr_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_const_ptr_compound_add_read_only(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    p += 0;
    (void)*p;
    return 1 + ok_const_ptr_compound_add_read_only(d - 1);
}

int bad_delete_operator_delete_rec();
struct OpDeleteRec {
    static void operator delete(void*) noexcept {
        bad_delete_operator_delete_rec();  // expected-warning {{mutually recursive call to 'bad_delete_operator_delete_rec' participates in an unbounded cycle with 'operator delete'}}
    }
};
int bad_delete_operator_delete_rec() {
    delete new OpDeleteRec;  // expected-warning {{mutually recursive call to 'operator delete' participates in an unbounded cycle with 'bad_delete_operator_delete_rec' (via allocation/deallocation operator 'operator delete' has no bounded depth guard)}}
    return 0;
}

int bad_delete_array_operator_delete_rec();
struct OpDeleteArrayRec {
    static void operator delete[](void*) noexcept {
        bad_delete_array_operator_delete_rec();  // expected-warning {{mutually recursive call to 'bad_delete_array_operator_delete_rec' participates in an unbounded cycle with 'operator delete[]'}}
    }
};
int bad_delete_array_operator_delete_rec() {
    delete[] new OpDeleteArrayRec[2];  // expected-warning {{mutually recursive call to 'operator delete[]' participates in an unbounded cycle with 'bad_delete_array_operator_delete_rec' (via allocation/deallocation operator 'operator delete[]' has no bounded depth guard)}}
    return 0;
}

int bad_new_operator_new_rec();
struct OpNewRec {
    static void* operator new(__SIZE_TYPE__) noexcept {
        bad_new_operator_new_rec();  // expected-warning {{mutually recursive call to 'bad_new_operator_new_rec' participates in an unbounded cycle with 'operator new'}}
        return nullptr;
    }
};
int bad_new_operator_new_rec() {
    OpNewRec* p = new OpNewRec;  // expected-warning {{mutually recursive call to 'operator new' participates in an unbounded cycle with 'bad_new_operator_new_rec' (via allocation/deallocation operator 'operator new' has no bounded depth guard)}}
    (void)p;
    return 0;
}

int ok_unreachable_delete_operator_delete_rec();
struct DeadOpDeleteRec {
    static void operator delete(void*) noexcept {
        ok_unreachable_delete_operator_delete_rec();
    }
};
int ok_unreachable_delete_operator_delete_rec() {
    if (false) {
        delete new DeadOpDeleteRec;
    }
    return 0;
}

struct CtorInitOpNewOwner;
struct CtorInitOpNewTarget {
    static void* operator new(__SIZE_TYPE__) noexcept;
};
struct CtorInitOpNewOwner {
    CtorInitOpNewTarget* p;
    CtorInitOpNewOwner() : p(new CtorInitOpNewTarget) {}  // expected-warning {{mutually recursive call to 'operator new' participates in an unbounded cycle with 'CtorInitOpNewOwner' (via allocation/deallocation operator 'operator new' has no bounded depth guard)}}
};
void* CtorInitOpNewTarget::operator new(__SIZE_TYPE__) noexcept {
    CtorInitOpNewOwner o;  // expected-warning {{mutually recursive call to 'CtorInitOpNewOwner' participates in an unbounded cycle with 'operator new'}}
    (void)o;
    return nullptr;
}

struct CtorInitOpDeleteOwner;
struct CtorInitOpDeleteTarget {
    static void operator delete(void*) noexcept;
};
struct CtorInitOpDeleteOwner {
    int x;
    CtorInitOpDeleteOwner() : x((delete new CtorInitOpDeleteTarget, 0)) {}  // expected-warning {{mutually recursive call to 'operator delete' participates in an unbounded cycle with 'CtorInitOpDeleteOwner' (via allocation/deallocation operator 'operator delete' has no bounded depth guard)}}
};
void CtorInitOpDeleteTarget::operator delete(void*) noexcept {
    CtorInitOpDeleteOwner o;  // expected-warning {{mutually recursive call to 'CtorInitOpDeleteOwner' participates in an unbounded cycle with 'operator delete'}}
    (void)o;
}

int bad_temp_wrapped_defaulted_dtor_rec();
struct TempWrapMemberRec {
    ~TempWrapMemberRec();
};
struct TempWrapDefaultDtor {
    TempWrapMemberRec m;
};
int bad_temp_wrapped_defaulted_dtor_rec() {
    (void)TempWrapDefaultDtor{};  // expected-warning {{mutually recursive call to '~TempWrapMemberRec' participates in an unbounded cycle with 'bad_temp_wrapped_defaulted_dtor_rec' (via implicit destructor '~TempWrapMemberRec' has no bounded depth guard)}}
    return 0;
}
TempWrapMemberRec::~TempWrapMemberRec() {
    bad_temp_wrapped_defaulted_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_temp_wrapped_defaulted_dtor_rec' participates in an unbounded cycle with '~TempWrapMemberRec'}}
}

int ok_unreachable_temp_wrapped_defaulted_dtor_rec();
struct DeadTempWrapMemberRec {
    ~DeadTempWrapMemberRec();
};
struct DeadTempWrapDefaultDtor {
    DeadTempWrapMemberRec m;
};
int ok_unreachable_temp_wrapped_defaulted_dtor_rec() {
    if (false) (void)DeadTempWrapDefaultDtor{};
    return 0;
}
DeadTempWrapMemberRec::~DeadTempWrapMemberRec() {
    ok_unreachable_temp_wrapped_defaulted_dtor_rec();
}

int bad_default_arg_temp_dtor_rec();
struct DefaultArgDtorRec {
    ~DefaultArgDtorRec();
};
void helper_default_arg_dtor(const DefaultArgDtorRec& = DefaultArgDtorRec{}) {}
int bad_default_arg_temp_dtor_rec() {
    helper_default_arg_dtor();  // expected-warning {{mutually recursive call to '~DefaultArgDtorRec' participates in an unbounded cycle with 'bad_default_arg_temp_dtor_rec' (via default argument calling '~DefaultArgDtorRec' has no bounded depth guard)}}
    return 0;
}
DefaultArgDtorRec::~DefaultArgDtorRec() {
    bad_default_arg_temp_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_default_arg_temp_dtor_rec' participates in an unbounded cycle with '~DefaultArgDtorRec'}}
}

int bad_default_arg_wrapped_defaulted_dtor_rec();
struct DefaultArgWrapMemberRec {
    ~DefaultArgWrapMemberRec();
};
struct DefaultArgWrapDtorRec {
    DefaultArgWrapMemberRec m;
};
void helper_default_arg_wrap_dtor(const DefaultArgWrapDtorRec& = DefaultArgWrapDtorRec{}) {}
int bad_default_arg_wrapped_defaulted_dtor_rec() {
    helper_default_arg_wrap_dtor();  // expected-warning {{mutually recursive call to '~DefaultArgWrapMemberRec' participates in an unbounded cycle with 'bad_default_arg_wrapped_defaulted_dtor_rec' (via default argument calling '~DefaultArgWrapMemberRec' has no bounded depth guard)}}
    return 0;
}
DefaultArgWrapMemberRec::~DefaultArgWrapMemberRec() {
    bad_default_arg_wrapped_defaulted_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_default_arg_wrapped_defaulted_dtor_rec' participates in an unbounded cycle with '~DefaultArgWrapMemberRec'}}
}

int ok_unreachable_default_arg_temp_dtor_rec();
struct DeadDefaultArgDtorRec {
    ~DeadDefaultArgDtorRec();
};
void helper_dead_default_arg_dtor(const DeadDefaultArgDtorRec& = DeadDefaultArgDtorRec{}) {}
int ok_unreachable_default_arg_temp_dtor_rec() {
    if (false) helper_dead_default_arg_dtor();
    return 0;
}
DeadDefaultArgDtorRec::~DeadDefaultArgDtorRec() {
    ok_unreachable_default_arg_temp_dtor_rec();
}

struct ConstPtrHolder {
    const unsigned* p;
};
unsigned bad_const_ptr_field_init_list_cast(unsigned d) {
    if (!d) return 0;
    ConstPtrHolder h{&d};
    *const_cast<unsigned*>(h.p) = 2;
    return 1 + bad_const_ptr_field_init_list_cast(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_field_init_list_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_const_ptr_field_assign_cast(unsigned d) {
    if (!d) return 0;
    ConstPtrHolder h{nullptr};
    h.p = &d;
    *const_cast<unsigned*>(h.p) = 2;
    return 1 + bad_const_ptr_field_assign_cast(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_field_assign_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_const_ptr_array_init_cast(unsigned d) {
    if (!d) return 0;
    const unsigned* arr[1] = {&d};
    *const_cast<unsigned*>(arr[0]) = 2;
    return 1 + bad_const_ptr_array_init_cast(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_array_init_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

struct ConstRefHolder {
    const unsigned& r;
};
unsigned bad_const_ref_field_init_cast(unsigned d) {
    if (!d) return 0;
    ConstRefHolder h{d};
    const_cast<unsigned&>(h.r) = 2;
    return 1 + bad_const_ref_field_init_cast(d - 1);  // expected-warning {{recursive call to 'bad_const_ref_field_init_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_const_ptr_direct_var_read_only(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    (void)*p;
    return 1 + ok_const_ptr_direct_var_read_only(d - 1);
}

struct ConstPtrCtorHolder {
    const unsigned* p;
    explicit ConstPtrCtorHolder(const unsigned* q) : p(q) {}
};
unsigned bad_ctor_const_ptr_cast(unsigned d) {
    if (!d) return 0;
    ConstPtrCtorHolder h(&d);
    *const_cast<unsigned*>(h.p) = 2;
    return 1 + bad_ctor_const_ptr_cast(d - 1);  // expected-warning {{recursive call to 'bad_ctor_const_ptr_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_ctor_copied_const_ptr_cast(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    ConstPtrCtorHolder h(p);
    *const_cast<unsigned*>(h.p) = 2;
    return 1 + bad_ctor_copied_const_ptr_cast(d - 1);  // expected-warning {{recursive call to 'bad_ctor_copied_const_ptr_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

struct ConstRefCtorHolder {
    const unsigned& r;
    explicit ConstRefCtorHolder(const unsigned& q) : r(q) {}
};
unsigned bad_ctor_const_ref_cast(unsigned d) {
    if (!d) return 0;
    ConstRefCtorHolder h(d);
    const_cast<unsigned&>(h.r) = 2;
    return 1 + bad_ctor_const_ref_cast(d - 1);  // expected-warning {{recursive call to 'bad_ctor_const_ref_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

int bad_default_ctor_temp_dtor_rec();
struct DefaultCtorTempDtorMember {
    ~DefaultCtorTempDtorMember();
};
struct DefaultCtorTempDtorWrap {
    DefaultCtorTempDtorMember m;
};
struct DefaultCtorInClassTempDtor {
    int x = (static_cast<void>(DefaultCtorTempDtorWrap{}), 0);
};
int bad_default_ctor_temp_dtor_rec() {
    DefaultCtorInClassTempDtor s;  // expected-warning {{mutually recursive call to '~DefaultCtorTempDtorMember' participates in an unbounded cycle with 'bad_default_ctor_temp_dtor_rec' (via defaulted constructor '~DefaultCtorTempDtorMember' has no bounded depth guard)}}
    return s.x;
}
DefaultCtorTempDtorMember::~DefaultCtorTempDtorMember() {
    bad_default_ctor_temp_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_default_ctor_temp_dtor_rec' participates in an unbounded cycle with '~DefaultCtorTempDtorMember'}}
}

unsigned bad_const_ptr_subscript_cast(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    const_cast<unsigned&>(p[0]) = 2;
    return 1 + bad_const_ptr_subscript_cast(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_subscript_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_const_ptr_commuted_subscript_cast(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    const_cast<unsigned&>(0[p]) = 2;
    return 1 + bad_const_ptr_commuted_subscript_cast(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_commuted_subscript_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_const_ptr_subscript_addr_cast(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    *const_cast<unsigned*>(&p[0]) = 2;
    return 1 + bad_const_ptr_subscript_addr_cast(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_subscript_addr_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_const_ptr_subscript_read_only(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    (void)p[0];
    return 1 + ok_const_ptr_subscript_read_only(d - 1);
}

int bad_budget_assign_invalidates_const_ptr_alias(safecpp::recursion_budget<16> b) {
    const safecpp::recursion_budget<16>* p = &b;
    b = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!p->try_descend(&next)) return 0;
    return 1 + bad_budget_assign_invalidates_const_ptr_alias(next);  // expected-warning {{recursive call to 'bad_budget_assign_invalidates_const_ptr_alias' uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

int bad_budget_assign_invalidates_const_ref_alias(safecpp::recursion_budget<16> b) {
    const safecpp::recursion_budget<16>& r = b;
    b = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!r.try_descend(&next)) return 0;
    return 1 + bad_budget_assign_invalidates_const_ref_alias(next);  // expected-warning {{recursive call to 'bad_budget_assign_invalidates_const_ref_alias' uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

unsigned bad_int_assign_invalidates_const_ref_alias(unsigned d) {
    if (!d) return 0;
    const unsigned& r = d;
    d = 2;
    return 1 + bad_int_assign_invalidates_const_ref_alias(r - 1);  // expected-warning {{recursive call to 'bad_int_assign_invalidates_const_ref_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}

struct ExplicitObjectMutator {
    void operator()(this const ExplicitObjectMutator&, unsigned& value) {
        value = 2;
    }
};
unsigned bad_explicit_object_operator_mutation(unsigned d) {
    if (!d) return 0;
    ExplicitObjectMutator{}(d);
    return 1 + bad_explicit_object_operator_mutation(d - 1);  // expected-warning {{recursive call to 'bad_explicit_object_operator_mutation' has no bounded depth guard or safecpp::recursion_budget descent}}
}

struct StaticSubscriptMutator {
    static void operator[](unsigned& value) { value = 2; }
};
unsigned bad_static_subscript_operator_mutation(unsigned d) {
    if (!d) return 0;
    StaticSubscriptMutator{}[d];
    return 1 + bad_static_subscript_operator_mutation(d - 1);  // expected-warning {{recursive call to 'bad_static_subscript_operator_mutation' has no bounded depth guard or safecpp::recursion_budget descent}}
}

struct StaticSubscriptReader {
    static unsigned operator[](const unsigned& value) { return value; }
};
unsigned ok_static_subscript_operator_readonly(unsigned d) {
    if (!d) return 0;
    return StaticSubscriptReader{}[d] + ok_static_subscript_operator_readonly(d - 1);
}

struct StaticSubscriptBudgetStepper {
    static int operator[](safecpp::recursion_budget<16> b) {
        safecpp::recursion_budget<16> next;
        if (!b.try_descend(&next)) return 0;
        return 1 + StaticSubscriptBudgetStepper{}[next];
    }
};

struct ExplicitObjectReader {
    unsigned operator()(this const ExplicitObjectReader&, const unsigned& value) {
        return value;
    }
};
unsigned ok_explicit_object_operator_readonly(unsigned d) {
    if (!d) return 0;
    return ExplicitObjectReader{}(d) + ok_explicit_object_operator_readonly(d - 1);
}

int ok_budget_const_ptr_no_reassign(safecpp::recursion_budget<16> b) {
    const safecpp::recursion_budget<16>* p = &b;
    safecpp::recursion_budget<16> next;
    if (!p->try_descend(&next)) return 0;
    return 1 + ok_budget_const_ptr_no_reassign(next);
}

int bad_default_ctor_delete_dtor_rec();
struct DefaultCtorDeleteDtorMember {
    ~DefaultCtorDeleteDtorMember();
};
struct DefaultCtorDeleteDtorInit {
    int n = (delete new DefaultCtorDeleteDtorMember, 0);
};
int bad_default_ctor_delete_dtor_rec() {
    DefaultCtorDeleteDtorInit s;  // expected-warning {{mutually recursive call to '~DefaultCtorDeleteDtorMember' participates in an unbounded cycle with 'bad_default_ctor_delete_dtor_rec' (via defaulted constructor '~DefaultCtorDeleteDtorMember' has no bounded depth guard)}}
    return s.n;
}
DefaultCtorDeleteDtorMember::~DefaultCtorDeleteDtorMember() {
    bad_default_ctor_delete_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_default_ctor_delete_dtor_rec' participates in an unbounded cycle with '~DefaultCtorDeleteDtorMember'}}
}

int bad_default_ctor_delete_array_wrapped_dtor_rec();
struct DefaultCtorDeleteArrMember {
    ~DefaultCtorDeleteArrMember();
};
struct DefaultCtorDeleteArrWrap {
    DefaultCtorDeleteArrMember m;
};
struct DefaultCtorDeleteArrInit {
    int n = (delete[] new DefaultCtorDeleteArrWrap[2], 0);
};
int bad_default_ctor_delete_array_wrapped_dtor_rec() {
    DefaultCtorDeleteArrInit s;  // expected-warning {{mutually recursive call to '~DefaultCtorDeleteArrMember' participates in an unbounded cycle with 'bad_default_ctor_delete_array_wrapped_dtor_rec' (via defaulted constructor '~DefaultCtorDeleteArrMember' has no bounded depth guard)}}
    return s.n;
}
DefaultCtorDeleteArrMember::~DefaultCtorDeleteArrMember() {
    bad_default_ctor_delete_array_wrapped_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_default_ctor_delete_array_wrapped_dtor_rec' participates in an unbounded cycle with '~DefaultCtorDeleteArrMember'}}
}

int ok_default_ctor_delete_dtor_unreachable_rec();
struct DeadDefaultCtorDeleteDtorMember {
    ~DeadDefaultCtorDeleteDtorMember();
};
struct DeadDefaultCtorDeleteDtorInit {
    int n = false ? (delete new DeadDefaultCtorDeleteDtorMember, 0) : 0;
};
int ok_default_ctor_delete_dtor_unreachable_rec() {
    DeadDefaultCtorDeleteDtorInit s;
    return s.n;
}
DeadDefaultCtorDeleteDtorMember::~DeadDefaultCtorDeleteDtorMember() {
    ok_default_ctor_delete_dtor_unreachable_rec();
}

void bad_overaligned_local_frame() {
    alignas(32768) char x;  // expected-warning {{local variable 'x' (32768 bytes) exceeds stack frame limit (16384 bytes)}}
    (void)&x;
}

void bad_overaligned_realign_pad_frame() {  // expected-warning {{stack frame size of 'bad_overaligned_realign_pad_frame' (32752 bytes) exceeds limit (16384 bytes)}}
    alignas(16384) char x;
    (void)&x;
}

int bad_recursive_overaligned_local(int d) {  // expected-warning {{stack frame size of recursive function 'bad_recursive_overaligned_local' (4084 bytes) exceeds recursive stack frame limit (2048 bytes)}}
    alignas(2048) char x;
    (void)&x;
    if (d > 0) return bad_recursive_overaligned_local(d - 1);
    return 0;
}

void ok_cache_line_aligned_local() {
    alignas(64) char x;
    (void)&x;
}

void ok_overaligned_static_local() {
    alignas(32768) static char x;
    (void)&x;
}

SAFECPP_ALLOW_LARGE_STACK_FRAME void ok_overaligned_allowed_large() {
    alignas(32768) char x;
    (void)&x;
}

int bad_cond_budget_assign_reset(safecpp::recursion_budget<16> b, bool c) {
    safecpp::recursion_budget<16> other;
    (c ? b : other) = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_cond_budget_assign_reset(next, c);  // expected-warning {{recursive call to 'bad_cond_budget_assign_reset' uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

int bad_cond_budget_member_assign_reset(safecpp::recursion_budget<16> b, bool c) {
    safecpp::recursion_budget<16> other;
    (c ? b : other).operator=(safecpp::recursion_budget<16>::root());
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_cond_budget_member_assign_reset(next, c);  // expected-warning {{recursive call to 'bad_cond_budget_member_assign_reset' uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

int bad_comma_budget_assign_reset(safecpp::recursion_budget<16> b) {
    safecpp::recursion_budget<16> other;
    (other = safecpp::recursion_budget<16>::root(), b) = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_comma_budget_assign_reset(next);  // expected-warning {{recursive call to 'bad_comma_budget_assign_reset' uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

int bad_cond_budget_assign_unrelated_other(safecpp::recursion_budget<16> b, bool c) {
    safecpp::recursion_budget<16> other;
    safecpp::recursion_budget<16> third;
    (c ? other : third) = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_cond_budget_assign_unrelated_other(next, c);
}

struct HugeTempFrame {
    char bytes[32768];
};
void consume_huge_temp(const HugeTempFrame&);
bool use_huge_temp(const HugeTempFrame&);

void ok_const_dead_short_circuit_huge_temp() {
    (void)(false && use_huge_temp(HugeTempFrame{}));
    (void)(true || use_huge_temp(HugeTempFrame{}));
}

void ok_const_dead_conditional_huge_temp() {
    (void)(true ? false : use_huge_temp(HugeTempFrame{}));
    (void)(false ? use_huge_temp(HugeTempFrame{}) : false);
}

void bad_runtime_short_circuit_huge_temp(bool use) {
    (void)(use && use_huge_temp(HugeTempFrame{}));  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}

void bad_runtime_conditional_huge_temp(bool use) {
    (void)(use ? use_huge_temp(HugeTempFrame{}) : false);  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}

void bad_materialized_temp_ref() {
    const HugeTempFrame& h = HugeTempFrame{};  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
    consume_huge_temp(h);
}

void bad_full_expr_materialized_temp() {
    consume_huge_temp(HugeTempFrame{});  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}

struct OverAligned16KTemp {
    alignas(16384) char x;
};
void consume_overaligned_temp(const OverAligned16KTemp&);

void bad_overaligned_materialized_temp() {  // expected-warning {{stack frame size of 'bad_overaligned_materialized_temp' (32760 bytes) exceeds limit (16384 bytes)}}
    const OverAligned16KTemp& h = OverAligned16KTemp{};
    consume_overaligned_temp(h);
}

void ok_sizeof_huge_temp() {
    (void)sizeof(HugeTempFrame{});
}

void ok_noexcept_huge_temp() {
    (void)noexcept(HugeTempFrame{});
}

struct SmallTempFrame {
    char bytes[64];
};
void consume_small_temp(const SmallTempFrame&);

void ok_small_materialized_temp_ref() {
    const SmallTempFrame& s = SmallTempFrame{};
    consume_small_temp(s);
}

void consume_huge_value(HugeTempFrame);
extern HugeTempFrame g_huge_temp;
HugeTempFrame make_huge_temp();
const HugeTempFrame& get_huge_ref();

void bad_outgoing_huge_prvalue_arg() {
    consume_huge_value(HugeTempFrame{});  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
}

void bad_outgoing_huge_global_arg() {
    consume_huge_value(g_huge_temp);  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
}

void bad_outgoing_huge_fn_ptr_arg(void (*fp)(HugeTempFrame)) {
    fp(HugeTempFrame{});  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
}

struct HugeCtorArgConsumer {
    explicit HugeCtorArgConsumer(HugeTempFrame);
};
void bad_outgoing_huge_ctor_arg() {
    HugeCtorArgConsumer c(HugeTempFrame{});  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
    (void)c;
}

struct HalfFrame {
    char bytes[12000];
};
struct HalfOverlapArg {
    char bytes[12000];
    HalfOverlapArg();
    ~HalfOverlapArg();
};
void consume_two_half(HalfOverlapArg, HalfOverlapArg);
void bad_outgoing_two_half_args() {  // expected-warning {{stack frame size of 'bad_outgoing_two_half_args' (24000 bytes) exceeds limit (16384 bytes)}}
    consume_two_half(HalfOverlapArg{}, HalfOverlapArg{});
}

void bad_discarded_sret_call() {
    (void)make_huge_temp();  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}

void consume_default_huge_ref(const HugeTempFrame& = HugeTempFrame{});
void bad_default_arg_const_ref_temp() {
    consume_default_huge_ref();  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}

void consume_default_huge_val(HugeTempFrame = HugeTempFrame{});
void bad_default_arg_by_val_temp() {
    consume_default_huge_val();  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
}

struct DefaultHugeRefInit {
    const HugeTempFrame& h = HugeTempFrame{};
};
void bad_default_init_const_ref_temp() {
    DefaultHugeRefInit s{};  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
    (void)s;
}

void ok_consume_global_huge_by_ref() {
    consume_huge_temp(g_huge_temp);
}

HugeTempFrame ok_return_make_huge_temp() {
    return make_huge_temp();
}

void ok_get_huge_ref_discarded() {
    (void)get_huge_ref();
}

void consume_small_value(SmallTempFrame);
void ok_many_small_by_value_calls() {
    consume_small_value(SmallTempFrame{});
    consume_small_value(SmallTempFrame{});
    consume_small_value(SmallTempFrame{});
    consume_small_value(SmallTempFrame{});
    consume_small_value(SmallTempFrame{});
}

int consume_huge_value_ret_int(HugeTempFrame);
struct BadCtorInitMemberArg {
    int n;
    BadCtorInitMemberArg() : n(consume_huge_value_ret_int(HugeTempFrame{})) {}  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
};

struct HugeBaseInitTarget {
    explicit HugeBaseInitTarget(HugeTempFrame);
};
struct BadCtorInitBaseArg : HugeBaseInitTarget {
    BadCtorInitBaseArg() : HugeBaseInitTarget(HugeTempFrame{}) {}  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
};

struct BadCtorInitDelegatingArg {
    explicit BadCtorInitDelegatingArg(HugeTempFrame);
    BadCtorInitDelegatingArg() : BadCtorInitDelegatingArg(HugeTempFrame{}) {}  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
};

struct BadExplicitCtorDefaultMemberInitArg {
    int n = consume_huge_value_ret_int(HugeTempFrame{});
    BadExplicitCtorDefaultMemberInitArg() {}  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
};

struct BadCtorInitAlloca {
    void* p;
    explicit BadCtorInitAlloca(unsigned n) : p(__builtin_alloca(n)) {}  // expected-warning {{dynamic stack allocation via '__builtin_alloca' is prohibited}}
};

struct OkSmallCtorInit {
    int n;
    OkSmallCtorInit() : n(1) {}
};

struct OkCtorInitHugeMemberFromSret {
    HugeTempFrame h;
    OkCtorInitHugeMemberFromSret() : h(make_huge_temp()) {}
};

int bad_lambda_capture_init_huge_arg() {
    auto l = [n = consume_huge_value_ret_int(HugeTempFrame{})] { return n; };  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
    return l();
}

int bad_lambda_capture_init_huge_sret_no_double_count() {
    auto l = [h = make_huge_temp()] { return h.bytes[0]; };  // expected-warning {{local variable 'l' (32768 bytes) exceeds stack frame limit (16384 bytes)}}
    return l();
}

int ok_lambda_small_capture_init() {
    auto l = [n = 1] { return n; };
    return l();
}

struct BadImplicitDefaultCtorHugeArg {  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
    int n = consume_huge_value_ret_int(HugeTempFrame{});
};
int use_bad_implicit_default_ctor_huge() {
    BadImplicitDefaultCtorHugeArg s;
    return s.n;
}

struct BadExplicitDefaultCtorHugeArg {
    int n = consume_huge_value_ret_int(HugeTempFrame{});  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
    BadExplicitDefaultCtorHugeArg() = default;
};

struct BadInnerDefaultCtorHuge {  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
    int n = consume_huge_value_ret_int(HugeTempFrame{});
};
struct BadOuterDefaultCtorWrap {
    BadInnerDefaultCtorHuge in;
};
int use_bad_outer_default_ctor_wrap() {
    BadOuterDefaultCtorWrap o;
    return o.in.n;
}

struct OkSmallImplicitDefaultCtor {
    int n = 42;
};
int use_ok_small_implicit_default_ctor() {
    OkSmallImplicitDefaultCtor s;
    return s.n;
}

int ok_union_user_dtor_no_implicit_member_dtor();
struct OkUnionMemberRec {
    ~OkUnionMemberRec() { ok_union_user_dtor_no_implicit_member_dtor(); }
};
union OkUnionUserDtor {
    OkUnionMemberRec m;
    int i;
    OkUnionUserDtor() : i(0) {}
    ~OkUnionUserDtor() {}
};
int ok_union_user_dtor_no_implicit_member_dtor() {
    OkUnionUserDtor u;
    return u.i;
}

int bad_union_user_dtor_explicit_member_dtor();
struct BadUnionMemberRec {
    ~BadUnionMemberRec() {
        bad_union_user_dtor_explicit_member_dtor();  // expected-warning {{mutually recursive call to 'bad_union_user_dtor_explicit_member_dtor' participates in an unbounded cycle with '~BadUnionMemberRec'}}
    }
};
union BadUnionExplicitDtor {
    BadUnionMemberRec m;
    int i;
    BadUnionExplicitDtor() : i(0) {}
    ~BadUnionExplicitDtor() {
        m.~BadUnionMemberRec();  // expected-warning {{mutually recursive call to '~BadUnionMemberRec' participates in an unbounded cycle with '~BadUnionExplicitDtor'}}
    }
};
int bad_union_user_dtor_explicit_member_dtor() {
    BadUnionExplicitDtor u;  // expected-warning {{mutually recursive call to '~BadUnionExplicitDtor' participates in an unbounded cycle with 'bad_union_user_dtor_explicit_member_dtor' (via implicit destructor '~BadUnionExplicitDtor' has no bounded depth guard)}}
    return u.i;
}

int inner_half_arg(HalfFrame);
int inner_half_overlap_arg(HalfOverlapArg);
void outer_half_arg_and_int(HalfOverlapArg, int);
void bad_nested_call_overlapping_args() {  // expected-warning {{stack frame size of 'bad_nested_call_overlapping_args' (24000 bytes) exceeds limit (16384 bytes)}}
    outer_half_arg_and_int(HalfOverlapArg{}, inner_half_overlap_arg(HalfOverlapArg{}));
}

struct HalfCtorAndInt {
    HalfCtorAndInt(HalfOverlapArg, int);
};
void bad_nested_ctor_and_call_overlapping_args() {  // expected-warning {{stack frame size of 'bad_nested_ctor_and_call_overlapping_args' (24001 bytes) exceeds limit (16384 bytes)}}
    HalfCtorAndInt h(HalfOverlapArg{}, inner_half_overlap_arg(HalfOverlapArg{}));
    (void)h;
}

int bad_same_full_expr_two_half_calls() {  // expected-warning {{stack frame size of 'bad_same_full_expr_two_half_calls' (24000 bytes) exceeds limit (16384 bytes)}}
    return inner_half_overlap_arg(HalfOverlapArg{}) + inner_half_overlap_arg(HalfOverlapArg{});
}

void ok_sequential_half_arg_calls() {
    (void)inner_half_overlap_arg(HalfOverlapArg{});
    (void)inner_half_overlap_arg(HalfOverlapArg{});
}

unsigned bad_lambda_byval_const_ptr_capture_cast(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    auto reset = [p] { *const_cast<unsigned*>(p) = 2; };
    reset();
    return 1 + bad_lambda_byval_const_ptr_capture_cast(d - 1);  // expected-warning {{recursive call to 'bad_lambda_byval_const_ptr_capture_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_lambda_init_capture_addrof_cast(unsigned d) {
    if (!d) return 0;
    auto reset = [q = &d] { *const_cast<unsigned*>(q) = 2; };
    reset();
    return 1 + bad_lambda_init_capture_addrof_cast(d - 1);  // expected-warning {{recursive call to 'bad_lambda_init_capture_addrof_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_lambda_init_capture_const_ptr_cast(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    auto reset = [q = p] { *const_cast<unsigned*>(q) = 2; };
    reset();
    return 1 + bad_lambda_init_capture_const_ptr_cast(d - 1);  // expected-warning {{recursive call to 'bad_lambda_init_capture_const_ptr_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_lambda_byval_int_capture(unsigned d) {
    if (!d) return 0;
    auto copy = [d] { return d; };
    (void)copy();
    return 1 + ok_lambda_byval_int_capture(d - 1);
}

int bad_default_ctor_defaulted_assign_rec();
struct CtorInitAssignMember {
    CtorInitAssignMember& operator=(const CtorInitAssignMember&) {
        bad_default_ctor_defaulted_assign_rec();  // expected-warning {{mutually recursive call to 'bad_default_ctor_defaulted_assign_rec' participates in an unbounded cycle with 'operator='}}
        return *this;
    }
};
struct CtorInitAssignAgg {
    CtorInitAssignMember m;
};
struct CtorInitAssignHolder {
    int n = (CtorInitAssignAgg{} = CtorInitAssignAgg{}, 0);
};
int bad_default_ctor_defaulted_assign_rec() {
    CtorInitAssignHolder s;  // expected-warning {{mutually recursive call to 'operator=' participates in an unbounded cycle with 'bad_default_ctor_defaulted_assign_rec' (via defaulted assignment operator 'operator=' has no bounded depth guard)}}
    return s.n;
}

void consume_default_half_ref(const HalfFrame& = HalfFrame{});
void bad_two_default_arg_temps_same_full_expr() {  // expected-warning {{stack frame size of 'bad_two_default_arg_temps_same_full_expr' (24000 bytes) exceeds limit (16384 bytes)}}
    (consume_default_half_ref(), consume_default_half_ref());
}

void ok_two_default_arg_temps_sequential() {
    consume_default_half_ref();
    consume_default_half_ref();
}

struct TwoDefaultHalfRefInit {
    const HalfFrame& a = HalfFrame{};
    const HalfFrame& b = HalfFrame{};
};
void bad_two_default_init_half_refs() {  // expected-warning {{stack frame size of 'bad_two_default_init_half_refs' (24016 bytes) exceeds limit (16384 bytes)}}
    TwoDefaultHalfRefInit s{};
    (void)s;
}

struct HugeCtorDtorTemp {
    char bytes[32768];
    HugeCtorDtorTemp();
    ~HugeCtorDtorTemp();
};
void bad_discarded_ctor_temp_cast() {
    (void)HugeCtorDtorTemp{};  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}

void bad_discarded_ctor_temp_stmt() {
    HugeCtorDtorTemp{};  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}

void bad_discarded_pod_temp() {
    (void)HugeTempFrame{};  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}

struct HalfCtorDtorTemp {
    char bytes[12000];
    HalfCtorDtorTemp();
    ~HalfCtorDtorTemp();
};
void bad_two_discarded_half_temps_same_full_expr() {  // expected-warning {{stack frame size of 'bad_two_discarded_half_temps_same_full_expr' (24000 bytes) exceeds limit (16384 bytes)}}
    (HalfCtorDtorTemp{}, HalfCtorDtorTemp{});
}

void ok_sequential_discarded_half_temps() {
    HalfCtorDtorTemp{};
    HalfCtorDtorTemp{};
}

void ok_heap_new_huge_ctor() {
    HugeCtorDtorTemp* p = new HugeCtorDtorTemp();
    delete p;
}

void consume_default_huge_ctor_val(HugeCtorDtorTemp = HugeCtorDtorTemp{});
void bad_default_arg_by_val_ctor_temp() {
    consume_default_huge_ctor_val();  // expected-warning {{outgoing argument (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}

void consume_default_discarded_temp(int = ((void)HugeCtorDtorTemp{}, 0));
void bad_default_arg_discarded_temp() {
    consume_default_discarded_temp();  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}

struct DefaultHalfValInit {
    HalfFrame h = HalfFrame{};
};
void ok_default_init_by_val_half() {
    DefaultHalfValInit s{};
    (void)s;
}

struct DefaultHalfCtorValInit {
    HalfCtorDtorTemp h = HalfCtorDtorTemp{};
};
void ok_default_init_ctor_by_val_half() {
    DefaultHalfCtorValInit s{};
    (void)s;
}

void* operator new(__SIZE_TYPE__, HugeCtorDtorTemp);
void operator delete(void*, HugeCtorDtorTemp);
void bad_placement_new_huge_arg() {
    int* p = new (HugeCtorDtorTemp{}) int;  // expected-warning {{outgoing argument (32768 bytes) exceeds stack frame limit (16384 bytes)}}
    delete p;
}

struct HalfConvTemp {
    char bytes[12000];
    explicit HalfConvTemp(int);
    ~HalfConvTemp();
};
void ok_static_cast_ctor_conv_init(int x) {
    HalfConvTemp h = static_cast<HalfConvTemp>(x);
    (void)h;
}
void ok_cstyle_cast_ctor_conv_init(int x) {
    HalfConvTemp h = (HalfConvTemp)x;
    (void)h;
}

void reset_budget_ptr(safecpp::recursion_budget<16>* p) {
    *p = safecpp::recursion_budget<16>::root();
}
void observe_budget_const_ptr(const safecpp::recursion_budget<16>* p) {
    (void)p->remaining();
}
int bad_named_budget_ptr_reset(safecpp::recursion_budget<16>* b) {
    reset_budget_ptr(b);
    safecpp::recursion_budget<16> next;
    if (!b->try_descend(&next)) return 0;
    return 1 + bad_named_budget_ptr_reset(&next);  // expected-warning {{recursive call to 'bad_named_budget_ptr_reset' uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape}}
}
int bad_named_budget_ptr_reset_step(safecpp::recursion_budget<16> next);
int bad_named_budget_ptr_reset_by_val(safecpp::recursion_budget<16>* b) {
    reset_budget_ptr(b);
    safecpp::recursion_budget<16> next;
    if (!b->try_descend(&next)) return 0;
    return 1 + bad_named_budget_ptr_reset_step(next);  // expected-warning {{mutually recursive call to 'bad_named_budget_ptr_reset_step' participates in an unbounded cycle with 'bad_named_budget_ptr_reset_by_val' (uses recursion_budget 'next' not proven via try_descend() on all CFG paths)}}
}
int bad_named_budget_ptr_reset_step(safecpp::recursion_budget<16> next) {
    return bad_named_budget_ptr_reset_by_val(&next);  // expected-warning {{mutually recursive call to 'bad_named_budget_ptr_reset_by_val' participates in an unbounded cycle with 'bad_named_budget_ptr_reset_step' (uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape)}}
}
int bad_named_budget_ptr_observe_backedge_step(safecpp::recursion_budget<16> next);
int bad_named_budget_ptr_observe_backedge(safecpp::recursion_budget<16>* b) {
    observe_budget_const_ptr(b);
    safecpp::recursion_budget<16> next;
    if (!b->try_descend(&next)) return 0;
    return 1 + bad_named_budget_ptr_observe_backedge_step(next);  // expected-warning {{mutually recursive call to 'bad_named_budget_ptr_observe_backedge_step' participates in an unbounded cycle with 'bad_named_budget_ptr_observe_backedge' (no consistent strictly decreasing depth or recursion_budget descent on cycle)}}
}
int bad_named_budget_ptr_observe_backedge_step(safecpp::recursion_budget<16> next) {
    return bad_named_budget_ptr_observe_backedge(&next);  // expected-warning {{mutually recursive call to 'bad_named_budget_ptr_observe_backedge' participates in an unbounded cycle with 'bad_named_budget_ptr_observe_backedge_step' (uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape)}}
}
int ok_const_budget_ptr_observe(const safecpp::recursion_budget<16>* b) {
    observe_budget_const_ptr(b);
    safecpp::recursion_budget<16> next;
    if (!b->try_descend(&next)) return 0;
    return 1 + ok_const_budget_ptr_observe(&next);
}
int ok_const_budget_ptr_alias(safecpp::recursion_budget<16> b) {
    const safecpp::recursion_budget<16>* cp = &b;
    safecpp::recursion_budget<16> next;
    if (!cp->try_descend(&next)) return 0;
    return 1 + ok_const_budget_ptr_alias(next);
}
int bad_mutable_budget_ptr_local_alias_step(safecpp::recursion_budget<16> next);
int bad_mutable_budget_ptr_local_alias(safecpp::recursion_budget<16>* b) {
    safecpp::recursion_budget<16>* p = b;
    *p = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b->try_descend(&next)) return 0;
    return 1 + bad_mutable_budget_ptr_local_alias_step(next);  // expected-warning {{mutually recursive call to 'bad_mutable_budget_ptr_local_alias_step' participates in an unbounded cycle with 'bad_mutable_budget_ptr_local_alias' (uses recursion_budget 'next' not proven via try_descend() on all CFG paths)}}
}
int bad_mutable_budget_ptr_local_alias_step(safecpp::recursion_budget<16> next) {
    return bad_mutable_budget_ptr_local_alias(&next);  // expected-warning {{mutually recursive call to 'bad_mutable_budget_ptr_local_alias' participates in an unbounded cycle with 'bad_mutable_budget_ptr_local_alias_step' (uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape)}}
}
int bad_mutable_budget_ptr_assign_alias_step(safecpp::recursion_budget<16> next);
int bad_mutable_budget_ptr_assign_alias(safecpp::recursion_budget<16>* b) {
    safecpp::recursion_budget<16>* p = nullptr;
    p = b;
    *p = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b->try_descend(&next)) return 0;
    return 1 + bad_mutable_budget_ptr_assign_alias_step(next);  // expected-warning {{mutually recursive call to 'bad_mutable_budget_ptr_assign_alias_step' participates in an unbounded cycle with 'bad_mutable_budget_ptr_assign_alias' (uses recursion_budget 'next' not proven via try_descend() on all CFG paths)}}
}
int bad_mutable_budget_ptr_assign_alias_step(safecpp::recursion_budget<16> next) {
    return bad_mutable_budget_ptr_assign_alias(&next);  // expected-warning {{mutually recursive call to 'bad_mutable_budget_ptr_assign_alias' participates in an unbounded cycle with 'bad_mutable_budget_ptr_assign_alias_step' (uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape)}}
}
int bad_mutable_budget_ptr_local_alias_direct(safecpp::recursion_budget<16>* b) {
    safecpp::recursion_budget<16>* p = b;
    *p = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b->try_descend(&next)) return 0;
    return 1 + bad_mutable_budget_ptr_local_alias_direct(&next);  // expected-warning {{recursive call to 'bad_mutable_budget_ptr_local_alias_direct' uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape}}
}
int bad_local_budget_ptr_reset(safecpp::recursion_budget<16> b) {
    safecpp::recursion_budget<16>* p = &b;
    reset_budget_ptr(p);
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_local_budget_ptr_reset(next);  // expected-warning {{recursive call to 'bad_local_budget_ptr_reset' uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

int ok_assign_overload_nonconst_first();
struct AssignOverloadMemberOk {
    AssignOverloadMemberOk& operator=(AssignOverloadMemberOk&) {
        ok_assign_overload_nonconst_first();
        return *this;
    }
    AssignOverloadMemberOk& operator=(const AssignOverloadMemberOk&) {
        return *this;
    }
};
struct AssignOverloadWrapOk {
    AssignOverloadMemberOk m;
};
int ok_assign_overload_nonconst_first() {
    AssignOverloadWrapOk a, b;
    a = b;
    return 0;
}

int bad_assign_overload_nonconst_selected();
struct AssignOverloadMemberBad {
    AssignOverloadMemberBad& operator=(AssignOverloadMemberBad&) {
        bad_assign_overload_nonconst_selected();  // expected-warning {{mutually recursive call to 'bad_assign_overload_nonconst_selected' participates in an unbounded cycle with 'operator='}}
        return *this;
    }
    AssignOverloadMemberBad& operator=(const AssignOverloadMemberBad&) {
        return *this;
    }
};
struct AssignOverloadWrapBad {
    AssignOverloadMemberBad m;
    AssignOverloadWrapBad& operator=(AssignOverloadWrapBad&) = default;
};
int bad_assign_overload_nonconst_selected() {
    AssignOverloadWrapBad a, b;
    a = b;  // expected-warning {{mutually recursive call to 'operator=' participates in an unbounded cycle with 'bad_assign_overload_nonconst_selected' (via defaulted assignment operator 'operator=' has no bounded depth guard)}}
    return 0;
}

int bad_assign_overload_move_selected();
struct AssignOverloadMoveMemberBad {
    AssignOverloadMoveMemberBad& operator=(AssignOverloadMoveMemberBad&&) {
        bad_assign_overload_move_selected();  // expected-warning {{mutually recursive call to 'bad_assign_overload_move_selected' participates in an unbounded cycle with 'operator='}}
        return *this;
    }
    AssignOverloadMoveMemberBad& operator=(const AssignOverloadMoveMemberBad&) {
        return *this;
    }
};
struct AssignOverloadMoveWrapBad {
    AssignOverloadMoveMemberBad m;
};
int bad_assign_overload_move_selected() {
    AssignOverloadMoveWrapBad a, b;
    a = static_cast<AssignOverloadMoveWrapBad&&>(b);  // expected-warning {{mutually recursive call to 'operator=' participates in an unbounded cycle with 'bad_assign_overload_move_selected' (via defaulted assignment operator 'operator=' has no bounded depth guard)}}
    return 0;
}

#if __cplusplus >= 202002L
int bad_defaulted_eq_rec();
struct EqRecMember {
    bool operator==(const EqRecMember&) const {
        return bad_defaulted_eq_rec() != 0;  // expected-warning {{mutually recursive call to 'bad_defaulted_eq_rec' participates in an unbounded cycle with 'operator=='}}
    }
};
struct EqRecWrap {
    EqRecMember m;
    bool operator==(const EqRecWrap&) const = default;  // expected-warning {{mutually recursive call to 'operator==' participates in an unbounded cycle with 'operator=='}}
};
int bad_defaulted_eq_rec() {
    EqRecWrap a, b;
    return (a == b) ? 1 : 0;  // expected-warning {{mutually recursive call to 'operator==' participates in an unbounded cycle with 'bad_defaulted_eq_rec'}}
}

int bad_defaulted_ne_rewrite_rec();
struct NeRecMember {
    bool operator==(const NeRecMember&) const {
        return bad_defaulted_ne_rewrite_rec() != 0;  // expected-warning {{mutually recursive call to 'bad_defaulted_ne_rewrite_rec' participates in an unbounded cycle with 'operator=='}}
    }
};
struct NeRecWrap {
    NeRecMember m;
    bool operator==(const NeRecWrap&) const = default;  // expected-warning {{mutually recursive call to 'operator==' participates in an unbounded cycle with 'operator=='}}
};
int bad_defaulted_ne_rewrite_rec() {
    NeRecWrap a, b;
    return (a != b) ? 1 : 0;  // expected-warning {{mutually recursive call to 'operator==' participates in an unbounded cycle with 'bad_defaulted_ne_rewrite_rec'}}
}

int bad_defaulted_friend_eq_rec();
struct FriendEqRecMember {
    bool operator==(const FriendEqRecMember&) const {
        return bad_defaulted_friend_eq_rec() != 0;  // expected-warning {{mutually recursive call to 'bad_defaulted_friend_eq_rec' participates in an unbounded cycle with 'operator=='}}
    }
};
struct FriendEqRecWrap {
    FriendEqRecMember m;
    friend bool operator==(const FriendEqRecWrap&, const FriendEqRecWrap&) = default;  // expected-warning {{mutually recursive call to 'operator==' participates in an unbounded cycle with 'operator=='}}
};
int bad_defaulted_friend_eq_rec() {
    FriendEqRecWrap a, b;
    return (a == b) ? 1 : 0;  // expected-warning {{mutually recursive call to 'operator==' participates in an unbounded cycle with 'bad_defaulted_friend_eq_rec'}}
}

struct OkEqMember {
    int x;
    bool operator==(const OkEqMember& other) const { return x == other.x; }
};
struct OkEqWrap {
    OkEqMember m;
    bool operator==(const OkEqWrap&) const = default;
    friend bool operator!=(const OkEqWrap& a, const OkEqWrap& b) { return !(a == b); }
};
int ok_defaulted_eq() {
    OkEqWrap a{{1}}, b{{2}};
    return (a == b || a != b) ? 1 : 0;
}

#if __has_include(<compare>)
int bad_defaulted_spaceship_rec();
struct SpaceshipRecMember {
    std::strong_ordering operator<=>(const SpaceshipRecMember&) const {
        (void)bad_defaulted_spaceship_rec();  // expected-warning {{mutually recursive call to 'bad_defaulted_spaceship_rec' participates in an unbounded cycle with 'operator<=>'}}
        return std::strong_ordering::equal;
    }
};
struct SpaceshipRecWrap {
    SpaceshipRecMember m;
    auto operator<=>(const SpaceshipRecWrap&) const = default;  // expected-warning {{mutually recursive call to 'operator<=>' participates in an unbounded cycle with 'operator<=>'}}
};
int bad_defaulted_spaceship_rec() {
    SpaceshipRecWrap a, b;
    return (a < b) ? 1 : 0;  // expected-warning {{mutually recursive call to 'operator<=>' participates in an unbounded cycle with 'bad_defaulted_spaceship_rec'}}
}
#endif
#endif

int ok_default_init_sizeof_no_rec();
struct SizeofDefaultInitOk {
    int n = sizeof(ok_default_init_sizeof_no_rec());
};
int ok_default_init_sizeof_no_rec() {
    SizeofDefaultInitOk s;
    return s.n;
}

int ok_default_init_noexcept_no_rec();
struct NoexceptDefaultInitOk {
    bool b = noexcept(ok_default_init_noexcept_no_rec());
};
int ok_default_init_noexcept_no_rec() {
    NoexceptDefaultInitOk s;
    return s.b ? 1 : 0;
}

[[noreturn]] void stop_noexcept_test() noexcept;
[[noreturn]] void stop_throwing_test();

struct NoreturnNoexceptDtor {
    ~NoreturnNoexceptDtor();
};
void ok_noreturn_noexcept_skips_dtor_rec() {
    NoreturnNoexceptDtor m;
    stop_noexcept_test();
}
NoreturnNoexceptDtor::~NoreturnNoexceptDtor() {
    ok_noreturn_noexcept_skips_dtor_rec();
}

struct CondNoreturnDtor {
    ~CondNoreturnDtor();
};
void bad_cond_noreturn_dtor_rec(bool c) {
    CondNoreturnDtor m;  // expected-warning {{mutually recursive call to '~CondNoreturnDtor' participates in an unbounded cycle with 'bad_cond_noreturn_dtor_rec' (via implicit destructor '~CondNoreturnDtor' has no bounded depth guard)}}
    if (c) stop_noexcept_test();
}
CondNoreturnDtor::~CondNoreturnDtor() {
    bad_cond_noreturn_dtor_rec(false);  // expected-warning {{mutually recursive call to 'bad_cond_noreturn_dtor_rec' participates in an unbounded cycle with '~CondNoreturnDtor'}}
}

#if defined(__cpp_exceptions)
struct NoreturnThrowingDtor {
    ~NoreturnThrowingDtor();
};
void bad_noreturn_throwing_unwinds_dtor_rec() {
    NoreturnThrowingDtor m;  // expected-warning {{mutually recursive call to '~NoreturnThrowingDtor' participates in an unbounded cycle with 'bad_noreturn_throwing_unwinds_dtor_rec' (via implicit destructor '~NoreturnThrowingDtor' has no bounded depth guard)}}
    stop_throwing_test();
}
NoreturnThrowingDtor::~NoreturnThrowingDtor() {
    bad_noreturn_throwing_unwinds_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_noreturn_throwing_unwinds_dtor_rec' participates in an unbounded cycle with '~NoreturnThrowingDtor'}}
}

struct ThrowUnwindDtor {
    ~ThrowUnwindDtor();
};
void bad_throw_unwinds_dtor_rec() {
    ThrowUnwindDtor m;  // expected-warning {{mutually recursive call to '~ThrowUnwindDtor' participates in an unbounded cycle with 'bad_throw_unwinds_dtor_rec' (via implicit destructor '~ThrowUnwindDtor' has no bounded depth guard)}}
    throw 1;
}
ThrowUnwindDtor::~ThrowUnwindDtor() {
    bad_throw_unwinds_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_throw_unwinds_dtor_rec' participates in an unbounded cycle with '~ThrowUnwindDtor'}}
}

struct DynCastBase {
    virtual ~DynCastBase() = default;
};
struct DynCastSub : DynCastBase {};
struct DynCastUnwindDtor {
    ~DynCastUnwindDtor();
};
void bad_dyncast_ref_unwinds_dtor_rec(DynCastBase& base) {
    DynCastUnwindDtor m;  // expected-warning {{mutually recursive call to '~DynCastUnwindDtor' participates in an unbounded cycle with 'bad_dyncast_ref_unwinds_dtor_rec' (via implicit destructor '~DynCastUnwindDtor' has no bounded depth guard)}}
    (void)dynamic_cast<DynCastSub&>(base);
    stop_noexcept_test();
}
DynCastUnwindDtor::~DynCastUnwindDtor() {
    DynCastSub sub;
    bad_dyncast_ref_unwinds_dtor_rec(sub);  // expected-warning {{mutually recursive call to 'bad_dyncast_ref_unwinds_dtor_rec' participates in an unbounded cycle with '~DynCastUnwindDtor'}}
}

int may_throw_int_arg();
void helper_noexcept_throwing_default(int = may_throw_int_arg()) noexcept;
struct DefaultArgUnwindDtor {
    ~DefaultArgUnwindDtor();
};
void bad_default_arg_unwinds_dtor_rec() {
    DefaultArgUnwindDtor m;  // expected-warning {{mutually recursive call to '~DefaultArgUnwindDtor' participates in an unbounded cycle with 'bad_default_arg_unwinds_dtor_rec' (via implicit destructor '~DefaultArgUnwindDtor' has no bounded depth guard)}}
    helper_noexcept_throwing_default();
    stop_noexcept_test();
}
DefaultArgUnwindDtor::~DefaultArgUnwindDtor() {
    bad_default_arg_unwinds_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_default_arg_unwinds_dtor_rec' participates in an unbounded cycle with '~DefaultArgUnwindDtor'}}
}

#if __has_include(<typeinfo>)
struct TypeidUnwindDtor {
    ~TypeidUnwindDtor();
};
void bad_typeid_unwinds_dtor_rec(DynCastBase* p) {
    TypeidUnwindDtor m;  // expected-warning {{mutually recursive call to '~TypeidUnwindDtor' participates in an unbounded cycle with 'bad_typeid_unwinds_dtor_rec' (via implicit destructor '~TypeidUnwindDtor' has no bounded depth guard)}}
    (void)typeid(*p);
    stop_noexcept_test();
}
TypeidUnwindDtor::~TypeidUnwindDtor() {
    bad_typeid_unwinds_dtor_rec(nullptr);  // expected-warning {{mutually recursive call to 'bad_typeid_unwinds_dtor_rec' participates in an unbounded cycle with '~TypeidUnwindDtor'}}
}
#endif
#endif

int bad_explicit_defaulted_dtor_rec();
struct ExplicitDtorRecMember {
    ~ExplicitDtorRecMember();
};
struct ExplicitDtorRecWrap {
    ExplicitDtorRecMember m;
};
int bad_explicit_defaulted_dtor_rec() {
    (new ExplicitDtorRecWrap)->~ExplicitDtorRecWrap();  // expected-warning {{mutually recursive call to '~ExplicitDtorRecMember' participates in an unbounded cycle with 'bad_explicit_defaulted_dtor_rec' (via implicit destructor '~ExplicitDtorRecMember' has no bounded depth guard)}}
    return 0;
}
ExplicitDtorRecMember::~ExplicitDtorRecMember() {
    bad_explicit_defaulted_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_explicit_defaulted_dtor_rec' participates in an unbounded cycle with '~ExplicitDtorRecMember'}}
}

int ok_unreachable_explicit_defaulted_dtor();
struct DeadExplicitDtorMember {
    ~DeadExplicitDtorMember();
};
struct DeadExplicitDtorWrap {
    DeadExplicitDtorMember m;
};
int ok_unreachable_explicit_defaulted_dtor() {
    if (false) {
        (new DeadExplicitDtorWrap)->~DeadExplicitDtorWrap();
    }
    return 0;
}
DeadExplicitDtorMember::~DeadExplicitDtorMember() {
    ok_unreachable_explicit_defaulted_dtor();
}

int bad_explicit_nested_defaulted_dtor_rec();
struct NestedExplicitDtorMember {
    ~NestedExplicitDtorMember();
};
struct NestedExplicitDtorInner {
    NestedExplicitDtorMember m;
};
struct NestedExplicitDtorOuter {
    NestedExplicitDtorInner inner;
};
int bad_explicit_nested_defaulted_dtor_rec() {
    (new NestedExplicitDtorOuter)->~NestedExplicitDtorOuter();  // expected-warning {{mutually recursive call to '~NestedExplicitDtorMember' participates in an unbounded cycle with 'bad_explicit_nested_defaulted_dtor_rec' (via implicit destructor '~NestedExplicitDtorMember' has no bounded depth guard)}}
    return 0;
}
NestedExplicitDtorMember::~NestedExplicitDtorMember() {
    bad_explicit_nested_defaulted_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_explicit_nested_defaulted_dtor_rec' participates in an unbounded cycle with '~NestedExplicitDtorMember'}}
}

int ok_qualified_base_defaulted_dtor(struct QualBaseDerived* p);
struct QualBaseNonRecMember {
    ~QualBaseNonRecMember() {}
};
struct QualBase {
    QualBaseNonRecMember ok_m;
    ~QualBase() = default;
};
struct QualBaseRecMember {
    ~QualBaseRecMember();
};
struct QualBaseDerived : QualBase {
    QualBaseRecMember rec_m;
};
int ok_qualified_base_defaulted_dtor(QualBaseDerived* p) {
    p->QualBase::~QualBase();
    return 0;
}
QualBaseRecMember::~QualBaseRecMember() {
    ok_qualified_base_defaulted_dtor(nullptr);
}

unsigned bad_const_cast_postinc_depth(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    *const_cast<unsigned*>(p++) = 2;
    return 1 + bad_const_cast_postinc_depth(d - 1);  // expected-warning {{recursive call to 'bad_const_cast_postinc_depth' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_const_cast_preinc_depth(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    *const_cast<unsigned*>(++p) = 2;
    return 1 + bad_const_cast_preinc_depth(d - 1);  // expected-warning {{recursive call to 'bad_const_cast_preinc_depth' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_const_cast_compound_assign_depth(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    *const_cast<unsigned*>(p += 0) = 2;
    return 1 + bad_const_cast_compound_assign_depth(d - 1);  // expected-warning {{recursive call to 'bad_const_cast_compound_assign_depth' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_const_cast_ptr_assign_expr_depth(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    const unsigned* q = nullptr;
    *const_cast<unsigned*>(q = p) = 2;
    return 1 + bad_const_cast_ptr_assign_expr_depth(d - 1);  // expected-warning {{recursive call to 'bad_const_cast_ptr_assign_expr_depth' has no bounded depth guard or safecpp::recursion_budget descent}}
}

int bad_const_cast_postinc_budget(safecpp::recursion_budget<16> b) {
    const safecpp::recursion_budget<16>* p = &b;
    *const_cast<safecpp::recursion_budget<16>*>(p++) = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_const_cast_postinc_budget(next);  // expected-warning {{recursive call to 'bad_const_cast_postinc_budget' uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

unsigned ok_postinc_read_depth(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    unsigned v = *(p++);
    return v ? 1 + ok_postinc_read_depth(d - 1) : 0;
}

int bad_aliasing_budget_ref_params(const safecpp::recursion_budget<16>& b,
                                   safecpp::recursion_budget<16>& other) {
    other = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_aliasing_budget_ref_params(next, next);  // expected-warning {{recursive call to 'bad_aliasing_budget_ref_params' uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

int bad_aliasing_budget_ptr_params_step(safecpp::recursion_budget<16> next);
int bad_aliasing_budget_ptr_params(safecpp::recursion_budget<16>* b,
                                   safecpp::recursion_budget<16>* other) {
    *other = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b->try_descend(&next)) return 0;
    return 1 + bad_aliasing_budget_ptr_params_step(next);  // expected-warning {{mutually recursive call to 'bad_aliasing_budget_ptr_params_step' participates in an unbounded cycle with 'bad_aliasing_budget_ptr_params' (uses recursion_budget 'next' not proven via try_descend() on all CFG paths)}}
}
int bad_aliasing_budget_ptr_params_step(safecpp::recursion_budget<16> next) {
    return bad_aliasing_budget_ptr_params(&next, &next);  // expected-warning {{mutually recursive call to 'bad_aliasing_budget_ptr_params' participates in an unbounded cycle with 'bad_aliasing_budget_ptr_params_step' (uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape)}}
}

int bad_aliasing_budget_const_ptr_mut_ptr_step(safecpp::recursion_budget<16> next);
int bad_aliasing_budget_const_ptr_mut_ptr(const safecpp::recursion_budget<16>* b,
                                          safecpp::recursion_budget<16>* other) {
    *other = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b->try_descend(&next)) return 0;
    return 1 + bad_aliasing_budget_const_ptr_mut_ptr_step(next);  // expected-warning {{mutually recursive call to 'bad_aliasing_budget_const_ptr_mut_ptr_step' participates in an unbounded cycle with 'bad_aliasing_budget_const_ptr_mut_ptr' (uses recursion_budget 'next' not proven via try_descend() on all CFG paths)}}
}
int bad_aliasing_budget_const_ptr_mut_ptr_step(safecpp::recursion_budget<16> next) {
    return bad_aliasing_budget_const_ptr_mut_ptr(&next, &next);  // expected-warning {{mutually recursive call to 'bad_aliasing_budget_const_ptr_mut_ptr' participates in an unbounded cycle with 'bad_aliasing_budget_const_ptr_mut_ptr_step' (uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape)}}
}

int ok_non_aliasing_const_budget_ptr_params(const safecpp::recursion_budget<16>* b,
                                            const safecpp::recursion_budget<16>* other) {
    safecpp::recursion_budget<16> next;
    if (!b->try_descend(&next)) return 0;
    return 1 + ok_non_aliasing_const_budget_ptr_params(&next, other);
}

const unsigned* identity_const_ptr(const unsigned* p) { return p; }
unsigned bad_call_returned_alias_cast(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    const unsigned* q = identity_const_ptr(p);
    *const_cast<unsigned*>(q) = 2;
    return 1 + bad_call_returned_alias_cast(d - 1);  // expected-warning {{recursive call to 'bad_call_returned_alias_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_call_returned_alias_direct(unsigned d) {
    if (!d) return 0;
    *const_cast<unsigned*>(identity_const_ptr(&d)) = 2;
    return 1 + bad_call_returned_alias_direct(d - 1);  // expected-warning {{recursive call to 'bad_call_returned_alias_direct' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_call_returned_alias_chained(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    const unsigned* q = identity_const_ptr(identity_const_ptr(p));
    *const_cast<unsigned*>(q) = 2;
    return 1 + bad_call_returned_alias_chained(d - 1);  // expected-warning {{recursive call to 'bad_call_returned_alias_chained' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_call_returned_alias_read_only(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    const unsigned* q = identity_const_ptr(p);
    return *q ? 1 + ok_call_returned_alias_read_only(d - 1) : 0;
}

struct PtrBox {
    const unsigned* p;
};
PtrBox wrap_const_ptr(const unsigned* p) { return PtrBox{p}; }
unsigned bad_call_returned_ptr_box_cast(unsigned d) {
    if (!d) return 0;
    PtrBox b = wrap_const_ptr(&d);
    *const_cast<unsigned*>(b.p) = 2;
    return 1 + bad_call_returned_ptr_box_cast(d - 1);  // expected-warning {{recursive call to 'bad_call_returned_ptr_box_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

const safecpp::recursion_budget<16>* identity_budget_ptr(const safecpp::recursion_budget<16>* p) {
    return p;
}
int bad_call_returned_budget_alias_cast(const safecpp::recursion_budget<16>* b) {
    const safecpp::recursion_budget<16>* q = identity_budget_ptr(b);
    *const_cast<safecpp::recursion_budget<16>*>(q) = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b->try_descend(&next)) return 0;
    return 1 + bad_call_returned_budget_alias_cast(&next);  // expected-warning {{recursive call to 'bad_call_returned_budget_alias_cast' uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape}}
}

void bad_single_trivial_half_prvalue_arg() {
    (void)inner_half_arg(HalfFrame{});  // expected-warning {{outgoing argument (24000 bytes) exceeds stack frame limit (16384 bytes)}}
}

HalfFrame make_half_frame();
void bad_single_trivial_half_call_arg() {
    (void)inner_half_arg(make_half_frame());  // expected-warning {{outgoing argument (24000 bytes) exceeds stack frame limit (16384 bytes)}}
}

void consume_half_dtor(HalfCtorDtorTemp);
void ok_single_nontrivial_half_arg() {
    consume_half_dtor(HalfCtorDtorTemp{});
}

struct QuarterFrame {
    char bytes[6000];
};
int inner_quarter_arg(QuarterFrame);
void ok_sequential_quarter_arg_calls() {
    (void)inner_quarter_arg(QuarterFrame{});
    (void)inner_quarter_arg(QuarterFrame{});
}

const unsigned& identity_const_ref(const unsigned& x) { return x; }
unsigned bad_call_returned_ref_alias_cast(unsigned d) {
    if (!d) return 0;
    const unsigned& q = identity_const_ref(d);
    const_cast<unsigned&>(q) = 2;
    return 1 + bad_call_returned_ref_alias_cast(d - 1);  // expected-warning {{recursive call to 'bad_call_returned_ref_alias_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_call_returned_ref_alias_direct(unsigned d) {
    if (!d) return 0;
    const_cast<unsigned&>(identity_const_ref(d)) = 2;
    return 1 + bad_call_returned_ref_alias_direct(d - 1);  // expected-warning {{recursive call to 'bad_call_returned_ref_alias_direct' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_call_returned_ref_alias_chained(unsigned d) {
    if (!d) return 0;
    const unsigned& q = identity_const_ref(identity_const_ref(d));
    const_cast<unsigned&>(q) = 2;
    return 1 + bad_call_returned_ref_alias_chained(d - 1);  // expected-warning {{recursive call to 'bad_call_returned_ref_alias_chained' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_call_returned_ref_alias_read_only(unsigned d) {
    if (!d) return 0;
    const unsigned& q = identity_const_ref(d);
    return q ? 1 + ok_call_returned_ref_alias_read_only(d - 1) : 0;
}

const safecpp::recursion_budget<16>& identity_budget_ref(const safecpp::recursion_budget<16>& x) {
    return x;
}
int bad_call_returned_budget_ref_alias_cast(const safecpp::recursion_budget<16>& b) {
    const safecpp::recursion_budget<16>& q = identity_budget_ref(b);
    const_cast<safecpp::recursion_budget<16>&>(q) = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_call_returned_budget_ref_alias_cast(next);  // expected-warning {{recursive call to 'bad_call_returned_budget_ref_alias_cast' uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

int bad_try_descend_output_aliases_param(const safecpp::recursion_budget<16>& b,
                                         safecpp::recursion_budget<16>& other) {
    if (!safecpp::recursion_budget<16>::root().try_descend(&other)) return 0;
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_try_descend_output_aliases_param(next, next);  // expected-warning {{recursive call to 'bad_try_descend_output_aliases_param' uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

int bad_try_descend_output_stale_b(const safecpp::recursion_budget<16>& b,
                                   safecpp::recursion_budget<16>& other) {
    if (!b.try_descend(&other)) return 0;
    return 1 + bad_try_descend_output_stale_b(b, other);  // expected-warning {{recursive call to 'bad_try_descend_output_stale_b' uses recursion_budget 'other' not proven via try_descend() on all CFG paths}}
}

safecpp::recursion_budget<16>* external_mut_budget_ptr();
int bad_try_descend_unknown_output_ptr(const safecpp::recursion_budget<16>& b) {
    if (!safecpp::recursion_budget<16>::root().try_descend(external_mut_budget_ptr())) return 0;
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_try_descend_unknown_output_ptr(next);  // expected-warning {{recursive call to 'bad_try_descend_unknown_output_ptr' uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

int bad_erased_void_ptr_budget_cast(const safecpp::recursion_budget<16>& b, const void* p) {
    *const_cast<safecpp::recursion_budget<16>*>(
        static_cast<const safecpp::recursion_budget<16>*>(p)) =
        safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    const safecpp::recursion_budget<16>* q = &next;
    return 1 + bad_erased_void_ptr_budget_cast(next, q);  // expected-warning {{recursive call to 'bad_erased_void_ptr_budget_cast' uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

int bad_erased_void_ptr_cstyle_cast(const safecpp::recursion_budget<16>& b, void* p) {
    *(safecpp::recursion_budget<16>*)p = safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_erased_void_ptr_cstyle_cast(next, &next);  // expected-warning {{recursive call to 'bad_erased_void_ptr_cstyle_cast' uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape}}
}

int bad_try_create_output_aliases_param(const safecpp::recursion_budget<16>& b,
                                        safecpp::recursion_budget<16>& other) {
    if (!safecpp::recursion_budget<16>::try_create(16, &other)) return 0;
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_try_create_output_aliases_param(next, next);  // expected-warning {{recursive call to 'bad_try_create_output_aliases_param' uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

int bad_try_create_output_erased_ptr(const safecpp::recursion_budget<16>& b, void* p) {
    if (!safecpp::recursion_budget<16>::try_create(
            16, static_cast<safecpp::recursion_budget<16>*>(p))) {
        return 0;
    }
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_try_create_output_erased_ptr(next, &next);  // expected-warning {{recursive call to 'bad_try_create_output_erased_ptr' uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape}}
}

int ok_erased_void_ptr_read_only(const safecpp::recursion_budget<16>& b, const void* p) {
    (void)static_cast<const safecpp::recursion_budget<16>*>(p)->remaining();
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    const safecpp::recursion_budget<16>* q = &next;
    return 1 + ok_erased_void_ptr_read_only(next, q);
}

struct CopyCtorDefaultBigArg {
    CopyCtorDefaultBigArg();
    CopyCtorDefaultBigArg(const CopyCtorDefaultBigArg&, HugeTempFrame = {});
    CopyCtorDefaultBigArg(CopyCtorDefaultBigArg&&, HugeTempFrame = {});
};
void bad_copy_ctor_default_big_arg(const CopyCtorDefaultBigArg& s) {
    CopyCtorDefaultBigArg copy(s);  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
    (void)copy;
}
void bad_copy_ctor_explicit_big_arg(const CopyCtorDefaultBigArg& s) {
    CopyCtorDefaultBigArg copy(s, HugeTempFrame{});  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
    (void)copy;
}
void bad_move_ctor_default_big_arg(CopyCtorDefaultBigArg&& s) {
    CopyCtorDefaultBigArg moved(static_cast<CopyCtorDefaultBigArg&&>(s));  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
    (void)moved;
}
void ok_ordinary_copy_ctor(const HalfFrame& a) {
    HalfFrame c(a);
    (void)c;
}
void ok_ordinary_move_ctor(HalfFrame&& b) {
    HalfFrame d(static_cast<HalfFrame&&>(b));
    (void)d;
}

int bad_erased_void_ptr_functional_cast(const safecpp::recursion_budget<16>& b, void* p) {
    using BPtr = safecpp::recursion_budget<16>*;
    BPtr q = BPtr(p);
    reset_budget_ptr(q);
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_erased_void_ptr_functional_cast(next, &next);  // expected-warning {{recursive call to 'bad_erased_void_ptr_functional_cast' uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape}}
}

int bad_erased_void_ptr_functional_cast_step(safecpp::recursion_budget<16> next);
int bad_erased_void_ptr_functional_cast_isolated(const safecpp::recursion_budget<16>& b, void* p) {
    using BPtr = safecpp::recursion_budget<16>*;
    reset_budget_ptr(BPtr(p));
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_erased_void_ptr_functional_cast_step(next);  // expected-warning {{mutually recursive call to 'bad_erased_void_ptr_functional_cast_step' participates in an unbounded cycle with 'bad_erased_void_ptr_functional_cast_isolated' (uses recursion_budget 'next' not proven via try_descend() on all CFG paths)}}
}
int bad_erased_void_ptr_functional_cast_step(safecpp::recursion_budget<16> next) {
    return bad_erased_void_ptr_functional_cast_isolated(next, &next);  // expected-warning {{mutually recursive call to 'bad_erased_void_ptr_functional_cast_isolated' participates in an unbounded cycle with 'bad_erased_void_ptr_functional_cast_step' (uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape)}}
}

int bad_erased_void_ptr_bit_cast_step(safecpp::recursion_budget<16> next);
int bad_erased_void_ptr_bit_cast(const safecpp::recursion_budget<16>& b, void* p) {
    using BPtr = safecpp::recursion_budget<16>*;
    reset_budget_ptr(__builtin_bit_cast(BPtr, p));
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_erased_void_ptr_bit_cast_step(next);  // expected-warning {{mutually recursive call to 'bad_erased_void_ptr_bit_cast_step' participates in an unbounded cycle with 'bad_erased_void_ptr_bit_cast' (uses recursion_budget 'next' not proven via try_descend() on all CFG paths)}}
}
int bad_erased_void_ptr_bit_cast_step(safecpp::recursion_budget<16> next) {
    return bad_erased_void_ptr_bit_cast(next, &next);  // expected-warning {{mutually recursive call to 'bad_erased_void_ptr_bit_cast' participates in an unbounded cycle with 'bad_erased_void_ptr_bit_cast_step' (uses recursion_budget 'next' invalidated by an earlier mutable alias or pointer escape)}}
}

int ok_erased_void_ptr_const_functional_cast(const safecpp::recursion_budget<16>& b,
                                             const void* p) {
    using BCPtr = const safecpp::recursion_budget<16>*;
    (void)BCPtr(p)->remaining();
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    const safecpp::recursion_budget<16>* q = &next;
    return 1 + ok_erased_void_ptr_const_functional_cast(next, q);
}

unsigned bad_ptr_to_int_reinterpret_roundtrip(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    auto bits = reinterpret_cast<__UINTPTR_TYPE__>(p);
    *reinterpret_cast<unsigned*>(bits) = 2;
    return 1 + bad_ptr_to_int_reinterpret_roundtrip(d - 1);  // expected-warning {{recursive call to 'bad_ptr_to_int_reinterpret_roundtrip' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_ptr_to_int_cstyle_roundtrip(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    auto bits = (__UINTPTR_TYPE__)p;
    *(unsigned*)bits = 2;
    return 1 + bad_ptr_to_int_cstyle_roundtrip(d - 1);  // expected-warning {{recursive call to 'bad_ptr_to_int_cstyle_roundtrip' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_ptr_to_int_functional_roundtrip(unsigned d) {
    if (!d) return 0;
    using UIntPtr = __UINTPTR_TYPE__;
    const unsigned* p = &d;
    auto bits = UIntPtr(p);
    *reinterpret_cast<unsigned*>(bits) = 2;
    return 1 + bad_ptr_to_int_functional_roundtrip(d - 1);  // expected-warning {{recursive call to 'bad_ptr_to_int_functional_roundtrip' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_ptr_to_int_bit_cast_roundtrip(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    auto bits = __builtin_bit_cast(__UINTPTR_TYPE__, p);
    *reinterpret_cast<unsigned*>(bits) = 2;
    return 1 + bad_ptr_to_int_bit_cast_roundtrip(d - 1);  // expected-warning {{recursive call to 'bad_ptr_to_int_bit_cast_roundtrip' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_void_ptr_to_int_chained_roundtrip(unsigned d) {
    if (!d) return 0;
    const void* vp = &d;
    auto bits = reinterpret_cast<__UINTPTR_TYPE__>(vp);
    *reinterpret_cast<unsigned*>(bits) = 2;
    return 1 + bad_void_ptr_to_int_chained_roundtrip(d - 1);  // expected-warning {{recursive call to 'bad_void_ptr_to_int_chained_roundtrip' has no bounded depth guard or safecpp::recursion_budget descent}}
}

int bad_budget_ptr_to_int_roundtrip(safecpp::recursion_budget<16> b) {
    const safecpp::recursion_budget<16>* p = &b;
    auto bits = reinterpret_cast<__UINTPTR_TYPE__>(p);
    *reinterpret_cast<safecpp::recursion_budget<16>*>(bits) =
        safecpp::recursion_budget<16>::root();
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return 1 + bad_budget_ptr_to_int_roundtrip(next);  // expected-warning {{recursive call to 'bad_budget_ptr_to_int_roundtrip' uses recursion_budget 'next' not proven via try_descend() on all CFG paths}}
}

unsigned ok_ptr_to_bool_cast_depth(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    if (static_cast<bool>(p)) return 1 + ok_ptr_to_bool_cast_depth(d - 1);
    return 0;
}

struct VariadicCtor {
    VariadicCtor();
    VariadicCtor(int, ...);
    VariadicCtor(const VariadicCtor&, ...);
};
void bad_variadic_ctor_huge_arg() {
    VariadicCtor s(0, HugeTempFrame{});  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
    (void)s;
}
void bad_variadic_ctor_half_arg() {
    VariadicCtor s(0, HalfFrame{});  // expected-warning {{outgoing argument (24000 bytes) exceeds stack frame limit (16384 bytes)}}
    (void)s;
}
void bad_variadic_copy_ctor_half_arg(const VariadicCtor& s) {
    VariadicCtor copy(s, HalfFrame{});  // expected-warning {{outgoing argument (24000 bytes) exceeds stack frame limit (16384 bytes)}}
    (void)copy;
}

void* operator new(__SIZE_TYPE__, HalfFrame);
void operator delete(void*, HalfFrame);
void bad_placement_new_trivial_half_arg() {
    int* p = new (HalfFrame{}) int;  // expected-warning {{outgoing argument (24000 bytes) exceeds stack frame limit (16384 bytes)}}
    (void)p;
}

void* operator new(__SIZE_TYPE__, HalfOverlapArg);
void operator delete(void*, HalfOverlapArg);
void ok_placement_new_nontrivial_half_arg() {
    int* p = new (HalfOverlapArg{}) int;
    (void)p;
}

struct ConstRefPlacementTag {};
void* operator new(__SIZE_TYPE__, const HalfFrame&, ConstRefPlacementTag);
void operator delete(void*, const HalfFrame&, ConstRefPlacementTag);
void ok_placement_new_const_ref_half_arg() {
    int* p = new (HalfFrame{}, ConstRefPlacementTag{}) int;
    (void)p;
}

struct VariadicPlacementTag {};
void* operator new(__SIZE_TYPE__, VariadicPlacementTag, ...);
void operator delete(void*, VariadicPlacementTag, ...);
void bad_placement_new_variadic_half_arg() {
    int* p = new (VariadicPlacementTag{}, HalfFrame{}) int;  // expected-warning {{outgoing argument (24000 bytes) exceeds stack frame limit (16384 bytes)}}
    (void)p;
}

void* operator new(__SIZE_TYPE__, int*) noexcept;
void ok_placement_new_ptr_arg() {
    int buf = 0;
    int* p = new (&buf) int;
    (void)p;
}

#if defined(__cpp_exceptions)
void may_throw_catch_test();
void no_throw_catch_test() noexcept;

int bad_try_catch_rec() {
    try {
        may_throw_catch_test();
    } catch (...) {
        return 1 + bad_try_catch_rec();  // expected-warning {{recursive call to 'bad_try_catch_rec' has no bounded depth guard or safecpp::recursion_budget descent}}
    }
    return 0;
}

int bad_nested_try_catch_rec() {
    try {
        try {
            may_throw_catch_test();
        } catch (int) {
            return 0;
        }
    } catch (...) {
        return 1 + bad_nested_try_catch_rec();  // expected-warning {{recursive call to 'bad_nested_try_catch_rec' has no bounded depth guard or safecpp::recursion_budget descent}}
    }
    return 0;
}

int bad_try_catch_cond_no_descent(int d) {
    try {
        if (d <= 0) return 0;
        may_throw_catch_test();
        return 1 + bad_try_catch_cond_no_descent(d - 1);
    } catch (...) {
        return 1 + bad_try_catch_cond_no_descent(d);  // expected-warning {{recursive call to 'bad_try_catch_cond_no_descent' has no bounded depth guard or safecpp::recursion_budget descent}}
    }
}

int ok_try_catch_noexcept_unreachable() {
    try {
        no_throw_catch_test();
    } catch (...) {
        return 1 + ok_try_catch_noexcept_unreachable();
    }
    return 0;
}

void save_ref_and_throw(int& r);
void bump_saved_ref();
int bad_try_catch_save_and_throw(int d) {
    try {
        save_ref_and_throw(d);
    } catch (...) {
        if (d <= 0) return 0;
        bump_saved_ref();
        return 1 + bad_try_catch_save_and_throw(d - 1);  // expected-warning {{recursive call to 'bad_try_catch_save_and_throw' has no bounded depth guard or safecpp::recursion_budget descent}}
    }
    return 0;
}
#endif

struct HugeCondCtorDtor {
    char bytes[32768];
    explicit HugeCondCtorDtor(int);
    explicit HugeCondCtorDtor(HugeTempFrame);
    bool ok() const;
    ~HugeCondCtorDtor();
};
HugeCondCtorDtor* ok_new_conditional_prvalue(bool c) {
    return new HugeCondCtorDtor(c ? HugeCondCtorDtor(1) : HugeCondCtorDtor(2));
}
HugeCondCtorDtor* ok_new_nested_conditional_prvalue(bool c1, bool c2) {
    return new HugeCondCtorDtor(
        c1 ? HugeCondCtorDtor(1) : (c2 ? HugeCondCtorDtor(2) : HugeCondCtorDtor(3)));
}
HugeCondCtorDtor ok_return_conditional_prvalue(bool c) {
    return c ? HugeCondCtorDtor(1) : HugeCondCtorDtor(2);
}
HugeCondCtorDtor* bad_new_conditional_cond_temp() {
    return new HugeCondCtorDtor(HugeCondCtorDtor(0).ok() ? HugeCondCtorDtor(1) : HugeCondCtorDtor(2));  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}
HugeCondCtorDtor* bad_new_conditional_arg_temp(bool c) {
    return new HugeCondCtorDtor(c ? HugeCondCtorDtor(HugeTempFrame{}) : HugeCondCtorDtor(2));  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
}
void bad_discarded_conditional_prvalue(bool c) {
    (void)(c ? HugeCondCtorDtor(1) : HugeCondCtorDtor(2));  // expected-warning 2 {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}
void bad_pass_conditional_half_prvalue(bool c) {
    (void)inner_half_arg(c ? HalfFrame{} : HalfFrame{});  // expected-warning {{outgoing argument (24000 bytes) exceeds stack frame limit (16384 bytes)}}
}

#if defined(__cpp_exceptions)
void ok_throw_huge_ctor() {
    throw HugeCtorDtorTemp{};
}
void ok_throw_huge_pod() {
    throw HugeTempFrame{};
}
void ok_throw_make_huge() {
    throw make_huge_temp();
}
struct SmallWithHugeCtorArg {
    explicit SmallWithHugeCtorArg(HugeCtorDtorTemp);
};
void bad_throw_wrapper_huge_arg() {
    throw SmallWithHugeCtorArg(HugeCtorDtorTemp{});  // expected-warning {{outgoing argument (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}
void bad_throw_comma_discarded_huge() {
    throw ((void)HugeCtorDtorTemp{}, 1);  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}
#endif

// ---------------------------------------------------------------------------
// Round 35 regressions
// ---------------------------------------------------------------------------
[[noreturn]] void stop_noreturn_noexcept_test() noexcept;
void normal_noexcept_fn() noexcept;
void may_throw_temp_test();

#if !defined(__cpp_exceptions)
void ok_unreachable_temp_dtor_before_noreturn();
struct UnreachTemp {
    UnreachTemp();
    ~UnreachTemp() { ok_unreachable_temp_dtor_before_noreturn(); }
};
void ok_unreachable_temp_dtor_before_noreturn() {
    (UnreachTemp{}, stop_noreturn_noexcept_test());
}

void ok_unreachable_ref_temp_before_noreturn();
struct UnreachRefTemp {
    UnreachRefTemp();
    ~UnreachRefTemp() { ok_unreachable_ref_temp_before_noreturn(); }
};
void ok_unreachable_ref_temp_before_noreturn() {
    const UnreachRefTemp& r = UnreachRefTemp{};
    (void)r;
    stop_noreturn_noexcept_test();
}

void ok_short_circuit_temp_dtor();
struct UnreachShortTemp {
    UnreachShortTemp();
    bool ok() const noexcept;
    ~UnreachShortTemp() { ok_short_circuit_temp_dtor(); }
};
void ok_short_circuit_temp_dtor() {
    if (false && UnreachShortTemp{}.ok()) normal_noexcept_fn();
}
#endif

void bad_reachable_temp_dtor();
struct ReachTemp {
    ReachTemp();
    ~ReachTemp() { bad_reachable_temp_dtor(); }  // expected-warning {{recursive call to 'bad_reachable_temp_dtor'}}
};
void bad_reachable_temp_dtor() {
    (ReachTemp{}, normal_noexcept_fn());  // expected-warning {{mutually recursive call to '~ReachTemp' participates in an unbounded cycle with 'bad_reachable_temp_dtor' (via implicit destructor '~ReachTemp' has no bounded depth guard)}}
}

void bad_reachable_ref_temp();
struct ReachRefTemp {
    ReachRefTemp();
    ~ReachRefTemp() { bad_reachable_ref_temp(); }  // expected-warning {{recursive call to 'bad_reachable_ref_temp'}}
};
void bad_reachable_ref_temp() {
    const ReachRefTemp& r = ReachRefTemp{};  // expected-warning {{mutually recursive call to '~ReachRefTemp' participates in an unbounded cycle with 'bad_reachable_ref_temp' (via implicit destructor '~ReachRefTemp' has no bounded depth guard)}}
    (void)r;
    normal_noexcept_fn();
}

#if defined(__cpp_exceptions)
void bad_unwinding_temp_dtor_before_noreturn();
struct UnwindTemp {
    UnwindTemp();
    ~UnwindTemp() { bad_unwinding_temp_dtor_before_noreturn(); }  // expected-warning {{recursive call to 'bad_unwinding_temp_dtor_before_noreturn'}}
};
void bad_unwinding_temp_dtor_before_noreturn() {
    (UnwindTemp{}, may_throw_temp_test(), stop_noreturn_noexcept_test());  // expected-warning {{mutually recursive call to '~UnwindTemp' participates in an unbounded cycle with 'bad_unwinding_temp_dtor_before_noreturn' (via implicit destructor '~UnwindTemp' has no bounded depth guard)}}
}

void ok_unreachable_temp_dtor_before_noexcept_noreturn();
struct OkNoexceptTemp {
    OkNoexceptTemp();
    ~OkNoexceptTemp() { ok_unreachable_temp_dtor_before_noexcept_noreturn(); }
};
void ok_unreachable_temp_dtor_before_noexcept_noreturn() {
    (OkNoexceptTemp{}, stop_noreturn_noexcept_test());
}
#endif

void ok_delete_static_cast_null();
struct NullDelRec {
    ~NullDelRec() { ok_delete_static_cast_null(); }
};
void ok_delete_static_cast_null() {
    delete static_cast<NullDelRec*>(nullptr);
}

void ok_delete_array_static_cast_null();
struct NullDelArrRec {
    ~NullDelArrRec() { ok_delete_array_static_cast_null(); }
};
void ok_delete_array_static_cast_null() {
    delete[] static_cast<NullDelArrRec*>(nullptr);
}

void ok_delete_constexpr_null();
struct NullDelConstexprRec {
    ~NullDelConstexprRec() { ok_delete_constexpr_null(); }
};
void ok_delete_constexpr_null() {
    constexpr NullDelConstexprRec* p = nullptr;
    delete p;
}

void ok_in_class_init_delete_null();
struct NullDelInitRec {
    ~NullDelInitRec() { ok_in_class_init_delete_null(); }
};
struct NullDelInitWrap {
    int n = (delete static_cast<NullDelInitRec*>(nullptr), 0);
};
void ok_in_class_init_delete_null() {
    NullDelInitWrap w;
    (void)w;
}

struct UnknownDelRec;
void bad_delete_unknown_ptr(UnknownDelRec* p);
struct UnknownDelRec {
    ~UnknownDelRec() { bad_delete_unknown_ptr(nullptr); }  // expected-warning {{recursive call to 'bad_delete_unknown_ptr'}}
};
void bad_delete_unknown_ptr(UnknownDelRec* p) {
    delete p;  // expected-warning {{mutually recursive call to '~UnknownDelRec' participates in an unbounded cycle with 'bad_delete_unknown_ptr' (via implicit destructor '~UnknownDelRec' has no bounded depth guard)}}
}

void sink_six_int_eight_double(int, int, int, int, int, int, double, double, double, double,
                               double, double, double, double);
void ok_six_int_eight_double_args() {
    sink_six_int_eight_double(1, 2, 3, 4, 5, 6, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0);
}

void sink_many_ints(int, ...);
void sink_many_doubles(double, ...);
struct ManyCtorArgs {
    ManyCtorArgs(int, ...);
};
#define SC_A10(x) x, x, x, x, x, x, x, x, x, x
#define SC_A100(x) \
    SC_A10(x), SC_A10(x), SC_A10(x), SC_A10(x), SC_A10(x), SC_A10(x), SC_A10(x), SC_A10(x), \
        SC_A10(x), SC_A10(x)
#define SC_A1000(x) \
    SC_A100(x), SC_A100(x), SC_A100(x), SC_A100(x), SC_A100(x), SC_A100(x), SC_A100(x), \
        SC_A100(x), SC_A100(x), SC_A100(x)
#define SC_A2200(x) SC_A1000(x), SC_A1000(x), SC_A100(x), SC_A100(x)

void ok_many_args_under_limit() {
    sink_many_ints(SC_A100(1));
}
void bad_many_int_args() {  // expected-warning {{stack frame size of 'bad_many_int_args' (17552 bytes) exceeds limit (16384 bytes)}}
    sink_many_ints(SC_A2200(1));
}
void bad_many_double_args() {  // expected-warning {{stack frame size of 'bad_many_double_args' (17536 bytes) exceeds limit (16384 bytes)}}
    sink_many_doubles(SC_A2200(1.0));
}
void bad_many_ctor_args() {  // expected-warning {{stack frame size of 'bad_many_ctor_args' (17561 bytes) exceeds limit (16384 bytes)}}
    ManyCtorArgs m(SC_A2200(1));
    (void)m;
}
#undef SC_A2200
#undef SC_A1000
#undef SC_A100
#undef SC_A10

// ---------------------------------------------------------------------------
// Round 36 regressions
// ---------------------------------------------------------------------------
// Finding 1: virtual override call edges.
struct VirtBase {
    virtual ~VirtBase() = default;
    virtual int run() { return 0; }
};
int bad_virtual_ref_cycle(VirtBase& b) {
    return b.run();  // expected-warning {{mutually recursive call to 'run' participates in an unbounded cycle with 'bad_virtual_ref_cycle'}}
}
struct VirtDerived : VirtBase {
    int run() override {
        return 1 + bad_virtual_ref_cycle(*this);  // expected-warning {{mutually recursive call to 'bad_virtual_ref_cycle' participates in an unbounded cycle with 'run'}}
    }
};

struct VirtPureBase {
    virtual ~VirtPureBase() = default;
    virtual int step() = 0;
};
struct VirtMid : VirtPureBase {
    int step() override;  // out-of-line
};
int bad_virtual_pure_multilevel_cycle(VirtPureBase& b) {
    return b.step();  // expected-warning {{mutually recursive call to 'step' participates in an unbounded cycle with 'bad_virtual_pure_multilevel_cycle'}}
}
struct VirtLeaf : VirtMid {
    int step() override {
        return 1 + bad_virtual_pure_multilevel_cycle(*this);  // expected-warning {{mutually recursive call to 'bad_virtual_pure_multilevel_cycle' participates in an unbounded cycle with 'step'}}
    }
};

struct DelVirtBase {
    virtual ~DelVirtBase() = default;
};
void bad_virtual_delete_cycle(DelVirtBase* p) {
    delete p;  // expected-warning {{mutually recursive call to '~DelVirtDerived' participates in an unbounded cycle with 'bad_virtual_delete_cycle'}}
}
struct DelVirtDerived : DelVirtBase {
    ~DelVirtDerived() override {
        bad_virtual_delete_cycle(nullptr);  // expected-warning {{mutually recursive call to 'bad_virtual_delete_cycle' participates in an unbounded cycle with '~DelVirtDerived'}}
    }
};

struct ExplicitVirtBase {
    virtual ~ExplicitVirtBase() = default;
};
void bad_virtual_explicit_dtor_cycle(ExplicitVirtBase* p) {
    p->~ExplicitVirtBase();  // expected-warning {{mutually recursive call to '~ExplicitVirtDerived' participates in an unbounded cycle with 'bad_virtual_explicit_dtor_cycle'}}
}
struct ExplicitVirtDerived : ExplicitVirtBase {
    ~ExplicitVirtDerived() override {
        bad_virtual_explicit_dtor_cycle(nullptr);  // expected-warning {{mutually recursive call to 'bad_virtual_explicit_dtor_cycle' participates in an unbounded cycle with '~ExplicitVirtDerived'}}
    }
};

struct QualVirtBase {
    virtual ~QualVirtBase() = default;
    virtual int run() { return 0; }
};
int ok_virtual_qualified_call(QualVirtBase& b) {
    return b.QualVirtBase::run();
}
struct QualVirtDerived : QualVirtBase {
    int run() override { return 1 + ok_virtual_qualified_call(*this); }
};

struct ValVirtBase {
    virtual ~ValVirtBase() = default;
    virtual int run() { return 0; }
};
int ok_virtual_value_receiver() {
    ValVirtBase b;
    return b.run();
}
struct ValVirtDerived : ValVirtBase {
    int run() override { return 1 + ok_virtual_value_receiver(); }
};

struct SibVirtBase {
    virtual ~SibVirtBase() = default;
    virtual int run() { return 0; }
};
struct SibVirtA : SibVirtBase {
    int run() override { return 0; }
};
int ok_virtual_sibling_ref(SibVirtA& a) {
    return a.run();
}
struct SibVirtB : SibVirtBase {
    SibVirtA a;
    int run() override { return 1 + ok_virtual_sibling_ref(a); }
};

struct BudgetVirtBase {
    virtual ~BudgetVirtBase() = default;
    virtual int run(safecpp::recursion_budget<16> b) = 0;
};
int ok_virtual_budget_descent(BudgetVirtBase& obj, safecpp::recursion_budget<16> b) {
    safecpp::recursion_budget<16> next;
    if (!b.try_descend(&next)) return 0;
    return obj.run(next);
}
struct BudgetVirtDerived : BudgetVirtBase {
    int run(safecpp::recursion_budget<16> b) override {
        return 1 + ok_virtual_budget_descent(*this, b);
    }
};

// Finding 2: reachability of implicit member/base destruction in user-defined dtors.
#if !defined(__cpp_exceptions)
void ok_dtor_noreturn_member();
struct NoRetMem {
    ~NoRetMem() { ok_dtor_noreturn_member(); }
};
struct NoRetMemOwner {
    NoRetMem m;
    ~NoRetMemOwner() { stop_noreturn_noexcept_test(); }
};
void ok_dtor_noreturn_member() {
    NoRetMemOwner o;
    (void)o;
}

void ok_dtor_noreturn_base();
struct NoRetBase {
    ~NoRetBase() { ok_dtor_noreturn_base(); }
};
struct NoRetBaseOwner : NoRetBase {
    ~NoRetBaseOwner() { stop_noreturn_noexcept_test(); }
};
void ok_dtor_noreturn_base() {
    NoRetBaseOwner o;
    (void)o;
}

void ok_dtor_noreturn_array_member();
struct NoRetArrMem {
    ~NoRetArrMem() { ok_dtor_noreturn_array_member(); }
};
struct NoRetArrOwner {
    NoRetArrMem arr[2];
    ~NoRetArrOwner() { stop_noreturn_noexcept_test(); }
};
void ok_dtor_noreturn_array_member() {
    NoRetArrOwner o;
    (void)o;
}
#endif

void bad_dtor_normal_member();
struct NormMem {
    ~NormMem() { bad_dtor_normal_member(); }  // expected-warning {{mutually recursive call to 'bad_dtor_normal_member' participates in an unbounded cycle with '~NormMem'}}
};
struct NormMemOwner {
    NormMem m;
    ~NormMemOwner() {}  // expected-warning {{mutually recursive call to '~NormMem' participates in an unbounded cycle with '~NormMemOwner'}}
};
void bad_dtor_normal_member() {
    NormMemOwner o;  // expected-warning {{mutually recursive call to '~NormMemOwner' participates in an unbounded cycle with 'bad_dtor_normal_member'}}
    (void)o;
}

void bad_dtor_normal_base();
struct NormBase {
    ~NormBase() { bad_dtor_normal_base(); }  // expected-warning {{mutually recursive call to 'bad_dtor_normal_base' participates in an unbounded cycle with '~NormBase'}}
};
struct NormBaseOwner : NormBase {
    ~NormBaseOwner() {}  // expected-warning {{mutually recursive call to '~NormBase' participates in an unbounded cycle with '~NormBaseOwner'}}
};
void bad_dtor_normal_base() {
    NormBaseOwner o;  // expected-warning {{mutually recursive call to '~NormBaseOwner' participates in an unbounded cycle with 'bad_dtor_normal_base'}}
    (void)o;
}

void bad_dtor_normal_array_member();
struct NormArrMem {
    ~NormArrMem() { bad_dtor_normal_array_member(); }  // expected-warning {{mutually recursive call to 'bad_dtor_normal_array_member' participates in an unbounded cycle with '~NormArrMem'}}
};
struct NormArrOwner {
    NormArrMem arr[2];
    ~NormArrOwner() {}  // expected-warning {{mutually recursive call to '~NormArrMem' participates in an unbounded cycle with '~NormArrOwner'}}
};
void bad_dtor_normal_array_member() {
    NormArrOwner o;  // expected-warning {{mutually recursive call to '~NormArrOwner' participates in an unbounded cycle with 'bad_dtor_normal_array_member'}}
    (void)o;
}

#if defined(__cpp_exceptions)
void ok_dtor_noexcept_noreturn_member();
struct NoexceptNoRetMem {
    ~NoexceptNoRetMem() { ok_dtor_noexcept_noreturn_member(); }
};
struct NoexceptNoRetOwner {
    NoexceptNoRetMem m;
    ~NoexceptNoRetOwner() { stop_noreturn_noexcept_test(); }
};
void ok_dtor_noexcept_noreturn_member() {
    NoexceptNoRetOwner o;
    (void)o;
}

void bad_dtor_throwing_member();
struct ThrowMem {
    ~ThrowMem() { bad_dtor_throwing_member(); }  // expected-warning {{mutually recursive call to 'bad_dtor_throwing_member' participates in an unbounded cycle with '~ThrowMem'}}
};
struct ThrowMemOwner {
    ThrowMem m;
    ~ThrowMemOwner() {  // expected-warning {{mutually recursive call to '~ThrowMem' participates in an unbounded cycle with '~ThrowMemOwner'}}
        may_throw_temp_test();
        stop_noreturn_noexcept_test();
    }
};
void bad_dtor_throwing_member() {
    ThrowMemOwner o;  // expected-warning {{mutually recursive call to '~ThrowMemOwner' participates in an unbounded cycle with 'bad_dtor_throwing_member'}}
    (void)o;
}

void bad_dtor_throwing_base();
struct ThrowBase {
    ~ThrowBase() { bad_dtor_throwing_base(); }  // expected-warning {{mutually recursive call to 'bad_dtor_throwing_base' participates in an unbounded cycle with '~ThrowBase'}}
};
struct ThrowBaseOwner : ThrowBase {
    ~ThrowBaseOwner() {  // expected-warning {{mutually recursive call to '~ThrowBase' participates in an unbounded cycle with '~ThrowBaseOwner'}}
        may_throw_temp_test();
        stop_noreturn_noexcept_test();
    }
};
void bad_dtor_throwing_base() {
    ThrowBaseOwner o;  // expected-warning {{mutually recursive call to '~ThrowBaseOwner' participates in an unbounded cycle with 'bad_dtor_throwing_base'}}
    (void)o;
}

struct LocalThrowDtor {
    ~LocalThrowDtor() noexcept(false) { throw 1; }
};
void bad_dtor_throwing_local_dtor();
struct ThrowLocalMem {
    ~ThrowLocalMem() { bad_dtor_throwing_local_dtor(); }  // expected-warning {{mutually recursive call to 'bad_dtor_throwing_local_dtor' participates in an unbounded cycle with '~ThrowLocalMem'}}
};
struct ThrowLocalDtorOwner {
    ThrowLocalMem m;
    ~ThrowLocalDtorOwner() {  // expected-warning {{mutually recursive call to '~ThrowLocalMem' participates in an unbounded cycle with '~ThrowLocalDtorOwner'}}
        { LocalThrowDtor local; (void)local; }
        stop_noreturn_noexcept_test();
    }
};
void bad_dtor_throwing_local_dtor() {
    ThrowLocalDtorOwner o;  // expected-warning {{mutually recursive call to '~ThrowLocalDtorOwner' participates in an unbounded cycle with 'bad_dtor_throwing_local_dtor'}}
    (void)o;
}

void bad_dtor_throwing_temp_dtor();
struct ThrowTempMem {
    ~ThrowTempMem() { bad_dtor_throwing_temp_dtor(); }  // expected-warning {{mutually recursive call to 'bad_dtor_throwing_temp_dtor' participates in an unbounded cycle with '~ThrowTempMem'}}
};
struct ThrowTempDtorOwner {
    ThrowTempMem m;
    ~ThrowTempDtorOwner() {  // expected-warning {{mutually recursive call to '~ThrowTempMem' participates in an unbounded cycle with '~ThrowTempDtorOwner'}}
        (void)LocalThrowDtor{};
        stop_noreturn_noexcept_test();
    }
};
void bad_dtor_throwing_temp_dtor() {
    ThrowTempDtorOwner o;  // expected-warning {{mutually recursive call to '~ThrowTempDtorOwner' participates in an unbounded cycle with 'bad_dtor_throwing_temp_dtor'}}
    (void)o;
}

void bad_dtor_throwing_array_local_dtor();
struct ThrowArrLocalMem {
    ~ThrowArrLocalMem() { bad_dtor_throwing_array_local_dtor(); }  // expected-warning {{mutually recursive call to 'bad_dtor_throwing_array_local_dtor' participates in an unbounded cycle with '~ThrowArrLocalMem'}}
};
struct ThrowArrLocalDtorOwner {
    ThrowArrLocalMem m;
    ~ThrowArrLocalDtorOwner() {  // expected-warning {{mutually recursive call to '~ThrowArrLocalMem' participates in an unbounded cycle with '~ThrowArrLocalDtorOwner'}}
        { LocalThrowDtor arr[2]; (void)arr; }
        stop_noreturn_noexcept_test();
    }
};
void bad_dtor_throwing_array_local_dtor() {
    ThrowArrLocalDtorOwner o;  // expected-warning {{mutually recursive call to '~ThrowArrLocalDtorOwner' participates in an unbounded cycle with 'bad_dtor_throwing_array_local_dtor'}}
    (void)o;
}
#endif

// Round 36 Sol follow-up: implicit/defaulted derived virtual destructors.
struct ImplVirtDelBase {
    virtual ~ImplVirtDelBase() = default;
};
void bad_virtual_delete_implicit_dtor(ImplVirtDelBase* p);
struct ImplVirtDelMem {
    ~ImplVirtDelMem() {
        bad_virtual_delete_implicit_dtor(nullptr);  // expected-warning {{mutually recursive call to 'bad_virtual_delete_implicit_dtor' participates in an unbounded cycle with '~ImplVirtDelMem'}}
    }
};
struct ImplVirtDelDerived : ImplVirtDelBase {
    ImplVirtDelMem m;
};
void bad_virtual_delete_implicit_dtor(ImplVirtDelBase* p) {
    delete p;  // expected-warning {{mutually recursive call to '~ImplVirtDelMem' participates in an unbounded cycle with 'bad_virtual_delete_implicit_dtor'}}
}

struct MultiImplVirtBase {
    virtual ~MultiImplVirtBase() = default;
};
struct MultiImplVirtMid : MultiImplVirtBase {};
void bad_virtual_delete_multilevel_implicit_dtor(MultiImplVirtBase* p);
struct MultiImplVirtMem {
    ~MultiImplVirtMem() {
        bad_virtual_delete_multilevel_implicit_dtor(nullptr);  // expected-warning {{mutually recursive call to 'bad_virtual_delete_multilevel_implicit_dtor' participates in an unbounded cycle with '~MultiImplVirtMem'}}
    }
};
struct MultiImplVirtLeaf : MultiImplVirtMid {
    MultiImplVirtMem m;
};
void bad_virtual_delete_multilevel_implicit_dtor(MultiImplVirtBase* p) {
    delete p;  // expected-warning {{mutually recursive call to '~MultiImplVirtMem' participates in an unbounded cycle with 'bad_virtual_delete_multilevel_implicit_dtor'}}
}

struct QualImplVirtBase {
    virtual ~QualImplVirtBase() = default;
};
void ok_qualified_base_dtor_with_implicit_derived(QualImplVirtBase* p);
struct QualImplVirtMem {
    ~QualImplVirtMem() { ok_qualified_base_dtor_with_implicit_derived(nullptr); }
};
struct QualImplVirtDerived : QualImplVirtBase {
    QualImplVirtMem m;
};
void ok_qualified_base_dtor_with_implicit_derived(QualImplVirtBase* p) {
    p->QualImplVirtBase::~QualImplVirtBase();
}

// ---------------------------------------------------------------------------
// Round 37 regressions
// ---------------------------------------------------------------------------
// Finding 1: const-pointer aliases stored in aggregate fields / paren init.
unsigned bad_const_ptr_aggregate_const_cast_escape(unsigned d) {
    if (!d) return 0;
    struct Holder {
        const unsigned* p;
    };
    Holder h{&d};
    *const_cast<unsigned*>(h.p) = 2;
    return 1 + bad_const_ptr_aggregate_const_cast_escape(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_aggregate_const_cast_escape' has no bounded depth guard or safecpp::recursion_budget descent}}
}

#if __cplusplus >= 202002L
unsigned bad_const_ptr_paren_init_cast_escape(unsigned d) {
    if (!d) return 0;
    struct Holder {
        const unsigned* p;
    };
    Holder h(&d);
    *const_cast<unsigned*>(h.p) = 2;
    return 1 + bad_const_ptr_paren_init_cast_escape(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_paren_init_cast_escape' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_const_ptr_paren_init_from_var_escape(unsigned d) {
    if (!d) return 0;
    struct Holder {
        const unsigned* p;
    };
    const unsigned* p = &d;
    Holder h(p);
    *const_cast<unsigned*>(h.p) = 2;
    return 1 + bad_const_ptr_paren_init_from_var_escape(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_paren_init_from_var_escape' has no bounded depth guard or safecpp::recursion_budget descent}}
}
#endif

unsigned bad_const_ptr_const_ref_param_aggregate_cast(const unsigned& d) {
    if (!d) return 0;
    struct Holder {
        const unsigned* p;
    };
    Holder h{&d};
    *const_cast<unsigned*>(h.p) = 2;
    return 1 + bad_const_ptr_const_ref_param_aggregate_cast(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_const_ref_param_aggregate_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

void read_const_u32_ptr(const unsigned* p);
unsigned ok_const_ptr_direct_call_read(unsigned d) {
    if (!d) return 0;
    read_const_u32_ptr(&d);
    return 1 + ok_const_ptr_direct_call_read(d - 1);  // expected-warning {{recursive call to 'ok_const_ptr_direct_call_read' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_const_ptr_null_check(unsigned d) {
    if (!d) return 0;
    if (&d) return 1 + ok_const_ptr_null_check(d - 1);  // expected-warning {{address of 'd' will always evaluate to 'true'}}
    return 0;
}

// Finding 2: construction/destruction-time virtual dispatch on `this`.
struct CtorVirtBase {
    virtual ~CtorVirtBase() = default;
    virtual int run() { return 0; }
    CtorVirtBase() { (void)run(); }
};
struct CtorVirtDerived : CtorVirtBase {
    int run() override {
        CtorVirtDerived d;
        (void)d;
        return 1;
    }
};

struct DtorVirtBase {
    virtual int run() { return 0; }
    virtual ~DtorVirtBase() { (void)run(); }
};
struct DtorVirtDerived : DtorVirtBase {
    int run() override {
        DtorVirtDerived d;
        (void)d;
        return 1;
    }
};

struct CtorInitVirtBase {
    int n;
    virtual ~CtorInitVirtBase() = default;
    virtual int run() { return 0; }
    CtorInitVirtBase() : n(run()) {}
};
struct CtorInitVirtDerived : CtorInitVirtBase {
    int run() override {
        CtorInitVirtDerived d;
        return d.n;
    }
};

struct CtorOtherRefBase {
    virtual ~CtorOtherRefBase() = default;
    virtual int run() { return 0; }
    explicit CtorOtherRefBase(CtorOtherRefBase* other) {
        if (other) (void)other->run();  // expected-warning {{mutually recursive call to 'run' participates in an unbounded cycle with 'CtorOtherRefBase'}}
    }
};
struct CtorOtherRefDerived : CtorOtherRefBase {
    CtorOtherRefDerived() : CtorOtherRefBase(nullptr) {}  // expected-warning {{mutually recursive call to 'CtorOtherRefBase' participates in an unbounded cycle with 'CtorOtherRefDerived'}}
    int run() override {
        CtorOtherRefDerived d;  // expected-warning {{mutually recursive call to 'CtorOtherRefDerived' participates in an unbounded cycle with 'run'}}
        (void)d;
        return 1;
    }
};

struct CastCtorBase {
    virtual ~CastCtorBase() = default;
    virtual int run() { return 0; }
};
struct CastCtorMid : CastCtorBase {
    CastCtorMid() {
        (void)static_cast<CastCtorBase*>(this)->run();  // expected-warning {{mutually recursive call to 'run' participates in an unbounded cycle with 'CastCtorMid'}}
    }
    int run() override {
        CastCtorMid m;  // expected-warning {{mutually recursive call to 'CastCtorMid' participates in an unbounded cycle with 'run'}}
        (void)m;
        return 1;
    }
};
struct CastCtorLeaf : CastCtorMid {
    int run() override { return 0; }
};

// ---------------------------------------------------------------------------
// Round 38 regressions: by-value parameter destructor reachability
// ---------------------------------------------------------------------------
#if !defined(__cpp_exceptions)
struct NoRetParamMem {
    ~NoRetParamMem();
};
[[noreturn]] void ok_noreturn_param_dtor(NoRetParamMem m) {
    (void)m;
    stop_noreturn_noexcept_test();
}
NoRetParamMem::~NoRetParamMem() {
    ok_noreturn_param_dtor(NoRetParamMem{});
}

struct NoRetParamWrapMem {
    ~NoRetParamWrapMem();
};
struct NoRetParamWrap {
    NoRetParamWrapMem m;
};
[[noreturn]] void ok_noreturn_param_wrapper_dtor(NoRetParamWrap w) {
    (void)w;
    stop_noreturn_noexcept_test();
}
NoRetParamWrapMem::~NoRetParamWrapMem() {
    ok_noreturn_param_wrapper_dtor(NoRetParamWrap{});
}

struct InfLoopParamMem {
    ~InfLoopParamMem();
};
[[noreturn]] void ok_infinite_loop_param_dtor(InfLoopParamMem m) {
    (void)m;
    for (;;) {}
}
InfLoopParamMem::~InfLoopParamMem() {
    ok_infinite_loop_param_dtor(InfLoopParamMem{});
}
#endif

struct CondRetParamMem {
    ~CondRetParamMem();
};
void bad_cond_return_param_dtor(CondRetParamMem m, bool c) {  // expected-warning {{mutually recursive call to '~CondRetParamMem' participates in an unbounded cycle with 'bad_cond_return_param_dtor'}}
    (void)m;
    if (c) return;
    stop_noreturn_noexcept_test();
}
CondRetParamMem::~CondRetParamMem() {
    bad_cond_return_param_dtor(CondRetParamMem{}, true);  // expected-warning {{mutually recursive call to 'bad_cond_return_param_dtor' participates in an unbounded cycle with '~CondRetParamMem'}} expected-warning {{mutually recursive call to '~CondRetParamMem' participates in an unbounded cycle with '~CondRetParamMem'}}
}

#if defined(__cpp_exceptions)
struct NoexceptNoRetParamMem {
    ~NoexceptNoRetParamMem();
};
[[noreturn]] void ok_noexcept_noreturn_param_dtor(NoexceptNoRetParamMem m) noexcept {
    (void)m;
    stop_noreturn_noexcept_test();
}
NoexceptNoRetParamMem::~NoexceptNoRetParamMem() {
    ok_noexcept_noreturn_param_dtor(NoexceptNoRetParamMem{});
}

struct ThrowParamMem {
    ~ThrowParamMem();
};
[[noreturn]] void bad_throwing_noreturn_param_dtor(ThrowParamMem m) {  // expected-warning {{mutually recursive call to '~ThrowParamMem' participates in an unbounded cycle with 'bad_throwing_noreturn_param_dtor'}}
    (void)m;
    may_throw_temp_test();
    stop_noreturn_noexcept_test();
}
ThrowParamMem::~ThrowParamMem() {
    bad_throwing_noreturn_param_dtor(ThrowParamMem{});  // expected-warning {{mutually recursive call to 'bad_throwing_noreturn_param_dtor' participates in an unbounded cycle with '~ThrowParamMem'}} expected-warning {{mutually recursive call to '~ThrowParamMem' participates in an unbounded cycle with '~ThrowParamMem'}}
}

struct ThrowLocalDtorParamMem {
    ~ThrowLocalDtorParamMem();
};
[[noreturn]] void bad_throwing_local_dtor_param_dtor(ThrowLocalDtorParamMem m) {  // expected-warning {{mutually recursive call to '~ThrowLocalDtorParamMem' participates in an unbounded cycle with 'bad_throwing_local_dtor_param_dtor'}}
    (void)m;
    { LocalThrowDtor local; (void)local; }
    stop_noreturn_noexcept_test();
}
ThrowLocalDtorParamMem::~ThrowLocalDtorParamMem() {
    bad_throwing_local_dtor_param_dtor(ThrowLocalDtorParamMem{});  // expected-warning {{mutually recursive call to 'bad_throwing_local_dtor_param_dtor' participates in an unbounded cycle with '~ThrowLocalDtorParamMem'}} expected-warning {{mutually recursive call to '~ThrowLocalDtorParamMem' participates in an unbounded cycle with '~ThrowLocalDtorParamMem'}}
}

struct ThrowCtorInitParamMem {
    ~ThrowCtorInitParamMem();
};
int may_throw_int_init();
struct BadThrowCtorInitParam {
    int n;
    BadThrowCtorInitParam(ThrowCtorInitParamMem m) : n(may_throw_int_init()) {  // expected-warning {{mutually recursive call to '~ThrowCtorInitParamMem' participates in an unbounded cycle with 'BadThrowCtorInitParam'}}
        (void)m;
        stop_noreturn_noexcept_test();
    }
};
ThrowCtorInitParamMem::~ThrowCtorInitParamMem() {
    BadThrowCtorInitParam b{ThrowCtorInitParamMem{}};  // expected-warning {{mutually recursive call to 'BadThrowCtorInitParam' participates in an unbounded cycle with '~ThrowCtorInitParamMem'}} expected-warning {{mutually recursive call to '~ThrowCtorInitParamMem' participates in an unbounded cycle with '~ThrowCtorInitParamMem'}}
    (void)b;
}
#endif

// ---------------------------------------------------------------------------
// Round 39 regressions
// ---------------------------------------------------------------------------
#if defined(__cpp_exceptions)
struct ThrowCatchM {
    ThrowCatchM() noexcept;
    ~ThrowCatchM() noexcept(false);
};
int bad_try_catch_throwing_local_dtor() {
    try {
        ThrowCatchM m;
    } catch (...) {
        return 1 + bad_try_catch_throwing_local_dtor();  // expected-warning {{recursive call to 'bad_try_catch_throwing_local_dtor' has no bounded depth guard or safecpp::recursion_budget descent}}
    }
    return 0;
}

int bad_try_catch_throwing_temp_dtor() {
    try {
        (void)ThrowCatchM{};
    } catch (...) {
        return 1 + bad_try_catch_throwing_temp_dtor();  // expected-warning {{recursive call to 'bad_try_catch_throwing_temp_dtor' has no bounded depth guard or safecpp::recursion_budget descent}}
    }
    return 0;
}

struct ThrowCatchOkM {
    ThrowCatchOkM() noexcept;
    bool ok() const noexcept;
    ~ThrowCatchOkM() noexcept(false);
};
int bad_short_circuit_temp_dtor(bool c, bool f1, bool f2) {
    try {
        (void)(c ? 0 : (f1 && f2 && ThrowCatchOkM{}.ok()));
    } catch (...) {
        return 1 + bad_short_circuit_temp_dtor(false, false, false);  // expected-warning {{recursive call to 'bad_short_circuit_temp_dtor' has no bounded depth guard or safecpp::recursion_budget descent}}
    }
    return 0;
}

int ok_dead_short_circuit_temp_dtor() {
    try {
        (void)(false && ThrowCatchOkM{}.ok());
    } catch (...) {
        return 1 + ok_dead_short_circuit_temp_dtor();
    }
    return 0;
}

// ---------------------------------------------------------------------------
// Round 40 regressions: throwing delete / CFGDeleteDtor / dynamic_cast / new
// ---------------------------------------------------------------------------
struct ThrowDelM {
    ~ThrowDelM() noexcept(false);
};
ThrowDelM* get_throw_del_m() noexcept;
ThrowDelM* get_throw_del_m_arr() noexcept;

int bad_try_catch_throwing_delete() {
    try {
        delete get_throw_del_m();
    } catch (...) {
        return 1 + bad_try_catch_throwing_delete();  // expected-warning {{recursive call to 'bad_try_catch_throwing_delete' has no bounded depth guard or safecpp::recursion_budget descent}}
    }
    return 0;
}

int bad_try_catch_throwing_delete_array() {
    try {
        delete[] get_throw_del_m_arr();
    } catch (...) {
        return 1 + bad_try_catch_throwing_delete_array();  // expected-warning {{recursive call to 'bad_try_catch_throwing_delete_array' has no bounded depth guard or safecpp::recursion_budget descent}}
    }
    return 0;
}

struct NothrowDelM {
    ~NothrowDelM() noexcept;
};
NothrowDelM* get_nothrow_del_m() noexcept;
int ok_try_catch_nothrow_delete() {
    try {
        delete get_nothrow_del_m();
    } catch (...) {
        return 1 + ok_try_catch_nothrow_delete();
    }
    return 0;
}

int ok_try_catch_null_throwing_delete() {
    try {
        delete static_cast<ThrowDelM*>(nullptr);
    } catch (...) {
        return 1 + ok_try_catch_null_throwing_delete();
    }
    return 0;
}

struct DynCastBaseR40 {
    virtual ~DynCastBaseR40() = default;
};
struct DynCastDerivedR40 : DynCastBaseR40 {};
int bad_try_catch_dynamic_cast_ref(DynCastBaseR40& base) {
    try {
        (void)dynamic_cast<DynCastDerivedR40&>(base);
    } catch (...) {
        return 1 + bad_try_catch_dynamic_cast_ref(base);  // expected-warning {{recursive call to 'bad_try_catch_dynamic_cast_ref' has no bounded depth guard or safecpp::recursion_budget descent}}
    }
    return 0;
}

struct NothrowAllocThrowCtor {
    NothrowAllocThrowCtor() noexcept(false);
    static void* operator new(decltype(sizeof(0))) noexcept;
};
int bad_try_catch_nothrow_new_throwing_ctor() {
    try {
        NothrowAllocThrowCtor* p = new NothrowAllocThrowCtor();
        (void)p;
    } catch (...) {
        return 1 + bad_try_catch_nothrow_new_throwing_ctor();  // expected-warning {{recursive call to 'bad_try_catch_nothrow_new_throwing_ctor' has no bounded depth guard or safecpp::recursion_budget descent}}
    }
    return 0;
}

// ---------------------------------------------------------------------------
// Round 41 regressions: throwing constructor subobject cleanup
// ---------------------------------------------------------------------------
struct CtorBodyUnwindM {
    CtorBodyUnwindM() noexcept;
    ~CtorBodyUnwindM();
};
struct CtorBodyUnwindS {
    CtorBodyUnwindM m;
    CtorBodyUnwindS() { throw 1; }  // expected-warning {{mutually recursive call to '~CtorBodyUnwindM' participates in an unbounded cycle with 'CtorBodyUnwindS'}}
};
void bad_throwing_ctor_body_unwinds_member() {
    try {
        CtorBodyUnwindS* p = new CtorBodyUnwindS();  // expected-warning {{mutually recursive call to 'CtorBodyUnwindS' participates in an unbounded cycle with 'bad_throwing_ctor_body_unwinds_member'}}
        (void)p;
    } catch (...) {}
}
CtorBodyUnwindM::~CtorBodyUnwindM() {
    bad_throwing_ctor_body_unwinds_member();  // expected-warning {{mutually recursive call to 'bad_throwing_ctor_body_unwinds_member' participates in an unbounded cycle with '~CtorBodyUnwindM'}}
}

struct LaterInitThrowCtor {
    LaterInitThrowCtor() noexcept(false);
};
struct LaterInitUnwindM {
    LaterInitUnwindM() noexcept;
    ~LaterInitUnwindM();
};
struct LaterInitUnwindS {
    LaterInitUnwindM m;
    LaterInitThrowCtor t;
    LaterInitUnwindS() noexcept : m(), t() {}  // expected-warning {{mutually recursive call to '~LaterInitUnwindM' participates in an unbounded cycle with 'LaterInitUnwindS'}}
};
void bad_throwing_ctor_later_init_unwinds_earlier_member() {
    LaterInitUnwindS* p = new LaterInitUnwindS();  // expected-warning {{mutually recursive call to 'LaterInitUnwindS' participates in an unbounded cycle with 'bad_throwing_ctor_later_init_unwinds_earlier_member'}}
    (void)p;
}
LaterInitUnwindM::~LaterInitUnwindM() {
    bad_throwing_ctor_later_init_unwinds_earlier_member();  // expected-warning {{mutually recursive call to 'bad_throwing_ctor_later_init_unwinds_earlier_member' participates in an unbounded cycle with '~LaterInitUnwindM'}}
}

struct CtorBaseUnwindB {
    CtorBaseUnwindB() noexcept;
    ~CtorBaseUnwindB();
};
struct CtorBaseUnwindD : CtorBaseUnwindB {
    CtorBaseUnwindD() { throw 1; }  // expected-warning {{mutually recursive call to '~CtorBaseUnwindB' participates in an unbounded cycle with 'CtorBaseUnwindD'}}
};
void bad_throwing_ctor_unwinds_base() {
    try {
        CtorBaseUnwindD* p = new CtorBaseUnwindD();  // expected-warning {{mutually recursive call to 'CtorBaseUnwindD' participates in an unbounded cycle with 'bad_throwing_ctor_unwinds_base'}}
        (void)p;
    } catch (...) {}
}
CtorBaseUnwindB::~CtorBaseUnwindB() {
    bad_throwing_ctor_unwinds_base();  // expected-warning {{mutually recursive call to 'bad_throwing_ctor_unwinds_base' participates in an unbounded cycle with '~CtorBaseUnwindB'}}
}

struct DelCtorUnwindS {
    DelCtorUnwindS(int) noexcept;
    DelCtorUnwindS() : DelCtorUnwindS(0) { throw 1; }  // expected-warning {{mutually recursive call to '~DelCtorUnwindS' participates in an unbounded cycle with 'DelCtorUnwindS'}}
    ~DelCtorUnwindS();
};
void bad_throwing_delegating_ctor_unwinds_self_dtor() {
    try {
        DelCtorUnwindS* p = new DelCtorUnwindS();  // expected-warning {{mutually recursive call to 'DelCtorUnwindS' participates in an unbounded cycle with 'bad_throwing_delegating_ctor_unwinds_self_dtor'}}
        (void)p;
    } catch (...) {}
}
DelCtorUnwindS::~DelCtorUnwindS() {
    bad_throwing_delegating_ctor_unwinds_self_dtor();  // expected-warning {{mutually recursive call to 'bad_throwing_delegating_ctor_unwinds_self_dtor' participates in an unbounded cycle with '~DelCtorUnwindS'}}
}

struct DefCtorUnwindM {
    DefCtorUnwindM() noexcept;
    ~DefCtorUnwindM();
};
struct DefCtorUnwindS {
    DefCtorUnwindM m;
    LaterInitThrowCtor t;
};
void bad_throwing_defaulted_ctor_unwinds_member() {
    try {
        DefCtorUnwindS* p = new DefCtorUnwindS();  // expected-warning {{mutually recursive call to '~DefCtorUnwindM' participates in an unbounded cycle with 'bad_throwing_defaulted_ctor_unwinds_member'}}
        (void)p;
    } catch (...) {}
}
DefCtorUnwindM::~DefCtorUnwindM() {
    bad_throwing_defaulted_ctor_unwinds_member();  // expected-warning {{mutually recursive call to 'bad_throwing_defaulted_ctor_unwinds_member' participates in an unbounded cycle with '~DefCtorUnwindM'}}
}

struct NothrowCtorNoUnwindM {
    NothrowCtorNoUnwindM() noexcept;
    ~NothrowCtorNoUnwindM();
};
struct NothrowCtorNoUnwindS {
    NothrowCtorNoUnwindM m;
    NothrowCtorNoUnwindS() noexcept : m() {}
};
void ok_nothrow_ctor_no_unwind_member() {
    NothrowCtorNoUnwindS* p = new NothrowCtorNoUnwindS();
    (void)p;
}
NothrowCtorNoUnwindM::~NothrowCtorNoUnwindM() {
    ok_nothrow_ctor_no_unwind_member();
}

// Round 41 Sol follow-up: indirect virtual base cleanup in throwing ctors & throwing temp dtor in init.
struct IndirectVBaseUnwindV {
    IndirectVBaseUnwindV() noexcept;
    ~IndirectVBaseUnwindV();
};
struct IndirectVBaseUnwindB : virtual IndirectVBaseUnwindV {
    IndirectVBaseUnwindB() noexcept;
    ~IndirectVBaseUnwindB();
};
struct IndirectVBaseUnwindD : IndirectVBaseUnwindB {
    LaterInitThrowCtor t;
    IndirectVBaseUnwindD() {}  // expected-warning {{mutually recursive call to '~IndirectVBaseUnwindV' participates in an unbounded cycle with 'IndirectVBaseUnwindD'}}
};
void bad_throwing_ctor_unwinds_indirect_vbase() {
    try {
        IndirectVBaseUnwindD* p = new IndirectVBaseUnwindD();  // expected-warning {{mutually recursive call to 'IndirectVBaseUnwindD' participates in an unbounded cycle with 'bad_throwing_ctor_unwinds_indirect_vbase'}}
        (void)p;
    } catch (...) {}
}
IndirectVBaseUnwindV::~IndirectVBaseUnwindV() {
    bad_throwing_ctor_unwinds_indirect_vbase();  // expected-warning {{mutually recursive call to 'bad_throwing_ctor_unwinds_indirect_vbase' participates in an unbounded cycle with '~IndirectVBaseUnwindV'}}
}

struct DefIndirectVBaseUnwindV {
    DefIndirectVBaseUnwindV() noexcept;
    ~DefIndirectVBaseUnwindV();
};
struct DefIndirectVBaseUnwindB : virtual DefIndirectVBaseUnwindV {
    DefIndirectVBaseUnwindB() noexcept;
    ~DefIndirectVBaseUnwindB();
};
struct DefIndirectVBaseUnwindD : DefIndirectVBaseUnwindB {
    LaterInitThrowCtor t;
};
void bad_throwing_defaulted_ctor_unwinds_indirect_vbase() {
    try {
        DefIndirectVBaseUnwindD* p = new DefIndirectVBaseUnwindD();  // expected-warning {{mutually recursive call to '~DefIndirectVBaseUnwindV' participates in an unbounded cycle with 'bad_throwing_defaulted_ctor_unwinds_indirect_vbase'}}
        (void)p;
    } catch (...) {}
}
DefIndirectVBaseUnwindV::~DefIndirectVBaseUnwindV() {
    bad_throwing_defaulted_ctor_unwinds_indirect_vbase();  // expected-warning {{mutually recursive call to 'bad_throwing_defaulted_ctor_unwinds_indirect_vbase' participates in an unbounded cycle with '~DefIndirectVBaseUnwindV'}}
}

struct ThrowTempArgInInit {
    ThrowTempArgInInit() noexcept;
    ~ThrowTempArgInInit() noexcept(false);
};
int take_throw_temp_arg_noexcept(const ThrowTempArgInInit&) noexcept;
struct InitTempThrowUnwindM {
    InitTempThrowUnwindM() noexcept;
    ~InitTempThrowUnwindM();
};
struct InitTempThrowUnwindS {
    InitTempThrowUnwindM m;
    int n;
    InitTempThrowUnwindS() noexcept  // expected-warning {{mutually recursive call to '~InitTempThrowUnwindM' participates in an unbounded cycle with 'InitTempThrowUnwindS'}}
        : m(), n(take_throw_temp_arg_noexcept(ThrowTempArgInInit{})) {}
};
void bad_ctor_init_throwing_temp_dtor_unwinds_member() {
    InitTempThrowUnwindS* p = new InitTempThrowUnwindS();  // expected-warning {{mutually recursive call to 'InitTempThrowUnwindS' participates in an unbounded cycle with 'bad_ctor_init_throwing_temp_dtor_unwinds_member'}}
    (void)p;
}
InitTempThrowUnwindM::~InitTempThrowUnwindM() {
    bad_ctor_init_throwing_temp_dtor_unwinds_member();  // expected-warning {{mutually recursive call to 'bad_ctor_init_throwing_temp_dtor_unwinds_member' participates in an unbounded cycle with '~InitTempThrowUnwindM'}}
}

struct NothrowCatchM {
    NothrowCatchM() noexcept;
    ~NothrowCatchM() noexcept;
};
int ok_try_catch_nothrow_local_dtor() {
    try {
        NothrowCatchM m;
    } catch (...) {
        return 1 + ok_try_catch_nothrow_local_dtor();
    }
    return 0;
}

int ok_try_catch_outer_throwing_local_dtor() {
    ThrowCatchM outer;
    try {
        return 0;
    } catch (...) {
        return 1 + ok_try_catch_outer_throwing_local_dtor();
    }
}
#endif

struct SmallIndirectArg {
    char x[16];
    SmallIndirectArg();
    ~SmallIndirectArg();
};
#define SC_I10(x) x, x, x, x, x, x, x, x, x, x
#define SC_I100(x) \
    SC_I10(x), SC_I10(x), SC_I10(x), SC_I10(x), SC_I10(x), SC_I10(x), SC_I10(x), SC_I10(x), \
        SC_I10(x), SC_I10(x)
#define SC_I1100(x) \
    SC_I100(x), SC_I100(x), SC_I100(x), SC_I100(x), SC_I100(x), SC_I100(x), SC_I100(x), \
        SC_I100(x), SC_I100(x), SC_I100(x), SC_I100(x)
void sink_small_indirect_4(SmallIndirectArg, SmallIndirectArg, SmallIndirectArg, SmallIndirectArg);
void sink_small_indirect_1100(SC_I1100(SmallIndirectArg));

void ok_few_small_indirect_record_args() {
    sink_small_indirect_4(SmallIndirectArg{}, SmallIndirectArg{}, SmallIndirectArg{},
                          SmallIndirectArg{});
}
void bad_many_small_indirect_record_args() {  // expected-warning {{stack frame size of 'bad_many_small_indirect_record_args' (26352 bytes) exceeds limit (16384 bytes)}}
    sink_small_indirect_1100(SC_I1100(SmallIndirectArg{}));
}
void bad_many_small_indirect_record_lvalue_args() {  // expected-warning {{stack frame size of 'bad_many_small_indirect_record_lvalue_args' (26368 bytes) exceeds limit (16384 bytes)}}
    SmallIndirectArg s;
    sink_small_indirect_1100(SC_I1100(s));
}
#undef SC_I1100
#undef SC_I100
#undef SC_I10

// Round 41 regression: hidden argument pointers for large indirect records.
struct LargeIndirectArg {
    char x[40];
    LargeIndirectArg();
    ~LargeIndirectArg();
};
#define SC_L10(x) x, x, x, x, x, x, x, x, x, x
#define SC_L100(x) \
    SC_L10(x), SC_L10(x), SC_L10(x), SC_L10(x), SC_L10(x), SC_L10(x), SC_L10(x), SC_L10(x), \
        SC_L10(x), SC_L10(x)
#define SC_L400(x) SC_L100(x), SC_L100(x), SC_L100(x), SC_L100(x)
void sink_large_indirect_4(LargeIndirectArg, LargeIndirectArg, LargeIndirectArg, LargeIndirectArg);
void sink_large_indirect_400(SC_L400(LargeIndirectArg));

void ok_few_large_indirect_record_args() {
    sink_large_indirect_4(LargeIndirectArg{}, LargeIndirectArg{}, LargeIndirectArg{},
                          LargeIndirectArg{});
}
void bad_many_large_indirect_record_args() {  // expected-warning {{stack frame size of 'bad_many_large_indirect_record_args' (19152 bytes) exceeds limit (16384 bytes)}}
    sink_large_indirect_400(SC_L400(LargeIndirectArg{}));
}
#undef SC_L400
#undef SC_L100
#undef SC_L10

// ---------------------------------------------------------------------------
// Round 42 regressions: union designated initializer & variadic ctor ellipsis
// ---------------------------------------------------------------------------
union ConstPtrUnion {
    unsigned x;
    const unsigned* p;
};
unsigned bad_union_designated_const_ptr_alias(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    ConstPtrUnion u{.p = p};
    *const_cast<unsigned*>(u.p) = 2;
    return 1 + bad_union_designated_const_ptr_alias(d - 1);  // expected-warning {{recursive call to 'bad_union_designated_const_ptr_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_union_designated_scalar_member(unsigned d) {
    if (!d) return 0;
    ConstPtrUnion u{.x = d};
    return u.x + ok_union_designated_scalar_member(d - 1);
}

unsigned ok_union_empty_init(unsigned d) {
    if (!d) return 0;
    ConstPtrUnion u{};
    (void)u;
    return 1 + ok_union_empty_init(d - 1);
}

struct VariadicPtrHolder {
    const unsigned* p;
    VariadicPtrHolder(int, ...);
};
unsigned bad_variadic_ctor_const_ptr_alias(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    VariadicPtrHolder h(0, p);
    *const_cast<unsigned*>(h.p) = 2;
    return 1 + bad_variadic_ctor_const_ptr_alias(d - 1);  // expected-warning {{recursive call to 'bad_variadic_ctor_const_ptr_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_variadic_ctor_scalar_arg(unsigned d) {
    if (!d) return 0;
    VariadicPtrHolder h(0, d);
    (void)h;
    return 1 + ok_variadic_ctor_scalar_arg(d - 1);
}

struct VariadicCopyPtrHolder {
    const unsigned* p;
    VariadicCopyPtrHolder() = default;
    VariadicCopyPtrHolder(const VariadicCopyPtrHolder&, ...);
};
unsigned bad_variadic_copy_ctor_const_ptr_alias(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    VariadicCopyPtrHolder src;
    VariadicCopyPtrHolder dst(src, p);
    *const_cast<unsigned*>(dst.p) = 2;
    return 1 + bad_variadic_copy_ctor_const_ptr_alias(d - 1);  // expected-warning {{recursive call to 'bad_variadic_copy_ctor_const_ptr_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}

// ---------------------------------------------------------------------------
// Round 43 regressions: CXXParenListInitExpr temps & static fn-ptr targets
// ---------------------------------------------------------------------------
#if __cplusplus >= 202002L
struct HugeParenAgg {
    int n;
    char bytes[32768];
    ~HugeParenAgg();
};
struct HugeParenOuter {
    HugeParenAgg inner;
};
void bad_discarded_paren_agg_temp() {
    (void)HugeParenAgg(1);  // expected-warning {{temporary object (32772 bytes) exceeds stack frame limit (16384 bytes)}}
}
void bad_expr_stmt_paren_agg_temp() {
    HugeParenAgg(1);  // expected-warning {{expression result unused}} expected-warning {{temporary object (32772 bytes) exceeds stack frame limit (16384 bytes)}}
}
HugeParenAgg ok_return_paren_agg_temp() {
    return HugeParenAgg(1);
}
HugeParenAgg* ok_new_paren_agg_temp() {
    return new HugeParenAgg(1);
}
struct HalfParenAgg {
    int n;
    char bytes[12000];
    ~HalfParenAgg();
};
struct HalfParenOuter {
    HalfParenAgg inner;
};
void ok_nested_paren_agg_no_double_count() {
    HalfParenOuter o(HalfParenAgg(1));
    (void)o;
}
#endif

void bad_const_fn_ptr_self_rec() {
    void (*const again)() = &bad_const_fn_ptr_self_rec;
    again();  // expected-warning {{recursive call to 'bad_const_fn_ptr_self_rec' has no bounded depth guard or safecpp::recursion_budget descent}}
}

void bad_constexpr_fn_ptr_deref_rec() {
    constexpr void (*again)() = &bad_constexpr_fn_ptr_deref_rec;
    (*again)();  // expected-warning {{recursive call to 'bad_constexpr_fn_ptr_deref_rec' has no bounded depth guard or safecpp::recursion_budget descent}}
}

void bad_fn_ref_self_rec() {
    void (&again)() = bad_fn_ref_self_rec;
    again();  // expected-warning {{recursive call to 'bad_fn_ref_self_rec' has no bounded depth guard or safecpp::recursion_budget descent}}
}

void safe_leaf_for_fn_ptr() {}
void bad_const_fn_ptr_cond_rec(bool c) {
    void (*const fp)(bool) = c ? &bad_const_fn_ptr_cond_rec : nullptr;
    if (fp) fp(c);  // expected-warning {{recursive call to 'bad_const_fn_ptr_cond_rec' has no bounded depth guard or safecpp::recursion_budget descent}}
}

void bad_const_fn_ptr_mutual_b();
void bad_const_fn_ptr_mutual_a() {
    void (*const go)() = &bad_const_fn_ptr_mutual_b;
    go();  // expected-warning {{mutually recursive call to 'bad_const_fn_ptr_mutual_b' participates in an unbounded cycle with 'bad_const_fn_ptr_mutual_a'}}
}
void bad_const_fn_ptr_mutual_b() {
    bad_const_fn_ptr_mutual_a();  // expected-warning {{mutually recursive call to 'bad_const_fn_ptr_mutual_a' participates in an unbounded cycle with 'bad_const_fn_ptr_mutual_b'}}
}

unsigned ok_const_fn_ptr_bounded_rec(unsigned n) {
    if (!n) return 0;
    unsigned (*const again)(unsigned) = &ok_const_fn_ptr_bounded_rec;
    return 1 + again(n - 1);
}

void ok_const_fn_ptr_leaf() {
    void (*const fp)() = &safe_leaf_for_fn_ptr;
    fp();
}

void ok_mutable_fn_ptr_reassigned() {
    void (*fp)() = &ok_mutable_fn_ptr_reassigned;
    fp = &safe_leaf_for_fn_ptr;
    fp();
}

// ---------------------------------------------------------------------------
// Round 44 regressions: discarded lambda closure storage & global/static const-ptr escapes
// ---------------------------------------------------------------------------
struct HugeLamCap {
    char bytes[32768];
    ~HugeLamCap();
};
struct HalfLamCap {
    char bytes[12000];
    ~HalfLamCap();
};

void bad_discarded_lambda_huge_capture() {
    (void)[x = HugeLamCap{}] {};  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}

void bad_expr_stmt_lambda_huge_capture() {
    [x = HugeLamCap{}] {};  // expected-warning {{expression result unused}} expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}

void bad_iife_lambda_huge_capture() {
    (void)[x = HugeLamCap{}] {}();  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}

void bad_discarded_nested_lambda_huge_capture() {
    (void)[inner = [x = HugeLamCap{}] {}] {};  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
}

void ok_local_lambda_half_capture_no_double_count() {
    auto fn = [x = HalfLamCap{}] {};
    (void)fn;
}

void ok_nested_lambda_half_capture_no_double_count() {
    auto outer = [inner = [x = HalfLamCap{}] {}] {};
    (void)outer;
}

auto ok_return_lambda_huge_capture() {
    return [x = HugeLamCap{}] {};
}

auto* ok_new_lambda_huge_capture() {
    return new auto([x = HugeLamCap{}] {});
}

const unsigned* g_saved_const_ptr = nullptr;
void reset_from_global_saved_const_ptr() {
    *const_cast<unsigned*>(g_saved_const_ptr) = 2;
}

unsigned bad_global_const_ptr_assign_addr(unsigned d) {
    if (!d) return 0;
    g_saved_const_ptr = &d;
    reset_from_global_saved_const_ptr();
    return 1 + bad_global_const_ptr_assign_addr(d - 1);  // expected-warning {{recursive call to 'bad_global_const_ptr_assign_addr' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_global_const_ptr_assign_alias(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    g_saved_const_ptr = p;
    reset_from_global_saved_const_ptr();
    return 1 + bad_global_const_ptr_assign_alias(d - 1);  // expected-warning {{recursive call to 'bad_global_const_ptr_assign_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_static_local_const_ptr_init_addr(unsigned d) {
    if (!d) return 0;
    static const unsigned* s = &d;
    auto rst = [] { *const_cast<unsigned*>(s) = 2; };
    rst();
    return 1 + bad_static_local_const_ptr_init_addr(d - 1);  // expected-warning {{recursive call to 'bad_static_local_const_ptr_init_addr' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_static_local_const_ptr_init_alias(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    static const unsigned* s = p;
    auto rst = [] { *const_cast<unsigned*>(s) = 2; };
    rst();
    return 1 + bad_static_local_const_ptr_init_alias(d - 1);  // expected-warning {{recursive call to 'bad_static_local_const_ptr_init_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_static_local_const_ptr_assign_alias(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    static const unsigned* s = nullptr;
    s = p;
    auto rst = [] { *const_cast<unsigned*>(s) = 2; };
    rst();
    return 1 + bad_static_local_const_ptr_assign_alias(d - 1);  // expected-warning {{recursive call to 'bad_static_local_const_ptr_assign_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_ref_to_global_const_ptr_assign_alias(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    const unsigned*& r = g_saved_const_ptr;
    r = p;
    reset_from_global_saved_const_ptr();
    return 1 + bad_ref_to_global_const_ptr_assign_alias(d - 1);  // expected-warning {{recursive call to 'bad_ref_to_global_const_ptr_assign_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_local_const_ptr_alias_bounded(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    const unsigned* q = nullptr;
    q = p;
    (void)q;
    return 1 + ok_local_const_ptr_alias_bounded(d - 1);
}

// ---------------------------------------------------------------------------
// Round 45 regressions: inline assembly operand & alias invalidation
// ---------------------------------------------------------------------------
unsigned bad_asm_output_overwrites_depth(unsigned d) {
    if (!d) return 0;
    asm volatile("" : "=r"(d));
    return 1 + bad_asm_output_overwrites_depth(d - 1);  // expected-warning {{recursive call to 'bad_asm_output_overwrites_depth' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_asm_readwrite_output_overwrites_depth(unsigned d) {
    if (!d) return 0;
    asm volatile("" : "+r"(d));
    return 1 + bad_asm_readwrite_output_overwrites_depth(d - 1);  // expected-warning {{recursive call to 'bad_asm_readwrite_output_overwrites_depth' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_asm_const_ptr_alias_input_memory_clobber(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    asm volatile("" :: "r"(p) : "memory");
    return 1 + bad_asm_const_ptr_alias_input_memory_clobber(d - 1);  // expected-warning {{recursive call to 'bad_asm_const_ptr_alias_input_memory_clobber' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_asm_readwrite_const_ptr_alias(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    asm volatile("" : "+r"(p));
    *const_cast<unsigned*>(p) = 2;
    return 1 + bad_asm_readwrite_const_ptr_alias(d - 1);  // expected-warning {{recursive call to 'bad_asm_readwrite_const_ptr_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_asm_mem_input_depth(unsigned d) {
    if (!d) return 0;
    asm volatile("" :: "m"(d));
    return 1 + bad_asm_mem_input_depth(d - 1);  // expected-warning {{recursive call to 'bad_asm_mem_input_depth' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_asm_memory_barrier_unescaped_depth(unsigned d) {
    if (!d) return 0;
    asm volatile("" ::: "memory");
    return 1 + ok_asm_memory_barrier_unescaped_depth(d - 1);
}

unsigned ok_asm_output_unrelated_var(unsigned d) {
    if (!d) return 0;
    unsigned tmp = 0;
    asm volatile("" : "=r"(tmp));
    (void)tmp;
    return 1 + ok_asm_output_unrelated_var(d - 1);
}

// ---------------------------------------------------------------------------
// Round 46 regressions: placement-new argument mutation & alias escapes
// ---------------------------------------------------------------------------
struct PlacementTagByValue {};
struct PlacementTagVariadic {};
void* operator new(__SIZE_TYPE__, unsigned&) noexcept;
void* operator new(__SIZE_TYPE__, const unsigned*) noexcept;
void* operator new(__SIZE_TYPE__, PlacementTagVariadic, ...) noexcept;
void* operator new(__SIZE_TYPE__, PlacementTagByValue, unsigned) noexcept;

unsigned bad_placement_new_mut_ref_depth(unsigned d) {
    if (!d) return 0;
    (void)new (d) int;
    return 1 + bad_placement_new_mut_ref_depth(d - 1);  // expected-warning {{recursive call to 'bad_placement_new_mut_ref_depth' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_placement_new_const_ptr_alias(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    (void)new (p) int;
    return 1 + bad_placement_new_const_ptr_alias(d - 1);  // expected-warning {{recursive call to 'bad_placement_new_const_ptr_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_placement_new_variadic_ptr_alias(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    (void)new (PlacementTagVariadic{}, p) int;
    return 1 + bad_placement_new_variadic_ptr_alias(d - 1);  // expected-warning {{recursive call to 'bad_placement_new_variadic_ptr_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}

#if __cplusplus >= 201703L && __has_include(<new>)
struct alignas(64) OverAlignedPlacementInt {
    int x;
};
void* operator new(__SIZE_TYPE__, std::align_val_t, unsigned&) noexcept;

unsigned bad_placement_new_overaligned_mut_ref_depth(unsigned d) {
    if (!d) return 0;
    (void)new (d) OverAlignedPlacementInt;
    return 1 + bad_placement_new_overaligned_mut_ref_depth(d - 1);  // expected-warning {{recursive call to 'bad_placement_new_overaligned_mut_ref_depth' has no bounded depth guard or safecpp::recursion_budget descent}}
}
#endif

unsigned bad_new_mutates_escaped_depth(unsigned d) {
    if (!d) return 0;
    g_saved_const_ptr = &d;
    (void)new int;
    return 1 + bad_new_mutates_escaped_depth(d - 1);  // expected-warning {{recursive call to 'bad_new_mutates_escaped_depth' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_placement_new_by_value_depth(unsigned d) {
    if (!d) return 0;
    (void)new (PlacementTagByValue{}, d) int;
    return 1 + ok_placement_new_by_value_depth(d - 1);
}

#if __has_include(<new>)
unsigned ok_std_placement_new_unrelated_buf(unsigned d) {
    if (!d) return 0;
    alignas(int) unsigned char buf[sizeof(int)];
    (void)new (buf) int(static_cast<int>(d));
    return 1 + ok_std_placement_new_unrelated_buf(d - 1);
}
#endif

// ---------------------------------------------------------------------------
// Round 47 regressions: inter-object padding for aligned locals (align <= 16)
// ---------------------------------------------------------------------------
void retain_stack_char(char*);

#define DECL_ALIGN_CHAR_1(qual, p) qual char p = 0; retain_stack_char(&p);
#define DECL_ALIGN_CHAR_10(qual, p) \
    DECL_ALIGN_CHAR_1(qual, p##_0) DECL_ALIGN_CHAR_1(qual, p##_1) \
    DECL_ALIGN_CHAR_1(qual, p##_2) DECL_ALIGN_CHAR_1(qual, p##_3) \
    DECL_ALIGN_CHAR_1(qual, p##_4) DECL_ALIGN_CHAR_1(qual, p##_5) \
    DECL_ALIGN_CHAR_1(qual, p##_6) DECL_ALIGN_CHAR_1(qual, p##_7) \
    DECL_ALIGN_CHAR_1(qual, p##_8) DECL_ALIGN_CHAR_1(qual, p##_9)
#define DECL_ALIGN_CHAR_100(qual, p) \
    DECL_ALIGN_CHAR_10(qual, p##_0) DECL_ALIGN_CHAR_10(qual, p##_1) \
    DECL_ALIGN_CHAR_10(qual, p##_2) DECL_ALIGN_CHAR_10(qual, p##_3) \
    DECL_ALIGN_CHAR_10(qual, p##_4) DECL_ALIGN_CHAR_10(qual, p##_5) \
    DECL_ALIGN_CHAR_10(qual, p##_6) DECL_ALIGN_CHAR_10(qual, p##_7) \
    DECL_ALIGN_CHAR_10(qual, p##_8) DECL_ALIGN_CHAR_10(qual, p##_9)
#define DECL_ALIGN_CHAR_1000(qual, p) \
    DECL_ALIGN_CHAR_100(qual, p##_0) DECL_ALIGN_CHAR_100(qual, p##_1) \
    DECL_ALIGN_CHAR_100(qual, p##_2) DECL_ALIGN_CHAR_100(qual, p##_3) \
    DECL_ALIGN_CHAR_100(qual, p##_4) DECL_ALIGN_CHAR_100(qual, p##_5) \
    DECL_ALIGN_CHAR_100(qual, p##_6) DECL_ALIGN_CHAR_100(qual, p##_7) \
    DECL_ALIGN_CHAR_100(qual, p##_8) DECL_ALIGN_CHAR_100(qual, p##_9)

void bad_many_alignas16_char_locals() {  // expected-warning {{stack frame size of 'bad_many_alignas16_char_locals' (17600 bytes) exceeds limit (16384 bytes)}}
    DECL_ALIGN_CHAR_1000(alignas(16), a)
    DECL_ALIGN_CHAR_100(alignas(16), b)
}

void bad_many_alignas8_char_locals() {  // expected-warning {{stack frame size of 'bad_many_alignas8_char_locals' (16800 bytes) exceeds limit (16384 bytes)}}
    DECL_ALIGN_CHAR_1000(alignas(8), a)
    DECL_ALIGN_CHAR_1000(alignas(8), b)
    DECL_ALIGN_CHAR_100(alignas(8), c)
}

void ok_alignas16_within_limit() {
    DECL_ALIGN_CHAR_10(alignas(16), a)
}

void ok_normal_char_locals_unpadded() {
    DECL_ALIGN_CHAR_1000(, a)
    DECL_ALIGN_CHAR_100(, b)
}

#undef DECL_ALIGN_CHAR_1000
#undef DECL_ALIGN_CHAR_100
#undef DECL_ALIGN_CHAR_10
#undef DECL_ALIGN_CHAR_1

// ---------------------------------------------------------------------------
// Round 48 regressions: const-pointer call escapes & partial array-new dtors
// ---------------------------------------------------------------------------
void reset_via_const_ptr(const unsigned* p) {
    *const_cast<unsigned*>(p) = 2;
}
void opaque_const_ptr_reader(const unsigned* p);

unsigned bad_const_ptr_call_addrof(unsigned d) {
    if (!d) return 0;
    reset_via_const_ptr(&d);
    return 1 + bad_const_ptr_call_addrof(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_call_addrof' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_const_ptr_call_alias(unsigned d) {
    if (!d) return 0;
    const unsigned* p = &d;
    reset_via_const_ptr(p);
    return 1 + bad_const_ptr_call_alias(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_call_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_opaque_const_ptr_call(unsigned d) {
    if (!d) return 0;
    opaque_const_ptr_reader(&d);
    return 1 + bad_opaque_const_ptr_call(d - 1);  // expected-warning {{recursive call to 'bad_opaque_const_ptr_call' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_const_ptr_call_unrelated_local(unsigned d) {
    if (!d) return 0;
    unsigned tmp = d;
    opaque_const_ptr_reader(&tmp);
    return 1 + ok_const_ptr_call_unrelated_local(d - 1);
}

void read_const_u32_ptr_defined(const unsigned* p) {
    if (p) (void)*p;
}
unsigned ok_const_ptr_defined_readonly_call(unsigned d) {
    if (!d) return 0;
    read_const_u32_ptr_defined(&d);
    return 1 + ok_const_ptr_defined_readonly_call(d - 1);
}

void reset_const_u32_ptr_alias(const unsigned** p) noexcept {
    *const_cast<unsigned*>(*p) = 2;
}
void observe_const_u32_ptr_with_cleanup(const unsigned* p) noexcept {
    const unsigned* alias __attribute__((cleanup(reset_const_u32_ptr_alias))) = p;
    (void)alias;
}
unsigned bad_const_ptr_call_cleanup_alias(unsigned d) {
    if (!d) return 0;
    observe_const_u32_ptr_with_cleanup(&d);
    return 1 + bad_const_ptr_call_cleanup_alias(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_call_cleanup_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}

void sneaky_reset_via_identity(const unsigned* p) {
    *const_cast<unsigned*>(identity_const_ptr(p)) = 2;
}
unsigned bad_const_ptr_call_via_identity_const_cast(unsigned d) {
    if (!d) return 0;
    sneaky_reset_via_identity(&d);
    return 1 + bad_const_ptr_call_via_identity_const_cast(d - 1);  // expected-warning {{recursive call to 'bad_const_ptr_call_via_identity_const_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

#if defined(__cpp_exceptions)
struct ArrayNewThrowElem;
ArrayNewThrowElem* bad_array_new_partial_dtor_rec();
struct ArrayNewThrowElem {
    ArrayNewThrowElem();
    ~ArrayNewThrowElem();
};
inline ArrayNewThrowElem::~ArrayNewThrowElem() {
    (void)bad_array_new_partial_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_array_new_partial_dtor_rec' participates in an unbounded cycle with '~ArrayNewThrowElem'}}
}
ArrayNewThrowElem* bad_array_new_partial_dtor_rec() {
    return new ArrayNewThrowElem[2];  // expected-warning {{mutually recursive call to '~ArrayNewThrowElem' participates in an unbounded cycle with 'bad_array_new_partial_dtor_rec' (via implicit destructor '~ArrayNewThrowElem' has no bounded depth guard)}}
}

struct ArrayNewWrapElem;
ArrayNewWrapElem* bad_array_new_partial_dtor_wrap_rec();
struct ArrayNewInnerM {
    ArrayNewInnerM();
    ~ArrayNewInnerM();
};
struct ArrayNewWrapElem {
    ArrayNewInnerM m;
};
inline ArrayNewInnerM::~ArrayNewInnerM() {
    (void)bad_array_new_partial_dtor_wrap_rec();  // expected-warning {{mutually recursive call to 'bad_array_new_partial_dtor_wrap_rec' participates in an unbounded cycle with '~ArrayNewInnerM'}}
}
ArrayNewWrapElem* bad_array_new_partial_dtor_wrap_rec() {
    return new ArrayNewWrapElem[2];  // expected-warning {{mutually recursive call to '~ArrayNewInnerM' participates in an unbounded cycle with 'bad_array_new_partial_dtor_wrap_rec' (via implicit destructor '~ArrayNewInnerM' has no bounded depth guard)}}
}

struct ArrayNewNoThrowElem;
ArrayNewNoThrowElem* ok_array_new_nothrow_elem();
struct ArrayNewNoThrowElem {
    ArrayNewNoThrowElem() noexcept;
    ~ArrayNewNoThrowElem();
};
inline ArrayNewNoThrowElem::~ArrayNewNoThrowElem() {
    (void)ok_array_new_nothrow_elem();
}
ArrayNewNoThrowElem* ok_array_new_nothrow_elem() {
    return new ArrayNewNoThrowElem[2];
}

struct ArrayNewSingleElem;
ArrayNewSingleElem* ok_array_new_single_elem();
struct ArrayNewSingleElem {
    ArrayNewSingleElem();
    ~ArrayNewSingleElem();
};
inline ArrayNewSingleElem::~ArrayNewSingleElem() {
    (void)ok_array_new_single_elem();
}
ArrayNewSingleElem* ok_array_new_single_elem() {
    return new ArrayNewSingleElem[1];
}

#if __cplusplus >= 202002L
struct ArrayNewDeducedElem;
ArrayNewDeducedElem (*bad_array_new_deduced_multidim_dtor_rec())[2];
struct ArrayNewDeducedElem {
    ArrayNewDeducedElem();
    ~ArrayNewDeducedElem();
};
inline ArrayNewDeducedElem::~ArrayNewDeducedElem() {
    (void)bad_array_new_deduced_multidim_dtor_rec();  // expected-warning {{mutually recursive call to 'bad_array_new_deduced_multidim_dtor_rec' participates in an unbounded cycle with '~ArrayNewDeducedElem'}}
}
ArrayNewDeducedElem (*bad_array_new_deduced_multidim_dtor_rec())[2] {
    return new ArrayNewDeducedElem[][2]{{}};  // expected-warning {{mutually recursive call to '~ArrayNewDeducedElem' participates in an unbounded cycle with 'bad_array_new_deduced_multidim_dtor_rec' (via implicit destructor '~ArrayNewDeducedElem' has no bounded depth guard)}}
}
#endif
#endif

void sneaky_dbl_ptr(const unsigned* const* pp) {
    *const_cast<unsigned*>(*pp) = 2;
}
unsigned bad_dbl_ptr_const_cast(unsigned d) {
    if (!d) return 0;
    const unsigned* const p = &d;
    sneaky_dbl_ptr(&p);
    return 1 + bad_dbl_ptr_const_cast(d - 1);  // expected-warning {{recursive call to 'bad_dbl_ptr_const_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

struct PtrBearingInner {
    const unsigned* p;
};
struct PtrBearingOuter {
    PtrBearingInner inner;
};
void sneaky_ptr_bearing_member(const PtrBearingOuter* o) {
    PtrBearingInner c = o->inner;
    *const_cast<unsigned*>(c.p) = 2;
}
unsigned bad_ptr_bearing_member_const_cast(unsigned d) {
    if (!d) return 0;
    const PtrBearingOuter o{{&d}};
    sneaky_ptr_bearing_member(&o);
    return 1 + bad_ptr_bearing_member_const_cast(d - 1);  // expected-warning {{recursive call to 'bad_ptr_bearing_member_const_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

// ---------------------------------------------------------------------------
// Round 49 regression: implicit range-for iterator variables in frame estimates
// ---------------------------------------------------------------------------
void consume_range_elem(int);

struct HugeRangeIter {
    char data[32768];
    int operator*() const;
    HugeRangeIter& operator++();
    bool operator!=(const HugeRangeIter&) const;
};
struct HugeIterRange {
    HugeRangeIter begin();
    HugeRangeIter end();
};
void bad_range_for_huge_iter(HugeIterRange& r) {
    for (int x : r) {  // expected-warning {{local variable '__begin1' (32768 bytes) exceeds stack frame limit (16384 bytes)}} expected-warning {{local variable '__end1' (32768 bytes) exceeds stack frame limit (16384 bytes)}}
        consume_range_elem(x);
    }
}

struct HalfRangeIter {
    char data[12000];
    int operator*() const;
    HalfRangeIter& operator++();
    bool operator!=(const HalfRangeIter&) const;
};
struct HalfIterRange {
    HalfRangeIter begin();
    HalfRangeIter end();
};
void bad_range_for_half_iters_cumulative(HalfIterRange& r) {  // expected-warning {{stack frame size of 'bad_range_for_half_iters_cumulative' (24020 bytes) exceeds limit (16384 bytes)}}
    for (int x : r) {
        consume_range_elem(x);
    }
}

struct HugeTempRange {
    char data[32768];
    int* begin();
    int* end();
};
HugeTempRange make_huge_temp_range();
void bad_range_for_huge_temp_range() {
    for (int x : make_huge_temp_range()) {  // expected-warning {{temporary object (32768 bytes) exceeds stack frame limit (16384 bytes)}}
        consume_range_elem(x);
    }
}

struct SmallIterRange {
    int data[4];
    int* begin();
    int* end();
};
void ok_range_for_small_range(SmallIterRange& r) {
    for (int x : r) {
        consume_range_elem(x);
    }
}

struct DestructorCycleIter {
    ~DestructorCycleIter();
    int operator*() const;
    DestructorCycleIter& operator++();
    bool operator!=(const DestructorCycleIter&) const;
};
struct DestructorCycleRange {
    DestructorCycleIter begin();
    DestructorCycleIter end();
};
void bad_range_for_iterator_destructor_cycle();
DestructorCycleIter::~DestructorCycleIter() { bad_range_for_iterator_destructor_cycle(); }  // expected-warning {{mutually recursive call to 'bad_range_for_iterator_destructor_cycle' participates in an unbounded cycle with '~DestructorCycleIter' (has no bounded depth guard or safecpp::recursion_budget descent)}}
void bad_range_for_iterator_destructor_cycle() {
    DestructorCycleRange r;
    for (int x : r) { consume_range_elem(x); }  // expected-warning {{mutually recursive call to '~DestructorCycleIter' participates in an unbounded cycle with 'bad_range_for_iterator_destructor_cycle' (via implicit destructor '~DestructorCycleIter' has no bounded depth guard)}}
}

extern void win64_six_ints(int, int, int, int, int, int) __attribute__((ms_abi));
void bad_ms_abi_outgoing_stack() {  // expected-warning {{stack frame size of 'bad_ms_abi_outgoing_stack' (16400 bytes) exceeds limit (16384 bytes)}}
    char b[16340];
    win64_six_ints(1, 2, 3, 4, 5, 6);
    (void)b;
}
void ok_ms_abi_outgoing_stack() {
    char b[16000];
    win64_six_ints(1, 2, 3, 4, 5, 6);
    (void)b;
}
#if defined(__linux__) && defined(__x86_64__)
struct LinuxMsAbiIndirectMember {
    void sink(int, int, int, int) __attribute__((ms_abi));
    void sink_three(int, int, int) __attribute__((ms_abi));
};
extern LinuxMsAbiIndirectMember linux_ms_abi_indirect_member;
extern decltype(&LinuxMsAbiIndirectMember::sink) linux_ms_abi_indirect_member_ptr;
extern decltype(&LinuxMsAbiIndirectMember::sink_three)
    linux_ms_abi_indirect_member_three_ptr;
extern char* stack_safety_escaped_linux_ms_abi;
struct LinuxMsAbiMemberPointerOwner {};
struct LinuxMsAbiDataMemberPointerOwner { int value; };
using LinuxMsAbiMemberPointer = void (LinuxMsAbiMemberPointerOwner::*)();
using LinuxMsAbiDataMemberPointer = int LinuxMsAbiDataMemberPointerOwner::*;
extern LinuxMsAbiMemberPointer linux_ms_abi_member_pointer;
extern LinuxMsAbiDataMemberPointer linux_ms_abi_data_member_pointer;
extern void linux_ms_abi_take_member_pointer(LinuxMsAbiMemberPointer)
    __attribute__((ms_abi));
extern void linux_ms_abi_take_data_member_pointer(LinuxMsAbiDataMemberPointer)
    __attribute__((ms_abi));
extern LinuxMsAbiMemberPointer linux_ms_abi_make_member_pointer(int, int, int, int)
    __attribute__((ms_abi));
extern LinuxMsAbiMemberPointer linux_ms_abi_make_member_pointer_three(int, int, int)
    __attribute__((ms_abi));
extern LinuxMsAbiDataMemberPointer linux_ms_abi_make_data_member_pointer(int, int, int, int)
    __attribute__((ms_abi));
void bad_linux_ms_abi_member_pointer_copy() {  // expected-warning {{stack frame size of 'bad_linux_ms_abi_member_pointer_copy' (16400 bytes) exceeds limit (16384 bytes)}}
    char b[16352];
    stack_safety_escaped_linux_ms_abi = b;
    linux_ms_abi_take_member_pointer(linux_ms_abi_member_pointer);
}
void ok_linux_ms_abi_member_pointer_copy_control() {
    char b[16336];
    stack_safety_escaped_linux_ms_abi = b;
    linux_ms_abi_take_member_pointer(linux_ms_abi_member_pointer);
}
void bad_linux_ms_abi_member_pointer_return_sret() {  // expected-warning {{stack frame size of 'bad_linux_ms_abi_member_pointer_return_sret' (16392 bytes) exceeds limit (16384 bytes)}}
    char b[16336];
    stack_safety_escaped_linux_ms_abi = b;
    LinuxMsAbiMemberPointer value = linux_ms_abi_make_member_pointer(1, 2, 3, 4);
    (void)value;
}
void ok_linux_ms_abi_member_pointer_return_three_args_control() {
    char b[16336];
    stack_safety_escaped_linux_ms_abi = b;
    LinuxMsAbiMemberPointer value = linux_ms_abi_make_member_pointer_three(1, 2, 3);
    (void)value;
}
void ok_linux_ms_abi_data_member_pointer_argument_control() {
    char b[16352];
    stack_safety_escaped_linux_ms_abi = b;
    linux_ms_abi_take_data_member_pointer(linux_ms_abi_data_member_pointer);
}
void ok_linux_ms_abi_data_member_pointer_return_boundary_control() {
    char b[16336];
    stack_safety_escaped_linux_ms_abi = b;
    LinuxMsAbiDataMemberPointer value =
        linux_ms_abi_make_data_member_pointer(1, 2, 3, 4);
    (void)value;
}
void bad_linux_ms_abi_indirect_member_outgoing_stack() {  // expected-warning {{stack frame size of 'bad_linux_ms_abi_indirect_member_outgoing_stack' (16392 bytes) exceeds limit (16384 bytes)}}
    char b[16352];
    stack_safety_escaped_linux_ms_abi = b;
    (linux_ms_abi_indirect_member.*linux_ms_abi_indirect_member_ptr)(1, 2, 3, 4);
}
void ok_linux_ms_abi_indirect_member_three_args_control() {
    char b[16352];
    stack_safety_escaped_linux_ms_abi = b;
    (linux_ms_abi_indirect_member.*linux_ms_abi_indirect_member_three_ptr)(1, 2, 3);
}
struct LinuxMsAbiDestructorParamControl {
    int value;
    __attribute__((ms_abi)) ~LinuxMsAbiDestructorParamControl() noexcept;
};
void ok_linux_ms_abi_by_value_param_no_shadow_control(LinuxMsAbiDestructorParamControl value) {
    char b[16368];
    (void)b;
    (void)value;
}
#endif
// Mixed ABI delete and SysV wide _BitInt result-pointer regressions.
#if defined(__linux__) && defined(__x86_64__)
struct LinuxMsAbiDeleteDestructor {
    __attribute__((ms_abi)) ~LinuxMsAbiDeleteDestructor() noexcept;
};
extern char* stack_safety_escaped_linux_ms_abi_delete;
void bad_linux_ms_abi_delete_destructor_outgoing_stack(LinuxMsAbiDeleteDestructor* value) {  // expected-warning {{stack frame size of 'bad_linux_ms_abi_delete_destructor_outgoing_stack' (16392 bytes) exceeds limit (16384 bytes)}}
    char bytes[16352];
    stack_safety_escaped_linux_ms_abi_delete = bytes;
    delete value;
}
struct LinuxSysVDeleteDestructor {
    ~LinuxSysVDeleteDestructor() noexcept;
};
void ok_linux_sysv_delete_destructor_boundary(LinuxSysVDeleteDestructor* value) {
    char bytes[16352];
    stack_safety_escaped_linux_ms_abi_delete = bytes;
    delete value;
}

#if defined(__BITINT_MAXWIDTH__) && __BITINT_MAXWIDTH__ >= 256
using LinuxWideBitInt = _BitInt(256);
extern LinuxWideBitInt linux_make_wide_bitint(int, int, int, int, int, int);
extern LinuxWideBitInt linux_make_wide_bitint_five(int, int, int, int, int);
extern void linux_retain_wide_bitint(const LinuxWideBitInt&);
extern char* stack_safety_escaped_linux_wide_bitint;
void bad_linux_wide_bitint_sret_spill() {  // expected-warning {{stack frame size of 'bad_linux_wide_bitint_sret_spill' (16392 bytes) exceeds limit (16384 bytes)}}
    char bytes[16352];
    stack_safety_escaped_linux_wide_bitint = bytes;
    LinuxWideBitInt value = linux_make_wide_bitint(1, 2, 3, 4, 5, 6);
    linux_retain_wide_bitint(value);
}
void ok_linux_wide_bitint_sret_five_registers() {
    char bytes[16352];
    stack_safety_escaped_linux_wide_bitint = bytes;
    LinuxWideBitInt value = linux_make_wide_bitint_five(1, 2, 3, 4, 5);
    linux_retain_wide_bitint(value);
}
#endif
#endif
struct Win64SmallNonTrivialReturn {
    Win64SmallNonTrivialReturn();
    int value;
};
extern Win64SmallNonTrivialReturn win64_make_small_nontrivial(int, int, int, int)
    __attribute__((ms_abi));
#if defined(_MSC_VER)
void bad_ms_abi_small_nontrivial_return() {  // expected-warning {{stack frame size of 'bad_ms_abi_small_nontrivial_return' (16388 bytes) exceeds limit (16384 bytes)}}
    char b[16344];
    Win64SmallNonTrivialReturn value = win64_make_small_nontrivial(1, 2, 3, 4);
    (void)b;
    (void)value;
}
#else
void ok_linux_ms_abi_small_nontrivial_return_control() {
    char b[16332];
    Win64SmallNonTrivialReturn value = win64_make_small_nontrivial(1, 2, 3, 4);
    (void)b;
    (void)value;
}
#endif
struct Win64SmallTrivialReturn { int value; };
extern Win64SmallTrivialReturn win64_make_small_trivial(int, int, int, int)
    __attribute__((ms_abi));
void ok_ms_abi_small_trivial_return_control() {
    char b[16332];
    Win64SmallTrivialReturn value = win64_make_small_trivial(1, 2, 3, 4);
    (void)b;
    (void)value;
}
struct Win64SmallPrivateReturn {
private:
    int value;
public:
    int get() const;
};
extern Win64SmallPrivateReturn win64_make_small_private(int, int, int, int)
    __attribute__((ms_abi));
#if defined(_MSC_VER)
void bad_ms_abi_small_private_return() {  // expected-warning {{stack frame size of 'bad_ms_abi_small_private_return' (16388 bytes) exceeds limit (16384 bytes)}}
    char b[16344];
    Win64SmallPrivateReturn value = win64_make_small_private(1, 2, 3, 4);
    (void)b;
    (void)value;
}
#else
void ok_linux_ms_abi_small_private_return_control() {
    char b[16332];
    Win64SmallPrivateReturn value = win64_make_small_private(1, 2, 3, 4);
    (void)b;
    (void)value;
}
#endif

struct Win64EmptyBase {};
struct Win64SmallBaseReturn : Win64EmptyBase { int value; };
extern Win64SmallBaseReturn win64_make_small_base(int, int, int, int) __attribute__((ms_abi));
#if defined(_MSC_VER)
void bad_ms_abi_small_base_return() {  // expected-warning {{stack frame size of 'bad_ms_abi_small_base_return' (16388 bytes) exceeds limit (16384 bytes)}}
    char b[16344];
    Win64SmallBaseReturn value = win64_make_small_base(1, 2, 3, 4);
    (void)b;
    (void)value;
}
#else
void ok_linux_ms_abi_small_base_return_control() {
    char b[16332];
    Win64SmallBaseReturn value = win64_make_small_base(1, 2, 3, 4);
    (void)b;
    (void)value;
}
#endif

struct Win64SmallReturnMaker {
    Win64SmallTrivialReturn make(int, int, int) __attribute__((ms_abi));
};
#if defined(_MSC_VER)
void bad_ms_abi_small_return_from_method(Win64SmallReturnMaker& maker) {  // expected-warning {{stack frame size of 'bad_ms_abi_small_return_from_method' (16396 bytes) exceeds limit (16384 bytes)}}
    char b[16344];
    Win64SmallTrivialReturn value = maker.make(1, 2, 3);
    (void)b;
    (void)value;
}
#else
void ok_linux_ms_abi_small_return_from_method_control(Win64SmallReturnMaker& maker) {
    char b[16332];
    Win64SmallTrivialReturn value = maker.make(1, 2, 3);
    (void)b;
    (void)value;
}
#endif

using Win64Vector = float __attribute__((vector_size(16)));
extern Win64Vector win64_vector_global;
extern void win64_take_vector(Win64Vector) __attribute__((ms_abi));
extern void win64_take_vector_ref(const Win64Vector&) __attribute__((ms_abi));
void bad_ms_abi_vector_copy() {  // expected-warning {{stack frame size of 'bad_ms_abi_vector_copy' (16400 bytes) exceeds limit (16384 bytes)}}
    char b[16340];
    win64_take_vector(win64_vector_global);
    (void)b;
}
void ok_ms_abi_vector_copy_below_limit() {
    char b[16320];
    win64_take_vector(win64_vector_global);
    (void)b;
}
void ok_ms_abi_vector_reference() {
    char b[16340];
    win64_take_vector_ref(win64_vector_global);
    (void)b;
}
#if defined(__linux__) && defined(__x86_64__)
using Win64WideInteger = __int128;
using Win64ComplexDouble = _Complex double;
extern Win64WideInteger win64_wide_integer_global;
extern Win64ComplexDouble win64_complex_double_global;
extern long double win64_long_double_global;
extern void win64_take_wide_integer(Win64WideInteger) __attribute__((ms_abi));
extern void win64_take_complex_double(Win64ComplexDouble) __attribute__((ms_abi));
extern void win64_take_long_double(long double) __attribute__((ms_abi));
extern Win64ComplexDouble win64_make_complex_double(int, int, int, int)
    __attribute__((ms_abi));
extern Win64ComplexDouble win64_make_complex_double_three_args(int, int, int)
    __attribute__((ms_abi));
extern Win64WideInteger win64_make_wide_integer(int, int, int, int)
    __attribute__((ms_abi));
extern void win64_take_wide_integer_ref(const Win64WideInteger&)
    __attribute__((ms_abi));
using Win64BitInt64 = _BitInt(64);
using Win64BitInt65 = _BitInt(65);
using Win64BitInt128 = _BitInt(128);
using Win64BitInt129 = _BitInt(129);
extern Win64BitInt64 win64_make_bitint64(int, int, int, int) __attribute__((ms_abi));
extern Win64BitInt65 win64_make_bitint65(int, int, int, int) __attribute__((ms_abi));
extern Win64BitInt65 win64_make_bitint65_three_args(int, int, int) __attribute__((ms_abi));
extern Win64BitInt128 win64_make_bitint128_three_args(int, int, int)
    __attribute__((ms_abi));
extern Win64BitInt128 win64_make_bitint128(int, int, int, int) __attribute__((ms_abi));
extern Win64BitInt129 win64_make_bitint129_three_args(int, int, int)
    __attribute__((ms_abi));
extern Win64BitInt129 win64_make_bitint129(int, int, int, int) __attribute__((ms_abi));
void bad_ms_abi_wide_integer_copy() {  // expected-warning {{stack frame size of 'bad_ms_abi_wide_integer_copy' (16400 bytes) exceeds limit (16384 bytes)}}
    char b[16340];
    win64_take_wide_integer(win64_wide_integer_global);
    (void)b;
}
void bad_ms_abi_complex_double_copy() {  // expected-warning {{stack frame size of 'bad_ms_abi_complex_double_copy' (16400 bytes) exceeds limit (16384 bytes)}}
    char b[16340];
    win64_take_complex_double(win64_complex_double_global);
    (void)b;
}
void bad_ms_abi_long_double_copy() {  // expected-warning {{stack frame size of 'bad_ms_abi_long_double_copy' (16400 bytes) exceeds limit (16384 bytes)}}
    char b[16340];
    win64_take_long_double(win64_long_double_global);
    (void)b;
}
void bad_ms_abi_complex_double_return() {  // expected-warning {{stack frame size of 'bad_ms_abi_complex_double_return' (16392 bytes) exceeds limit (16384 bytes)}}
    char b[16336];
    Win64ComplexDouble value = win64_make_complex_double(1, 2, 3, 4);
    (void)b;
    (void)value;
}
void ok_ms_abi_complex_double_return_three_args() {
    char b[16336];
    Win64ComplexDouble value = win64_make_complex_double_three_args(1, 2, 3);
    (void)b;
    (void)value;
}
void ok_ms_abi_wide_integer_return() {
    char b[16336];
    Win64WideInteger value = win64_make_wide_integer(1, 2, 3, 4);
    (void)b;
    (void)value;
}
void ok_ms_abi_wide_integer_copy_below_limit() {
    char b[16320];
    win64_take_wide_integer(win64_wide_integer_global);
    (void)b;
}
void ok_ms_abi_wide_integer_reference() {
    char b[16340];
    win64_take_wide_integer_ref(win64_wide_integer_global);
    (void)b;
}
void ok_ms_abi_bitint64_return_boundary() {
    char b[16336];
    Win64BitInt64 value = win64_make_bitint64(1, 2, 3, 4);
    (void)b;
    (void)value;
}
void bad_ms_abi_bitint65_return_sret() {  // expected-warning {{stack frame size of 'bad_ms_abi_bitint65_return_sret' (16392 bytes) exceeds limit (16384 bytes)}}
    char b[16336];
    Win64BitInt65 value = win64_make_bitint65(1, 2, 3, 4);
    (void)b;
    (void)value;
}
void ok_ms_abi_bitint65_return_three_args_control() {
    char b[16336];
    Win64BitInt65 value = win64_make_bitint65_three_args(1, 2, 3);
    (void)b;
    (void)value;
}
void ok_ms_abi_bitint128_return_three_args_boundary() {
    char b[16336];
    Win64BitInt128 value = win64_make_bitint128_three_args(1, 2, 3);
    (void)b;
    (void)value;
}
void bad_ms_abi_bitint128_return_sret() {  // expected-warning {{stack frame size of 'bad_ms_abi_bitint128_return_sret' (16392 bytes) exceeds limit (16384 bytes)}}
    char b[16336];
    Win64BitInt128 value = win64_make_bitint128(1, 2, 3, 4);
    (void)b;
    (void)value;
}
void ok_ms_abi_bitint129_return_three_args_boundary() {
    char b[16320];
    Win64BitInt129 value = win64_make_bitint129_three_args(1, 2, 3);
    (void)b;
    (void)value;
}
void bad_ms_abi_bitint129_return_sret() {  // expected-warning {{stack frame size of 'bad_ms_abi_bitint129_return_sret' (16400 bytes) exceeds limit (16384 bytes)}}
    char b[16336];
    Win64BitInt129 value = win64_make_bitint129(1, 2, 3, 4);
    (void)b;
    (void)value;
}
#endif
struct StaticMsAbiSubscript {
    static int operator[](int, int, int, int, int) __attribute__((ms_abi));
};
void bad_ms_abi_static_subscript_slots() {  // expected-warning {{stack frame size of 'bad_ms_abi_static_subscript_slots' (16393 bytes) exceeds limit (16384 bytes)}}
    char b[16344];
    StaticMsAbiSubscript obj;
    (void)obj[1, 2, 3, 4, 5];
    (void)b;
}
void ok_ms_abi_static_subscript_slots() {
    char b[16312];
    StaticMsAbiSubscript obj;
    (void)obj[1, 2, 3, 4, 5];
    (void)b;
}
struct SysvStaticSubscriptReceiver {
    char bytes[32768];
    static void operator[]();
};
extern SysvStaticSubscriptReceiver sysv_static_subscript_receiver;
void ok_sysv_static_subscript_receiver() {
    sysv_static_subscript_receiver[];
}
extern void sysv_take_large_record(SysvStaticSubscriptReceiver);
void bad_sysv_large_record_copy() {
    sysv_take_large_record(sysv_static_subscript_receiver);  // expected-warning {{outgoing argument (65536 bytes) exceeds stack frame limit (16384 bytes)}}
}
struct Win64LargeRecord { char bytes[32768]; };
extern Win64LargeRecord win64_large_record;
extern void win64_take_large_record(Win64LargeRecord) __attribute__((ms_abi));
extern void win64_take_large_record_ref(const Win64LargeRecord&) __attribute__((ms_abi));
void bad_ms_abi_large_record_copy() {
    win64_take_large_record(win64_large_record);  // expected-warning {{outgoing argument (32800 bytes) exceeds stack frame limit (16384 bytes)}}
}
void ok_ms_abi_large_record_reference() {
    char b[16340];
    win64_take_large_record_ref(win64_large_record);
    (void)b;
}
struct Win64SixArgCtor {
    Win64SixArgCtor(int, int, int, int, int, int) __attribute__((ms_abi));
    Win64SixArgCtor(int, int, int) __attribute__((ms_abi));
};
void bad_ms_abi_constructor_outgoing_stack() {  // expected-warning {{stack frame size of 'bad_ms_abi_constructor_outgoing_stack' (16409 bytes) exceeds limit (16384 bytes)}}
    char b[16340];
    Win64SixArgCtor value(1, 2, 3, 4, 5, 6);
    (void)b;
    (void)value;
}
void ok_ms_abi_constructor_outgoing_stack() {
    char b[16320];
    Win64SixArgCtor value(1, 2, 3);
    (void)b;
    (void)value;
}
void* operator new(__SIZE_TYPE__, int, int, int, int, int, int) __attribute__((ms_abi));
void bad_ms_abi_placement_new_outgoing_stack() {  // expected-warning {{stack frame size of 'bad_ms_abi_placement_new_outgoing_stack' (16416 bytes) exceeds limit (16384 bytes)}}
    char b[16340];
    int* p = new (1, 2, 3, 4, 5, 6) int;
    (void)b;
    (void)p;
}
void ok_ms_abi_placement_new_outgoing_stack() {
    char b[16000];
    int* p = new (1, 2, 3, 4, 5, 6) int;
    (void)b;
    (void)p;
}
using Win64PlacementVector = float __attribute__((vector_size(16)));
extern Win64PlacementVector win64_placement_vector;
void* operator new(__SIZE_TYPE__, int, ...) __attribute__((ms_abi));
void bad_ms_abi_variadic_placement_vector() {  // expected-warning {{stack frame size of 'bad_ms_abi_variadic_placement_vector' (16408 bytes) exceeds limit (16384 bytes)}}
    char b[16340];
    int* p = new (1, win64_placement_vector) int;
    (void)b;
    (void)p;
}
struct SysvPlacementTag {};
void* operator new(__SIZE_TYPE__, SysvPlacementTag, int, int, int, int, int);
void ok_sysv_placement_new_outgoing_stack() {
    char b[16340];
    int* p = new (SysvPlacementTag{}, 2, 3, 4, 5, 6) int;
    (void)b;
    (void)p;
}
struct Win64LargeRecordCtor {
    Win64LargeRecordCtor(Win64LargeRecord) __attribute__((ms_abi));
};
void bad_ms_abi_large_record_constructor_copy() {  // expected-warning {{stack frame size of 'bad_ms_abi_large_record_constructor_copy' (32801 bytes) exceeds limit (16384 bytes)}}
    Win64LargeRecordCtor value(win64_large_record);
    (void)value;
}

// ---------------------------------------------------------------------------
// Round 50 regression: resolve final overrider with using-declaration on concrete receiver
// ---------------------------------------------------------------------------
void bad_using_decl_virtual_rec();
struct UsingVirtBase {
    virtual ~UsingVirtBase() = default;
    virtual void run() {}
};
struct UsingVirtDerived : UsingVirtBase {
    void run() override {
        bad_using_decl_virtual_rec();  // expected-warning {{mutually recursive call to 'bad_using_decl_virtual_rec' participates in an unbounded cycle with 'run'}}
    }
};
struct UsingVirtLeaf : UsingVirtDerived {
    using UsingVirtBase::run;
};
void bad_using_decl_virtual_rec() {
    UsingVirtLeaf x;
    x.run();  // expected-warning {{mutually recursive call to 'run' participates in an unbounded cycle with 'bad_using_decl_virtual_rec'}}
}

void ok_using_decl_qualified_base_call() {
    UsingVirtLeaf x;
    x.UsingVirtBase::run();
}

void bad_using_decl_virtual_op_rec();
struct UsingOpBase {
    virtual ~UsingOpBase() = default;
    virtual void operator()() {}
};
struct UsingOpDerived : UsingOpBase {
    void operator()() override {
        bad_using_decl_virtual_op_rec();  // expected-warning {{mutually recursive call to 'bad_using_decl_virtual_op_rec' participates in an unbounded cycle with 'operator()'}}
    }
};
struct UsingOpLeaf : UsingOpDerived {
    using UsingOpBase::operator();
};
void bad_using_decl_virtual_op_rec() {
    UsingOpLeaf x;
    x();  // expected-warning {{mutually recursive call to 'operator()' participates in an unbounded cycle with 'bad_using_decl_virtual_op_rec'}}
}

void ok_using_decl_nonrec_sibling();
struct UsingSafeBase {
    virtual ~UsingSafeBase() = default;
    virtual void run() {}
};
struct UsingSafeDerived : UsingSafeBase {
    void run() override {}
};
struct UsingRecSibling : UsingSafeBase {
    void run() override {
        ok_using_decl_nonrec_sibling();
    }
};
struct UsingSafeLeaf : UsingSafeDerived {
    using UsingSafeBase::run;
};
void ok_using_decl_nonrec_sibling() {
    UsingSafeLeaf x;
    x.run();
}

// ---------------------------------------------------------------------------
// Round 51 regressions: const-ref call escapes & throwing placement-new delete
// ---------------------------------------------------------------------------
void reset_via_const_ref(const unsigned& x) {
    const_cast<unsigned&>(x) = 2;
}
void opaque_const_ref_reader(const unsigned& x);
void addr_escape_via_const_ref(const unsigned& x) {
    *const_cast<unsigned*>(&x) = 2;
}
unsigned readonly_const_ref_helper(const unsigned& x) {
    return x + 1;
}

unsigned bad_const_ref_const_cast_reset(unsigned d) {
    if (!d) return 0;
    reset_via_const_ref(d);
    return 1 + bad_const_ref_const_cast_reset(d - 1);  // expected-warning {{recursive call to 'bad_const_ref_const_cast_reset' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_const_ref_opaque_call(unsigned d) {
    if (!d) return 0;
    opaque_const_ref_reader(d);
    return 1 + bad_const_ref_opaque_call(d - 1);  // expected-warning {{recursive call to 'bad_const_ref_opaque_call' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_const_ref_addr_escape(unsigned d) {
    if (!d) return 0;
    addr_escape_via_const_ref(d);
    return 1 + bad_const_ref_addr_escape(d - 1);  // expected-warning {{recursive call to 'bad_const_ref_addr_escape' has no bounded depth guard or safecpp::recursion_budget descent}}
}

void sneaky_reset_ref_via_identity(const unsigned& x) {
    const_cast<unsigned&>(identity_const_ref(x)) = 2;
}
unsigned bad_const_ref_via_identity_const_cast(unsigned d) {
    if (!d) return 0;
    sneaky_reset_ref_via_identity(d);
    return 1 + bad_const_ref_via_identity_const_cast(d - 1);  // expected-warning {{recursive call to 'bad_const_ref_via_identity_const_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_const_ref_readonly_call(unsigned d) {
    if (!d) return 0;
    (void)readonly_const_ref_helper(d);
    return 1 + ok_const_ref_readonly_call(d - 1);
}

unsigned ok_const_ref_prvalue_temp(unsigned d) {
    if (!d) return 0;
    opaque_const_ref_reader(d - 1);
    return 1 + ok_const_ref_prvalue_temp(d - 1);
}

#if defined(__cpp_exceptions)
struct PlacementDelTag {};
struct PlacementDelNoThrowTag {};
struct PlacementThrowCtorM {
    PlacementThrowCtorM();
};
struct PlacementNoThrowCtorM {
    PlacementNoThrowCtorM() noexcept;
};
void bad_placement_new_throw_operator_delete_rec();
void* operator new(__SIZE_TYPE__, PlacementDelTag) noexcept;
void operator delete(void*, PlacementDelTag) noexcept {
    bad_placement_new_throw_operator_delete_rec();  // expected-warning {{mutually recursive call to 'bad_placement_new_throw_operator_delete_rec' participates in an unbounded cycle with 'operator delete'}}
}
void bad_placement_new_throw_operator_delete_rec() {
    try {
        (void)new (PlacementDelTag{}) PlacementThrowCtorM;  // expected-warning {{mutually recursive call to 'operator delete' participates in an unbounded cycle with 'bad_placement_new_throw_operator_delete_rec' (via allocation/deallocation operator 'operator delete' has no bounded depth guard)}}
    } catch (...) {
    }
}

void ok_placement_new_nothrow_ctor_operator_delete();
void* operator new(__SIZE_TYPE__, PlacementDelNoThrowTag) noexcept;
void operator delete(void*, PlacementDelNoThrowTag) noexcept {
    ok_placement_new_nothrow_ctor_operator_delete();
}
void ok_placement_new_nothrow_ctor_operator_delete() {
    try {
        (void)new (PlacementDelNoThrowTag{}) PlacementNoThrowCtorM;
    } catch (...) {
    }
}
#endif

// ---------------------------------------------------------------------------
// Round 52 regression: SysV x86-64 eightbyte ABI classification for small records
// ---------------------------------------------------------------------------
struct SseDoubleRec {
    double x;
};
struct MixedIntDoubleRec {
    int a;
    double b;
};
struct MergedIntFloatRec {
    int a;
    float b;
};
struct LongDoubleRec {
    long double x;
};
void retain_sse_bytes(char*);
void sink_eight_doubles_six_d(double, double, double, double, double, double, double, double,
                              SseDoubleRec, SseDoubleRec, SseDoubleRec, SseDoubleRec,
                              SseDoubleRec, SseDoubleRec);
void sink_eight_doubles_mixed(double, double, double, double, double, double, double, double,
                              MixedIntDoubleRec);
void sink_eight_doubles_merged(double, double, double, double, double, double, double, double,
                               MergedIntFloatRec);
void sink_small_sse_rec(SseDoubleRec);
void sink_long_double_rec(LongDoubleRec);

void bad_sse_record_spill_after_eight_doubles() {  // expected-warning {{stack frame size of 'bad_sse_record_spill_after_eight_doubles' (16416 bytes) exceeds limit (16384 bytes)}}
    char bytes[16360];
    retain_sse_bytes(bytes);
    sink_eight_doubles_six_d(0, 0, 0, 0, 0, 0, 0, 0, SseDoubleRec{1}, SseDoubleRec{2},
                             SseDoubleRec{3}, SseDoubleRec{4}, SseDoubleRec{5}, SseDoubleRec{6});
}

void bad_mixed_int_double_spill_after_eight_doubles() {  // expected-warning {{stack frame size of 'bad_mixed_int_double_spill_after_eight_doubles' (16400 bytes) exceeds limit (16384 bytes)}}
    char bytes[16376];
    retain_sse_bytes(bytes);
    sink_eight_doubles_mixed(0, 0, 0, 0, 0, 0, 0, 0, MixedIntDoubleRec{1, 2.0});
}

void ok_merged_int_float_fits_in_gpr_after_eight_doubles() {
    char bytes[16376];
    retain_sse_bytes(bytes);
    sink_eight_doubles_merged(0, 0, 0, 0, 0, 0, 0, 0, MergedIntFloatRec{1, 2.0f});
}

void ok_small_sse_rec_fits_in_xmm() {
    char bytes[16376];
    retain_sse_bytes(bytes);
    sink_small_sse_rec(SseDoubleRec{1.0});
}

void bad_long_double_rec_classified_memory() {  // expected-warning {{stack frame size of 'bad_long_double_rec_classified_memory' (16400 bytes) exceeds limit (16384 bytes)}}
    char bytes[16376];
    retain_sse_bytes(bytes);
    sink_long_double_rec(LongDoubleRec{1.0L});
}

// ---------------------------------------------------------------------------
// Round 53 regressions: const-ref placement-new & virtual derived operator delete
// ---------------------------------------------------------------------------
struct PlacementConstRefMutTag {};
struct PlacementConstRefOpaqueTag {};
struct PlacementConstRefReadOnlyTag {};
alignas(alignof(int)) unsigned char g_placement_const_ref_buf[sizeof(int)];
void* operator new(__SIZE_TYPE__, PlacementConstRefMutTag, const unsigned& d) noexcept {
    const_cast<unsigned&>(d) = 2;
    return g_placement_const_ref_buf;
}
void* operator new(__SIZE_TYPE__, PlacementConstRefOpaqueTag, const unsigned&) noexcept;
void* operator new(__SIZE_TYPE__, PlacementConstRefReadOnlyTag, const unsigned& d) noexcept {
    (void)d;
    return g_placement_const_ref_buf;
}

unsigned bad_placement_new_const_ref_const_cast(unsigned d) {
    if (!d) return 0;
    (void)new (PlacementConstRefMutTag{}, d) int;
    return 1 + bad_placement_new_const_ref_const_cast(d - 1);  // expected-warning {{recursive call to 'bad_placement_new_const_ref_const_cast' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned bad_placement_new_opaque_const_ref(unsigned d) {
    if (!d) return 0;
    (void)new (PlacementConstRefOpaqueTag{}, d) int;
    return 1 + bad_placement_new_opaque_const_ref(d - 1);  // expected-warning {{recursive call to 'bad_placement_new_opaque_const_ref' has no bounded depth guard or safecpp::recursion_budget descent}}
}

unsigned ok_placement_new_const_ref_readonly(unsigned d) {
    if (!d) return 0;
    (void)new (PlacementConstRefReadOnlyTag{}, d) int;
    (void)new (PlacementConstRefOpaqueTag{}, d - 1) int;
    return 1 + ok_placement_new_const_ref_readonly(d - 1);
}

void bad_virtual_delete_derived_operator_delete_rec();
struct VirtDelBase {
    virtual ~VirtDelBase() {}
};
struct VirtDelDerived : VirtDelBase {
    static void operator delete(void*) noexcept {
        bad_virtual_delete_derived_operator_delete_rec();  // expected-warning {{mutually recursive call to 'bad_virtual_delete_derived_operator_delete_rec' participates in an unbounded cycle with 'operator delete'}}
    }
};
void bad_virtual_delete_derived_operator_delete_rec() {
    VirtDelBase* p = new VirtDelDerived;
    delete p;  // expected-warning {{mutually recursive call to 'operator delete' participates in an unbounded cycle with 'bad_virtual_delete_derived_operator_delete_rec' (via allocation/deallocation operator 'operator delete' has no bounded depth guard)}}
}

void bad_virtual_delete_grandchild_operator_delete_rec();
struct VirtDelGrandBase {
    virtual ~VirtDelGrandBase() {}
};
struct VirtDelGrandMid : VirtDelGrandBase {
    static void operator delete(void*) noexcept {
        bad_virtual_delete_grandchild_operator_delete_rec();  // expected-warning {{mutually recursive call to 'bad_virtual_delete_grandchild_operator_delete_rec' participates in an unbounded cycle with 'operator delete'}}
    }
};
struct VirtDelGrandChild : VirtDelGrandMid {};
void bad_virtual_delete_grandchild_operator_delete_rec() {
    VirtDelGrandBase* p = new VirtDelGrandChild;
    delete p;  // expected-warning {{mutually recursive call to 'operator delete' participates in an unbounded cycle with 'bad_virtual_delete_grandchild_operator_delete_rec' (via allocation/deallocation operator 'operator delete' has no bounded depth guard)}}
}

struct VirtDelSafeBase {
    virtual ~VirtDelSafeBase() {}
};
struct VirtDelSafeDerived : VirtDelSafeBase {
    static void operator delete(void*) noexcept {}
};
void ok_virtual_delete_nonrec_derived_operator_delete() {
    VirtDelSafeBase* p = new VirtDelSafeDerived;
    delete p;
}

void ok_global_virtual_delete_skips_derived_operator_delete_rec();
struct GlobalVirtDelBase {
    virtual ~GlobalVirtDelBase() {}
};
struct GlobalVirtDelDerived : GlobalVirtDelBase {
    static void operator delete(void*) noexcept {
        ok_global_virtual_delete_skips_derived_operator_delete_rec();
    }
};
void ok_global_virtual_delete_skips_derived_operator_delete_rec() {
    GlobalVirtDelBase* p = new GlobalVirtDelDerived;
    ::delete p;
}

// ---------------------------------------------------------------------------
// Round 54 regressions: SysV vector argument spills and selected delete overload
// ---------------------------------------------------------------------------
using StackVec128 = float __attribute__((vector_size(16)));
void sink_eight_doubles_vectors(double, double, double, double, double, double, double, double,
                                StackVec128, StackVec128, StackVec128);
void sink_eight_doubles_two_vectors(double, double, double, double, double, double, double, double,
                                    StackVec128, StackVec128);
void bad_sse_vector_spill_after_eight_doubles() {  // expected-warning {{stack frame size of 'bad_sse_vector_spill_after_eight_doubles' (16400 bytes) exceeds limit (16384 bytes)}}
    char bytes[16352];
    retain_sse_bytes(bytes);
    sink_eight_doubles_vectors(0, 0, 0, 0, 0, 0, 0, 0, StackVec128{}, StackVec128{}, StackVec128{});
}
void ok_two_sse_vectors_fit_after_eight_doubles() {
    char bytes[16352];
    retain_sse_bytes(bytes);
    sink_eight_doubles_two_vectors(0, 0, 0, 0, 0, 0, 0, 0, StackVec128{}, StackVec128{});
}
void sink_eight_doubles_complexes(double, double, double, double, double, double, double, double,
                                  __complex__ double, __complex__ double, __complex__ double);
void bad_sse_complex_spill_after_eight_doubles() {  // expected-warning {{stack frame size of 'bad_sse_complex_spill_after_eight_doubles' (16400 bytes) exceeds limit (16384 bytes)}}
    char bytes[16352];
    retain_sse_bytes(bytes);
    sink_eight_doubles_complexes(0, 0, 0, 0, 0, 0, 0, 0, {}, {}, {});
}

void ok_virtual_delete_ignores_unselected_sized_overload();
struct VirtDelSizedBase {
    virtual ~VirtDelSizedBase() {}
};
struct VirtDelSizedDerived final : VirtDelSizedBase {
    static void operator delete(void*) noexcept {}
    static void operator delete(void*, __SIZE_TYPE__) noexcept {
        ok_virtual_delete_ignores_unselected_sized_overload();
    }
};
void ok_virtual_delete_ignores_unselected_sized_overload() {
    VirtDelSizedBase* p = new VirtDelSizedDerived;
    delete p;
}

// ---------------------------------------------------------------------------
// Round 54 regression: partial aggregate initialization subobject cleanup
// ---------------------------------------------------------------------------
#if defined(__cpp_exceptions)
[[noreturn]] int partial_agg_fail();
[[noreturn]] int partial_agg_fail_noexcept() noexcept;

struct PartialAggM {
    PartialAggM() noexcept;
    ~PartialAggM();
};
struct PartialAggS {
    PartialAggM m;
    int x;
};
void bad_partial_agg_init_designated_rec();
inline PartialAggM::~PartialAggM() {
    bad_partial_agg_init_designated_rec();  // expected-warning {{mutually recursive call to 'bad_partial_agg_init_designated_rec' participates in an unbounded cycle with '~PartialAggM'}}
}
void bad_partial_agg_init_designated_rec() {
    try {
        PartialAggS s{.x = partial_agg_fail()};  // expected-warning {{mutually recursive call to '~PartialAggM' participates in an unbounded cycle with 'bad_partial_agg_init_designated_rec' (via implicit destructor '~PartialAggM' has no bounded depth guard)}}
        (void)s;
    } catch (...) {
    }
}

#if __cplusplus >= 202002L
struct PartialParenM {
    PartialParenM() noexcept;
    ~PartialParenM();
};
struct PartialParenS {
    PartialParenM m;
    int x;
};
void bad_partial_agg_paren_init_rec();
inline PartialParenM::~PartialParenM() {
    bad_partial_agg_paren_init_rec();  // expected-warning {{mutually recursive call to 'bad_partial_agg_paren_init_rec' participates in an unbounded cycle with '~PartialParenM'}}
}
void bad_partial_agg_paren_init_rec() {
    try {
        PartialParenS s(PartialParenM{}, partial_agg_fail());  // expected-warning {{mutually recursive call to '~PartialParenM' participates in an unbounded cycle with 'bad_partial_agg_paren_init_rec' (via implicit destructor '~PartialParenM' has no bounded depth guard)}}
        (void)s;
    } catch (...) {
    }
}
#endif

struct PartialArrM {
    PartialArrM() noexcept;
    ~PartialArrM();
};
void bad_partial_agg_array_init_rec();
inline PartialArrM::~PartialArrM() {
    bad_partial_agg_array_init_rec();  // expected-warning {{mutually recursive call to 'bad_partial_agg_array_init_rec' participates in an unbounded cycle with '~PartialArrM'}}
}
void bad_partial_agg_array_init_rec() {
    try {
        PartialArrM arr[2] = {PartialArrM{}, (partial_agg_fail(), PartialArrM{})};  // expected-warning {{mutually recursive call to '~PartialArrM' participates in an unbounded cycle with 'bad_partial_agg_array_init_rec' (via implicit destructor '~PartialArrM' has no bounded depth guard)}}
        (void)arr;
    } catch (...) {
    }
}

struct PartialNestedM {
    PartialNestedM() noexcept;
    ~PartialNestedM();
};
struct PartialNestedInner {
    PartialNestedM m;
    int x;
};
struct PartialNestedOuter {
    PartialNestedInner inner;
    int y;
};
void bad_partial_agg_nested_init_rec();
inline PartialNestedM::~PartialNestedM() {
    bad_partial_agg_nested_init_rec();  // expected-warning {{mutually recursive call to 'bad_partial_agg_nested_init_rec' participates in an unbounded cycle with '~PartialNestedM'}}
}
void bad_partial_agg_nested_init_rec() {
    try {
        PartialNestedOuter o{.y = partial_agg_fail()};  // expected-warning {{mutually recursive call to '~PartialNestedM' participates in an unbounded cycle with 'bad_partial_agg_nested_init_rec' (via implicit destructor '~PartialNestedM' has no bounded depth guard)}}
        (void)o;
    } catch (...) {
    }
}

struct PartialNoThrowM {
    PartialNoThrowM() noexcept;
    ~PartialNoThrowM();
};
struct PartialNoThrowS {
    PartialNoThrowM m;
    int x;
};
void ok_partial_agg_init_noexcept_noreturn();
inline PartialNoThrowM::~PartialNoThrowM() {
    ok_partial_agg_init_noexcept_noreturn();
}
void ok_partial_agg_init_noexcept_noreturn() {
    try {
        PartialNoThrowS s{.x = partial_agg_fail_noexcept()};
        (void)s;
    } catch (...) {
    }
}

struct PartialLamM {
    PartialLamM() noexcept;
    ~PartialLamM();
};
struct PartialLamS {
    PartialLamM m;
    int x;
};
void bad_partial_agg_lambda_comma_rec();
inline PartialLamM::~PartialLamM() {
    bad_partial_agg_lambda_comma_rec();  // expected-warning {{mutually recursive call to 'bad_partial_agg_lambda_comma_rec' participates in an unbounded cycle with '~PartialLamM'}}
}
void bad_partial_agg_lambda_comma_rec() {
    try {
        PartialLamS s{.x = ((void)[]() { partial_agg_fail(); }, partial_agg_fail())};  // expected-warning {{mutually recursive call to '~PartialLamM' participates in an unbounded cycle with 'bad_partial_agg_lambda_comma_rec' (via implicit destructor '~PartialLamM' has no bounded depth guard)}}
        (void)s;
    } catch (...) {
    }
}

struct PartialSingleNewM {
    PartialSingleNewM() noexcept;
    ~PartialSingleNewM();
};
struct PartialSingleNewS {
    PartialSingleNewM m;
    int x;
};
void bad_partial_agg_array_new_single_elem_rec();
inline PartialSingleNewM::~PartialSingleNewM() {
    bad_partial_agg_array_new_single_elem_rec();  // expected-warning {{mutually recursive call to 'bad_partial_agg_array_new_single_elem_rec' participates in an unbounded cycle with '~PartialSingleNewM'}}
}
void bad_partial_agg_array_new_single_elem_rec() {
    try {
        (void)new PartialSingleNewS[1]{{PartialSingleNewM{}, partial_agg_fail()}};  // expected-warning {{mutually recursive call to '~PartialSingleNewM' participates in an unbounded cycle with 'bad_partial_agg_array_new_single_elem_rec' (via implicit destructor '~PartialSingleNewM' has no bounded depth guard)}}
    } catch (...) {
    }
}
#endif

// ---------------------------------------------------------------------------
// Round 55 regressions: outgoing stack-arg alignment gaps & const-cond fn-ptrs
// ---------------------------------------------------------------------------
#define PAIR_INT_LD_1 int, long double
#define PAIR_INT_LD_5 PAIR_INT_LD_1, PAIR_INT_LD_1, PAIR_INT_LD_1, PAIR_INT_LD_1, PAIR_INT_LD_1
#define PAIR_INT_LD_20 PAIR_INT_LD_5, PAIR_INT_LD_5, PAIR_INT_LD_5, PAIR_INT_LD_5
#define PAIR_INT_LD_100 PAIR_INT_LD_20, PAIR_INT_LD_20, PAIR_INT_LD_20, PAIR_INT_LD_20, PAIR_INT_LD_20
#define PAIR_INT_LD_600 PAIR_INT_LD_100, PAIR_INT_LD_100, PAIR_INT_LD_100, PAIR_INT_LD_100, PAIR_INT_LD_100, PAIR_INT_LD_100

#define ARG_INT_LD_1 0, 0.0L
#define ARG_INT_LD_5 ARG_INT_LD_1, ARG_INT_LD_1, ARG_INT_LD_1, ARG_INT_LD_1, ARG_INT_LD_1
#define ARG_INT_LD_20 ARG_INT_LD_5, ARG_INT_LD_5, ARG_INT_LD_5, ARG_INT_LD_5
#define ARG_INT_LD_100 ARG_INT_LD_20, ARG_INT_LD_20, ARG_INT_LD_20, ARG_INT_LD_20, ARG_INT_LD_20
#define ARG_INT_LD_600 ARG_INT_LD_100, ARG_INT_LD_100, ARG_INT_LD_100, ARG_INT_LD_100, ARG_INT_LD_100, ARG_INT_LD_100

void sink_600_int_ld_pairs(PAIR_INT_LD_600);
void bad_outgoing_arg_alignment_gaps() {  // expected-warning {{stack frame size of 'bad_outgoing_arg_alignment_gaps' (19104 bytes) exceeds limit (16384 bytes)}}
    sink_600_int_ld_pairs(ARG_INT_LD_600);
}

#undef ARG_INT_LD_600
#undef ARG_INT_LD_100
#undef ARG_INT_LD_20
#undef ARG_INT_LD_5
#undef ARG_INT_LD_1
#undef PAIR_INT_LD_600
#undef PAIR_INT_LD_100
#undef PAIR_INT_LD_20
#undef PAIR_INT_LD_5
#undef PAIR_INT_LD_1

void ok_const_cond_fn_ptr_true_noop() {
    void (*const p)() = true ? &safe_leaf_for_fn_ptr : &ok_const_cond_fn_ptr_true_noop;
    p();
}

void ok_const_cond_fn_ptr_false_noop() {
    void (*const p)() = false ? &ok_const_cond_fn_ptr_false_noop : &safe_leaf_for_fn_ptr;
    p();
}

void bad_const_cond_fn_ptr_true_rec() {
    void (*const p)() = true ? &bad_const_cond_fn_ptr_true_rec : &safe_leaf_for_fn_ptr;
    p();  // expected-warning {{recursive call to 'bad_const_cond_fn_ptr_true_rec' has no bounded depth guard or safecpp::recursion_budget descent}}
}

void ok_const_bcond_fn_ptr_noop() {
    void (*const p)() = &safe_leaf_for_fn_ptr ?: &ok_const_bcond_fn_ptr_noop;
    p();
}

// ---------------------------------------------------------------------------
// Round 56 regressions: cleanup attribute calls & System V sret GPR reserve
// ---------------------------------------------------------------------------
void bad_cleanup_attr_rec();
void cleanup_calls_back(int*) { bad_cleanup_attr_rec(); }  // expected-warning {{mutually recursive call to 'bad_cleanup_attr_rec' participates in an unbounded cycle with 'cleanup_calls_back' (has no bounded depth guard or safecpp::recursion_budget descent)}}
void bad_cleanup_attr_rec() {
    int x __attribute__((cleanup(cleanup_calls_back))) = 0;  // expected-warning {{mutually recursive call to 'cleanup_calls_back' participates in an unbounded cycle with 'bad_cleanup_attr_rec' (via cleanup function 'cleanup_calls_back' has no bounded depth guard)}}
    (void)x;
}

void ok_cleanup_attr_dead_branch();
void cleanup_dead_branch(int*) { ok_cleanup_attr_dead_branch(); }
void ok_cleanup_attr_dead_branch() {
    if (false) {
        int x __attribute__((cleanup(cleanup_dead_branch))) = 0;
        (void)x;
    }
}

void cleanup_mutates_const_depth_alias(const unsigned** p) noexcept {
    *const_cast<unsigned*>(*p) = 2;
}
unsigned bad_cleanup_mutates_const_depth_alias(unsigned d) {
    if (!d) return 0;
    {
        const unsigned* p __attribute__((cleanup(cleanup_mutates_const_depth_alias))) = &d;
    }
    return 1 + bad_cleanup_mutates_const_depth_alias(d - 1);  // expected-warning {{recursive call to 'bad_cleanup_mutates_const_depth_alias' has no bounded depth guard or safecpp::recursion_budget descent}}
}
unsigned ok_function_scope_cleanup_after_recursive_argument(unsigned d) {
    if (!d) return 0;
    const unsigned* p __attribute__((cleanup(cleanup_mutates_const_depth_alias))) = &d;
    return 1 + ok_function_scope_cleanup_after_recursive_argument(d - 1);
}

void cleanup_unrelated_local(int*) noexcept {}
unsigned ok_cleanup_unrelated_local_depth(unsigned d) {
    if (!d) return 0;
    int local __attribute__((cleanup(cleanup_unrelated_local))) = 0;
    return 1 + ok_cleanup_unrelated_local_depth(d - 1);
}

[[noreturn]] void cleanup_stop() noexcept;
void ok_cleanup_attr_noreturn();
void cleanup_noreturn_cb(int*) { ok_cleanup_attr_noreturn(); }
void ok_cleanup_attr_noreturn() {
    int x __attribute__((cleanup(cleanup_noreturn_cb))) = 0;
    (void)x;
    cleanup_stop();
}

struct CleanWithDtor {
    int v;
    ~CleanWithDtor() noexcept {}
};
void bad_cleanup_attr_and_dtor_rec();
void cleanup_obj_rec(CleanWithDtor*) { bad_cleanup_attr_and_dtor_rec(); }  // expected-warning {{mutually recursive call to 'bad_cleanup_attr_and_dtor_rec' participates in an unbounded cycle with 'cleanup_obj_rec' (has no bounded depth guard or safecpp::recursion_budget descent)}}
void bad_cleanup_attr_and_dtor_rec() {
    CleanWithDtor obj __attribute__((cleanup(cleanup_obj_rec))){0};  // expected-warning {{mutually recursive call to 'cleanup_obj_rec' participates in an unbounded cycle with 'bad_cleanup_attr_and_dtor_rec' (via cleanup function 'cleanup_obj_rec' has no bounded depth guard)}}
    (void)obj;
}

#if defined(__cpp_exceptions)
[[noreturn]] void cleanup_always_throw();
void bad_cleanup_attr_throw_unwind_rec();
void cleanup_unwind_rec(int*) { bad_cleanup_attr_throw_unwind_rec(); }  // expected-warning {{mutually recursive call to 'bad_cleanup_attr_throw_unwind_rec' participates in an unbounded cycle with 'cleanup_unwind_rec' (has no bounded depth guard or safecpp::recursion_budget descent)}}
void bad_cleanup_attr_throw_unwind_rec() {
    try {
        int x __attribute__((cleanup(cleanup_unwind_rec))) = 0;  // expected-warning {{mutually recursive call to 'cleanup_unwind_rec' participates in an unbounded cycle with 'bad_cleanup_attr_throw_unwind_rec' (via cleanup function 'cleanup_unwind_rec' has no bounded depth guard)}}
        (void)x;
        cleanup_always_throw();
    } catch (...) {
    }
}

void throwing_cleanup_fn(int*) noexcept(false);
void bad_cleanup_attr_throwing_cleanup_rec() {
    try {
        int x __attribute__((cleanup(throwing_cleanup_fn))) = 0;
        (void)x;
    } catch (...) {
        bad_cleanup_attr_throwing_cleanup_rec();  // expected-warning {{recursive call to 'bad_cleanup_attr_throwing_cleanup_rec' has no bounded depth guard or safecpp::recursion_budget descent}}
    }
}
#endif

struct SretNonTriv {
    char c;
    ~SretNonTriv();
};
SretNonTriv make_sret_5(int, int, int, int, int);
SretNonTriv make_sret_6(int, int, int, int, int, int);
SretNonTriv& make_sret_ref_6(int, int, int, int, int, int);

struct SretMaker {
    SretNonTriv make(int, int, int, int, int);
};

struct SretLd {
    long double x;
};
SretLd make_sret_ld_6(int, int, int, int, int, int);

struct SretBig {
    char b[17];
};
SretBig make_sret_big_6(int, int, int, int, int, int);

union SretUnionLd {
    long double x;
    long a;
};
SretUnionLd make_sret_uld_6(int, int, int, int, int, int);

struct SretBuf16380 {
    char b[16380];
};
struct SretBuf16376 {
    char b[16376];
};
struct SretBuf16364 {
    char b[16364];
};

void bad_sret_free_6_args() {  // expected-warning {{stack frame size of 'bad_sret_free_6_args' (16389 bytes) exceeds limit (16384 bytes)}}
    SretBuf16380 buf{};
    (void)buf;
    SretNonTriv s = make_sret_6(1, 2, 3, 4, 5, 6);
    (void)s;
}

void ok_sret_free_5_args() {
    SretBuf16380 buf{};
    (void)buf;
    SretNonTriv s = make_sret_5(1, 2, 3, 4, 5);
    (void)s;
}

void bad_sret_member_5_args(SretMaker& m) {  // expected-warning {{stack frame size of 'bad_sret_member_5_args' (16397 bytes) exceeds limit (16384 bytes)}}
    SretBuf16380 buf{};
    (void)buf;
    SretNonTriv s = m.make(1, 2, 3, 4, 5);
    (void)s;
}

void ok_sret_ref_6_args() {
    SretBuf16376 buf{};
    (void)buf;
    SretNonTriv& r = make_sret_ref_6(1, 2, 3, 4, 5, 6);
    (void)r;
}

void ok_ret_struct_ld_6_args() {
    char buf[16368];
    (void)buf;
    SretLd v = make_sret_ld_6(1, 2, 3, 4, 5, 6);
    (void)v;
}

void bad_sret_big_trivial_6_args() {  // expected-warning {{stack frame size of 'bad_sret_big_trivial_6_args' (16389 bytes) exceeds limit (16384 bytes)}}
    SretBuf16364 buf{};
    (void)buf;
    SretBig v = make_sret_big_6(1, 2, 3, 4, 5, 6);
    (void)v;
}

void bad_sret_union_ld_6_args() {  // expected-warning {{stack frame size of 'bad_sret_union_ld_6_args' (16392 bytes) exceeds limit (16384 bytes)}}
    char buf[16368];
    (void)buf;
    SretUnionLd u = make_sret_uld_6(1, 2, 3, 4, 5, 6);
    (void)u;
}

// Round 55: SysV base-constructor VTT and indirect virtual-base destructor calls.
struct SysVVttVirtual {};
struct SysVVttBase : virtual SysVVttVirtual {
    SysVVttBase(int, int, int, int, int);
};
extern char* stack_safety_escaped_sysv_vtt;
struct SysVVttDerived : SysVVttBase {
    SysVVttDerived() : SysVVttBase(1, 2, 3, 4, 5) {  // expected-warning {{stack frame size of 'SysVVttDerived' (16392 bytes) exceeds limit (16384 bytes)}}
        char bytes[16384];
        stack_safety_escaped_sysv_vtt = bytes;
    }
};

struct SysVNoVttBase {
    SysVNoVttBase(int, int, int, int, int);
};
extern char* stack_safety_escaped_sysv_no_vtt;
struct SysVNoVttDerived : SysVNoVttBase {
    SysVNoVttDerived() : SysVNoVttBase(1, 2, 3, 4, 5) {
        char bytes[16384];
        stack_safety_escaped_sysv_no_vtt = bytes;
    }
};

struct SysVVttRoot {};
struct SysVVttVirtualBase : virtual SysVVttRoot {
    SysVVttVirtualBase(int, int, int, int, int);
};
extern char* stack_safety_escaped_sysv_virtual_vtt;
struct SysVVttVirtualDerived : virtual SysVVttVirtualBase {
    SysVVttVirtualDerived() : SysVVttVirtualBase(1, 2, 3, 4, 5) {  // expected-warning {{stack frame size of 'SysVVttVirtualDerived' (16392 bytes) exceeds limit (16384 bytes)}}
        char bytes[16384];
        stack_safety_escaped_sysv_virtual_vtt = bytes;
    }
};

struct SysVIndirectDtorVirtual {
    __attribute__((ms_abi)) ~SysVIndirectDtorVirtual();
};
struct SysVIndirectDtorBase : virtual SysVIndirectDtorVirtual {
    ~SysVIndirectDtorBase();
};
extern char* stack_safety_escaped_indirect_vbase_dtor;
struct SysVIndirectDtorDerived : SysVIndirectDtorBase {
    ~SysVIndirectDtorDerived();
};
SysVIndirectDtorDerived::~SysVIndirectDtorDerived() {  // expected-warning {{stack frame size of '~SysVIndirectDtorDerived' (16400 bytes) exceeds limit (16384 bytes)}}
    char bytes[16368];
    stack_safety_escaped_indirect_vbase_dtor = bytes;
}

struct SysVIndirectDtorBoundaryVirtual {
    __attribute__((ms_abi)) ~SysVIndirectDtorBoundaryVirtual();
};
struct SysVIndirectDtorBoundaryBase : virtual SysVIndirectDtorBoundaryVirtual {
    ~SysVIndirectDtorBoundaryBase();
};
extern char* stack_safety_escaped_indirect_vbase_dtor_boundary;
struct SysVIndirectDtorBoundaryDerived : SysVIndirectDtorBoundaryBase {
    ~SysVIndirectDtorBoundaryDerived();
};
SysVIndirectDtorBoundaryDerived::~SysVIndirectDtorBoundaryDerived() {
    char bytes[16352];
    stack_safety_escaped_indirect_vbase_dtor_boundary = bytes;
}

// Round 56: Itanium VTT slot on an ms_abi base-constructor call.
struct MsAbiVttVirtual {};
struct MsAbiVttBase : virtual MsAbiVttVirtual {
    __attribute__((ms_abi)) MsAbiVttBase(int, int, int);
};
extern char* stack_safety_escaped_ms_abi_vtt;
struct MsAbiVttDerived : MsAbiVttBase {
    MsAbiVttDerived() : MsAbiVttBase(1, 2, 3) {  // expected-warning {{stack frame size of 'MsAbiVttDerived' (16392 bytes) exceeds limit (16384 bytes)}}
        char bytes[16352];
        stack_safety_escaped_ms_abi_vtt = bytes;
    }
};

struct MsAbiNoVttBase {
    __attribute__((ms_abi)) MsAbiNoVttBase(int, int, int);
};
extern char* stack_safety_escaped_ms_abi_no_vtt;
struct MsAbiNoVttDerived : MsAbiNoVttBase {
    MsAbiNoVttDerived() : MsAbiNoVttBase(1, 2, 3) {
        char bytes[16352];
        stack_safety_escaped_ms_abi_no_vtt = bytes;
    }
};

void ok_discarded_constexpr_large_frame() {
    if constexpr (false) {
        char bytes[32768];
        (void)bytes;
    }
}

void ok_discarded_constexpr_init_large_frame() {
    if constexpr (int n = 0; false) {
        (void)n;
        char bytes[32768];
        (void)bytes;
    }
}

void bad_selected_constexpr_init_large_frame() {
    if constexpr (int n = 0; true) {
        (void)n;
        char bytes[32768];  // expected-warning {{local variable 'bytes' (32768 bytes) exceeds stack frame limit (16384 bytes)}}
        (void)bytes;
    }
}

void constexpr_call_target() {
    char bytes[10000];
    (void)bytes;
}

void ok_discarded_constexpr_calls() {
    char bytes[10000];
    (void)bytes;
    if constexpr (false) constexpr_call_target();
}

void bad_runtime_if_large_frame() {
    if (false) {
        char bytes[32768];  // expected-warning {{local variable 'bytes' (32768 bytes) exceeds stack frame limit (16384 bytes)}}
        (void)bytes;
    }
}

void ok_discarded_constexpr_alloca() {
    if constexpr (false) __builtin_alloca(32);
}

void bad_runtime_if_alloca() {
    if (false) __builtin_alloca(32);  // expected-warning {{dynamic stack allocation via '__builtin_alloca' is prohibited (CWE-121/CWE-770)}}
}
