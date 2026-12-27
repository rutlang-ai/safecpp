#include "safecpp/cstring_view.h"
#include "safecpp/non_null.h"

#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <new>
#include <string>
#include <string_view>
#include <typeinfo>

struct Node {
    int val = 0;
    Node* next = nullptr;
    int arr[4]{1, 2, 3, 4};
};

struct Ctx {
    int* ptr = nullptr;
    int* nn_ptr SAFECPP_NONNULL;
    int* opt_ptr SAFECPP_NULLABLE = nullptr;

    explicit Ctx(int& x) : ptr(&x), nn_ptr(&x) {}
    void reset() { ptr = nullptr; }
    int inspect() const { return 1; }
    int read_this_safe() {
        if (!ptr) return 0;
        return *ptr;
    }
    int read_this_after_reset() {
        if (!ptr) return 0;
        reset();
        return *ptr;  // expected-warning {{[null] dereference of pointer 'this.ptr' that may be null on at least one path}}
    }
    int read_this_after_const_call() {
        if (!ptr) return 0;
        (void)inspect();
        return *ptr;
    }
    int read_nonnull_field() {
        return *nn_ptr;
    }
};

struct BadCtorInit {
    int* nn_ptr SAFECPP_NONNULL;
    explicit BadCtorInit(int* raw)
        : nn_ptr(raw) {}  // expected-warning {{[null] initialization of SAFECPP_NONNULL field 'nn_ptr' of unchecked pointer 'raw'}}
};

int* get_raw_ptr();
SAFECPP_NONNULL int* get_nonnull_ptr();
SAFECPP_NULLABLE int* get_nullable_ptr();
__attribute__((returns_nonnull)) int* get_attr_nonnull_ptr();
void take_nonnull(int* p SAFECPP_NONNULL);
void take_attr_nonnull(int* p) __attribute__((nonnull(1)));
void maybe_clear_ptr(int** pp);
void mutate_ctx(Ctx* c);
void read_ctx(const Ctx* c);

struct Base {
    virtual ~Base() = default;
    int tag = 1;
};
struct Derived : Base {
    int extra = 2;
};

// --- 1. Definite null dereferences & UB ---

int bad_definite_null_deref() {
    int* p = nullptr;
    return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

int bad_definite_null_member() {
    Node* n = nullptr;
    return n->val;  // expected-warning {{[null] definite null pointer member access of 'n'}}
}

int bad_definite_null_subscript() {
    int* p = nullptr;
    return p[0];  // expected-warning {{[null] definite null pointer subscript of 'p'}}
}

int bad_definite_null_cast() {
    return *reinterpret_cast<int*>(0);  // expected-warning {{[null] definite null pointer dereference of pointer expression}}
}

int bad_definite_null_fn_ptr() {
    int (*fp)() = nullptr;
    return fp();  // expected-warning {{[null] definite null pointer function pointer call of 'fp'}}
}

int bad_definite_null_ptr_to_member() {
    Node* n = nullptr;
    int Node::*pm = &Node::val;
    return n->*pm;  // expected-warning {{[null] definite null pointer pointer-to-member dereference of 'n'}}
}

int* bad_definite_null_arith() {
    int* p = nullptr;
    return p + 1;  // expected-warning {{[null] pointer arithmetic on definite null pointer 'p'}}
}

int* ok_null_plus_zero() {
    int* p = nullptr;
    return p + 0;
}

int* bad_addr_of_null_member() {
    Node* n = nullptr;
    return &n->val;  // expected-warning {{[null] definite null pointer member access of 'n'}}
}

// --- 2. Strict unchecked raw pointers vs CFG guards ---

int bad_unchecked_param(int* p) {
    return *p;  // expected-warning {{[null] dereference of unchecked pointer 'p'}}
}

int bad_unchecked_return() {
    int* p = get_raw_ptr();
    return *p;  // expected-warning {{[null] dereference of unchecked pointer 'p'}}
}

int bad_unchecked_direct_return_deref() {
    return *get_raw_ptr();  // expected-warning {{[null] dereference of unchecked pointer return value of 'get_raw_ptr'}}
}

int bad_unchecked_fn_ptr(int (*cb)(int)) {
    return cb(1);  // expected-warning {{[null] function pointer call of unchecked pointer 'cb'}}
}

int ok_guarded_early_return(int* p) {
    if (!p) return 0;
    return *p;
}

int ok_guarded_ne_nullptr(int* p) {
    if (p != nullptr) {
        return *p;
    }
    return 0;
}

int ok_guarded_fallback_assign(int* p) {
    int fallback = 7;
    if (p == nullptr) {
        p = &fallback;
    }
    return *p;
}

int ok_guarded_trap(int* p) {
    if (!p) SAFECPP_TRAP("null p");
    return *p;
}

int ok_guarded_fn_ptr(int (*cb)(int)) {
    if (cb != nullptr) return cb(1);
    return 0;
}

int ok_init_in_if() {
    if (int* p = get_raw_ptr()) {
        return *p;
    }
    return 0;
}

int ok_cxx17_if_init() {
    if (int* p = get_raw_ptr(); p != nullptr) {
        return *p;
    }
    return 0;
}

// --- 3. Inverted null checks & short-circuit / ternary ---

int bad_inverted_if_not(int* p) {
    if (!p) {
        return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
    }
    return 0;
}

int bad_inverted_else(int* p) {
    if (p != nullptr) {
        return 1;
    } else {
        return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
    }
}

bool bad_short_circuit_inverted_and(int* p) {
    return !p && *p > 0;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

bool bad_short_circuit_inverted_or(int* p) {
    return p || *p > 0;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

int bad_ternary_inverted(int* p) {
    return p ? 0 : *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

bool ok_short_circuit_and(int* p) {
    return p && *p > 0;
}

bool ok_short_circuit_or(int* p) {
    return !p || *p > 0;
}

int ok_ternary_guarded(int* p) {
    return p ? *p : 0;
}

int ok_ternary_fallback_ptr(int* p) {
    int fb = 9;
    int* safe = p ? p : &fb;
    return *safe;
}

bool ok_chained_members(Node* head) {
    return head && head->next && head->next->val > 0;
}

// --- 4. Partial CFG paths ---

int bad_partial_path_init(bool cond) {
    int x = 1;
    int* p = nullptr;
    if (cond) p = &x;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_partial_path_overwrite(bool cond) {
    int x = 1;
    int* p = &x;
    if (cond) p = nullptr;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int ok_all_paths_assigned(bool cond) {
    int a = 1, b = 2;
    int* p = nullptr;
    if (cond)
        p = &a;
    else
        p = &b;
    return *p;
}

int bad_deref_before_check(Node* n) {
    int v = n->val;  // expected-warning {{[null] member access of unchecked pointer 'n'}}
    if (!n) return 0;
    return v;
}

// --- 5. Loops & linked-list traversal ---

int ok_linked_list_while(Node* head) {
    int sum = 0;
    Node* cur = head;
    while (cur != nullptr) {
        sum += cur->val;
        cur = cur->next;
    }
    return sum;
}

int ok_linked_list_for(Node* head) {
    int sum = 0;
    for (Node* cur = head; cur; cur = cur->next) {
        sum += cur->val;
    }
    return sum;
}

int bad_after_null_terminating_loop(Node* head) {
    Node* cur = head;
    while (cur != nullptr) {
        cur = cur->next;
    }
    return cur->val;  // expected-warning {{[null] definite null pointer member access of 'cur'}}
}

int bad_loop_reassigned_unchecked(int n) {
    int x = 1;
    int* p = &x;
    int sum = 0;
    for (int i = 0; i < n; ++i) {
        sum += *p;  // expected-warning {{[null] dereference of unchecked pointer 'p'}}
        p = get_raw_ptr();
    }
    return sum;
}

// --- 6. Known-nullable APIs & dynamic_cast & nothrow new ---

int bad_malloc_deref() {
    int* p = static_cast<int*>(std::malloc(sizeof(int)));
    int v = *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
    std::free(p);
    return v;
}

int ok_malloc_checked() {
    int* p = static_cast<int*>(std::malloc(sizeof(int)));
    if (!p) return 0;
    *p = 5;
    int v = *p;
    std::free(p);
    return v;
}

int bad_dynamic_cast(Base& b) {
    Derived* d = dynamic_cast<Derived*>(&b);
    return d->extra;  // expected-warning {{[null] member access of pointer 'd' that may be null on at least one path}}
}

int ok_dynamic_cast_checked(Base& b) {
    if (Derived* d = dynamic_cast<Derived*>(&b)) {
        return d->extra;
    }
    return 0;
}

char bad_strchr_deref(const char* s SAFECPP_NONNULL) {
    const char* hit = std::strchr(s, '/');
    return *hit;  // expected-warning {{[null] dereference of pointer 'hit' that may be null on at least one path}}
}

char ok_strchr_checked(const char* s SAFECPP_NONNULL) {
    const char* hit = std::strchr(s, '/');
    if (!hit) return '\0';
    return *hit;
}

int bad_nothrow_new() {
    int* p = new (std::nothrow) int(5);
    int v = *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
    delete p;
    return v;
}

int bad_nullable_annotated_return() {
    int* p = get_nullable_ptr();
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

// std::string_view::data() can be nullptr when empty!
char bad_string_view_data(std::string_view sv) {
    return *sv.data();  // expected-warning {{[null] dereference of unchecked pointer return value of 'data'}}
}

// --- 7. Intrinsically non-null sources & contracts ---

int ok_intrinsically_nonnull() {
    int x = 10;
    int* p = &x;
    int arr[3] = {1, 2, 3};
    int* ap = arr;
    const char* lit = "hello";
    std::string s = "world";
    std::array<int, 2> sa{3, 4};
    safecpp::c_string_view csv = safecpp::c_string_view::from_literal("ok");
    return *p + ap[1] + lit[0] + s.c_str()[0] + sa.data()[0] + csv.c_str()[0];
}

int ok_nonnull_contracts(int* a SAFECPP_NONNULL, int* _Nonnull b) {
    int* r1 = get_nonnull_ptr();
    int* r2 = get_attr_nonnull_ptr();
    take_nonnull(a);
    take_attr_nonnull(b);
    return *a + *b + *r1 + *r2;
}

int bad_nonnull_param_reassigned_null(int* p SAFECPP_NONNULL) {
    p = nullptr;  // expected-warning {{[null] definite null pointer assignment to SAFECPP_NONNULL variable 'p'}}
    return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

void bad_pass_unchecked_to_nonnull(int* raw) {
    take_nonnull(raw);       // expected-warning {{[null] argument 1 to non-null parameter of 'take_nonnull' of unchecked pointer 'raw'}}
    take_attr_nonnull(raw);  // expected-warning {{[null] argument 1 to non-null parameter of 'take_attr_nonnull' of unchecked pointer 'raw'}}
}

SAFECPP_NONNULL int* bad_return_null_from_nonnull() {
    return nullptr;  // expected-warning {{[null] definite null pointer return from non-null function 'bad_return_null_from_nonnull' of pointer expression}}
}

__attribute__((returns_nonnull)) int* bad_return_unchecked_from_attr_nonnull(int* raw) {
    return raw;  // expected-warning {{[null] return from non-null function 'bad_return_unchecked_from_attr_nonnull' of unchecked pointer 'raw'}}
}

// --- 8. C standard library non-null sinks & well-defined null allowances ---

void bad_c_library_sinks(char* dst, const char* src) {
    (void)std::strlen(src);          // expected-warning {{[null] argument 1 to}}
    (void)std::memcpy(dst, src, 4);  // expected-warning {{[null] argument 1 to}} expected-warning {{[null] argument 2 to}}
    (void)std::snprintf(nullptr, 8, "%s", "hi");  // expected-warning {{[null] definite null pointer argument 1 to C function 'snprintf' of pointer expression}}
}

void ok_c_library_allowances(char* maybe_null, const char* num SAFECPP_NONNULL) {
    std::free(nullptr);
    std::free(maybe_null);
    delete maybe_null;
    void* grown = std::realloc(nullptr, 16);
    std::free(grown);
    (void)std::strtol(num, nullptr, 10);
    (void)std::snprintf(nullptr, 0, "%d", 42);
    std::fprintf(stderr, "ok\n");
}

// --- 9. Sound alias / escape / mutation invalidation ---

int bad_addr_escape_invalidation() {
    int x = 1;
    int* p = &x;
    maybe_clear_ptr(&p);
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_indirect_slot_write() {
    int x = 1;
    int* p = &x;
    int** pp = &p;
    *pp = nullptr;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_ref_alias_write() {
    int x = 1;
    int* p = &x;
    int*& ref = p;
    ref = nullptr;
    return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

int bad_lambda_ref_capture_mutation() {
    int x = 1;
    int* p = &x;
    auto resetter = [&p]() { p = nullptr; };
    resetter();
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_member_invalidated_by_base_reassign(Node* a, Node* b) {
    if (!a || !a->next) return 0;
    a = b;
    return a->next->val;  // expected-warning {{[null] member access of unchecked pointer 'a'}} expected-warning {{[null] member access of unchecked pointer 'a.next'}}
}

int bad_member_invalidated_by_nonconst_call(Ctx& c) {
    if (!c.ptr) return 0;
    mutate_ctx(&c);
    return *c.ptr;  // expected-warning {{[null] dereference of pointer 'c.ptr' that may be null on at least one path}}
}

int ok_member_preserved_by_const_call(Ctx& c) {
    if (!c.ptr) return 0;
    read_ctx(&c);
    return *c.ptr;
}

// --- 10. safecpp::non_null<T*> & safecpp::nullable_ptr<T*> ---

int ok_non_null_wrapper(safecpp::non_null<int*> p) {
    return *p.get() + *p;
}

int bad_nullable_ptr_unchecked(safecpp::nullable_ptr<int*> np) {
    return *np.try_get();  // expected-warning {{[null] dereference of nullable pointer 'np' (from 'try_get') without null check}}
}

int ok_nullable_ptr_checked(safecpp::nullable_ptr<int*> np) {
    if (np.has_value()) return *np.try_get();
    return 0;
}

int ok_nullable_ptr_is_null_guard(safecpp::nullable_ptr<int*> np) {
    if (np.is_null()) return 0;
    return *np.try_get();
}

int bad_nullable_ptr_after_reset(int& x) {
    safecpp::nullable_ptr<int*> np(safecpp::non_null<int*>::from_ref(x));
    np.reset();
    return *np.try_get();  // expected-warning {{[null] definite null pointer dereference of 'np'}}
}

// --- 11. Smart pointers (std::unique_ptr / std::shared_ptr) ---

void consume_unique(std::unique_ptr<int>);

int bad_default_unique_ptr() {
    std::unique_ptr<int> up;
    return *up;  // expected-warning {{[null] definite null pointer smart pointer dereference of 'up'}}
}

int ok_make_unique() {
    auto up = std::make_unique<int>(42);
    return *up;
}

int bad_unique_after_reset() {
    auto up = std::make_unique<int>(42);
    up.reset();
    return *up;  // expected-warning {{[null] definite null pointer smart pointer dereference of 'up'}}
}

int bad_unique_after_move() {
    auto up = std::make_unique<int>(42);
    consume_unique(std::move(up));
    return *up;  // expected-warning {{[null] smart pointer dereference of pointer 'up' that may be null on at least one path}}
}

int bad_unchecked_shared_param(std::shared_ptr<int> sp) {
    return *sp;  // expected-warning {{[null] smart pointer dereference of unchecked pointer 'sp'}}
}

int ok_checked_shared_param(std::shared_ptr<int> sp) {
    if (!sp) return 0;
    return *sp;
}

int ok_checked_unique_get(std::unique_ptr<int> up) {
    if (up.get() != nullptr) return *up;
    return 0;
}

// --- 12. Unevaluated contexts must never fire ---

size_t ok_unevaluated_contexts(int* raw) {
    using DerefT = decltype(*raw);
    constexpr bool ne = noexcept(*raw);
    return sizeof(*raw) + sizeof(DerefT) + (ne ? 1u : 0u);
}

// --- 13. Regression tests for pointer advancement, whole-object assignment, and default inits ---

struct Slot {
    int* p = nullptr;
    int val = 0;
};

struct NonTrivialSlot {
    int* p = nullptr;
    int val = 0;
    NonTrivialSlot() = default;
    explicit NonTrivialSlot(int* ptr) : p(ptr) {}
    NonTrivialSlot& operator=(const NonTrivialSlot& other) {
        p = other.p;
        val = other.val;
        return *this;
    }
};

Slot make_slot(int v);

int bad_inc_invalidates_member(Slot* s) {
    if (!s || !s->p) return 0;
    ++s;
    return *s->p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_postinc_invalidates_member(Slot* s) {
    if (!s || !s->p) return 0;
    s++;
    return *s->p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_dec_invalidates_member(Slot* s) {
    if (!s || !s->p) return 0;
    --s;
    return *s->p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_addassign_invalidates_member(Slot* s) {
    if (!s || !s->p) return 0;
    s += 1;
    return *s->p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_subassign_invalidates_member(Slot* s) {
    if (!s || !s->p) return 0;
    s -= 1;
    return *s->p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_addassign_self_member_rhs_safe(Slot* s) {
    if (!s || !s->p) return 0;
    s += *s->p;
    return *s->p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int ok_addassign_zero_keeps_member(Slot* s) {
    if (!s || !s->p) return 0;
    s += 0;
    return *s->p;
}

int ok_inc_keeps_pointer_nonnull(Slot* s) {
    if (!s) return 0;
    ++s;
    return s->val;
}

int bad_whole_object_assign_invalidates_field(Slot s) {
    if (!s.p) return 0;
    s = Slot{nullptr};
    return *s.p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}

int bad_deref_whole_object_assign_invalidates_field(Slot* s) {
    if (!s || !s->p) return 0;
    *s = Slot{nullptr};
    return *s->p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_nontrivial_assign_invalidates_field(NonTrivialSlot s) {
    if (!s.p) return 0;
    s = NonTrivialSlot{nullptr};
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_whole_object_assign_rhs_evaluated_first(Slot s) {
    if (!s.p) return 0;
    s = make_slot(*s.p);
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_unique_deref_assign_invalidates_field(std::unique_ptr<Slot> s) {
    if (!s || !s.get()->p) return 0;
    *s = Slot{nullptr};
    return *s.get()->p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}

int bad_shared_deref_assign_invalidates_field(std::shared_ptr<Slot> s) {
    if (!s || !s.get()->p) return 0;
    *s = Slot{nullptr};
    return *s.get()->p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}

int ok_whole_object_assign_keeps_pointer_nonnull(Slot* s) {
    if (!s || !s->p) return 0;
    *s = Slot{nullptr};
    return s->val;
}

int g_null_safety_int = 1;

struct BadDefaultInitEmptyCtor {
    int* p SAFECPP_NONNULL = nullptr;  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p' of pointer expression}}
    BadDefaultInitEmptyCtor() {}  // expected-warning {{[null] constructor 'BadDefaultInitEmptyCtor' exits without establishing non-null contract for SAFECPP_NONNULL field 'p'}}
    int read() { return *p; }
};

struct BadDefaultInitMultiCtor {
    int* p SAFECPP_NONNULL = nullptr;  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p' of pointer expression}}
    BadDefaultInitMultiCtor() {}  // expected-warning {{[null] constructor 'BadDefaultInitMultiCtor' exits without establishing non-null contract for SAFECPP_NONNULL field 'p'}}
    explicit BadDefaultInitMultiCtor(int) {}  // expected-warning {{[null] constructor 'BadDefaultInitMultiCtor' exits without establishing non-null contract for SAFECPP_NONNULL field 'p'}}
};

struct BadDefaultInitAggregate {
    int* p SAFECPP_NONNULL = nullptr;  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p' of pointer expression}}
};

struct BadDefaultInitCtorBody {
    int* p SAFECPP_NONNULL = nullptr;  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p' of pointer expression}}
    BadDefaultInitCtorBody() {  // expected-warning {{[null] constructor 'BadDefaultInitCtorBody' exits without establishing non-null contract for SAFECPP_NONNULL field 'p'}}
        (void)*p;  // expected-warning {{[null] definite null pointer dereference of 'this.p'}}
    }
};

struct BadDefaultInitRaw {
    int* p SAFECPP_NONNULL = get_raw_ptr();  // expected-warning {{[null] initialization of SAFECPP_NONNULL field 'p' of unchecked pointer return value of 'get_raw_ptr'}}
    BadDefaultInitRaw() {}
};

struct BadAggregateInit {
    int* p SAFECPP_NONNULL;
};

struct AggBase {
    int tag = 0;
};

struct BadAggDerived : AggBase {
    int* p SAFECPP_NONNULL;
};

void bad_and_ok_aggregate_inits(int* raw) {
    int x = 1;
    BadAggregateInit b{nullptr};     // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p' of pointer expression}}
    BadAggregateInit b2{raw};        // expected-warning {{[null] initialization of SAFECPP_NONNULL field 'p' of unchecked pointer 'raw'}}
    BadAggregateInit b3{};           // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p' of pointer expression}}
    BadAggregateInit b4{.p = nullptr};  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p' of pointer expression}}
    BadAggregateInit ok{&x};
    BadAggDerived bd{{1}, nullptr};  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p' of pointer expression}}
    BadAggDerived bd_ok{{1}, &x};
    (void)b;
    (void)b2;
    (void)b3;
    (void)b4;
    (void)ok;
    (void)bd;
    (void)bd_ok;
}

struct OkDefaultInit {
    int* p SAFECPP_NONNULL = &g_null_safety_int;
    OkDefaultInit() {}
};

struct OkDefaultInitAggregate {
    int* p SAFECPP_NONNULL = &g_null_safety_int;
};

// --- 14. Regression tests for shared_ptr aliasing ctors and ctor non-null contracts ---

int bad_shared_aliasing_null() {
    auto owner = std::make_shared<int>(1);
    std::shared_ptr<int> p(owner, nullptr);
    return *p;  // expected-warning {{[null] definite null pointer smart pointer dereference of 'p'}}
}

int bad_shared_aliasing_raw(int* raw) {
    auto owner = std::make_shared<int>(1);
    std::shared_ptr<int> p(owner, raw);
    return *p;  // expected-warning {{[null] smart pointer dereference of unchecked pointer 'p'}}
}

int ok_shared_aliasing_addr() {
    int x = 1;
    auto owner = std::make_shared<int>(1);
    std::shared_ptr<int> p(owner, &x);
    return *p;
}

int ok_shared_aliasing_null_owner_nonnull_ptr() {
    std::shared_ptr<int> empty;
    int x = 1;
    std::shared_ptr<int> p(empty, &x);
    return *p;
}

int bad_shared_rvalue_aliasing_moves_owner() {
    int x = 1;
    auto owner = std::make_shared<int>(1);
    std::shared_ptr<int> p(std::move(owner), &x);
    return *p + *owner;  // expected-warning {{[null] smart pointer dereference of pointer 'owner' that may be null on at least one path}}
}

int bad_unique_move_ctor_invalidates_source() {
    auto u1 = std::make_unique<int>(42);
    std::unique_ptr<int> u2(std::move(u1));
    (void)u2;
    return *u1;  // expected-warning {{[null] smart pointer dereference of pointer 'u1' that may be null on at least one path}}
}

struct NonNullCtor {
    explicit NonNullCtor(int* p SAFECPP_NONNULL) { (void)*p; }
};

struct AttrNonNullCtor {
    explicit AttrNonNullCtor(int* p) __attribute__((nonnull(2))) { (void)*p; }
};

struct NonNullDefaultCtor {
    explicit NonNullDefaultCtor(int* p SAFECPP_NONNULL = nullptr) { (void)*p; }
};

struct MemberInitBadNonNullCtor {
    NonNullCtor m;
    MemberInitBadNonNullCtor() : m(nullptr) {}  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'NonNullCtor' of pointer expression}}
};

struct BaseInitBadNonNullCtor : NonNullCtor {
    BaseInitBadNonNullCtor() : NonNullCtor(nullptr) {}  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'NonNullCtor' of pointer expression}}
};

void bad_and_ok_nonnull_ctors(int* raw) {
    int x = 1;
    NonNullCtor a(nullptr);         // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'NonNullCtor' of pointer expression}}
    NonNullCtor b(raw);             // expected-warning {{[null] argument 1 to non-null parameter of 'NonNullCtor' of unchecked pointer 'raw'}}
    NonNullCtor c{nullptr};         // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'NonNullCtor' of pointer expression}}
    (void)NonNullCtor(nullptr);     // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'NonNullCtor' of pointer expression}}
    NonNullCtor ok(&x);
    AttrNonNullCtor attr_bad(nullptr);  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'AttrNonNullCtor' of pointer expression}}
    AttrNonNullCtor attr_ok(&x);
    NonNullDefaultCtor def_bad;     // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'NonNullDefaultCtor' of pointer expression}}
    NonNullDefaultCtor def_ok(&x);
    (void)a;
    (void)b;
    (void)c;
    (void)ok;
    (void)attr_bad;
    (void)attr_ok;
    (void)def_bad;
    (void)def_ok;
}

// --- 15. Regression tests for default args, member operator indices, and mutable fields ---

void bad_default_arg_fn(int* p SAFECPP_NONNULL = nullptr) { (void)*p; }
void ok_default_arg_fn(int* p SAFECPP_NONNULL = &g_null_safety_int) { (void)*p; }

struct DefaultArgMethod {
    void take(int* p SAFECPP_NONNULL = nullptr) const { (void)*p; }
    void operator()(int* p SAFECPP_NONNULL = nullptr) const { (void)*p; }
};

void test_default_args_at_calls() {
    int x = 1;
    bad_default_arg_fn();  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'bad_default_arg_fn' of pointer expression}}
    bad_default_arg_fn(&x);
    ok_default_arg_fn();
    DefaultArgMethod m;
    m.take();  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'take' of pointer expression}}
    m.take(&x);
    m();  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'operator()' of pointer expression}}
    m(&x);
}

struct NonNullOp {
    int operator()(int* p SAFECPP_NONNULL) const { return *p; }
    int operator+(int* p SAFECPP_NONNULL) const { return *p; }
};

struct AttrNonNullOp {
    int operator()(int* p) const __attribute__((nonnull(2))) { return *p; }
};

struct EscapingOp {
    int* p = nullptr;
    void operator()(int*& out) { out = nullptr; }
    void operator()() { p = nullptr; }
};

void test_member_operator_param_indices(int* raw) {
    int x = 1;
    NonNullOp op;
    (void)op(nullptr);  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'operator()' of pointer expression}}
    (void)op(raw);      // expected-warning {{[null] argument 1 to non-null parameter of 'operator()' of unchecked pointer 'raw'}}
    (void)(op + nullptr);  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'operator+' of pointer expression}}
    (void)(op + raw);      // expected-warning {{[null] argument 1 to non-null parameter of 'operator+' of unchecked pointer 'raw'}}
    (void)op(&x);
    (void)(op + &x);
    AttrNonNullOp aop;
    (void)aop(nullptr);  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'operator()' of pointer expression}}
    (void)aop(&x);
}

int bad_member_op_ref_escape(int* q) {
    if (!q) return 0;
    EscapingOp esc;
    esc(q);
    return *q;  // expected-warning {{[null] dereference of pointer 'q' that may be null on at least one path}}
}

int bad_nonconst_member_op_invalidates_receiver(EscapingOp& esc) {
    if (!esc.p) return 0;
    esc();
    return *esc.p;  // expected-warning {{[null] dereference of pointer 'esc.p' that may be null on at least one path}}
}

struct MutSub {
    int* p = nullptr;
    void touch() const {}
};

struct MutHolder {
    int* plain = nullptr;
    mutable int* mp = nullptr;
    mutable MutSub msub;
    void reset_mut() const {
        mp = nullptr;
        msub.p = nullptr;
    }
    void operator()() const {
        mp = nullptr;
        msub.p = nullptr;
    }
};

void touch_const_ref(const MutHolder&);
void touch_const_ptr(const MutHolder*);

int bad_const_method_invalidates_mutable(MutHolder& s) {
    if (!s.mp) return 0;
    s.reset_mut();
    return *s.mp;  // expected-warning {{[null] dereference of pointer 's.mp' that may be null on at least one path}}
}

int bad_const_method_invalidates_mutable_sub(MutHolder& s) {
    if (!s.msub.p) return 0;
    s.reset_mut();
    return *s.msub.p;  // expected-warning {{[null] dereference of pointer 's.msub.p' that may be null on at least one path}}
}

int ok_const_method_preserves_nonmutable(MutHolder& s) {
    if (!s.plain) return 0;
    s.reset_mut();
    return *s.plain;
}

int ok_const_method_on_mut_subobject_preserves_nonmutable_leaf(MutHolder& s) {
    if (!s.msub.p) return 0;
    s.msub.touch();
    return *s.msub.p;
}

int bad_const_opcall_invalidates_mutable(MutHolder& s) {
    if (!s.mp) return 0;
    s();
    return *s.mp;  // expected-warning {{[null] dereference of pointer 's.mp' that may be null on at least one path}}
}

int ok_const_opcall_preserves_nonmutable(MutHolder& s) {
    if (!s.plain) return 0;
    s();
    return *s.plain;
}

int bad_const_ref_call_invalidates_mutable(MutHolder& s) {
    if (!s.mp) return 0;
    touch_const_ref(s);
    return *s.mp;  // expected-warning {{[null] dereference of pointer 's.mp' that may be null on at least one path}}
}

int ok_const_ref_call_preserves_nonmutable(MutHolder& s) {
    if (!s.plain) return 0;
    touch_const_ref(s);
    return *s.plain;
}

int bad_const_ptr_addr_call_invalidates_mutable(MutHolder& s) {
    if (!s.mp) return 0;
    touch_const_ptr(&s);
    return *s.mp;  // expected-warning {{[null] dereference of pointer 's.mp' that may be null on at least one path}}
}

int bad_const_ptr_call_invalidates_mutable(MutHolder* s) {
    if (!s || !s->mp) return 0;
    touch_const_ptr(s);
    return *s->mp;  // expected-warning {{[null] dereference of pointer 's.mp' that may be null on at least one path}}
}

int ok_const_ptr_call_preserves_nonmutable(MutHolder* s) {
    if (!s || !s->plain) return 0;
    touch_const_ptr(s);
    return *s->plain;
}

// --- 16. Regression tests for EH edges, const indirection fields, and object aliases ---

void may_throw_fn();

int bad_catch_definite_null() {
    try {
        may_throw_fn();
    } catch (...) {
        int* p = nullptr;
        return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
    }
    return 0;
}

int bad_catch_null_before_assign() {
    int x = 1;
    int* p = nullptr;
    try {
        may_throw_fn();
        p = &x;
    } catch (...) {
        return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
    }
    return *p;
}

int ok_catch_nonnull_before_try() {
    int x = 1;
    int* p = &x;
    try {
        may_throw_fn();
    } catch (...) {
        return *p;
    }
    return *p;
}

int ok_throw_guard(int* p) {
    if (!p) throw 1;
    return *p;
}

int bad_catch_after_null_throw(int* p) {
    try {
        if (!p) throw 1;
    } catch (...) {
        return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
    }
    return *p;
}

int bad_catch_may_throw_after_assign() {
    int x = 1;
    int* p = &x;
    try {
        may_throw_fn();
        p = nullptr;
        may_throw_fn();
    } catch (...) {
        return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
    }
    return 0;
}

int ok_try_if_else_branch(int* p) {
    try {
        if (p) {
            return *p;
        }
    } catch (...) {
        return 0;
    }
    return 0;
}

struct ConstIndirChild {
    int* p = nullptr;
    mutable int* mp = nullptr;
};

struct ConstIndirParent {
    ConstIndirChild* child = nullptr;
    const ConstIndirChild* cchild = nullptr;
    std::unique_ptr<ConstIndirChild> uchild;
    std::shared_ptr<const ConstIndirChild> csch;
    safecpp::non_null<ConstIndirChild*> nn;
    ConstIndirChild& cref;
    const ConstIndirChild& ccref;
    void reset() const;
};

int bad_const_call_invalidates_nonconst_ptr_pointee(ConstIndirParent& s) {
    if (!s.child || !s.child->p) return 0;
    s.reset();
    return *s.child->p;  // expected-warning {{[null] dereference of pointer 's.child.p' that may be null on at least one path}}
}

int ok_const_call_preserves_const_ptr_pointee(ConstIndirParent& s) {
    if (!s.cchild || !s.cchild->p) return 0;
    s.reset();
    return *s.cchild->p;
}

int bad_const_call_invalidates_mutable_behind_const_ptr(ConstIndirParent& s) {
    if (!s.cchild || !s.cchild->mp) return 0;
    s.reset();
    return *s.cchild->mp;  // expected-warning {{[null] dereference of pointer 's.cchild.mp' that may be null on at least one path}}
}

int bad_const_call_invalidates_unique_pointee(ConstIndirParent& s) {
    if (!s.uchild || !s.uchild.get()->p) return 0;
    s.reset();
    return *s.uchild.get()->p;  // expected-warning {{[null] dereference of pointer 's.uchild.p' that may be null on at least one path}}
}

int ok_const_call_preserves_const_shared_pointee(ConstIndirParent& s) {
    if (!s.csch || !s.csch.get()->p) return 0;
    s.reset();
    return *s.csch.get()->p;
}

int bad_const_call_invalidates_non_null_wrapper_pointee(ConstIndirParent& s) {
    if (!s.nn.get()->p) return 0;
    s.reset();
    return *s.nn.get()->p;  // expected-warning {{[null] dereference of pointer 's.nn.p' that may be null on at least one path}}
}

int bad_const_call_invalidates_nonconst_ref_member(ConstIndirParent& s) {
    if (!s.cref.p) return 0;
    s.reset();
    return *s.cref.p;  // expected-warning {{[null] dereference of pointer 's.cref.p' that may be null on at least one path}}
}

int ok_const_call_preserves_const_ref_member(ConstIndirParent& s) {
    if (!s.ccref.p) return 0;
    s.reset();
    return *s.ccref.p;
}

struct AliasSlot {
    int* p = nullptr;
    int* q = nullptr;
    mutable int* mp = nullptr;
    void mutate() { p = nullptr; }
    void touch_const() const { mp = nullptr; }
};

AliasSlot* pick_alias(AliasSlot*);

int bad_alias_field_write_invalidates_obj(AliasSlot s) {
    AliasSlot* alias = &s;
    if (!s.p) return 0;
    alias->p = nullptr;
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_obj_field_write_invalidates_alias(AliasSlot s) {
    AliasSlot* alias = &s;
    if (!alias->p) return 0;
    s.p = nullptr;
    return *alias->p;  // expected-warning {{[null] dereference of pointer 'alias.p' that may be null on at least one path}}
}

int bad_chained_alias_write_invalidates_obj(AliasSlot s) {
    AliasSlot* a = &s;
    AliasSlot* b = a;
    if (!s.p) return 0;
    b->p = nullptr;
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_alias_whole_assign_invalidates_obj(AliasSlot s) {
    AliasSlot* alias = &s;
    if (!s.p) return 0;
    *alias = AliasSlot{nullptr};
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_alias_nonconst_method_invalidates_obj(AliasSlot s) {
    AliasSlot* alias = &s;
    if (!s.p) return 0;
    alias->mutate();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_ref_alias_write_invalidates_obj(AliasSlot s) {
    AliasSlot& ref = s;
    if (!s.p) return 0;
    ref.p = nullptr;
    return *s.p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}

int bad_obj_write_invalidates_ref_alias(AliasSlot s) {
    AliasSlot& ref = s;
    if (!ref.p) return 0;
    s.p = nullptr;
    return *ref.p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}

int bad_opaque_alias_write_invalidates_escaped_obj(AliasSlot s) {
    AliasSlot* alias = pick_alias(&s);
    if (!alias || !s.p) return 0;
    alias->p = nullptr;
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int ok_opaque_alias_write_preserves_other_field(AliasSlot s) {
    AliasSlot* alias = pick_alias(&s);
    if (!alias || !s.q) return 0;
    alias->p = nullptr;
    return *s.q;
}

int ok_alias_write_preserves_unrelated_obj(AliasSlot s1, AliasSlot s2) {
    AliasSlot* alias = &s1;
    if (!s2.p) return 0;
    alias->p = nullptr;
    return *s2.p;
}

int ok_alias_reassigned_preserves_old_obj(AliasSlot s1, AliasSlot s2) {
    AliasSlot* alias = &s1;
    if (!s1.p) return 0;
    alias = &s2;
    alias->p = nullptr;
    return *s1.p;
}

int bad_const_method_invalidates_alias_mutable(AliasSlot s) {
    AliasSlot* alias = &s;
    if (!alias->mp) return 0;
    s.touch_const();
    return *alias->mp;  // expected-warning {{[null] dereference of pointer 'alias.mp' that may be null on at least one path}}
}

int bad_joined_opaque_alias(AliasSlot s1, AliasSlot s2, bool cond) {
    AliasSlot* alias = &s1;
    if (cond) alias = pick_alias(&s2);
    if (!alias || !s2.p) return 0;
    alias->p = nullptr;
    return *s2.p;  // expected-warning {{[null] dereference of pointer 's2.p' that may be null on at least one path}}
}

struct OuterAlias {
    AliasSlot inner;
};

int bad_outer_assign_invalidates_subobj_alias(OuterAlias o) {
    AliasSlot* alias = &o.inner;
    if (!alias->p) return 0;
    o = OuterAlias{};
    return *alias->p;  // expected-warning {{[null] dereference of pointer 'alias.p' that may be null on at least one path}}
}

struct OuterMut {
    mutable AliasSlot mut_inner;
    AliasSlot plain_inner;
    void touch() const;
};

int bad_outer_const_method_invalidates_mutable_subobj_alias(OuterMut o) {
    AliasSlot* alias = &o.mut_inner;
    if (!alias->p) return 0;
    o.touch();
    return *alias->p;  // expected-warning {{[null] dereference of pointer 'alias.p' that may be null on at least one path}}
}

int ok_outer_const_method_preserves_nonmutable_subobj_alias(OuterMut o) {
    AliasSlot* alias = &o.plain_inner;
    if (!alias->p) return 0;
    o.touch();
    return *alias->p;
}

struct ConstRefToNonConstPtr {
    ConstIndirChild* const& cptr_ref;
    void reset() const;
};

int bad_const_call_invalidates_const_ref_to_nonconst_ptr(ConstRefToNonConstPtr& s) {
    if (!s.cptr_ref || !s.cptr_ref->p) return 0;
    s.reset();
    return *s.cptr_ref->p;  // expected-warning {{[null] dereference of pointer 's.cptr_ref.p' that may be null on at least one path}}
}

// --- 17. Regression tests for rvalue-ref escapes and implicit/temporary destructors ---

void take_rval_slot(AliasSlot&&);
void take_const_rval_slot(const AliasSlot&&);
void take_rval_ptr(int*&&);

int bad_rval_obj_std_move(AliasSlot s) {
    if (!s.p) return 0;
    take_rval_slot(std::move(s));
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_rval_obj_static_cast(AliasSlot s) {
    if (!s.p) return 0;
    take_rval_slot(static_cast<AliasSlot&&>(s));
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_rval_ptr_std_move(int* p) {
    if (!p) return 0;
    take_rval_ptr(std::move(p));
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_const_rval_obj_invalidates_mutable(AliasSlot s) {
    if (!s.mp) return 0;
    take_const_rval_slot(std::move(s));
    return *s.mp;  // expected-warning {{[null] dereference of pointer 's.mp' that may be null on at least one path}}
}

int ok_const_rval_obj_preserves_nonmutable(AliasSlot s) {
    if (!s.p) return 0;
    take_const_rval_slot(std::move(s));
    return *s.p;
}

int bad_local_rval_ref_obj_write(AliasSlot s) {
    if (!s.p) return 0;
    AliasSlot&& r = std::move(s);
    r.p = nullptr;
    return *s.p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}

int bad_local_rval_ref_ptr_write(int* p) {
    if (!p) return 0;
    int*&& rp = std::move(p);
    rp = nullptr;
    return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

struct ResetRef {
    int*& slot;
    ~ResetRef() { slot = nullptr; }
};

struct ResetCtor {
    int*& slot;
    explicit ResetCtor(int*& s) : slot(s) {}
    ~ResetCtor() { slot = nullptr; }
};

struct ObjReset {
    AliasSlot& s;
    ~ObjReset() { s.p = nullptr; }
};

struct ResetPtr {
    int** slot;
    ~ResetPtr() {
        if (slot) *slot = nullptr;
    }
};

struct ResetHolder {
    ResetRef r;
};

int bad_dtor_aggregate_ref_escape(int* p) {
    {
        ResetRef r{p};
        if (!p) return 0;
    }
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_dtor_ctor_ref_escape(int* p) {
    {
        ResetCtor r(p);
        if (!p) return 0;
    }
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_dtor_obj_ref_escape(AliasSlot s) {
    {
        ObjReset r{s};
        if (!s.p) return 0;
    }
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_dtor_ptr_escape(int* p) {
    {
        ResetPtr r{&p};
        if (!p) return 0;
    }
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_dtor_temporary_escape(int* p) {
    if (!p) return 0;
    (void)ResetRef{p};
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_dtor_member_subobject_escape(int* p) {
    {
        ResetHolder h{{p}};
        if (!p) return 0;
    }
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int ok_unescaped_ptr_survives_string_dtor(int* p) {
    if (!p) return 0;
    {
        std::string s = "ok";
        (void)s;
    }
    return *p;
}

int ok_unescaped_ptr_survives_other_reset_dtor(int* p, int* other) {
    {
        ResetRef r{other};
        if (!p) return 0;
    }
    return *p;
}

int ok_deref_inside_scope_before_dtor(int* p) {
    {
        ResetRef r{p};
        if (!p) return 0;
        return *p;
    }
}

// --- 18. Regression tests for escaped-key invalidation across calls and union inits ---

void save_ptr(int**);
void save_obj(AliasSlot*);
void save_const_obj(const AliasSlot*);
void clear_saved();

struct NonTrivialCtorObj {
    NonTrivialCtorObj() { clear_saved(); }
};

int bad_escaped_ptr_invalidated_by_subsequent_call(int x) {
    int* p = &x;
    save_ptr(&p);
    if (!p) return 0;
    clear_saved();
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_escaped_obj_invalidated_by_subsequent_call(AliasSlot s) {
    save_obj(&s);
    if (!s.p) return 0;
    clear_saved();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_const_escaped_obj_mutable_invalidated_by_call(AliasSlot s) {
    save_const_obj(&s);
    if (!s.mp) return 0;
    clear_saved();
    return *s.mp;  // expected-warning {{[null] dereference of pointer 's.mp' that may be null on at least one path}}
}

int ok_const_escaped_obj_nonmutable_preserved_by_call(AliasSlot s) {
    save_const_obj(&s);
    if (!s.p) return 0;
    clear_saved();
    return *s.p;
}

int ok_escaped_ptr_survives_pure_smart_ptr_get(int x, const std::unique_ptr<int>& up) {
    int* p = &x;
    save_ptr(&p);
    if (!p || !up.get()) return 0;
    return *p + *up;
}

int ok_unescaped_ptr_survives_call_with_other_escape(int x, int* other) {
    int* p = &x;
    save_ptr(&other);
    if (!p) return 0;
    clear_saved();
    return *p;
}

int bad_escaped_ptr_invalidated_by_nontrivial_ctor(int x) {
    int* p = &x;
    save_ptr(&p);
    if (!p) return 0;
    NonTrivialCtorObj o;
    (void)o;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

union BadUnion {
    int* p SAFECPP_NONNULL;
};

union TaggedUnion {
    int tag;
    int* p SAFECPP_NONNULL;
};

union PtrEscapeUnion {
    int** slot;
};

void test_union_nonnull_initializers(int* raw) {
    int x = 1;
    BadUnion u1{nullptr};  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p' of pointer expression}}
    BadUnion u2{raw};      // expected-warning {{[null] initialization of SAFECPP_NONNULL field 'p' of unchecked pointer 'raw'}}
    BadUnion u3{};         // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p' of pointer expression}}
    BadUnion u4{.p = nullptr};  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p' of pointer expression}}
    BadUnion ok1{&x};
    BadUnion ok2{.p = &x};
    TaggedUnion tu1{0};
    TaggedUnion tu2{.tag = 1};
    TaggedUnion tu3{.p = nullptr};  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p' of pointer expression}}
    TaggedUnion tu4{.p = &x};
    (void)u1;
    (void)u2;
    (void)u3;
    (void)u4;
    (void)ok1;
    (void)ok2;
    (void)tu1;
    (void)tu2;
    (void)tu3;
    (void)tu4;
}

int bad_union_ptr_escape_invalidated_by_call(int* p) {
    PtrEscapeUnion u{&p};
    (void)u;
    if (!p) return 0;
    clear_saved();
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_escaped_alias_cleared_before_call(AliasSlot s) {
    AliasSlot* alias = &s;
    save_obj(alias);
    alias = nullptr;
    if (!s.p) return 0;
    clear_saved();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_const_escaped_alias_cleared_before_call(AliasSlot s) {
    AliasSlot* alias = &s;
    save_const_obj(alias);
    alias = nullptr;
    if (!s.mp) return 0;
    clear_saved();
    return *s.mp;  // expected-warning {{[null] dereference of pointer 's.mp' that may be null on at least one path}}
}

int ok_local_alias_survives_unrelated_call(AliasSlot s) {
    AliasSlot* alias = &s;
    (void)alias;
    if (!s.p) return 0;
    clear_saved();
    return *s.p;
}

AliasSlot* g_saved_alias = nullptr;

int bad_global_store_alias_invalidated_by_call(AliasSlot s) {
    AliasSlot* alias = &s;
    g_saved_alias = alias;
    alias = nullptr;
    if (!s.p) return 0;
    clear_saved();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

// --- 19. Regression tests for lambda IIFEs, overlapping union writes, and smart-ptr moves ---

template <typename F>
void run_cb(F&& f) {
    (void)f;
}

int bad_iife_lambda_ref_ptr(int* p) {
    if (!p) return 0;
    [&] { p = nullptr; }();
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_iife_lambda_ref_obj(AliasSlot s) {
    if (!s.p) return 0;
    [&] { s.p = nullptr; }();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

struct ThisLambdaBad {
    int* p = nullptr;
    int bad_iife() {
        if (!p) return 0;
        [&] { p = nullptr; }();
        return *p;  // expected-warning {{[null] dereference of pointer 'this.p' that may be null on at least one path}}
    }
    int bad_named() {
        auto fn = [&] { p = nullptr; };
        if (!p) return 0;
        fn();
        return *p;  // expected-warning {{[null] dereference of pointer 'this.p' that may be null on at least one path}}
    }
};

int bad_named_lambda_ref_obj(AliasSlot s) {
    auto fn = [&] { s.p = nullptr; };
    if (!s.p) return 0;
    fn();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_iife_lambda_init_capture_ptr(int* p) {
    if (!p) return 0;
    [q = &p] {
        if (q) *q = nullptr;
    }();
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_iife_lambda_init_capture_obj(AliasSlot s) {
    if (!s.p) return 0;
    [q = &s] {
        if (q) q->p = nullptr;
    }();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_iife_lambda_ref_member_alias(AliasSlot s) {
    if (!s.p) return 0;
    [&r = s.p] { r = nullptr; }();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_named_lambda_ref_member_alias(AliasSlot s) {
    int*& ref = s.p;
    auto fn = [&] { ref = nullptr; };
    if (!s.p) return 0;
    fn();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_escaping_lambda_arg(int* p) {
    if (!p) return 0;
    run_cb([&] { p = nullptr; });
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int ok_unused_named_lambda_preserves_ptr(int* p) {
    auto fn = [&] { p = nullptr; };
    (void)fn;
    if (!p) return 0;
    clear_saved();
    return *p;
}

union OverlapU {
    struct A {
        int* p;
    } a;
    struct B {
        int* p;
        int x;
    } b;
};

union FlatOverlapU {
    int* p;
    int* q;
};

int bad_union_overlap_nested_ptr_write(OverlapU u) {
    if (!u.a.p) return 0;
    u.b.p = nullptr;
    return *u.a.p;  // expected-warning {{[null] dereference of pointer 'u.a.p' that may be null on at least one path}}
}

int bad_union_overlap_flat_ptr_write(FlatOverlapU u) {
    if (!u.p) return 0;
    u.q = nullptr;
    return *u.p;  // expected-warning {{[null] dereference of pointer 'u.p' that may be null on at least one path}}
}

int bad_union_overlap_whole_struct_write(OverlapU u) {
    if (!u.a.p) return 0;
    u.b = OverlapU::B{nullptr, 0};
    return *u.a.p;  // expected-warning {{[null] dereference of pointer 'u.a.p' that may be null on at least one path}}
}

int bad_union_overlap_alias_write(OverlapU u) {
    OverlapU* alias = &u;
    if (!u.a.p) return 0;
    alias->b.p = nullptr;
    return *u.a.p;  // expected-warning {{[null] dereference of pointer 'u.a.p' that may be null on at least one path}}
}

OverlapU* pick_union(OverlapU*);

int bad_union_overlap_int_write(OverlapU u) {
    if (!u.a.p) return 0;
    u.b.x = 1;
    return *u.a.p;  // expected-warning {{[null] dereference of pointer 'u.a.p' that may be null on at least one path}}
}

int bad_union_overlap_opaque_alias_int_write(OverlapU u) {
    OverlapU* alias = pick_union(&u);
    if (!alias || !u.a.p) return 0;
    alias->b.x = 1;
    return *u.a.p;  // expected-warning {{[null] dereference of pointer 'u.a.p' that may be null on at least one path}}
}

struct StructWithUnion {
    OverlapU u;
    int* other_p;
};

int ok_union_write_preserves_sibling_struct_field(StructWithUnion s) {
    if (!s.other_p || !s.u.a.p) return 0;
    s.u.b.p = nullptr;
    return *s.other_p;
}

int ok_union_same_member_assign_keeps_nonnull(OverlapU u) {
    int x = 1;
    u.a.p = &x;
    return *u.a.p;
}

int ok_unique_move_ctor_transfers_nonnull() {
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    return *q;
}

int ok_unique_move_init_nonnull_var() {
    auto p = std::make_unique<int>(1);
    std::unique_ptr<int> q SAFECPP_NONNULL = std::move(p);
    return *q;
}

int bad_unique_move_ctor_still_invalidates_src() {
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    return *q + *p;  // expected-warning {{[null] smart pointer dereference of pointer 'p' that may be null on at least one path}}
}

int bad_unique_move_ctor_null_src() {
    std::unique_ptr<int> p;
    auto q = std::move(p);
    return *q;  // expected-warning {{[null] definite null pointer smart pointer dereference of 'q'}}
}

int bad_unique_move_ctor_unchecked_src(int* raw) {
    std::unique_ptr<int> p(raw);
    auto q = std::move(p);
    return *q;  // expected-warning {{[null] smart pointer dereference of unchecked pointer 'q'}}
}

int ok_shared_move_ctor_transfers_nonnull() {
    auto p = std::make_shared<int>(1);
    auto q = std::move(p);
    return *q;
}

int ok_unique_move_assign_transfers_nonnull() {
    auto p = std::make_unique<int>(1);
    std::unique_ptr<int> q;
    q = std::move(p);
    return *q;
}

int bad_unique_move_assign_invalidates_src() {
    auto p = std::make_unique<int>(1);
    std::unique_ptr<int> q;
    q = std::move(p);
    return *q + *p;  // expected-warning {{[null] smart pointer dereference of pointer 'p' that may be null on at least one path}}
}

int bad_unique_self_move_assign() {
    auto p = std::make_unique<int>(1);
    p = std::move(p);
    return *p;  // expected-warning {{[null] smart pointer dereference of pointer 'p' that may be null on at least one path}}
}

void take_nonnull_uptr(std::unique_ptr<int> p SAFECPP_NONNULL);

void ok_and_bad_pass_moved_unique_to_nonnull() {
    auto p = std::make_unique<int>(1);
    take_nonnull_uptr(std::move(p));
    std::unique_ptr<int> null_p;
    take_nonnull_uptr(std::move(null_p));  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'take_nonnull_uptr' of pointer expression}}
}

// --- 20. Regression tests for conditional/opaque ref aliases and short-circuit proofs ---

int*& pick_ptr_ref(int**);
AliasSlot& pick_obj_ref(AliasSlot*);
void clear_ptr_ref(int*&);

int bad_cond_ptr_ref_writes_target(int* p, int* q, bool c) {
    if (!p || !q) return 0;
    int*& r = c ? p : q;
    r = nullptr;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_cond_ptr_ref_invalidated_by_target_write(int* p, int* q, bool c) {
    if (!p || !q) return 0;
    int*& r = c ? p : q;
    p = nullptr;
    return *r;  // expected-warning {{[null] dereference of pointer 'r' that may be null on at least one path}}
}

int ok_cond_ptr_ref_read_when_both_nonnull(int* p, int* q, bool c) {
    if (!p || !q) return 0;
    int*& r = c ? p : q;
    return *r;
}

int bad_opaque_ptr_ref_writes_escaped(int* p) {
    int*& r = pick_ptr_ref(&p);
    if (!p) return 0;
    r = nullptr;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_opaque_ptr_ref_invalidated_by_target_write(int* p) {
    int*& r = pick_ptr_ref(&p);
    if (!r) return 0;
    p = nullptr;
    return *r;  // expected-warning {{[null] dereference of pointer 'r' that may be null on at least one path}}
}

int bad_cond_obj_ref_writes_target(AliasSlot s1, AliasSlot s2, bool c) {
    if (!s1.p || !s2.p) return 0;
    AliasSlot& r = c ? s1 : s2;
    r.p = nullptr;
    return *s1.p;  // expected-warning {{[null] dereference of pointer 's1.p' that may be null on at least one path}}
}

int bad_cond_obj_ref_invalidated_by_target_write(AliasSlot s1, AliasSlot s2, bool c) {
    AliasSlot& r = c ? s1 : s2;
    if (!r.p) return 0;
    s1.p = nullptr;
    return *r.p;  // expected-warning {{[null] dereference of pointer 'r.p' that may be null on at least one path}}
}

int bad_opaque_obj_ref_writes_target(AliasSlot s) {
    AliasSlot& r = pick_obj_ref(&s);
    if (!s.p) return 0;
    r.p = nullptr;
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_cond_lvalue_ptr_assign(int* p, int* q, bool c) {
    if (!p || !q) return 0;
    (c ? p : q) = nullptr;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_cond_lvalue_member_assign(AliasSlot s1, AliasSlot s2, bool c) {
    if (!s1.p || !s2.p) return 0;
    (c ? s1 : s2).p = nullptr;
    return *s1.p;  // expected-warning {{[null] dereference of pointer 's1.p' that may be null on at least one path}}
}

int bad_cond_lvalue_record_assign(AliasSlot s1, AliasSlot s2, bool c) {
    if (!s1.p || !s2.p) return 0;
    (c ? s1 : s2) = AliasSlot{nullptr};
    return *s1.p;  // expected-warning {{[null] dereference of pointer 's1.p' that may be null on at least one path}}
}

int bad_short_circuit_and_mutates_null(int* p) {
    if (p && (p = nullptr, true)) return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
    return 0;
}

int bad_short_circuit_or_mutates_null(int* p) {
    if (!p || (p = nullptr, false)) return 0;
    return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

int bad_short_circuit_and_false_mutates_null(int* p) {
    if (p && (p = nullptr, false)) return 0;
    return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

int bad_short_circuit_negated_and_mutates_null(int* p) {
    if (!(p && (p = nullptr, true))) return 0;
    return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

int ok_short_circuit_and_both_nonnull(int* p, int* q) {
    if (p && q) return *p + *q;
    return 0;
}

int ok_short_circuit_or_both_nonnull(int* p, int* q) {
    if (!p || !q) return 0;
    return *p + *q;
}

int ok_short_circuit_negated_and_both_nonnull(int* p, int* q) {
    if (!(p && q)) return 0;
    return *p + *q;
}

int ok_short_circuit_and_reassigns_nonnull(int* p) {
    int x = 1;
    if (p && (p = &x, true)) return *p;
    return 0;
}

int ok_short_circuit_negated_and_reassigns_nonnull(int* p) {
    int x = 1;
    if (!p && (p = &x, true)) return *p;
    return 0;
}

int bad_short_circuit_and_calls_clear(int* p) {
    if (p && (clear_ptr_ref(p), true)) return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
    return 0;
}

int bad_short_circuit_ternary_mutates_null(int* p) {
    return (p && (p = nullptr, true)) ? *p : 0;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

int bad_short_circuit_while_mutates_null(int* p) {
    while (p && (p = nullptr, true)) return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
    return 0;
}

// --- 21. Regression tests for conditional ref/ptr args and by-value pointer captures ---

struct MutCapSlot {
    mutable int* mp;
    int* plain;
};

void clear_obj_ref_arg(AliasSlot&);
void take_const_mut_cap_ref(const MutCapSlot&);
void clear_obj_ptr_arg(AliasSlot*);
void clear_ptr_addr_arg(int**);

int bad_cond_obj_ref_arg(AliasSlot s, AliasSlot t, bool c) {
    if (!s.p || !t.p) return 0;
    clear_obj_ref_arg(c ? s : t);
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_cond_ptr_ref_arg(int* p, int* q, bool c) {
    if (!p || !q) return 0;
    clear_ptr_ref(c ? p : q);
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_and_ok_cond_const_ref_arg(MutCapSlot m1, MutCapSlot m2, bool c) {
    if (!m1.mp || !m1.plain || !m2.mp || !m2.plain) return 0;
    take_const_mut_cap_ref(c ? m1 : m2);
    return *m1.plain + *m1.mp;  // expected-warning {{[null] dereference of pointer 'm1.mp' that may be null on at least one path}}
}

int bad_cond_obj_ptr_addr_arg(AliasSlot s, AliasSlot t, bool c) {
    if (!s.p || !t.p) return 0;
    clear_obj_ptr_arg(c ? &s : &t);
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_cond_ptr_addr_arg(int* p, int* q, bool c) {
    if (!p || !q) return 0;
    clear_ptr_addr_arg(c ? &p : &q);
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_by_value_ptr_capture_invalidates_obj_keeps_ptr(AliasSlot s) {
    AliasSlot* ptr = &s;
    auto clear = [ptr] {
        if (ptr) ptr->p = nullptr;
    };
    if (!ptr || !s.p) return 0;
    clear();
    (void)*ptr;
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_by_value_ptr_capture_after_rebind_still_invalidates_obj(AliasSlot s) {
    AliasSlot* ptr = &s;
    auto clear = [ptr] {
        if (ptr) ptr->p = nullptr;
    };
    ptr = nullptr;
    if (!s.p) return 0;
    clear();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_iife_default_copy_ptr_capture(AliasSlot s) {
    AliasSlot* ptr = &s;
    if (!s.p) return 0;
    [=] {
        if (ptr) ptr->p = nullptr;
    }();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_and_ok_by_value_const_ptr_capture(MutCapSlot m) {
    const MutCapSlot* cptr = &m;
    auto fn = [cptr] {
        if (cptr) cptr->mp = nullptr;
    };
    if (!cptr || !cptr->plain || !m.mp || !m.plain) return 0;
    fn();
    (void)*cptr;
    (void)*cptr->plain;
    return *m.plain + *m.mp;  // expected-warning {{[null] dereference of pointer 'm.mp' that may be null on at least one path}}
}

int bad_by_value_ptr_to_ptr_capture_keeps_pp(int* p) {
    int** pp = &p;
    auto fn = [pp] {
        if (pp) *pp = nullptr;
    };
    if (!pp || !p) return 0;
    fn();
    (void)*pp;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_escaping_by_value_ptr_capture(AliasSlot s) {
    AliasSlot* ptr = &s;
    if (!s.p) return 0;
    run_cb([ptr] {
        if (ptr) ptr->p = nullptr;
    });
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int ok_by_value_scalar_ptr_capture_preserves_ptr() {
    int x = 1;
    int* p = &x;
    auto fn = [p] { (void)p; };
    fn();
    return *p;
}

// --- 22. Regression tests for pointer-slot targets when binding references ---

int** pick_pp(int**);

int bad_ptr_slot_ref_invalidates_target_keeps_pp() {
    int x = 1;
    int* p = &x;
    int** pp = &p;
    int*& r = *pp;
    r = nullptr;
    (void)*pp;
    return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

int bad_ptr_slot_ref_arg_invalidates_target_keeps_pp() {
    int x = 1;
    int* p = &x;
    int** pp = &p;
    clear_ptr_ref(*pp);
    (void)*pp;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_cond_ptr_slot_ref_invalidates_targets(bool c) {
    int x = 1;
    int* p = &x;
    int* q = &x;
    int** pp1 = &p;
    int** pp2 = &q;
    int*& r = c ? *pp1 : *pp2;
    r = nullptr;
    (void)*pp1;
    (void)*pp2;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_opaque_ptr_slot_ref_invalidates_escaped(int* p) {
    int** pp = pick_pp(&p);
    if (!pp || !p) return 0;
    int*& r = *pp;
    r = nullptr;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_joined_opaque_ptr_slot_ref_invalidates_escaped(int* p, int* q, bool c) {
    int** pp = &p;
    if (c) pp = pick_pp(&q);
    if (!pp || !q) return 0;
    int*& r = *pp;
    r = nullptr;
    return *q;  // expected-warning {{[null] dereference of pointer 'q' that may be null on at least one path}}
}

int bad_obj_deref_ref_after_rebind_invalidates_obj(AliasSlot s) {
    AliasSlot* sp = &s;
    AliasSlot& r = *sp;
    sp = nullptr;
    if (!s.p) return 0;
    r.p = nullptr;
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

// --- 23. Regression tests for parameter aliasing and global/static pointer proofs ---

int bad_param_ref_pair_alias(AliasSlot& a, AliasSlot& b) {
    if (!a.p) return 0;
    b.p = nullptr;
    return *a.p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

int bad_param_const_and_mut_ref_alias(const AliasSlot& a, AliasSlot& b) {
    if (!a.p) return 0;
    b.p = nullptr;
    return *a.p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

int bad_param_ptr_pair_alias(AliasSlot* a, AliasSlot* b) {
    if (!a || !b || !a->p) return 0;
    b->p = nullptr;
    return *a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

struct ParamAliasThis {
    int* p;
    int bad_other_aliases_this(ParamAliasThis& other) {
        if (!p) return 0;
        other.p = nullptr;
        return *p;  // expected-warning {{[null] dereference of pointer 'this.p' that may be null on at least one path}}
    }
};

int bad_param_ptr_ref_pair_alias(int*& a, int*& b) {
    if (!a) return 0;
    b = nullptr;
    return *a;  // expected-warning {{[null] dereference of pointer 'a' that may be null on at least one path}}
}

struct OuterParamAlias {
    AliasSlot inner;
};

int bad_param_subobject_alias(OuterParamAlias& o, AliasSlot& s) {
    if (!o.inner.p) return 0;
    s.p = nullptr;
    return *o.inner.p;  // expected-warning {{[null] dereference of pointer 'o.inner.p' that may be null on at least one path}}
}

int ok_by_value_params_do_not_alias(AliasSlot a, AliasSlot b) {
    if (!a.p) return 0;
    b.p = nullptr;
    return *a.p;
}

extern int* g_ext_ptr;
extern AliasSlot g_ext_slot;
extern int* g_ext_nn SAFECPP_NONNULL;

struct StaticPtrHolder {
    static int* sp;
};

int ok_global_ptr_guarded() {
    if (!g_ext_ptr) return 0;
    return *g_ext_ptr;
}

int bad_global_ptr_unguarded() {
    return *g_ext_ptr;  // expected-warning {{[null] dereference of unchecked pointer 'g_ext_ptr' (not proven non-null on all paths; add null check, SAFECPP_NONNULL, or safecpp::non_null)}}
}

int bad_global_ptr_invalidated_by_call() {
    if (!g_ext_ptr) return 0;
    clear_saved();
    return *g_ext_ptr;  // expected-warning {{[null] dereference of pointer 'g_ext_ptr' that may be null on at least one path}}
}

int ok_global_ptr_assigned_addr() {
    int x = 1;
    g_ext_ptr = &x;
    return *g_ext_ptr;
}

int bad_global_ptr_assigned_null() {
    g_ext_ptr = nullptr;
    return *g_ext_ptr;  // expected-warning {{[null] definite null pointer dereference of 'g_ext_ptr'}}
}

int ok_static_member_ptr_guarded() {
    if (!StaticPtrHolder::sp) return 0;
    return *StaticPtrHolder::sp;
}

int bad_static_member_ptr_invalidated_by_call() {
    if (!StaticPtrHolder::sp) return 0;
    clear_saved();
    return *StaticPtrHolder::sp;  // expected-warning {{[null] dereference of pointer 'sp' that may be null on at least one path}}
}

int ok_global_struct_guarded() {
    if (!g_ext_slot.p) return 0;
    return *g_ext_slot.p;
}

int bad_global_struct_invalidated_by_call() {
    if (!g_ext_slot.p) return 0;
    clear_saved();
    return *g_ext_slot.p;  // expected-warning {{[null] dereference of pointer 'g_ext_slot.p' that may be null on at least one path}}
}

int bad_global_struct_invalidated_by_param_ref(AliasSlot& sr) {
    if (!g_ext_slot.p) return 0;
    sr.p = nullptr;
    return *g_ext_slot.p;  // expected-warning {{[null] dereference of pointer 'g_ext_slot.p' that may be null on at least one path}}
}

int bad_global_ptr_invalidated_by_indirect_write(int** pp) {
    if (!g_ext_ptr || !pp) return 0;
    *pp = nullptr;
    return *g_ext_ptr;  // expected-warning {{[null] dereference of pointer 'g_ext_ptr' that may be null on at least one path}}
}

int ok_global_nonnull_before_and_after_call() {
    int a = *g_ext_nn;
    clear_saved();
    return a + *g_ext_nn;
}

// --- 24. Regression tests for implicit zero-init of non-null globals and C library matching ---

int* g_zero_nn SAFECPP_NONNULL;  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL variable 'g_zero_nn'}}
static int* g_static_zero_nn SAFECPP_NONNULL;  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL variable 'g_static_zero_nn'}}
inline int* g_inline_zero_nn SAFECPP_NONNULL;  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL variable 'g_inline_zero_nn'}}
thread_local int* g_tl_zero_nn SAFECPP_NONNULL;  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL variable 'g_tl_zero_nn'}}

struct ZeroNonNullField {
    int* p SAFECPP_NONNULL;
};
ZeroNonNullField g_zero_record_nn;  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL field 'p' in variable 'g_zero_record_nn'}}

struct StaticZeroMember {
    static int* sp SAFECPP_NONNULL;
};
int* StaticZeroMember::sp SAFECPP_NONNULL;  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL variable 'sp'}}

struct OkZeroRecordDefault {
    int* p SAFECPP_NONNULL = &g_null_safety_int;
};
OkZeroRecordDefault g_ok_record_default;

int* g_ok_zero_init_nn SAFECPP_NONNULL = &g_null_safety_int;

int bad_local_static_zero_init_nn() {
    static int* s_nn SAFECPP_NONNULL;  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL variable 's_nn'}}
    return *s_nn;                      // expected-warning {{[null] definite null pointer dereference of 's_nn'}}
}

int bad_local_static_zero_init_record() {
    static ZeroNonNullField s_rec;  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL field 'p' in variable 's_rec'}}
    return *s_rec.p;
}

namespace app {
int strlen(const char* p) {
    return p ? 1 : 0;
}
}  // namespace app

int strlen(const char* p, int fallback) {
    return p ? 1 : fallback;
}

int fopen(const char* path) {
    return path ? 1 : 0;
}

int ok_non_libc_namesakes_do_not_warn() {
    return app::strlen(nullptr) + strlen(nullptr, 0) + fopen(nullptr);
}

void bad_real_libc_still_warns() {
    (void)std::strlen(nullptr);  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'strlen' of pointer expression}}
    (void)::strlen(nullptr);     // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'strlen' of pointer expression}}
    (void)std::memcpy(nullptr, nullptr, 0);  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'memcpy' of pointer expression}} expected-warning {{[null] definite null pointer argument 2 to non-null parameter of 'memcpy' of pointer expression}}
    (void)std::snprintf(nullptr, 8, "%s", "hi");  // expected-warning {{[null] definite null pointer argument 1 to C function 'snprintf' of pointer expression}}
}

// --- 25. Regression tests for reference members and closure aliases ---

struct PtrRefMember {
    int*& slot;
};

struct UniqueRefMember {
    std::unique_ptr<int>& slot;
};

struct ObjRefMember {
    AliasSlot& s;
};

int bad_ref_member_write_invalidates_target() {
    int x = 1;
    int* p = &x;
    PtrRefMember r{p};
    r.slot = nullptr;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_target_write_invalidates_ref_member() {
    int x = 1;
    int* p = &x;
    PtrRefMember r{p};
    if (!r.slot) return 0;
    p = nullptr;
    return *r.slot;  // expected-warning {{[null] dereference of pointer 'r.slot' that may be null on at least one path}}
}

int bad_unique_ref_member_reset_invalidates_target() {
    auto up = std::make_unique<int>(1);
    UniqueRefMember r{up};
    r.slot.reset();
    return *up;  // expected-warning {{[null] smart pointer dereference of pointer 'up' that may be null on at least one path}}
}

int bad_obj_ref_member_field_write_invalidates_target(AliasSlot s) {
    ObjRefMember r{s};
    if (!s.p) return 0;
    r.s.p = nullptr;
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_obj_ref_member_whole_assign_invalidates_target(AliasSlot s) {
    ObjRefMember r{s};
    if (!s.p) return 0;
    r.s = AliasSlot{nullptr};
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int ok_ref_member_write_preserves_unescaped_ptr() {
    int x = 1;
    int* p = &x;
    int* unescaped = &x;
    PtrRefMember r{p};
    r.slot = nullptr;
    return *unescaped;
}

int bad_closure_lvalue_ref_alias_call() {
    int x = 1;
    int* p = &x;
    auto clear = [&] { p = nullptr; };
    auto& invoke = clear;
    invoke();
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_closure_rvalue_ref_alias_call() {
    int x = 1;
    int* p = &x;
    auto clear = [&] { p = nullptr; };
    auto&& invoke = std::move(clear);
    invoke();
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_closure_ptr_deref_call() {
    int x = 1;
    int* p = &x;
    auto clear = [&] { p = nullptr; };
    auto* cp = &clear;
    (*cp)();
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_closure_ref_alias_escapes_to_call() {
    int x = 1;
    int* p = &x;
    auto clear = [&] { p = nullptr; };
    auto& invoke = clear;
    run_cb(invoke);
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_closure_copy_call() {
    int x = 1;
    int* p = &x;
    auto clear = [&] { p = nullptr; };
    auto copy = clear;
    copy();
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_cond_closure_ref_by_ref_call(bool cond) {
    int x = 1;
    int* p = &x;
    auto c1 = [&] { p = nullptr; };
    auto c2 = c1;
    auto& inv = cond ? c1 : c2;
    inv();
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_cond_closure_ref_by_value_ptr_call(AliasSlot s, bool cond) {
    AliasSlot* ptr = &s;
    auto c1 = [ptr] {
        if (ptr) ptr->p = nullptr;
    };
    auto c2 = c1;
    if (!s.p) return 0;
    auto& inv = cond ? c1 : c2;
    inv();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

// --- 26. Regression tests for indirect-call signatures, omitted ctor fields, and release() ---

int bad_indirect_ptr_ref_call(void (*clear)(int*&)) {
    int x = 1;
    int* p = &x;
    if (!clear) return 0;
    clear(p);
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_indirect_obj_ref_call(AliasSlot s, void (*clear_obj)(AliasSlot&)) {
    if (!clear_obj || !s.p) return 0;
    clear_obj(s);
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_and_ok_indirect_const_ref_call(MutCapSlot m, void (*take_const)(const MutCapSlot&)) {
    if (!take_const || !m.mp || !m.plain) return 0;
    take_const(m);
    return *m.plain + *m.mp;  // expected-warning {{[null] dereference of pointer 'm.mp' that may be null on at least one path}}
}

struct IndirectMemFnTarget {
    void clear_ptr(int*&);
};

int bad_member_ptr_ref_call(IndirectMemFnTarget& obj, void (IndirectMemFnTarget::*mf)(int*&)) {
    if (!mf) return 0;
    int x = 1;
    int* p = &x;
    (obj.*mf)(p);
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

struct BadOmittedCtorEmpty {
    int* p SAFECPP_NONNULL;
    BadOmittedCtorEmpty() {}  // expected-warning {{[null] constructor 'BadOmittedCtorEmpty' exits without establishing non-null contract for SAFECPP_NONNULL field 'p'}}
};

struct OkOmittedCtorAssignsInBody {
    int* p SAFECPP_NONNULL;
    OkOmittedCtorAssignsInBody(int& x) { p = &x; }
};

struct BadOmittedCtorCondAssign {
    int* p SAFECPP_NONNULL;
    BadOmittedCtorCondAssign(int& x, bool c) {  // expected-warning {{[null] constructor 'BadOmittedCtorCondAssign' exits without establishing non-null contract for SAFECPP_NONNULL field 'p'}}
        if (c) p = &x;
    }
};

struct OkOmittedCtorThrowsIfNull {
    int* p SAFECPP_NONNULL;
    OkOmittedCtorThrowsIfNull(int* q) {
        if (!q) throw 1;
        p = q;
    }
};

struct OkDelegatingCtor {
    int* p SAFECPP_NONNULL;
    OkDelegatingCtor(int& x) : p(&x) {}
    OkDelegatingCtor() : OkDelegatingCtor(g_null_safety_int) {}
};

struct BadOmittedCtorReadsBeforeAssign {
    int* p SAFECPP_NONNULL;
    BadOmittedCtorReadsBeforeAssign(int& x) {
        (void)*p;  // expected-warning {{[null] dereference of pointer 'this.p' that may be null on at least one path}}
        p = &x;
    }
};

void take_nonnull_raw(int* p SAFECPP_NONNULL);

int ok_unique_release_preserves_nonnull() {
    auto p = std::make_unique<int>(1);
    int* q = p.release();
    return *q;
}

int ok_unique_release_direct_deref() {
    auto p = std::make_unique<int>(1);
    return *p.release();
}

int bad_unique_release_invalidates_owner() {
    auto p = std::make_unique<int>(1);
    int* q = p.release();
    return *q + *p;  // expected-warning {{[null] definite null pointer smart pointer dereference of 'p'}}
}

void ok_unique_release_to_nonnull_var_and_call() {
    auto p = std::make_unique<int>(1);
    int* q SAFECPP_NONNULL = p.release();
    (void)*q;
    auto p2 = std::make_unique<int>(2);
    take_nonnull_raw(p2.release());
}

int bad_unique_release_null_and_unchecked(int* raw) {
    std::unique_ptr<int> null_p;
    std::unique_ptr<int> unk_p(raw);
    return *null_p.release() + *unk_p.release();  // expected-warning {{[null] definite null pointer dereference of return value of 'release'}} expected-warning {{[null] dereference of unchecked pointer return value of 'release'}}
}

// --- 27. Regression tests for indirect object-alias updates and conditional init effects ---

int bad_indirect_obj_ptr_rebind_tracks_new_target(AliasSlot s, AliasSlot t) {
    AliasSlot* a = &s;
    AliasSlot** pp = &a;
    *pp = &t;
    if (!a || !a->p) return 0;
    t.p = nullptr;
    return *a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

int ok_indirect_obj_ptr_rebind_drops_old_target(AliasSlot s, AliasSlot t) {
    AliasSlot* a = &s;
    AliasSlot** pp = &a;
    *pp = &t;
    if (!a || !a->p) return 0;
    s.p = nullptr;
    return *a->p;
}

int bad_indirect_obj_ptr_opaque_rebind(AliasSlot s, AliasSlot t) {
    AliasSlot* a = &s;
    AliasSlot** pp = &a;
    *pp = pick_alias(&t);
    if (!a || !a->p) return 0;
    t.p = nullptr;
    return *a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

int bad_multi_ref_obj_ptr_rebind(AliasSlot s, AliasSlot t, AliasSlot u, bool c) {
    AliasSlot* a1 = &s;
    AliasSlot* a2 = &u;
    AliasSlot*& r = c ? a1 : a2;
    r = &t;
    if (!a1 || !a1->p) return 0;
    t.p = nullptr;
    return *a1->p;  // expected-warning {{[null] dereference of pointer 'a1.p' that may be null on at least one path}}
}

struct CondInitTernaryMayBeNull {
    int x;
    int* p;
    int n;
    CondInitTernaryMayBeNull(bool c) : x(1), p(&x), n(c ? (p = nullptr, 0) : 0) {
        (void)*p;  // expected-warning {{[null] dereference of pointer 'this.p' that may be null on at least one path}}
    }
};

struct CondInitAndMayBeNull {
    int x;
    int* p;
    int n;
    CondInitAndMayBeNull(bool c) : x(1), p(&x), n(c && (p = nullptr, true)) {
        (void)*p;  // expected-warning {{[null] dereference of pointer 'this.p' that may be null on at least one path}}
    }
};

struct CondInitOrMayBeNull {
    int x;
    int* p;
    int n;
    CondInitOrMayBeNull(bool c) : x(1), p(&x), n(!c || (p = nullptr, false)) {
        (void)*p;  // expected-warning {{[null] dereference of pointer 'this.p' that may be null on at least one path}}
    }
};

struct CondInitTrueTernaryDefiniteNull {
    int x;
    int* p;
    int n;
    CondInitTrueTernaryDefiniteNull() : x(1), p(&x), n(true ? (p = nullptr, 0) : 0) {
        (void)*p;  // expected-warning {{[null] definite null pointer dereference of 'this.p'}}
    }
};

struct OkCondInitBothBranchesNonNull {
    int x;
    int* p;
    int n;
    OkCondInitBothBranchesNonNull(bool c) : x(1), p(nullptr), n(c ? (p = &x, 0) : (p = &x, 0)) {
        (void)*p;
    }
};

struct BadCondInitNonNullFieldAssign {
    int x;
    int* p SAFECPP_NONNULL;
    int n;
    BadCondInitNonNullFieldAssign(bool c)  // expected-warning {{[null] constructor 'BadCondInitNonNullFieldAssign' exits without establishing non-null contract for SAFECPP_NONNULL field 'p'}}
        : x(1), p(&x), n(c ? (p = nullptr, 0) : 0) {}  // expected-warning {{[null] definite null pointer assignment to SAFECPP_NONNULL field 'p' of pointer expression}}
};

// -----------------------------------------------------------------------------
// 28. Null-root `this` crash guard, value-init defaulted ctors, aggregate init
// -----------------------------------------------------------------------------

struct CrashMethodLocalEsc {
    void f() {
        AliasSlot s{&g_null_safety_int};
        save_obj(&s);
    }
};

struct SameTypeMethodLocalEsc {
    int* p;
    void f();
};
inline void touch_same(SameTypeMethodLocalEsc*) {}
inline void SameTypeMethodLocalEsc::f() {
    SameTypeMethodLocalEsc s{&g_null_safety_int};
    if (!p) return;
    touch_same(&s);
    (void)*p;  // expected-warning {{[null] dereference of pointer 'this.p' that may be null on at least one path}}
}

struct ZeroDefCtorNN {
    int* p SAFECPP_NONNULL;
    ZeroDefCtorNN() = default;
};

struct ZeroDefCtorNNBase {
    int* bp SAFECPP_NONNULL;
};
struct ZeroDefCtorNNDerived : ZeroDefCtorNNBase {
    ZeroDefCtorNNDerived() = default;
};

struct ZeroDefCtorNNWithDefault {
    int a;
    int* p SAFECPP_NONNULL = &g_null_safety_int;
    ZeroDefCtorNNWithDefault() = default;
};

struct ZeroDefCtorPtr {
    int* p;
    ZeroDefCtorPtr() = default;
};

struct ZeroDefCtorMixed {
    int a;
    int* p = &g_null_safety_int;
    ZeroDefCtorMixed() = default;
};

ZeroDefCtorNN g_zero_def_ctor_nn{};  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL field 'p' in value-initialized 'ZeroDefCtorNN'}}

int bad_auto_value_init_def_ctor_nonnull() {
    ZeroDefCtorNN s{};  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL field 'p' in value-initialized 'ZeroDefCtorNN'}}
    return *s.p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}

void bad_temp_and_new_value_init_def_ctor_nonnull() {
    (void)ZeroDefCtorNN{};  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL field 'p' in value-initialized 'ZeroDefCtorNN'}}
    ZeroDefCtorNNDerived d{};  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL field 'bp' in value-initialized 'ZeroDefCtorNNDerived'}}
    (void)d;
    ZeroDefCtorNN* hp = new ZeroDefCtorNN();  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL field 'p' in value-initialized 'ZeroDefCtorNN'}}
    delete hp;
}

int ok_auto_value_init_def_ctor_with_default() {
    ZeroDefCtorNNWithDefault s{};
    return *s.p;
}

int bad_auto_value_init_def_ctor_ptr() {
    ZeroDefCtorPtr s{};
    return *s.p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}

int ok_auto_value_init_def_ctor_mixed_default() {
    ZeroDefCtorMixed s{};
    return *s.p;
}

struct AggPtr {
    int* p;
};
struct AggOuter {
    AggPtr inner;
};
struct AggDefaultPtr {
    int* p = &g_null_safety_int;
    int* q;
};
struct AggUniquePtr {
    std::unique_ptr<int> u;
};
union AggUnionPtr {
    int* p;
    int i;
};

int ok_agg_init_transfers_nonnull() {
    int x = 1;
    AggPtr s{&x};
    return *s.p;
}

int ok_agg_init_nested_transfers_nonnull() {
    int x = 1;
    AggOuter o{{&x}};
    return *o.inner.p;
}

int bad_agg_init_transfers_null() {
    AggPtr s{nullptr};
    return *s.p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}

int bad_agg_init_empty_transfers_null() {
    AggPtr s{};
    return *s.p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}

int ok_agg_init_default_member_transfers_nonnull() {
    AggDefaultPtr s{};
    return *s.p;
}

int bad_agg_init_omitted_member_transfers_null() {
    AggDefaultPtr s{};
    return *s.q;  // expected-warning {{[null] definite null pointer dereference of 's.q'}}
}

int ok_agg_init_union_transfers_nonnull() {
    int x = 1;
    AggUnionPtr u{&x};
    return *u.p;
}

int bad_agg_init_union_inactive_member() {
    AggUnionPtr u{.i = 0};
    return *u.p;  // expected-warning {{[null] dereference of unchecked pointer 'u.p'}}
}

int ok_agg_init_move_unique_transfers_nonnull() {
    auto u = std::make_unique<int>(1);
    AggUniquePtr s{std::move(u)};
    return *s.u;
}

// -----------------------------------------------------------------------------
// 29. Callback-invoking safecpp wrapper methods & std stream global checks
// -----------------------------------------------------------------------------

int* g_try_apply_ptr = nullptr;
void clear_try_apply_global(safecpp::non_null<int*>) { g_try_apply_ptr = nullptr; }
void clear_saved_on_try_apply(safecpp::non_null<int*>) { clear_saved(); }

int bad_nullable_try_apply_invalidates_global(safecpp::nullable_ptr<int*> n) {
    if (!g_try_apply_ptr) return 0;
    (void)n.try_apply(clear_try_apply_global);
    return *g_try_apply_ptr;  // expected-warning {{[null] dereference of pointer 'g_try_apply_ptr' that may be null on at least one path}}
}

int bad_nullable_try_apply_invalidates_escaped(safecpp::nullable_ptr<int*> n) {
    int x = 1;
    int* p = &x;
    save_ptr(&p);
    if (!p) return 0;
    (void)n.try_apply(clear_saved_on_try_apply);
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int ok_safecpp_wrappers_preserve_escaped_and_global(safecpp::nullable_ptr<int*> n,
                                                    safecpp::non_null<int*> nn) {
    int x = 1;
    int* p = &x;
    save_ptr(&p);
    if (!p || !g_try_apply_ptr) return 0;
    (void)n.has_value();
    (void)n.is_null();
    (void)n.try_get();
    (void)nn.get();
    (void)*nn;
    return *p + *g_try_apply_ptr;
}

namespace fake_stdio {
int* stdout = nullptr;
struct FakeStream {
    int* p;
};
FakeStream* stderr = nullptr;
}  // namespace fake_stdio

int bad_fake_namespace_stdout_unchecked() {
    return *fake_stdio::stdout;  // expected-warning {{[null] dereference of unchecked pointer 'stdout'}}
}

int ok_fake_namespace_stdout_guarded() {
    if (!fake_stdio::stdout) return 0;
    return *fake_stdio::stdout;
}

int bad_fake_namespace_stderr_unchecked() {
    return *fake_stdio::stderr->p;  // expected-warning {{[null] member access of unchecked pointer 'stderr'}} expected-warning {{[null] dereference of unchecked pointer 'stderr.p'}}
}

int bad_real_stdout_reassigned_null() {
    stdout = nullptr;
    return std::fprintf(stdout, "x");  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'fprintf'}}
}

void ok_real_stdout_still_nonnull() {
    std::fprintf(stdout, "ok\n");
}

// -----------------------------------------------------------------------------
// 30. Smart-pointer swap custom deleter escape & dereferenced pointer slots
// -----------------------------------------------------------------------------

int* g_swap_deleter_ptr = nullptr;

struct MutatingSwapDeleter {
    void operator()(int* p) const { delete p; }
    friend void swap(MutatingSwapDeleter&, MutatingSwapDeleter&) noexcept {
        g_swap_deleter_ptr = nullptr;
        clear_saved();
    }
};

int bad_unique_swap_invalidates_global(std::unique_ptr<int, MutatingSwapDeleter>& a,
                                       std::unique_ptr<int, MutatingSwapDeleter>& b) {
    if (!g_swap_deleter_ptr) return 0;
    a.swap(b);
    return *g_swap_deleter_ptr;  // expected-warning {{[null] dereference of pointer 'g_swap_deleter_ptr' that may be null on at least one path}}
}

int bad_unique_swap_invalidates_escaped(std::unique_ptr<int, MutatingSwapDeleter>& a,
                                        std::unique_ptr<int, MutatingSwapDeleter>& b) {
    int x = 1;
    int* p = &x;
    save_ptr(&p);
    if (!p) return 0;
    a.swap(b);
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int ok_deref_slot_or_guard(int** pp) {
    if (!pp || !*pp) return 0;
    return **pp;
}

int ok_deref_slot_and_guard(int** pp) {
    if (pp && *pp) return **pp;
    return 0;
}

int ok_deref_slot_ternary(int** pp) {
    return (pp && *pp) ? **pp : 0;
}

int ok_deref_slot_copy_to_local(int** pp) {
    if (!pp || !*pp) return 0;
    int* q = *pp;
    return *q;
}

int ok_deref_slot_triple_ptr(int*** ppp) {
    if (!ppp || !*ppp || !**ppp) return 0;
    return ***ppp;
}

int ok_deref_slot_struct_member(Slot** sp) {
    if (!sp || !*sp || !(*sp)->p) return 0;
    return *(*sp)->p;
}

int ok_deref_slot_assigned_nonnull(int** pp, int& x) {
    if (!pp) return 0;
    *pp = &x;
    return **pp;
}

int ok_deref_slot_rewritten_after_null(int** pp, int& x) {
    if (!pp) return 0;
    *pp = nullptr;
    *pp = &x;
    return **pp;
}

int ok_deref_slot_local_copy_reassign(int** pp) {
    if (!pp || !*pp) return 0;
    int* q = *pp;
    q = nullptr;
    return **pp;
}

int bad_deref_slot_missing_outer_guard(int** pp) {
    if (!*pp) return 0;  // expected-warning {{[null] dereference of unchecked pointer 'pp'}}
    return **pp;
}

int bad_deref_slot_inverted_guard(int** pp) {
    if (!pp) return 0;
    if (!*pp) return **pp;  // expected-warning {{[null] definite null pointer dereference of '*pp'}}
    return 0;
}

int bad_deref_slot_reassigned_null(int** pp) {
    if (!pp || !*pp) return 0;
    *pp = nullptr;
    return **pp;  // expected-warning {{[null] definite null pointer dereference of '*pp'}}
}

int bad_deref_slot_outer_reassigned(int** pp, int** other) {
    if (!pp || !*pp) return 0;
    pp = other;
    return **pp;  // expected-warning {{[null] dereference of unchecked pointer 'pp'}} expected-warning {{[null] dereference of unchecked pointer '*pp'}}
}

int bad_deref_slot_outer_advanced(int** pp) {
    if (!pp || !*pp) return 0;
    ++pp;
    return **pp;  // expected-warning {{[null] dereference of pointer '*pp' that may be null on at least one path}}
}

int bad_deref_slot_invalidated_by_opaque_call(int** pp) {
    if (!pp || !*pp) return 0;
    clear_saved();
    return **pp;  // expected-warning {{[null] dereference of pointer '*pp' that may be null on at least one path}}
}

int bad_deref_slot_invalidated_by_other_pp(int** a, int** b) {
    if (!a || !*a || !b) return 0;
    *b = nullptr;
    return **a;  // expected-warning {{[null] dereference of pointer '*a' that may be null on at least one path}}
}

int bad_deref_slot_invalidated_by_aliased_var_write(int& x) {
    int* p = &x;
    int** pp = &p;
    if (*pp) {
        p = nullptr;
        return **pp;  // expected-warning {{[null] dereference of pointer '*pp' that may be null on at least one path}}
    }
    return 0;
}

int bad_deref_slot_invalidated_by_ref_binding(int** pp) {
    if (!pp || !*pp) return 0;
    int*& r = *pp;
    r = nullptr;
    return **pp;  // expected-warning {{[null] dereference of pointer '*pp' that may be null on at least one path}}
}

int bad_deref_slot_invalidated_by_ref_param(int** pp, int*& r) {
    if (!pp || !*pp) return 0;
    r = nullptr;
    return **pp;  // expected-warning {{[null] dereference of pointer '*pp' that may be null on at least one path}}
}

int bad_deref_slot_invalidated_by_other_struct_ptr(Slot** sp, Slot* other) {
    if (!sp || !*sp || !(*sp)->p || !other) return 0;
    other->p = nullptr;
    return *(*sp)->p;  // expected-warning {{[null] member access of pointer '*sp' that may be null on at least one path}} expected-warning {{[null] dereference of pointer '(*sp).p' that may be null on at least one path}}
}

// -----------------------------------------------------------------------------
// 31. Conditional arm result capture & initialized ctor field exit validation
// -----------------------------------------------------------------------------

int bad_cond_true_arm_mutates_cond_definite_null() {
    int x = 1;
    int* p = &x;
    int* q = p ? (p = nullptr) : &x;
    return *q;  // expected-warning {{[null] definite null pointer dereference of 'q'}}
}

int bad_cond_true_arm_mutates_cond_may_be_null(int* p) {
    int x = 1;
    int* q = p ? (p = nullptr) : &x;
    return *q;  // expected-warning {{[null] dereference of pointer 'q' that may be null on at least one path}}
}

int ok_cond_null_selects_false_arm() {
    int x = 1;
    int* p = nullptr;
    int* q = p ? (p = nullptr) : &x;
    return *q;
}

int ok_cond_refine_self_or_fallback(int* p) {
    int x = 1;
    int* q = p ? p : &x;
    return *q;
}

int ok_cond_false_arm_mutates_cond_returns_nonnull() {
    int x = 1;
    int* p = nullptr;
    int* q = p ? &x : (p = &x);
    return *q;
}

int bad_cond_false_arm_mutates_cond_returns_null() {
    int x = 1;
    int* p = nullptr;
    int* q = p ? &x : (p = &x, nullptr);
    return *q;  // expected-warning {{[null] definite null pointer dereference of 'q'}}
}

int bad_binary_cond_false_arm_mutates_cond_returns_null() {
    int x = 1;
    int* p = nullptr;
    int* q = p ?: (p = &x, (int*)nullptr);
    return *q;  // expected-warning {{[null] definite null pointer dereference of 'q'}}
}

int ok_binary_cond_fallback_nonnull(int* p) {
    int x = 1;
    int* q = p ?: &x;
    return *q;
}

int bad_nested_cond_mutates_outer_cond() {
    int x = 1;
    int* p = &x;
    bool c = true;
    int* q = p ? (c ? (p = nullptr) : &x) : &x;
    return *q;  // expected-warning {{[null] dereference of pointer 'q' that may be null on at least one path}}
}

inline void clear_nonnull_ref(int*& p) { p = nullptr; }

struct BadCtorInitThenClear {
    int x;
    int* p SAFECPP_NONNULL;
    BadCtorInitThenClear() : x(1), p(&x) { clear_nonnull_ref(p); }  // expected-warning {{[null] constructor 'BadCtorInitThenClear' exits without establishing non-null contract for SAFECPP_NONNULL field 'p'}}
};

struct BadCtorDefaultInitThenClear {
    int x = 1;
    int* p SAFECPP_NONNULL = &x;
    BadCtorDefaultInitThenClear() { clear_nonnull_ref(p); }  // expected-warning {{[null] constructor 'BadCtorDefaultInitThenClear' exits without establishing non-null contract for SAFECPP_NONNULL field 'p'}}
};

struct BadCtorConditionalClear {
    int x;
    int* p SAFECPP_NONNULL;
    BadCtorConditionalClear(bool c) : x(1), p(&x) {  // expected-warning {{[null] constructor 'BadCtorConditionalClear' exits without establishing non-null contract for SAFECPP_NONNULL field 'p'}}
        if (c) clear_nonnull_ref(p);
    }
};

struct BadCtorDelegatingClear {
    int x;
    int* p SAFECPP_NONNULL;
    BadCtorDelegatingClear(int v) : x(v), p(&x) {}
    BadCtorDelegatingClear() : BadCtorDelegatingClear(1) { clear_nonnull_ref(p); }  // expected-warning {{[null] constructor 'BadCtorDelegatingClear' exits without establishing non-null contract for SAFECPP_NONNULL field 'p'}}
};

struct OkCtorDelegating {
    int x;
    int* p SAFECPP_NONNULL;
    OkCtorDelegating(int v) : x(v), p(&x) {}
    OkCtorDelegating() : OkCtorDelegating(1) {}
};

struct OkCtorClearedThenRestored {
    int x;
    int* p SAFECPP_NONNULL;
    OkCtorClearedThenRestored() : x(1), p(&x) {
        clear_nonnull_ref(p);
        p = &x;
    }
};

struct BadCtorEscapeThis {
    int x;
    int* p SAFECPP_NONNULL;
    BadCtorEscapeThis();
};
inline void mutate_ctor_this(BadCtorEscapeThis*) {}
inline BadCtorEscapeThis::BadCtorEscapeThis() : x(1), p(&x) {  // expected-warning {{[null] constructor 'BadCtorEscapeThis' exits without establishing non-null contract for SAFECPP_NONNULL field 'p'}}
    mutate_ctor_this(this);
}

struct CtorNestedInner {
    int* p SAFECPP_NONNULL;
};
struct BadCtorNestedClear {
    int x;
    CtorNestedInner in;
    BadCtorNestedClear() : x(1), in{&x} { clear_nonnull_ref(in.p); }  // expected-warning {{[null] constructor 'BadCtorNestedClear' exits without establishing non-null contract for SAFECPP_NONNULL field 'this.in.p'}}
};
struct OkCtorNestedPreserved {
    int x;
    CtorNestedInner in;
    OkCtorNestedPreserved() : x(1), in{&x} {}
};

struct BadCtorInlineCondMutatesCond {
    int x;
    int* p;
    int* q;
    BadCtorInlineCondMutatesCond() : x(1), p(&x), q(p ? (p = nullptr) : &x) {
        (void)*q;  // expected-warning {{[null] definite null pointer dereference of 'this.q'}}
    }
};

// -----------------------------------------------------------------------------
// 32. Indirect member-function calls (.* / ->*) and operator new / delete
// -----------------------------------------------------------------------------

struct PtrToMemSlot {
    int* p;
    mutable int* mp;
    void clear() { p = nullptr; }
    void clear_mut() const { mp = nullptr; }
};

int bad_ptr_to_member_nonconst_invalidates_receiver(int& x) {
    PtrToMemSlot s{&x, &x};
    auto method = &PtrToMemSlot::clear;
    if (!s.p) return 0;
    (s.*method)();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_ptr_to_member_arrow_nonconst_invalidates_receiver(PtrToMemSlot* sp) {
    auto method = &PtrToMemSlot::clear;
    if (!sp || !sp->p) return 0;
    (sp->*method)();
    return *sp->p;  // expected-warning {{[null] dereference of pointer 'sp.p' that may be null on at least one path}}
}

int ok_ptr_to_member_const_preserves_nonmutable(int& x) {
    PtrToMemSlot s{&x, &x};
    auto const_method = &PtrToMemSlot::clear_mut;
    if (!s.p) return 0;
    (s.*const_method)();
    return *s.p;
}

int bad_ptr_to_member_const_invalidates_mutable(int& x) {
    PtrToMemSlot s{&x, &x};
    auto const_method = &PtrToMemSlot::clear_mut;
    if (!s.mp) return 0;
    (s.*const_method)();
    return *s.mp;  // expected-warning {{[null] dereference of pointer 's.mp' that may be null on at least one path}}
}

void bad_ptr_to_member_arrow_unchecked_receiver(PtrToMemSlot* sp) {
    auto const_method = &PtrToMemSlot::clear_mut;
    (sp->*const_method)();  // expected-warning {{[null] pointer-to-member dereference of unchecked pointer 'sp'}}
}

int* g_new_del_ptr = nullptr;

struct MutatingNewDelete {
    static void* operator new(std::size_t n) {
        g_new_del_ptr = nullptr;
        clear_saved();
        return ::operator new(n);
    }
    static void operator delete(void* p) noexcept {
        g_new_del_ptr = nullptr;
        clear_saved();
        ::operator delete(p);
    }
};

int bad_new_operator_invalidates_global() {
    if (!g_new_del_ptr) return 0;
    MutatingNewDelete* s = new MutatingNewDelete;
    int result = *g_new_del_ptr;  // expected-warning {{[null] dereference of pointer 'g_new_del_ptr' that may be null on at least one path}}
    delete s;
    return result;
}

int bad_new_operator_invalidates_escaped() {
    int x = 1;
    int* p = &x;
    save_ptr(&p);
    if (!p) return 0;
    MutatingNewDelete* s = new MutatingNewDelete;
    int result = *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
    delete s;
    return result;
}

int bad_delete_operator_invalidates_global(MutatingNewDelete* s) {
    if (!g_new_del_ptr) return 0;
    delete s;
    return *g_new_del_ptr;  // expected-warning {{[null] dereference of pointer 'g_new_del_ptr' that may be null on at least one path}}
}

int bad_delete_operator_invalidates_escaped(MutatingNewDelete* s) {
    int x = 1;
    int* p = &x;
    save_ptr(&p);
    if (!p) return 0;
    delete s;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int ok_new_preserves_unescaped_local() {
    int x = 1;
    int* p = &x;
    MutatingNewDelete* s = new MutatingNewDelete;
    delete s;
    return *p;
}

void ok_delete_nullptr_allowed() {
    MutatingNewDelete* s = nullptr;
    delete s;
}

#if __cpp_aligned_new
struct alignas(64) OverAlignedPlacement {
    int x = 0;
    static void* operator new(std::size_t n, std::align_val_t al, int* tag SAFECPP_NONNULL) {
        (void)tag;
        return ::operator new(n, al);
    }
    static void* operator new(std::size_t n, std::align_val_t al, int*& slot, int) {
        slot = nullptr;
        return ::operator new(n, al);
    }
    static void operator delete(void* p, std::align_val_t al) noexcept { ::operator delete(p, al); }
    static void operator delete(void* p, std::align_val_t al, int*) noexcept {
        ::operator delete(p, al);
    }
    static void operator delete(void* p, std::align_val_t al, int*&, int) noexcept {
        ::operator delete(p, al);
    }
};

void bad_overaligned_placement_new_nonnull(int* raw) {
    OverAlignedPlacement* p = new (nullptr) OverAlignedPlacement;  // expected-warning {{[null] definite null pointer placement argument 1 to non-null parameter of 'operator new'}}
    delete p;
    OverAlignedPlacement* p2 = new (raw) OverAlignedPlacement;  // expected-warning {{[null] placement argument 1 to non-null parameter of 'operator new' of unchecked pointer 'raw'}}
    delete p2;
}

int bad_overaligned_placement_new_mutating_ref(int& x) {
    int* slot = &x;
    OverAlignedPlacement* p = new (slot, 0) OverAlignedPlacement;
    int r = *slot;  // expected-warning {{[null] dereference of pointer 'slot' that may be null on at least one path}}
    delete p;
    return r;
}

void ok_overaligned_placement_new_nonnull(int& x) {
    OverAlignedPlacement* p = new (&x) OverAlignedPlacement;
    delete p;
}
#endif

// -----------------------------------------------------------------------------
// 33. Smart-pointer overloaded operator-> / operator* proofs & aliasing
// -----------------------------------------------------------------------------

struct SmartArrowSlot {
    int value = 0;
    int* p = nullptr;
    mutable int* mp = nullptr;
    void clear() { p = nullptr; }
    void const_method() const { mp = nullptr; }
};

int ok_unique_arrow_value(std::unique_ptr<SmartArrowSlot> s) {
    if (!s) return 0;
    return s->value;
}

int ok_shared_arrow_value(std::shared_ptr<SmartArrowSlot> s) {
    if (!s) return 0;
    return s->value;
}

int ok_unique_arrow_ptr_field(std::unique_ptr<SmartArrowSlot> s) {
    if (!s || !s->p) return 0;
    return *s->p;
}

int ok_shared_arrow_ptr_field(std::shared_ptr<SmartArrowSlot> s) {
    if (!s || !s->p) return 0;
    return *s->p;
}

int ok_unique_star_member_ptr_field(std::unique_ptr<SmartArrowSlot> s) {
    if (!s || !(*s).p) return 0;
    return *(*s).p;
}

int ok_unique_star_ptr_to_ptr(std::unique_ptr<int*> s) {
    if (!s || !*s) return 0;
    return **s;
}

int ok_unique_arrow_const_preserves_nonmutable(std::unique_ptr<SmartArrowSlot> s) {
    if (!s || !s->p) return 0;
    s->const_method();
    return *s->p;
}

int bad_unique_arrow_const_invalidates_mutable(std::unique_ptr<SmartArrowSlot> s) {
    if (!s || !s->mp) return 0;
    s->const_method();
    return *s->mp;  // expected-warning {{[null] dereference of pointer 's.mp' that may be null on at least one path}}
}

int ok_non_null_wrapper_arrow(safecpp::non_null<SmartArrowSlot*> s) {
    if (!s->p) return 0;
    return *s->p + s->value;
}

int ok_make_unique_arrow() {
    auto s = std::make_unique<SmartArrowSlot>();
    return s->value;
}

int bad_unique_arrow_unguarded(std::unique_ptr<SmartArrowSlot> s) {
    return s->value;  // expected-warning {{[null] smart pointer member access of unchecked pointer 's'}}
}

int bad_shared_arrow_unguarded(std::shared_ptr<SmartArrowSlot> s) {
    return s->value;  // expected-warning {{[null] smart pointer member access of unchecked pointer 's'}}
}

int bad_unique_arrow_definite_null() {
    std::unique_ptr<SmartArrowSlot> s = nullptr;
    return s->value;  // expected-warning {{[null] definite null pointer smart pointer member access of 's'}}
}

int bad_unique_arrow_field_assigned_null(std::unique_ptr<SmartArrowSlot> s) {
    if (!s || !s->p) return 0;
    s->p = nullptr;
    return *s->p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}

int bad_unique_arrow_after_reset(std::unique_ptr<SmartArrowSlot> s) {
    if (!s || !s->p) return 0;
    s.reset();
    return *s->p;  // expected-warning {{[null] definite null pointer smart pointer member access of 's'}} expected-warning {{[null] dereference of unchecked pointer 's.p'}}
}

int bad_unique_arrow_after_nonconst_method(std::unique_ptr<SmartArrowSlot> s) {
    if (!s || !s->p) return 0;
    s->clear();
    return *s->p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

void bad_shared_arrow_param_alias(std::shared_ptr<SmartArrowSlot> a,
                                  std::shared_ptr<SmartArrowSlot> b) {
    if (!a || !a->p || !b) return;
    b->p = nullptr;
    (void)*a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

void bad_shared_arrow_copied_alias(std::shared_ptr<SmartArrowSlot> a) {
    if (!a || !a->p) return;
    std::shared_ptr<SmartArrowSlot> b = a;
    b->p = nullptr;
    (void)*a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

void bad_unique_arrow_raw_param_alias(std::unique_ptr<SmartArrowSlot> s, SmartArrowSlot* raw) {
    if (!s || !s->p || !raw) return;
    raw->p = nullptr;
    (void)*s->p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

void bad_shared_arrow_invalidated_by_opaque_call(std::shared_ptr<SmartArrowSlot> s) {
    if (!s || !s->p) return;
    clear_saved();
    (void)*s->p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

void bad_unique_arrow_get_alias(std::unique_ptr<SmartArrowSlot> s) {
    if (!s || !s->p) return;
    SmartArrowSlot* raw = s.get();
    raw->p = nullptr;
    (void)*s->p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

// -----------------------------------------------------------------------------
// 34. Conditional member-call receivers & non_null<int**> operator* / ref()
// -----------------------------------------------------------------------------

int bad_cond_member_call_invalidates_receiver(bool c, int& x) {
    SmartArrowSlot s{0, &x, &x};
    SmartArrowSlot t{0, &x, &x};
    if (!s.p) return 0;
    (c ? s : t).clear();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_cond_ptr_member_call_invalidates_receiver(bool c, int& x) {
    SmartArrowSlot s{0, &x, &x};
    SmartArrowSlot t{0, &x, &x};
    if (!s.p) return 0;
    (c ? &s : &t)->clear();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_cond_smart_ptr_reset_invalidates_both(bool c) {
    auto a = std::make_unique<int>(1);
    auto b = std::make_unique<int>(2);
    (c ? a : b).reset();
    return *a;  // expected-warning {{[null] smart pointer dereference of pointer 'a' that may be null on at least one path}}
}

int bad_cond_member_operator_assign_invalidates_receiver(bool c, int& x) {
    NonTrivialSlot s{&x};
    NonTrivialSlot t{&x};
    if (!s.p) return 0;
    (c ? s : t) = NonTrivialSlot{nullptr};
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int ok_cond_const_member_call_preserves_nonmutable(bool c, int& x) {
    SmartArrowSlot s{0, &x, &x};
    SmartArrowSlot t{0, &x, &x};
    if (!s.p) return 0;
    (c ? s : t).const_method();
    return *s.p;
}

int bad_non_null_double_ptr_deref_unchecked() {
    int* p = nullptr;
    auto slot = safecpp::non_null<int**>::from_ref(p);
    return **slot;  // expected-warning {{[null] dereference of unchecked pointer '*slot'}}
}

int bad_non_null_double_ptr_ref_unchecked() {
    int* p = nullptr;
    auto slot = safecpp::non_null<int**>::from_ref(p);
    return *slot.ref();  // expected-warning {{[null] dereference of unchecked pointer return value of 'ref'}}
}

int ok_non_null_double_ptr_guarded_deref(int& x) {
    int* p = &x;
    auto slot = safecpp::non_null<int**>::from_ref(p);
    if (*slot) return **slot;
    return 0;
}

int bad_non_null_double_ptr_invalidated_by_backing_var(int& x) {
    int* p = &x;
    auto slot = safecpp::non_null<int**>::from_ref(p);
    if (!*slot) return 0;
    p = nullptr;
    return **slot;  // expected-warning {{[null] dereference of nullable pointer '*slot' (from '*slot') without null check}}
}

int bad_deref_cond_addr_member_call_invalidates_receiver(bool c, int& x) {
    SmartArrowSlot s{0, &x, &x};
    SmartArrowSlot t{0, &x, &x};
    if (!s.p) return 0;
    (*(c ? &s : &t)).clear();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_cond_unknown_smart_ptr_reset_may_be_null(bool c, std::unique_ptr<int> arr[], int i) {
    if (!arr) return 0;
    auto a = std::make_unique<int>(1);
    (c ? a : arr[i]).reset();
    return *a;  // expected-warning {{[null] smart pointer dereference of pointer 'a' that may be null on at least one path}}
}

int bad_non_null_slot_write_invalidates_backing(int& x) {
    int* p = &x;
    auto slot = safecpp::non_null<int**>::from_ref(p);
    if (!p) return 0;
    *slot = nullptr;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_non_null_ref_write_invalidates_backing(int& x) {
    int* p = &x;
    auto slot = safecpp::non_null<int**>::from_ref(p);
    if (!p) return 0;
    slot.ref() = nullptr;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_unique_ptr_slot_write_invalidates_escaped(std::unique_ptr<int*> up) {
    int x = 1;
    int* p = &x;
    save_ptr(&p);
    if (!up || !p) return 0;
    *up = nullptr;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

// -----------------------------------------------------------------------------
// 35. Alias metadata invalidation on replaceable pointers & default member inits
// -----------------------------------------------------------------------------

inline void replace_obj_ptr_ref(AliasSlot*& a, AliasSlot* b) { a = b; }
inline void replace_const_obj_ptr_ref(const AliasSlot*& a, const AliasSlot* b) { a = b; }
inline void replace_obj_ptr_ptr(AliasSlot** a, AliasSlot* b) {
    if (!a) return;
    *a = b;
}
inline void replace_ptr_slot_ref(int**& pp, int** next) { pp = next; }
inline void save_alias_slot_ptr_slot(AliasSlot** pp) { (void)pp; }
inline void take_alias_slot_obj(AliasSlot* p) { (void)p; }

int bad_replace_obj_ptr_ref_invalidates_alias(int& x) {
    AliasSlot s{&x};
    AliasSlot t{&x};
    AliasSlot* a = &s;
    replace_obj_ptr_ref(a, &t);
    if (!a || !a->p) return 0;
    t.p = nullptr;
    return *a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

int bad_replace_const_obj_ptr_ref_invalidates_alias(int& x) {
    AliasSlot s{&x};
    AliasSlot t{&x};
    const AliasSlot* a = &s;
    replace_const_obj_ptr_ref(a, &t);
    if (!a || !a->p) return 0;
    t.p = nullptr;
    return *a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

int bad_replace_obj_ptr_ptr_invalidates_alias(int& x) {
    AliasSlot s{&x};
    AliasSlot t{&x};
    AliasSlot* a = &s;
    replace_obj_ptr_ptr(&a, &t);
    if (!a || !a->p) return 0;
    t.p = nullptr;
    return *a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

int bad_replace_ptr_slot_ref_invalidates_alias(int& x) {
    int* p = &x;
    int* q = &x;
    int** pp = &p;
    replace_ptr_slot_ref(pp, &q);
    if (!pp) return 0;
    int*& r = *pp;
    r = nullptr;
    return *q;  // expected-warning {{[null] dereference of pointer 'q' that may be null on at least one path}}
}

int bad_escaped_obj_ptr_replaced_by_opaque_call(int& x) {
    AliasSlot s{&x};
    AliasSlot t{&x};
    AliasSlot* a = &s;
    save_alias_slot_ptr_slot(&a);
    take_alias_slot_obj(&t);
    clear_saved();
    if (!a || !a->p) return 0;
    t.p = nullptr;
    return *a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

int* g_agg_default_init_ptr = nullptr;
inline int clear_agg_default_init_global() {
    g_agg_default_init_ptr = nullptr;
    return 0;
}
inline int clear_saved_for_default_init() {
    clear_saved();
    return 0;
}

struct AggDefaultInitCallGlobal {
    int n = clear_agg_default_init_global();
};
struct AggDefaultInitAssignGlobal {
    int n = (g_agg_default_init_ptr = nullptr, 0);
};
struct AggDefaultInitCallEscaped {
    int n = clear_saved_for_default_init();
};
struct AggDefaultInitOuter {
    AggDefaultInitCallGlobal in{};
};
struct AggDefaultInitPureLocal {
    int x = 1;
    int* p = &x;
};

int bad_agg_default_init_call_invalidates_global() {
    if (!g_agg_default_init_ptr) return 0;
    AggDefaultInitCallGlobal s{};
    return *g_agg_default_init_ptr;  // expected-warning {{[null] dereference of pointer 'g_agg_default_init_ptr' that may be null on at least one path}}
}

int bad_agg_default_init_assign_invalidates_global() {
    if (!g_agg_default_init_ptr) return 0;
    AggDefaultInitAssignGlobal s{};
    return *g_agg_default_init_ptr;  // expected-warning {{[null] definite null pointer dereference of 'g_agg_default_init_ptr'}}
}

int bad_agg_default_init_call_invalidates_escaped(int& x) {
    int* p = &x;
    save_ptr(&p);
    if (!p) return 0;
    AggDefaultInitCallEscaped s{};
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_agg_nested_default_init_invalidates_global() {
    if (!g_agg_default_init_ptr) return 0;
    AggDefaultInitOuter o{};
    return *g_agg_default_init_ptr;  // expected-warning {{[null] dereference of pointer 'g_agg_default_init_ptr' that may be null on at least one path}}
}

struct OkAggDefaultInitPreservesThis {
    int* p;
    int read(int& x) {
        int* q = &x;
        if (!p) return 0;
        AggDefaultInitPureLocal b{};
        (void)b;
        return *p + *q;
    }
};

// -----------------------------------------------------------------------------
// 36. Conditional/unknown ref init-captures & call-site default arg traversal
// -----------------------------------------------------------------------------

template <typename Fn>
inline void register_init_cap_cb(Fn&& fn) { (void)fn; }

int bad_lambda_cond_ref_init_capture_stored(bool c, int& x) {
    int* p = &x;
    int* q = &x;
    auto clear = [&r = (c ? p : q)] { r = nullptr; };
    clear();
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_lambda_cond_ref_init_capture_iife(bool c, int& x) {
    int* p = &x;
    int* q = &x;
    [&r = (c ? p : q)] { r = nullptr; }();
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_lambda_cond_ref_init_capture_escaped(bool c, int& x) {
    int* p = &x;
    int* q = &x;
    register_init_cap_cb([&r = (c ? p : q)] { r = nullptr; });
    if (!p) return 0;
    clear_saved();
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_lambda_cond_record_ref_init_capture(bool c, int& x) {
    AliasSlot s{&x};
    AliasSlot t{&x};
    auto clear = [&r = (c ? s : t)] { r.p = nullptr; };
    clear();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_lambda_cond_ptr_init_capture(bool c, int& x) {
    AliasSlot s{&x};
    AliasSlot t{&x};
    auto clear = [ptr = (c ? &s : &t)] { ptr->p = nullptr; };
    clear();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_lambda_unknown_ref_init_capture(bool c, int& x, int** pp) {
    int* p = &x;
    if (!pp) return 0;
    [&r = (c ? p : *pp)] { r = nullptr; }();
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_lambda_unknown_only_ref_init_capture(int& x, int** pp) {
    int* p = &x;
    save_ptr(&p);
    if (!pp || !p) return 0;
    [&r = *pp] { r = nullptr; }();
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int ok_lambda_const_record_ref_init_capture(bool c, int& x) {
    AliasSlot s{&x};
    AliasSlot t{&x};
    const AliasSlot& cs = s;
    const AliasSlot& ct = t;
    auto read = [&r = (c ? cs : ct)] { return r.p ? *r.p : 0; };
    (void)read();
    return *s.p;
}

extern int* g_default_arg_ptr;
void consume_default_arg_deref(int x = *g_default_arg_ptr);
void consume_default_arg_pair(int a = (g_default_arg_ptr = nullptr, 0),
                              int b = *g_default_arg_ptr);
void consume_default_arg_guarded(int x = g_default_arg_ptr ? *g_default_arg_ptr : 0);

struct DefaultArgCtorDeref {
    DefaultArgCtorDeref(int x = *g_default_arg_ptr) { (void)x; }
};

void bad_default_arg_deref_unchecked() {
    consume_default_arg_deref();  // expected-warning {{[null] dereference of unchecked pointer 'g_default_arg_ptr'}}
}

void ok_default_arg_deref_guarded() {
    if (g_default_arg_ptr) consume_default_arg_deref();
}

void bad_default_arg_ctor_deref_unchecked() {
    DefaultArgCtorDeref w;  // expected-warning {{[null] dereference of unchecked pointer 'g_default_arg_ptr'}}
    (void)w;
}

void bad_default_arg_side_effect_then_deref_global() {
    if (!g_default_arg_ptr) return;
    consume_default_arg_pair();  // expected-warning {{[null] definite null pointer dereference of 'g_default_arg_ptr'}}
}

void ok_default_arg_self_guarded() {
    consume_default_arg_guarded();
}

void ok_default_arg_temp_ctor_guarded(bool c) {
    if (!g_default_arg_ptr) return;
    if (c) (void)DefaultArgCtorDeref();
}

// -----------------------------------------------------------------------------
// 37. Const smart-ptr/wrapper refs & pure smart-ptr observers
// -----------------------------------------------------------------------------

struct MutablePtrHolder {
    mutable int* p;
    int value = 0;
    void const_method() const { p = nullptr; }
};

inline void clear_const_unique_ref(const std::unique_ptr<AliasSlot>& s) {
    if (s) s.get()->p = nullptr;
}
inline void clear_const_shared_ref(const std::shared_ptr<AliasSlot>& s) {
    if (s) s.get()->p = nullptr;
}
inline void clear_const_raw_ptr_ref(AliasSlot* const& s) {
    if (s) s->p = nullptr;
}
inline void clear_non_null_val(safecpp::non_null<AliasSlot*> s) {
    s->p = nullptr;
}
inline void clear_const_non_null_ref(const safecpp::non_null<AliasSlot*>& s) {
    s->p = nullptr;
}
inline void clear_const_unique_ptr_to_ptr_ref(const std::unique_ptr<int*>& pp) {
    if (pp) *pp = nullptr;
}
inline void read_const_unique_const_pointee(const std::unique_ptr<const AliasSlot>& s) {
    (void)s;
}
inline void clear_const_unique_arrow_slot(const std::unique_ptr<SmartArrowSlot>& s) {
    if (s) s->p = nullptr;
}

int bad_const_unique_ref_mutates_pointee(std::unique_ptr<AliasSlot>& s) {
    if (!s || !s.get()->p) return 0;
    clear_const_unique_ref(s);
    return *s.get()->p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_const_shared_ref_mutates_pointee(std::shared_ptr<AliasSlot>& s) {
    if (!s || !s.get()->p) return 0;
    clear_const_shared_ref(s);
    return *s.get()->p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_const_raw_ptr_ref_mutates_pointee(AliasSlot* s) {
    if (!s || !s->p) return 0;
    clear_const_raw_ptr_ref(s);
    return *s->p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_non_null_val_arg_mutates_pointee(AliasSlot& obj) {
    if (!obj.p) return 0;
    auto s = safecpp::non_null<AliasSlot*>::from_ref(obj);
    if (!s->p) return 0;
    clear_non_null_val(s);
    return *s->p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_const_non_null_ref_mutates_pointee(AliasSlot& obj) {
    if (!obj.p) return 0;
    auto s = safecpp::non_null<AliasSlot*>::from_ref(obj);
    if (!s->p) return 0;
    clear_const_non_null_ref(s);
    return *s->p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_const_unique_ptr_to_ptr_ref_mutates_pointee(std::unique_ptr<int*>& pp) {
    if (!pp || !*pp) return 0;
    clear_const_unique_ptr_to_ptr_ref(pp);
    return **pp;  // expected-warning {{[null] dereference of nullable pointer '*pp' (from '*pp') without null check}}
}

int ok_const_unique_ref_to_const_pointee_preserves_nonmutable(
    const std::unique_ptr<const AliasSlot>& s) {
    if (!s || !s->p) return 0;
    read_const_unique_const_pointee(s);
    return *s->p;
}

int ok_const_unique_ref_preserves_outer_nonnull(std::unique_ptr<SmartArrowSlot>& s) {
    if (!s) return 0;
    clear_const_unique_arrow_slot(s);
    return s->value;
}

int ok_unique_get_preserves_mutable_pointee_field(std::unique_ptr<MutablePtrHolder>& s) {
    if (!s || !s.get()->p) return 0;
    return *s.get()->p;
}

int ok_unique_arrow_preserves_mutable_pointee_field(std::unique_ptr<MutablePtrHolder>& s) {
    if (!s || !s->p) return 0;
    return *s->p;
}

int ok_shared_get_and_arrow_preserves_mutable_pointee_field(std::shared_ptr<MutablePtrHolder>& s) {
    if (!s || !s.get()->p) return 0;
    return *s->p;
}

int bad_unique_const_method_still_invalidates_mutable_field(std::unique_ptr<MutablePtrHolder>& s) {
    if (!s || !s->p) return 0;
    s->const_method();
    return *s->p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int ok_unique_eq_nullptr_preserves_pointee_field(std::unique_ptr<AliasSlot>& s) {
    if (s == nullptr || !s->p) return 0;
    if (s == nullptr) return 0;
    return *s->p;
}

// -----------------------------------------------------------------------------
// 38. Zero-initialized record arrays & polymorphic typeid(*p) exemption
// -----------------------------------------------------------------------------

struct ZeroInitArrElem {
    int* p SAFECPP_NONNULL;
};
struct ZeroInitArrOuter {
    ZeroInitArrElem arr[2];
};
struct OkZeroInitArrElem {
    int x = 1;
    int* p SAFECPP_NONNULL = &x;
};

ZeroInitArrElem g_zero_init_arr[1];  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL field 'p' in variable 'g_zero_init_arr'}}
ZeroInitArrElem g_zero_init_grid[2][2];  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL field 'p' in variable 'g_zero_init_grid'}}
ZeroInitArrOuter g_zero_init_outer;  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL field 'p' in variable 'g_zero_init_outer'}}
OkZeroInitArrElem ok_g_zero_init_arr[2];

void bad_static_record_array_zero_init() {
    static ZeroInitArrElem values[1];  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL field 'p' in variable 'values'}}
    (void)values;
}

void bad_local_record_array_value_init(int& x) {
    ZeroInitArrElem values[1]{};  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p'}}
    ZeroInitArrElem partial[2] = {ZeroInitArrElem{&x}};  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p'}}
    (void)values;
    (void)partial;
}

void bad_new_record_array_value_init() {
    ZeroInitArrElem* a = new ZeroInitArrElem[2]{};  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p'}}
    delete[] a;
}

void ok_local_record_array_with_default_init() {
    OkZeroInitArrElem values[2]{};
    (void)values;
}

struct PolyTypeidBase {
    virtual ~PolyTypeidBase() = default;
    int value = 0;
};
struct PolyTypeidHolder {
    PolyTypeidBase* base = nullptr;
};
extern PolyTypeidBase* clear_and_return_poly_base();

void ok_polymorphic_typeid_deref_unchecked(PolyTypeidBase* p) {
    try {
        (void)typeid(*p);
    } catch (const std::bad_typeid&) {
    }
}

void ok_polymorphic_typeid_deref_nullptr() {
    PolyTypeidBase* p = nullptr;
    try {
        (void)typeid(*p);
    } catch (const std::bad_typeid&) {
    }
}

void ok_non_polymorphic_typeid_unevaluated() {
    int* p = nullptr;
    (void)typeid(*p);
}

void bad_polymorphic_typeid_nested_double_deref(PolyTypeidBase** pp) {
    try {
        (void)typeid(**pp);  // expected-warning {{[null] dereference of unchecked pointer 'pp'}}
    } catch (const std::bad_typeid&) {
    }
}

void bad_polymorphic_typeid_nested_member_deref(PolyTypeidHolder* s) {
    try {
        (void)typeid(*s->base);  // expected-warning {{[null] member access of unchecked pointer 's'}}
    } catch (const std::bad_typeid&) {
    }
}

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wpotentially-evaluated-expression"
void bad_polymorphic_typeid_smart_ptr_deref(std::unique_ptr<PolyTypeidBase>& up) {
    try {
        (void)typeid(*up);  // expected-warning {{[null] smart pointer dereference of unchecked pointer 'up'}}
    } catch (const std::bad_typeid&) {
    }
}

int bad_polymorphic_typeid_side_effect_invalidates_global() {
    if (!g_default_arg_ptr) return 0;
    try {
        (void)typeid(*clear_and_return_poly_base());
    } catch (const std::bad_typeid&) {
    }
    return *g_default_arg_ptr;  // expected-warning {{[null] dereference of pointer 'g_default_arg_ptr' that may be null on at least one path}}
}
#pragma clang diagnostic pop

int bad_polymorphic_typeid_does_not_prove_nonnull(PolyTypeidBase* p) {
    try {
        (void)typeid(*p);
    } catch (const std::bad_typeid&) {
    }
    return p->value;  // expected-warning {{[null] member access of unchecked pointer 'p'}}
}

// -----------------------------------------------------------------------------
// 39. Subscript pointer/object writes & evaluated aggregate default member inits
// -----------------------------------------------------------------------------

int bad_subscript_zero_ptr_slot_assign_null(int& x) {
    int* p = &x;
    int** pp = &p;
    pp[0] = nullptr;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_subscript_commutative_zero_ptr_slot_assign_null(int& x) {
    int* p = &x;
    int** pp = &p;
    0 [pp] = nullptr;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_subscript_var_idx_ptr_slot_assign_null(int& x, int i) {
    int* p = &x;
    int** pp = &p;
    pp[i] = nullptr;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_subscript_var_idx_does_not_prove_slot_nonnull(int& x, int i) {
    int* p = &x;
    int** pp = &p;
    pp[i] = &x;
    return **pp;  // expected-warning {{[null] dereference of unchecked pointer '*pp'}}
}

int bad_subscript_obj_member_assign_null(int& x) {
    AliasSlot s{&x};
    AliasSlot* sp = &s;
    sp[0].p = nullptr;
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_subscript_whole_obj_assign(int& x) {
    AliasSlot s{&x};
    AliasSlot* sp = &s;
    sp[0] = AliasSlot{nullptr};
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_subscript_ref_binding_assign_null(int& x) {
    int* p = &x;
    int** pp = &p;
    int*& r = pp[0];
    r = nullptr;
    return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

int bad_subscript_unique_array_ptr_slot(int& x, std::unique_ptr<int*[]>& up) {
    int* p = &x;
    save_ptr(&p);
    if (!up || !p) return 0;
    up[0] = nullptr;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

struct AggDefaultInitDeref {
    int n = *g_default_arg_ptr;
};
struct AggDefaultInitNestedDeref {
    AggDefaultInitDeref inner{};
};

int bad_agg_default_init_deref_unchecked() {
    AggDefaultInitDeref s{};  // expected-warning {{[null] dereference of unchecked pointer 'g_default_arg_ptr'}}
    return s.n;
}

int ok_agg_default_init_deref_guarded() {
    if (!g_default_arg_ptr) return 0;
    AggDefaultInitDeref s{};
    return s.n;
}

int bad_agg_nested_default_init_deref_unchecked() {
    AggDefaultInitNestedDeref o{};  // expected-warning {{[null] dereference of unchecked pointer 'g_default_arg_ptr'}}
    return o.inner.n;
}

int bad_agg_default_init_two_sites_both_diagnose() {
    AggDefaultInitDeref s1{};  // expected-warning {{[null] dereference of unchecked pointer 'g_default_arg_ptr'}}
    AggDefaultInitDeref s2{};  // expected-warning {{[null] dereference of unchecked pointer 'g_default_arg_ptr'}}
    return s1.n + s2.n;
}

// -----------------------------------------------------------------------------
// 40. Indirect-write alias peers & non-null contract checks through aliases
// -----------------------------------------------------------------------------

int bad_indirect_write_invalidates_obj_alias_peer(int& x) {
    AliasSlot s{&x};
    AliasSlot* a = &s;
    int** pp = &s.p;
    if (!a->p) return 0;
    *pp = nullptr;
    return *a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

int bad_indirect_subscript_write_invalidates_obj_alias_peer(int& x) {
    AliasSlot s{&x};
    AliasSlot* a = &s;
    int** pp = &s.p;
    if (!a->p) return 0;
    pp[0] = nullptr;
    return *a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

void bad_unknown_pp_write_invalidates_obj_ptr_param_field(AliasSlot* a, int** pp) {
    if (!a || !a->p || !pp) return;
    *pp = nullptr;
    (void)*a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

extern int** pick_int_pp(int** pp);

int bad_escaped_indirect_write_invalidates_obj_alias_peer(int& x) {
    AliasSlot s{&x};
    AliasSlot* a = &s;
    int** pp = pick_int_pp(&s.p);
    if (!pp || !a->p) return 0;
    *pp = nullptr;
    return *a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

int ok_unknown_pp_write_preserves_unrelated_local(int& x, int** pp) {
    int* q = &x;
    AliasSlot local{&x};
    if (!pp) return 0;
    *pp = nullptr;
    return *q + *local.p;
}

extern int g_nn_alias_val;
int* g_nn_alias_ptr SAFECPP_NONNULL = &g_nn_alias_val;

struct NonNullAliasField {
    int* p SAFECPP_NONNULL;
};

void bad_nonnull_global_assigned_null_via_ref_alias() {
    int*& alias = g_nn_alias_ptr;
    alias = nullptr;  // expected-warning {{[null] definite null pointer assignment to SAFECPP_NONNULL variable 'g_nn_alias_ptr'}}
}

void bad_nonnull_field_assigned_null_via_ref_alias(int& x) {
    NonNullAliasField s{&x};
    int*& alias = s.p;
    alias = nullptr;  // expected-warning {{[null] definite null pointer assignment to SAFECPP_NONNULL field 'p'}}
}

void bad_nonnull_assigned_null_via_cond_ref_alias(bool c, int*& other) {
    int*& alias = c ? g_nn_alias_ptr : other;
    alias = nullptr;  // expected-warning {{[null] definite null pointer assignment to SAFECPP_NONNULL variable 'g_nn_alias_ptr'}}
}

void bad_nonnull_assigned_null_via_cond_lvalue(bool c, int*& other) {
    (c ? g_nn_alias_ptr : other) = nullptr;  // expected-warning {{[null] definite null pointer assignment to SAFECPP_NONNULL variable 'g_nn_alias_ptr'}}
}

void bad_nonnull_assigned_null_via_ptr_to_ptr() {
    int** pp = &g_nn_alias_ptr;
    *pp = nullptr;  // expected-warning {{[null] definite null pointer assignment to SAFECPP_NONNULL variable 'g_nn_alias_ptr'}}
    pp[0] = nullptr;  // expected-warning {{[null] definite null pointer assignment to SAFECPP_NONNULL variable 'g_nn_alias_ptr'}}
}

void ok_nonnull_assigned_nonnull_via_ref_alias(int& x) {
    int*& alias = g_nn_alias_ptr;
    alias = &x;
}

// -----------------------------------------------------------------------------
// 41. Mutable pointee fields of const global pointers
// -----------------------------------------------------------------------------

struct ConstGlobalPtrSlot {
    int* p = nullptr;
    mutable int* mp = nullptr;
    int v = 0;
};
struct ConstGlobalPtrHolder {
    ConstGlobalPtrSlot* s = nullptr;
};

extern ConstGlobalPtrSlot* const g_const_ptr_mut_pointee;
extern const std::unique_ptr<ConstGlobalPtrSlot> g_const_unique_mut_pointee;
extern const ConstGlobalPtrHolder g_const_holder_nested_ptr;
extern const ConstGlobalPtrSlot* const g_const_ptr_const_pointee;
extern void clear_const_global_pointee();

int bad_const_global_ptr_pointee_invalidated_by_call() {
    if (!g_const_ptr_mut_pointee || !g_const_ptr_mut_pointee->p) return 0;
    clear_const_global_pointee();
    return *g_const_ptr_mut_pointee->p;  // expected-warning {{[null] dereference of pointer 'g_const_ptr_mut_pointee.p' that may be null on at least one path}}
}

int bad_const_global_unique_ptr_pointee_invalidated_by_call() {
    if (!g_const_unique_mut_pointee || !g_const_unique_mut_pointee->p) return 0;
    clear_const_global_pointee();
    return *g_const_unique_mut_pointee->p;  // expected-warning {{[null] dereference of pointer 'g_const_unique_mut_pointee.p' that may be null on at least one path}}
}

int bad_const_global_holder_nested_ptr_pointee_invalidated_by_call() {
    if (!g_const_holder_nested_ptr.s || !g_const_holder_nested_ptr.s->p) return 0;
    clear_const_global_pointee();
    return *g_const_holder_nested_ptr.s->p;  // expected-warning {{[null] dereference of pointer 'g_const_holder_nested_ptr.s.p' that may be null on at least one path}}
}

int bad_const_global_ptr_aliased_write() {
    if (!g_const_ptr_mut_pointee || !g_const_ptr_mut_pointee->p) return 0;
    ConstGlobalPtrSlot* a = g_const_ptr_mut_pointee;
    a->p = nullptr;
    return *g_const_ptr_mut_pointee->p;  // expected-warning {{[null] dereference of pointer 'g_const_ptr_mut_pointee.p' that may be null on at least one path}}
}

int bad_const_global_ptr_param_aliased_write(ConstGlobalPtrSlot* a) {
    if (!g_const_ptr_mut_pointee || !g_const_ptr_mut_pointee->p || !a) return 0;
    a->p = nullptr;
    return *g_const_ptr_mut_pointee->p;  // expected-warning {{[null] dereference of pointer 'g_const_ptr_mut_pointee.p' that may be null on at least one path}}
}

int ok_const_global_ptr_itself_preserved_by_call() {
    if (!g_const_ptr_mut_pointee) return 0;
    clear_const_global_pointee();
    return g_const_ptr_mut_pointee->v;
}

int ok_const_global_ptr_to_const_pointee_preserves_nonmutable() {
    if (!g_const_ptr_const_pointee || !g_const_ptr_const_pointee->p) return 0;
    clear_const_global_pointee();
    return *g_const_ptr_const_pointee->p;
}

int bad_const_global_ptr_to_const_pointee_invalidates_mutable() {
    if (!g_const_ptr_const_pointee || !g_const_ptr_const_pointee->mp) return 0;
    clear_const_global_pointee();
    return *g_const_ptr_const_pointee->mp;  // expected-warning {{[null] dereference of pointer 'g_const_ptr_const_pointee.mp' that may be null on at least one path}}
}

// -----------------------------------------------------------------------------
// 42. Standard non-allocating placement new buffer proof propagation
// -----------------------------------------------------------------------------

extern void* g_placement_buf;

struct CustomNoexceptPlacementTag {};
void* operator new(decltype(sizeof(0)), CustomNoexceptPlacementTag) noexcept;

int ok_standard_placement_new_array_storage() {
    alignas(int) unsigned char storage[sizeof(int)];
    int* p = new (storage) int(7);
    return *p;
}

int ok_standard_placement_new_guarded_buf(void* buf) {
    if (!buf) return 0;
    int* p = new (buf) int(7);
    return *p;
}

int ok_standard_placement_new_guarded_global_buf() {
    if (!g_placement_buf) return 0;
    int* p = new (g_placement_buf) int(7);
    return *p;
}

int ok_standard_placement_array_new_storage() {
    alignas(int) unsigned char storage[sizeof(int) * 2];
    int* p = new (storage) int[2]{1, 2};
    return *p;
}

int bad_standard_placement_new_unchecked_buf(void* buf) {
    int* p = new (buf) int(7);
    return *p;  // expected-warning {{[null] dereference of unchecked pointer 'p'}}
}

int bad_standard_placement_new_nullptr() {
    int* p = new (nullptr) int(7);
    return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

int bad_nothrow_new_still_nullable() {
    int* p = new (std::nothrow) int(7);
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_custom_noexcept_placement_new_still_nullable() {
    int* p = new (CustomNoexceptPlacementTag{}) int(7);
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_std_placement_new_overwrites_ptr_slot(int& x) {
    int* p_slot = &x;
    new (&p_slot) int*(nullptr);
    return *p_slot;  // expected-warning {{[null] dereference of pointer 'p_slot' that may be null on at least one path}}
}

int bad_std_placement_new_overwrites_record(int& x) {
    AliasSlot s{&x};
    new (&s) AliasSlot{nullptr};
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_std_placement_new_overwrites_aliased_void_buf(int& x) {
    int* p_slot = &x;
    void* buf = &p_slot;
    if (!p_slot) return 0;
    new (buf) int*(nullptr);
    return *p_slot;  // expected-warning {{[null] dereference of pointer 'p_slot' that may be null on at least one path}}
}

// -----------------------------------------------------------------------------
// 43. Smart-pointer reset/swap alias updates & static member arrow access
// -----------------------------------------------------------------------------

struct NoDeleteAlias {
    template <typename T>
    void operator()(T*) const noexcept {}
};

int bad_unique_reset_updates_obj_alias(int& x) {
    AliasSlot s{&x};
    AliasSlot t{&x};
    std::unique_ptr<AliasSlot, NoDeleteAlias> a(&s);
    a.reset(&t);
    if (!a || !a->p) return 0;
    t.p = nullptr;
    return *a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

int bad_shared_reset_updates_obj_alias(int& x) {
    AliasSlot s{&x};
    AliasSlot t{&x};
    std::shared_ptr<AliasSlot> a(&s, NoDeleteAlias{});
    a.reset(&t, NoDeleteAlias{});
    if (!a || !a->p) return 0;
    t.p = nullptr;
    return *a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

int bad_unique_reset_ptr_slot_alias(int& x) {
    int* p = &x;
    int* q = &x;
    std::unique_ptr<int*, NoDeleteAlias> a(&p);
    a.reset(&q);
    if (!a || !*a) return 0;
    q = nullptr;
    return **a;  // expected-warning {{[null] dereference of nullable pointer '*a' (from '*a') without null check}}
}

int bad_unique_swap_updates_obj_alias(int& x) {
    AliasSlot s{&x};
    AliasSlot t{&x};
    std::unique_ptr<AliasSlot, NoDeleteAlias> a(&s);
    std::unique_ptr<AliasSlot, NoDeleteAlias> b(&t);
    a.swap(b);
    if (!a || !a->p) return 0;
    t.p = nullptr;
    return *a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

int bad_cond_unique_reset_updates_obj_alias(bool c, int& x) {
    AliasSlot s{&x};
    AliasSlot t{&x};
    std::unique_ptr<AliasSlot, NoDeleteAlias> a(&s);
    std::unique_ptr<AliasSlot, NoDeleteAlias> b(&s);
    (c ? a : b).reset(&t);
    if (!a || !a->p) return 0;
    t.p = nullptr;
    return *a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

struct StaticMemberAccess {
    enum { K = 7 };
    static int s_val;
    static int read() { return 1; }
};
struct StaticMemberOuter {
    StaticMemberAccess* s = nullptr;
};
extern StaticMemberAccess* clear_and_get_static_owner();

int ok_arrow_static_method_unchecked_and_null(StaticMemberAccess* p) {
    StaticMemberAccess* q = nullptr;
    return p->read() + q->read();
}

int ok_arrow_static_data_member_unchecked_and_null(StaticMemberAccess* p) {
    StaticMemberAccess* q = nullptr;
    return p->s_val + q->s_val;
}

int ok_arrow_enum_constant_null() {
    StaticMemberAccess* q = nullptr;
    return q->K;
}

int bad_arrow_static_method_nested_unchecked_base(StaticMemberOuter* o) {
    return o->s->read();  // expected-warning {{[null] member access of unchecked pointer 'o'}}
}

int bad_arrow_static_method_base_side_effect() {
    if (!g_default_arg_ptr) return 0;
    (void)clear_and_get_static_owner()->read();
    return *g_default_arg_ptr;  // expected-warning {{[null] dereference of pointer 'g_default_arg_ptr' that may be null on at least one path}}
}

extern void save_unique_alias_slot(std::unique_ptr<AliasSlot, NoDeleteAlias>* slot);
extern void save_obj_for_deleter(AliasSlot* u);

int bad_escaped_unique_reset_updates_obj_alias(int& x) {
    AliasSlot s{&x};
    AliasSlot t{&x};
    AliasSlot u{&x};
    std::unique_ptr<AliasSlot, NoDeleteAlias> a(&s);
    save_unique_alias_slot(&a);
    save_obj_for_deleter(&u);
    a.reset(&t);
    if (!a || !a->p) return 0;
    u.p = nullptr;
    return *a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

int bad_escaped_unique_swap_updates_obj_alias(int& x) {
    AliasSlot s{&x};
    AliasSlot t{&x};
    AliasSlot u{&x};
    std::unique_ptr<AliasSlot, NoDeleteAlias> a(&s);
    std::unique_ptr<AliasSlot, NoDeleteAlias> b(&t);
    save_unique_alias_slot(&a);
    save_obj_for_deleter(&u);
    a.swap(b);
    if (!a || !a->p) return 0;
    u.p = nullptr;
    return *a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

// -----------------------------------------------------------------------------
// 44. Aggregate init pre-side-effect snapshots & member-pointer null checks
// -----------------------------------------------------------------------------

struct AggEvalOrder {
    int* p;
    int n;
};
struct AggEvalOrderNN {
    int* p SAFECPP_NONNULL;
    int n;
};
struct AggEvalOrderOuter {
    AggEvalOrder inner;
    int k;
};

int bad_agg_init_later_side_effect(int& x) {
    int* p = nullptr;
    AggEvalOrder s{p, (p = &x, 0)};
    return *s.p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}

int ok_agg_init_later_side_effect_reverse(int& x) {
    int* p = &x;
    AggEvalOrder s{p, (p = nullptr, 0)};
    return *s.p;
}

void bad_agg_init_later_side_effect_nonnull(int& x) {
    int* p = nullptr;
    AggEvalOrderNN s{p, (p = &x, 0)};  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p'}}
    (void)s;
}

int bad_agg_assign_later_side_effect(int& x) {
    int* p = nullptr;
    AggEvalOrder s{&x, 0};
    s = {p, (p = &x, 0)};
    return *s.p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}

int bad_agg_nested_init_later_side_effect(int& x) {
    int* p = nullptr;
    AggEvalOrderOuter o{{p, 0}, (p = &x, 0)};
    return *o.inner.p;  // expected-warning {{[null] definite null pointer dereference of 'o.inner.p'}}
}

int bad_agg_init_cond_branch_side_effect(int& x, int* p, bool c) {
    if (!c) p = nullptr;
    AggEvalOrder s{p, p ? (p = &x, 0) : 1};
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

#if __cplusplus >= 202002L
int bad_agg_paren_init_later_side_effect(int& x) {
    int* p = nullptr;
    AggEvalOrder s(p, (p = &x, 0));
    return *s.p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}
#endif

struct MemberPtrBase {
    int n = 1;
    int get() const { return n; }
};
struct MemberPtrDerived : MemberPtrBase {
    int d = 2;
};
extern void reset_member_ptr_ref(int MemberPtrBase::*& pm);

int bad_member_ptr_dot_null() {
    MemberPtrBase s{1};
    int MemberPtrBase::*pm = nullptr;
    return s.*pm;  // expected-warning {{[null] definite null pointer member pointer dereference of 'pm'}}
}

int bad_member_ptr_dot_value_init_null() {
    MemberPtrBase s{1};
    int MemberPtrBase::*pm{};
    return s.*pm;  // expected-warning {{[null] definite null pointer member pointer dereference of 'pm'}}
}

int bad_member_ptr_dot_unchecked(int MemberPtrBase::*pm) {
    MemberPtrBase s{1};
    return s.*pm;  // expected-warning {{[null] member pointer dereference of unchecked pointer 'pm'}}
}

int bad_member_ptr_arrow_null_rhs(MemberPtrBase* sp) {
    if (!sp) return 0;
    int MemberPtrBase::*pm = nullptr;
    return sp->*pm;  // expected-warning {{[null] definite null pointer member pointer dereference of 'pm'}}
}

int bad_member_ptr_call_null() {
    MemberPtrBase s{1};
    int (MemberPtrBase::*pmf)() const = nullptr;
    return (s.*pmf)();  // expected-warning {{[null] definite null pointer member pointer dereference of 'pmf'}}
}

int bad_member_ptr_arrow_call_null_rhs(MemberPtrBase* sp) {
    if (!sp) return 0;
    int (MemberPtrBase::*pmf)() const = nullptr;
    return (sp->*pmf)();  // expected-warning {{[null] definite null pointer member pointer dereference of 'pmf'}}
}

int ok_member_ptr_guarded_and_addr_of(MemberPtrBase* sp,
                                      MemberPtrDerived& d,
                                      int MemberPtrBase::*pm,
                                      int (MemberPtrBase::*pmf)() const) {
    int MemberPtrBase::*pn = &MemberPtrBase::n;
    int MemberPtrDerived::*pd = &MemberPtrBase::n;
    int (MemberPtrBase::*pg)() const = &MemberPtrBase::get;
    int sum = d.*pn + d.*pd + (d.*pg)();
    if (pm) sum += d.*pm;
    if (sp && pm) sum += sp->*pm;
    if (sp && pmf) sum += (sp->*pmf)();
    return sum;
}

int bad_member_ptr_invalidated_by_ref_call() {
    MemberPtrBase s{1};
    int MemberPtrBase::*pm = &MemberPtrBase::n;
    reset_member_ptr_ref(pm);
    return s.*pm;  // expected-warning {{[null] member pointer dereference of pointer 'pm' that may be null on at least one path}}
}

int bad_member_ptr_invalidated_by_ptr_slot() {
    MemberPtrBase s{1};
    int MemberPtrBase::*pm = &MemberPtrBase::n;
    int MemberPtrBase::**ppm = &pm;
    *ppm = nullptr;
    return s.*pm;  // expected-warning {{[null] member pointer dereference of pointer 'pm' that may be null on at least one path}}
}

// -----------------------------------------------------------------------------
// 45. Member-pointer writes & indirect-callee / non-null-arg snapshots
// -----------------------------------------------------------------------------

struct PmSlot {
    int* p;
};
struct PmSlotNN {
    int* p SAFECPP_NONNULL;
};
struct PmUniqueSlot {
    std::unique_ptr<int> up;
};
struct PmOuter {
    PmSlot inner;
    PmSlot* ptr;
};
extern void mutate_pm_ptr_ref(int*& r);

int bad_ptrmem_dot_write_invalidates_field(int& x) {
    PmSlot s{&x};
    int* PmSlot::*pm = &PmSlot::p;
    s.*pm = nullptr;
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_ptrmem_arrow_write_invalidates_field(PmSlot* sp) {
    if (!sp || !sp->p) return 0;
    int* PmSlot::*pm = &PmSlot::p;
    sp->*pm = nullptr;
    return *sp->p;  // expected-warning {{[null] dereference of pointer 'sp.p' that may be null on at least one path}}
}

int bad_ptrmem_dot_write_invalidates_alias(int& x) {
    PmSlot s{&x};
    PmSlot* a = &s;
    if (!a->p) return 0;
    int* PmSlot::*pm = &PmSlot::p;
    s.*pm = nullptr;
    return *a->p;  // expected-warning {{[null] dereference of pointer 'a.p' that may be null on at least one path}}
}

void bad_ptrmem_exact_addr_write_nonnull(PmSlotNN& s) {
    s.*(&PmSlotNN::p) = nullptr;  // expected-warning {{[null] definite null pointer assignment to SAFECPP_NONNULL field 'p'}}
}

int bad_ptrmem_nested_dot_write(int& x) {
    PmOuter o{PmSlot{&x}, nullptr};
    PmSlot PmOuter::*pm = &PmOuter::inner;
    (o.*pm).p = nullptr;
    return *o.inner.p;  // expected-warning {{[null] dereference of pointer 'o.inner.p' that may be null on at least one path}}
}

int bad_ptrmem_nested_arrow_write(int& x) {
    PmSlot s{&x};
    PmOuter o{PmSlot{&x}, &s};
    PmSlot* PmOuter::*pm = &PmOuter::ptr;
    (o.*pm)->p = nullptr;  // expected-warning {{[null] member access of unchecked pointer pointer expression}}
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_ptrmem_unique_ptr_assign() {
    PmUniqueSlot s{std::make_unique<int>(1)};
    std::unique_ptr<int> PmUniqueSlot::*pm = &PmUniqueSlot::up;
    s.*pm = nullptr;
    return *s.up;  // expected-warning {{[null] smart pointer dereference of pointer 's.up' that may be null on at least one path}}
}

int bad_ptrmem_record_assign(int& x) {
    PmOuter o{PmSlot{&x}, nullptr};
    PmSlot PmOuter::*pm = &PmOuter::inner;
    o.*pm = PmSlot{nullptr};
    return *o.inner.p;  // expected-warning {{[null] dereference of pointer 'o.inner.p' that may be null on at least one path}}
}

int bad_ptrmem_smart_ptr_reset() {
    PmUniqueSlot s{std::make_unique<int>(1)};
    std::unique_ptr<int> PmUniqueSlot::*pm = &PmUniqueSlot::up;
    (s.*pm).reset();
    return *s.up;  // expected-warning {{[null] smart pointer dereference of pointer 's.up' that may be null on at least one path}}
}

int bad_ptrmem_ref_param_escape(int& x) {
    PmSlot s{&x};
    int* PmSlot::*pm = &PmSlot::p;
    mutate_pm_ptr_ref(s.*pm);
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_ptrmem_addr_of_ptr_slot(int& x) {
    PmSlot s{&x};
    int* PmSlot::*pm = &PmSlot::p;
    int** pp = &(s.*pm);
    *pp = nullptr;
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_ptrmem_ref_binding(int& x) {
    PmSlot s{&x};
    int* PmSlot::*pm = &PmSlot::p;
    int*& r = s.*pm;
    r = nullptr;
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

void valid_indirect_callee(int) {}

struct IndirectCalleeHolder {
    void (*fp)(int);
    void call(int) {}
};

extern void takes_nonnull_then_int(int* p SAFECPP_NONNULL, int n);
extern void takes_int_then_nonnull(int n, int* p SAFECPP_NONNULL);

void bad_indirect_callee_null_mutated_by_arg() {
    void (*fp)(int) = nullptr;
    fp((fp = &valid_indirect_callee, 0));  // expected-warning {{[null] definite null pointer function pointer call of 'fp'}}
}

void bad_indirect_callee_nonnull_then_mutated_by_arg() {
    void (*fp)(int) = &valid_indirect_callee;
    fp((fp = nullptr, 0));
    fp(0);  // expected-warning {{[null] definite null pointer function pointer call of 'fp'}}
}

void bad_indirect_callee_struct_field_mutated_by_arg() {
    IndirectCalleeHolder h{nullptr};
    h.fp((h.fp = &valid_indirect_callee, 0));  // expected-warning {{[null] definite null pointer function pointer call of 'h.fp'}}
}

void bad_indirect_callee_deref_slot_mutated_by_arg() {
    void (*fp)(int) = nullptr;
    void (**pp)(int) = &fp;
    (*pp)((*pp = &valid_indirect_callee, 0));  // expected-warning {{[null] function pointer call of unchecked pointer '*pp'}}
}

void bad_member_call_receiver_mutated_by_arg(IndirectCalleeHolder& obj) {
    IndirectCalleeHolder* sp = nullptr;
    sp->call((sp = &obj, 0));  // expected-warning {{[null] definite null pointer member access of 'sp'}}
}

void bad_member_ptr_callee_mutated_by_arg(IndirectCalleeHolder& obj) {
    IndirectCalleeHolder* sp = nullptr;
    void (IndirectCalleeHolder::*pm)(int) = nullptr;
    (sp->*pm)((sp = &obj, pm = &IndirectCalleeHolder::call, 0));  // expected-warning {{[null] definite null pointer pointer-to-member dereference of 'sp'}} expected-warning {{[null] definite null pointer member pointer dereference of 'pm'}}
}

void bad_nonnull_arg_mutated_by_later_arg(int& x) {
    int* p = nullptr;
    takes_nonnull_then_int(p, (p = &x, 0));  // expected-warning {{unsequenced modification and access to 'p'}} expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'takes_nonnull_then_int'}}
}

void ok_nonnull_arg_initialized_by_earlier_arg(int& x) {
    int* p = nullptr;
    takes_int_then_nonnull((p = &x, 0), p);  // expected-warning {{unsequenced modification and access to 'p'}}
}

// -----------------------------------------------------------------------------
// 46. Receiver alias snapshots, ctor non-null arg snapshots, inherited ctor NN
// -----------------------------------------------------------------------------

struct RecvSnapSlot {
    int* p;
    void clear(int) { p = nullptr; }
    void operator()(int) { p = nullptr; }
};
struct RecvSnapNoDelete {
    void operator()(RecvSnapSlot*) const {}
};

int bad_recv_alias_reassigned_in_arg(int& x) {
    RecvSnapSlot s{&x}, t{&x};
    RecvSnapSlot* a = &s;
    a->clear((a = &t, 0));
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int ok_recv_alias_reassigned_in_arg_other(int& x) {
    RecvSnapSlot s{&x}, t{&x};
    RecvSnapSlot* a = &s;
    a->clear((a = &t, 0));
    return *t.p;
}

int bad_recv_deref_reassigned_in_arg(int& x) {
    RecvSnapSlot s{&x}, t{&x};
    RecvSnapSlot* a = &s;
    (*a).clear((a = &t, 0));
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_recv_ptrmem_reassigned_in_arg(int& x) {
    RecvSnapSlot s{&x}, t{&x};
    RecvSnapSlot* a = &s;
    void (RecvSnapSlot::*pm)(int) = &RecvSnapSlot::clear;
    (a->*pm)((a = &t, 0));
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_recv_operator_call_reassigned_in_arg(int& x) {
    RecvSnapSlot s{&x}, t{&x};
    RecvSnapSlot* a = &s;
    (*a)((a = &t, 0));
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_recv_smart_ptr_reset_in_arg(int& x) {
    RecvSnapSlot s{&x}, t{&x};
    std::unique_ptr<RecvSnapSlot, RecvSnapNoDelete> sp(&s);
    if (!sp || !s.p) return 0;
    sp->clear((sp.reset(&t), 0));
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int ok_recv_smart_ptr_reset_in_arg_other(int& x) {
    RecvSnapSlot s{&x}, t{&x};
    std::unique_ptr<RecvSnapSlot, RecvSnapNoDelete> sp(&s);
    if (!sp || !t.p) return 0;
    sp->clear((sp.reset(&t), 0));
    return *t.p;
}

struct CtorSnapNN {
    CtorSnapNN(int* p SAFECPP_NONNULL, int) { *p = 1; }
};

void bad_ctor_list_init_nonnull_mutated_by_later_arg(int& x) {
    int* p = nullptr;
    CtorSnapNN c{p, (p = &x, 0)};  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'CtorSnapNN'}}
    (void)c;
}

void ok_ctor_list_init_nonnull_reverse(int& x) {
    int* p = &x;
    CtorSnapNN c{p, (p = nullptr, 0)};
    (void)c;
}

extern void clear_inherited_nn_ref(int*& p);

struct InheritedCtorBaseNN {
    int* p SAFECPP_NONNULL;
    explicit InheritedCtorBaseNN(int& x) : p(&x) {}
};

struct OkDerivedPreservesInherited : InheritedCtorBaseNN {
    explicit OkDerivedPreservesInherited(int& x) : InheritedCtorBaseNN(x) {}
};

struct BadDerivedClearsInherited : InheritedCtorBaseNN {
    explicit BadDerivedClearsInherited(int& x) : InheritedCtorBaseNN(x) {  // expected-warning {{[null] constructor 'BadDerivedClearsInherited' exits without establishing non-null contract for SAFECPP_NONNULL field 'p'}}
        clear_inherited_nn_ref(p);
    }
};

struct BadDerivedNullsInherited : InheritedCtorBaseNN {
    explicit BadDerivedNullsInherited(int& x) : InheritedCtorBaseNN(x) {  // expected-warning {{[null] constructor 'BadDerivedNullsInherited' exits without establishing non-null contract for SAFECPP_NONNULL field 'p'}}
        p = nullptr;  // expected-warning {{[null] definite null pointer assignment to SAFECPP_NONNULL field 'p'}}
    }
};

struct OkDerivedRestoresInherited : InheritedCtorBaseNN {
    explicit OkDerivedRestoresInherited(int& x) : InheritedCtorBaseNN(x) {
        clear_inherited_nn_ref(p);
        p = &x;
    }
};

struct BadGrandChildClearsInherited : OkDerivedPreservesInherited {
    explicit BadGrandChildClearsInherited(int& x) : OkDerivedPreservesInherited(x) {  // expected-warning {{[null] constructor 'BadGrandChildClearsInherited' exits without establishing non-null contract for SAFECPP_NONNULL field 'p'}}
        clear_inherited_nn_ref(p);
    }
};

struct BadOuterClearsEmbeddedDerivedInherited {
    OkDerivedPreservesInherited dm;
    explicit BadOuterClearsEmbeddedDerivedInherited(int& x) : dm(x) {  // expected-warning {{[null] constructor 'BadOuterClearsEmbeddedDerivedInherited' exits without establishing non-null contract for SAFECPP_NONNULL field 'this.dm.p'}}
        clear_inherited_nn_ref(dm.p);
    }
};

// -----------------------------------------------------------------------------
// 47. Identity-preserving lvalue casts & argument alias snapshots
// -----------------------------------------------------------------------------

struct CastSlot {
    int* p;
    void clear() { p = nullptr; }
};
struct CastSlotNN {
    int* p SAFECPP_NONNULL;
};
struct CastNoDelete {
    void operator()(CastSlot*) const {}
};
extern void clear_cast_ptr_ref(int*& p);
extern void clear_cast_slot(CastSlot* s, int);

int bad_static_cast_lvalue_assign_null(int& x) {
    int* p = &x;
    static_cast<int*&>(p) = nullptr;
    return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

int bad_const_cast_lvalue_assign_null(int& x) {
    int* p = &x;
    const_cast<int*&>(p) = nullptr;
    return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

int bad_cstyle_cast_lvalue_assign_null(int& x) {
    int* p = &x;
    (int*&)p = nullptr;
    return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

int bad_reinterpret_cast_lvalue_assign_null(int& x) {
    int* p = &x;
    reinterpret_cast<int*&>(p) = nullptr;
    return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

int bad_comma_lvalue_assign_null(int& x) {
    int* p = &x;
    (x = 2, p) = nullptr;
    return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

void bad_static_cast_nonnull_field_assign_null(CastSlotNN& s) {
    static_cast<int*&>(s.p) = nullptr;  // expected-warning {{[null] definite null pointer assignment to SAFECPP_NONNULL field 'p'}}
}

int bad_static_cast_ref_arg_clear(int& x) {
    int* p = &x;
    clear_cast_ptr_ref(static_cast<int*&>(p));
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_static_cast_member_call_clear(int& x) {
    CastSlot s{&x};
    static_cast<CastSlot&>(s).clear();
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_static_cast_unique_ptr_reset() {
    auto up = std::make_unique<int>(1);
    static_cast<std::unique_ptr<int>&>(up).reset();
    return *up;  // expected-warning {{[null] definite null pointer smart pointer dereference of 'up'}}
}

int bad_static_cast_unique_ptr_assign_null() {
    auto up = std::make_unique<int>(1);
    static_cast<std::unique_ptr<int>&>(up) = nullptr;
    return *up;  // expected-warning {{[null] definite null pointer smart pointer dereference of 'up'}}
}

struct ClearCtorAlias {
    ClearCtorAlias(CastSlot* s SAFECPP_NONNULL, int) { s->p = nullptr; }
};
struct ClearSlotCtor {
    ClearSlotCtor(int** pp SAFECPP_NONNULL, int) { *pp = nullptr; }
};
struct ClearSPCtor {
    ClearSPCtor(std::shared_ptr<CastSlot> sp SAFECPP_NONNULL, int) { sp->p = nullptr; }
};
struct ObjAggSnap {
    CastSlot* a;
    int n;
};

int bad_ctor_arg_alias_reassigned_in_later_arg(int& x) {
    CastSlot s{&x}, t{&x};
    CastSlot* a = &s;
    ClearCtorAlias c{a, (a = &t, 0)};
    (void)c;
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int ok_ctor_arg_alias_reassigned_in_later_arg_other(int& x) {
    CastSlot s{&x}, t{&x};
    CastSlot* a = &s;
    ClearCtorAlias c{a, (a = &t, 0)};
    (void)c;
    return *t.p;
}

int bad_ctor_slot_alias_reassigned_in_later_arg(int& x) {
    int* p = &x;
    int* q = &x;
    int** pp = &p;
    ClearSlotCtor c{pp, (pp = &q, 0)};
    (void)c;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_ctor_slot_alias_escaped_by_reassign_other(int& x) {
    int* p = &x;
    int* q = &x;
    int** pp = &p;
    ClearSlotCtor c{pp, (pp = &q, 0)};
    (void)c;
    // `pp = &q` escapes `q`, so the opaque user-provided constructor still soundly invalidates `q`.
    return *q;  // expected-warning {{[null] dereference of pointer 'q' that may be null on at least one path}}
}

int bad_ctor_shared_ptr_reset_in_later_arg(int& x) {
    CastSlot s{&x}, t{&x};
    std::shared_ptr<CastSlot> sp(&s, CastNoDelete{});
    if (!sp || !s.p) return 0;
    ClearSPCtor c{sp, (sp.reset(&t), 0)};
    (void)c;
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_ctor_shared_ptr_escaped_by_reset_other(int& x) {
    CastSlot s{&x}, t{&x};
    std::shared_ptr<CastSlot> sp(&s, CastNoDelete{});
    if (!sp || !t.p) return 0;
    ClearSPCtor c{sp, (sp.reset(&t), 0)};
    (void)c;
    // `sp.reset(&t)` escapes `t`, so the opaque user-provided constructor still soundly invalidates `t.p`.
    return *t.p;  // expected-warning {{[null] dereference of pointer 't.p' that may be null on at least one path}}
}

int bad_call_arg_alias_reassigned_in_later_arg(int& x) {
    CastSlot s{&x}, t{&x};
    CastSlot* a = &s;
    clear_cast_slot(a, (a = &t, 0));  // expected-warning {{unsequenced modification and access to 'a'}}
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int ok_call_arg_alias_reassigned_in_later_arg_other(int& x) {
    CastSlot s{&x}, t{&x};
    CastSlot* a = &s;
    clear_cast_slot(a, (a = &t, 0));  // expected-warning {{unsequenced modification and access to 'a'}}
    return *t.p;
}

int bad_agg_obj_ptr_alias_reassigned_in_later_elem(int& x) {
    CastSlot s{&x}, t{&x};
    CastSlot* a = &s;
    ObjAggSnap o{a, (a = &t, 0)};
    o.a->p = nullptr;
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int ok_agg_obj_ptr_alias_reassigned_in_later_elem_other(int& x) {
    CastSlot s{&x}, t{&x};
    CastSlot* a = &s;
    ObjAggSnap o{a, (a = &t, 0)};
    o.a->p = nullptr;
    return *t.p;
}

int bad_slot_alias_peer_invalidated_in_later_arg(int& x) {
    CastSlot s{&x};
    CastSlot* alias = &s;
    int* q = &x;
    int** pp = &s.p;
    if (!alias->p) return 0;
    ClearSlotCtor c{pp, (pp = &q, 0)};
    (void)c;
    return *alias->p;  // expected-warning {{[null] dereference of pointer 'alias.p' that may be null on at least one path}}
}

// -----------------------------------------------------------------------------
// 48. Subscript base and standalone pointer-to-member LHS snapshots
// -----------------------------------------------------------------------------

int bad_subscript_base_null_mutated_by_index(int& x) {
    int* p = nullptr;
    return p[(p = &x, 0)];  // expected-warning {{[null] definite null pointer subscript of 'p'}}
}

int bad_subscript_base_nonnull_then_mutated_by_index(int& x) {
    int* p = &x;
    int v = p[(p = nullptr, 0)];
    return v + *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

int bad_reversed_subscript_ptr_mutated_before_use(int& x) {
    int* p = &x;
    return (p = nullptr, 0)[p];  // expected-warning {{[null] definite null pointer subscript of 'p'}}
}

int bad_subscript_slot_alias_mutated_by_index(int& x) {
    int* p = &x;
    int* q = &x;
    int** pp = &p;
    pp[(pp = &q, 0)] = nullptr;
    return *p;  // expected-warning {{[null] dereference of pointer 'p' that may be null on at least one path}}
}

int bad_subscript_slot_alias_escaped_by_index_other(int& x) {
    int* p = &x;
    int* q = &x;
    int** pp = &p;
    pp[(pp = &q, 0)] = nullptr;
    // `pp = &q` escapes `q`, so `allow_escaped_fallback` on the indirect write still invalidates `q`.
    return *q;  // expected-warning {{[null] dereference of pointer 'q' that may be null on at least one path}}
}

int bad_subscript_obj_alias_mutated_by_index(int& x) {
    CastSlot s{&x}, t{&x};
    CastSlot* a = &s;
    a[(a = &t, 0)].p = nullptr;
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int ok_subscript_obj_alias_mutated_by_index_other(int& x) {
    CastSlot s{&x}, t{&x};
    CastSlot* a = &s;
    a[(a = &t, 0)].p = nullptr;
    return *t.p;
}

int* bad_ptrmem_lhs_null_mutated_by_rhs(int& x) {
    CastSlot s{&x};
    CastSlot* sp = nullptr;
    int* CastSlot::*pm = &CastSlot::p;
    return sp->*(sp = &s, pm);  // expected-warning {{[null] definite null pointer pointer-to-member dereference of 'sp'}}
}

int* ok_ptrmem_lhs_nonnull_mutated_by_rhs(int& x) {
    CastSlot s{&x};
    CastSlot* sp = &s;
    int* CastSlot::*pm = &CastSlot::p;
    return sp->*(sp = nullptr, pm);
}

int bad_ptrmem_lhs_alias_mutated_by_rhs(int& x) {
    CastSlot s{&x}, t{&x};
    CastSlot* a = &s;
    int* CastSlot::*pm = &CastSlot::p;
    a->*(a = &t, pm) = nullptr;
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int ok_ptrmem_lhs_alias_mutated_by_rhs_other(int& x) {
    CastSlot s{&x}, t{&x};
    CastSlot* a = &s;
    int* CastSlot::*pm = &CastSlot::p;
    a->*(a = &t, pm) = nullptr;
    return *t.p;
}

int bad_unique_array_subscript_mutated_by_index() {
    std::unique_ptr<int[]> up;
    return up[(up.reset(new int[1]{1}), 0)];  // expected-warning {{[null] definite null pointer smart pointer subscript of 'up'}}
}

int bad_subscript_obj_assign_mutated_by_index(int& x) {
    CastSlot s{&x}, t{&x};
    CastSlot* a = &s;
    a[(a = &t, 0)] = CastSlot{nullptr};
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int ok_subscript_obj_assign_mutated_by_index_other(int& x) {
    CastSlot s{&x}, t{&x};
    CastSlot* a = &s;
    a[(a = &t, 0)] = CastSlot{nullptr};
    return *t.p;
}

// -----------------------------------------------------------------------------
// 49. Structured bindings (C++17+) & repeated non-virtual base subobjects
// -----------------------------------------------------------------------------

#if __cplusplus >= 201703L
extern void clear_sb_ptr_ref(int*& p);

int bad_sb_ref_assign_null_invalidates_field(int& x) {
    CastSlot s{&x};
    auto& [p] = s;
    p = nullptr;
    return *s.p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}

int ok_sb_ref_guard_proves_field(CastSlot& s) {
    auto& [p] = s;
    if (!p) return 0;
    return *s.p;
}

int bad_sb_ref_clear_invalidates_field(int& x) {
    CastSlot s{&x};
    auto& [p] = s;
    clear_sb_ptr_ref(p);
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

void bad_sb_ref_nonnull_field_assign_null(CastSlotNN& s) {
    auto& [p] = s;
    p = nullptr;  // expected-warning {{[null] definite null pointer assignment to SAFECPP_NONNULL field 'p'}}
}

int ok_sb_value_copy_keeps_original(int& x) {
    CastSlot s{&x};
    auto [p] = s;
    p = nullptr;
    return *s.p;
}

int bad_sb_value_init_null() {
    auto [p] = CastSlot{nullptr};
    return *p;  // expected-warning {{[null] definite null pointer dereference of '.p'}}
}

int ok_sb_value_init_nonnull(int& x) {
    auto [p] = CastSlot{&x};
    return *p;
}

int bad_sb_ref_deref_smart_ptr(std::unique_ptr<CastSlot> sp) {
    if (!sp || !sp->p) return 0;
    auto& [p] = *sp;
    p = nullptr;
    return *sp->p;  // expected-warning {{[null] definite null pointer dereference of 'sp.p'}}
}

int bad_sb_array_and_pair_no_crash(int& x) {
    int* arr[2] = {&x, nullptr};
    auto& [a1, a2] = arr;
    a1 = nullptr;
    std::pair<int*, int*> pr{&x, nullptr};
    auto& [t1, t2] = pr;
    t1 = nullptr;
    return *t1;  // expected-warning {{[null] definite null pointer dereference of 't1'}}
}
#endif

struct RepBase {
    int* p;
};
struct RepLeft : RepBase {};
struct RepRight : RepBase {};
struct RepDiamond : RepLeft, RepRight {};

int bad_repeated_base_distinct_paths(int& x) {
    RepDiamond d;
    d.RepLeft::p = nullptr;
    d.RepRight::p = &x;
    return *d.RepLeft::p;  // expected-warning {{[null] definite null pointer dereference of 'd.p'}}
}

int ok_repeated_base_distinct_paths_right(int& x) {
    RepDiamond d;
    d.RepLeft::p = nullptr;
    d.RepRight::p = &x;
    return *d.RepRight::p;
}

int bad_repeated_base_alias_invalidation(int& x) {
    RepDiamond d;
    d.RepLeft::p = &x;
    RepBase* bp = static_cast<RepLeft*>(&d);
    bp->p = nullptr;
    return *d.RepLeft::p;  // expected-warning {{[null] dereference of pointer 'd.p' that may be null on at least one path}}
}

struct VirtBase {
    int* p;
};
struct VirtLeft : virtual VirtBase {};
struct VirtRight : virtual VirtBase {};
struct VirtDiamond : VirtLeft, VirtRight {};

int ok_virtual_diamond_same_subobject(int& x) {
    VirtDiamond d;
    d.VirtLeft::p = nullptr;
    d.VirtRight::p = &x;
    return *d.VirtLeft::p;
}

int bad_virtual_diamond_same_subobject_null(int& x) {
    VirtDiamond d;
    d.VirtLeft::p = &x;
    d.VirtRight::p = nullptr;
    return *d.VirtLeft::p;  // expected-warning {{[null] definite null pointer dereference of 'd.p'}}
}

extern void clear_rep_nn_ref(int*& p);
struct RepBaseNN {
    int* p SAFECPP_NONNULL;
    explicit RepBaseNN(int& x) : p(&x) {}
};
struct RepLeftNN : RepBaseNN {
    explicit RepLeftNN(int& x) : RepBaseNN(x) {}
};
struct RepRightNN : RepBaseNN {
    explicit RepRightNN(int& x) : RepBaseNN(x) {}
};
struct BadRepDiamondCtorNN : RepLeftNN, RepRightNN {
    explicit BadRepDiamondCtorNN(int& x) : RepLeftNN(x), RepRightNN(x) {  // expected-warning {{[null] constructor 'BadRepDiamondCtorNN' exits without establishing non-null contract for SAFECPP_NONNULL field 'p'}}
        clear_rep_nn_ref(RepLeftNN::p);
    }
};

int bad_repeated_base_two_refs_distinct(int& x) {
    RepDiamond d;
    RepLeft& lr = d;
    RepRight& rr = d;
    rr.p = nullptr;
    lr.p = &x;
    return *rr.p;  // expected-warning {{[null] definite null pointer dereference of 'd.p'}}
}

int bad_repeated_base_ref_assign_null(int& x) {
    RepDiamond d;
    d.RepLeft::p = &x;
    RepLeft& lr = d;
    lr.p = nullptr;
    return *d.RepLeft::p;  // expected-warning {{[null] definite null pointer dereference of 'd.p'}}
}

int ok_repeated_base_ref_assign_other(int& x) {
    RepDiamond d;
    RepLeft& lr = d;
    lr.p = nullptr;
    d.RepRight::p = &x;
    return *d.RepRight::p;
}

int bad_repeated_base_ref_read_null() {
    RepDiamond d;
    d.RepLeft::p = nullptr;
    RepLeft& lr = d;
    return *lr.p;  // expected-warning {{[null] definite null pointer dereference of 'd.p'}}
}

int bad_repeated_base_base_ref_assign_null(int& x) {
    RepDiamond d;
    d.RepLeft::p = &x;
    RepBase& br = static_cast<RepLeft&>(d);
    br.p = nullptr;
    return *d.RepLeft::p;  // expected-warning {{[null] definite null pointer dereference of 'd.p'}}
}

#if __cplusplus >= 201703L
int bad_repeated_base_sb_ref_assign_null(int& x) {
    RepDiamond d;
    d.RepLeft::p = &x;
    auto& [p] = static_cast<RepLeft&>(d);
    p = nullptr;
    return *d.RepLeft::p;  // expected-warning {{[null] definite null pointer dereference of 'd.p'}}
}

int bad_repeated_base_sb_value_init_null() {
    RepDiamond d;
    d.RepLeft::p = nullptr;
    auto [p] = static_cast<RepLeft&>(d);
    return *p;  // expected-warning {{[null] definite null pointer dereference of '.p'}}
}
#endif

int bad_repeated_base_smart_ptr_distinct_paths(std::unique_ptr<RepDiamond> up, int& x) {
    if (!up) return 0;
    up->RepLeft::p = nullptr;
    up->RepRight::p = &x;
    return *up->RepLeft::p;  // expected-warning {{[null] definite null pointer dereference of 'up.p'}}
}

// -----------------------------------------------------------------------------
// 50. C++20 rewritten comparisons, BO_Assign RHS snapshots, default init snaps
// -----------------------------------------------------------------------------

int ok_unique_ne_nullptr_guard(std::unique_ptr<int>& p) {
    if (p != nullptr) return *p;
    return 0;
}

int ok_unique_nullptr_ne_guard(std::unique_ptr<int>& p) {
    if (nullptr != p) return *p;
    return 0;
}

int ok_unique_eq_nullptr_early_return(std::unique_ptr<int>& p) {
    if (p == nullptr) return 0;
    return *p;
}

int ok_unique_ne_nullptr_and_deref(std::unique_ptr<int>& p) {
    if (p != nullptr && *p > 0) return *p;
    return 0;
}

int ok_unique_ne_nullptr_ternary(std::unique_ptr<int>& p) {
    return p != nullptr ? *p : 0;
}

int ok_unique_not_ne_nullptr_early_return(std::unique_ptr<int>& p) {
    if (!(p != nullptr)) return 0;
    return *p;
}

int ok_shared_ne_nullptr_guard(std::shared_ptr<int>& p) {
    if (p != nullptr) return *p;
    return 0;
}

int ok_unique_member_ne_nullptr_guard(std::unique_ptr<CastSlot>& sp) {
    if (sp != nullptr && sp->p != nullptr) return *sp->p;
    return 0;
}

int ok_nullable_try_get_ne_nullptr_guard(safecpp::nullable_ptr<int*> p) {
    if (p.try_get() != nullptr) return *p.try_get();
    return 0;
}

int bad_assign_rhs_null_mutated_by_lhs(int& x) {
    int* p = nullptr;
    CastSlot s{};
    (p = &x, s).p = p;
    return *s.p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}

int bad_assign_rhs_nonnull_then_mutated_by_lhs(int& x) {
    int* p = &x;
    CastSlot s{};
    (p = nullptr, s).p = p;
    return *s.p + *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

void bad_assign_rhs_null_nonnull_field_mutated_by_lhs(int& x) {
    int* p = nullptr;
    CastSlotNN s{&x};
    (p = &x, s).p = p;  // expected-warning {{[null] definite null pointer assignment to SAFECPP_NONNULL field 'p'}}
    (void)s;
}

int bad_assign_rhs_obj_alias_mutated_by_lhs(int& x) {
    CastSlot s{&x}, t{&x};
    CastSlot* a = &s;
    CastSlot* b = nullptr;
    (a = &t, b) = a;
    s.p = nullptr;
    return *b->p;  // expected-warning {{[null] dereference of pointer 'b.p' that may be null on at least one path}}
}

int ok_assign_rhs_obj_alias_mutated_by_lhs_other(int& x) {
    CastSlot s{&x}, t{&x};
    CastSlot* a = &s;
    CastSlot* b = nullptr;
    (a = &t, b) = a;
    s.p = nullptr;
    return *t.p;
}

int* g_def_init_snap_p = nullptr;
int g_def_init_snap_x = 1;

struct DefInitBothOrder {
    int* p = g_def_init_snap_p;
    int n = (g_def_init_snap_p = &g_def_init_snap_x, 0);
};

int bad_default_init_both_order() {
    g_def_init_snap_p = nullptr;
    DefInitBothOrder s{};
    return *s.p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}

#if __cplusplus >= 202002L
struct DefInitDesig {
    int* p = g_def_init_snap_p;
    int n;
};

struct DefInitDesigNN {
    int* p SAFECPP_NONNULL = g_def_init_snap_p;  // expected-warning {{[null] initialization of SAFECPP_NONNULL field 'p' of unchecked pointer 'g_def_init_snap_p'}}
    int n;
};

int bad_default_init_designated_later_side_effect(int& x) {
    g_def_init_snap_p = nullptr;
    DefInitDesig s{.n = (g_def_init_snap_p = &x, 0)};
    return *s.p;  // expected-warning {{[null] definite null pointer dereference of 's.p'}}
}

int ok_default_init_designated_reverse(int& x) {
    g_def_init_snap_p = &x;
    DefInitDesig s{.n = (g_def_init_snap_p = nullptr, 0)};
    return *s.p;
}

void bad_default_init_designated_nonnull(int& x) {
    g_def_init_snap_p = nullptr;
    DefInitDesigNN s{.n = (g_def_init_snap_p = &x, 0)};  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p'}}
    (void)s;
}
#endif

// -----------------------------------------------------------------------------
// 51. C++20 parenthesized aggregate non-null validation & virtual overrides
// -----------------------------------------------------------------------------

#if __cplusplus >= 202002L
struct ParenAggNN {
    int* p SAFECPP_NONNULL;
};
struct ParenAggTwoNN {
    int n;
    int* p SAFECPP_NONNULL;
};
struct ParenAggOrderNN {
    int* p SAFECPP_NONNULL;
    int n;
};
struct ParenAggBaseNN {
    int* bp SAFECPP_NONNULL;
};
struct ParenAggDerivedNN : ParenAggBaseNN {
    int n;
};
union ParenAggUnionNN {
    int* p SAFECPP_NONNULL;
    int n;
};

ParenAggNN bad_paren_agg_return_null() {
    return ParenAggNN(nullptr);  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p'}}
}

ParenAggNN bad_paren_agg_unchecked(int* p) {
    return ParenAggNN(p);  // expected-warning {{[null] initialization of SAFECPP_NONNULL field 'p' of unchecked pointer 'p'}}
}

ParenAggNN ok_paren_agg_valid(int& x) {
    return ParenAggNN(&x);
}

void bad_paren_agg_later_side_effect_nonnull(int& x) {
    int* p = nullptr;
    ParenAggOrderNN s(p, (p = &x, 0));  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p'}}
    (void)s;
}

void ok_paren_agg_later_side_effect_reverse_nonnull(int& x) {
    int* p = &x;
    ParenAggOrderNN s(p, (p = nullptr, 0));
    (void)s;
}

void bad_paren_agg_omitted_trailing_nonnull() {
    ParenAggTwoNN s(1);  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p'}}
    (void)s;
}

void bad_paren_agg_array_filler_nonnull(int& x) {
    ParenAggNN arr[2](ParenAggNN{&x});  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL field 'p' in value-initialized 'ParenAggNN'}}
    (void)arr;
}

void bad_paren_agg_base_zero_init_nonnull() {
    ParenAggDerivedNN d(ParenAggBaseNN(), 1);  // expected-warning {{[null] definite null pointer implicit zero-initialization of SAFECPP_NONNULL field 'bp' in value-initialized 'ParenAggBaseNN'}}
    (void)d;
}

void bad_paren_agg_base_null_nonnull() {
    ParenAggDerivedNN d(ParenAggBaseNN(nullptr), 1);  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'bp'}}
    (void)d;
}

void bad_paren_agg_union_null() {
    ParenAggUnionNN u(nullptr);  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p'}}
    (void)u;
}
#endif

struct VirtRetBaseNN {
    SAFECPP_NONNULL virtual int* get() = 0;
    virtual ~VirtRetBaseNN() = default;
};
struct VirtRetMid : VirtRetBaseNN {
    int* get() override {
        return nullptr;  // expected-warning {{[null] definite null pointer return from non-null function 'get'}}
    }
};
struct VirtRetGrandChild : VirtRetMid {
    int* get() override {
        return nullptr;  // expected-warning {{[null] definite null pointer return from non-null function 'get'}}
    }
};
struct VirtRetOk : VirtRetBaseNN {
    int x = 1;
    int* get() override {
        return &x;
    }
};

struct VirtRetBaseOther {
    virtual int* get2() = 0;
    virtual ~VirtRetBaseOther() = default;
};
struct VirtRetBaseNN2 {
    SAFECPP_NONNULL virtual int* get2() = 0;
    virtual ~VirtRetBaseNN2() = default;
};
struct VirtRetMultiBad : VirtRetBaseOther, VirtRetBaseNN2 {
    int* get2() override {
        return nullptr;  // expected-warning {{[null] definite null pointer return from non-null function 'get2'}}
    }
};

int ok_virt_ret_inherited_trusted(VirtRetMid& m) {
    return *m.get();
}

struct VirtParamBaseUnann {
    virtual int read(int* p) = 0;
    virtual ~VirtParamBaseUnann() = default;
};
struct VirtParamDerivedStrengthened : VirtParamBaseUnann {
    int read(int* p SAFECPP_NONNULL) override {
        return *p;  // expected-warning {{[null] dereference of unchecked pointer 'p'}}
    }
};

struct VirtParamBaseNN {
    virtual int read(int* p SAFECPP_NONNULL) = 0;
    virtual ~VirtParamBaseNN() = default;
};
struct VirtParamDerivedOk : VirtParamBaseNN {
    int read(int* p SAFECPP_NONNULL) override {
        return *p;
    }
};

// -----------------------------------------------------------------------------
// 52. Smart-pointer constructor and reset source snapshots
// -----------------------------------------------------------------------------

struct SnapNoDeleteInt {
    void operator()(int*) const {}
};

int bad_unique_ctor_null_mutated_by_later_arg(int& x) {
    int* p = nullptr;
    std::unique_ptr<int, SnapNoDeleteInt> s{p, (p = &x, SnapNoDeleteInt{})};
    return *s;  // expected-warning {{[null] definite null pointer smart pointer dereference of 's'}}
}

int bad_unique_ctor_nonnull_then_mutated_by_later_arg(int& x) {
    int* p = &x;
    std::unique_ptr<int, SnapNoDeleteInt> s{p, (p = nullptr, SnapNoDeleteInt{})};
    return *s + *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

int bad_shared_ctor_null_mutated_by_later_arg(int& x) {
    int* p = nullptr;
    std::shared_ptr<int> s{p, (p = &x, SnapNoDeleteInt{})};
    return *s;  // expected-warning {{[null] definite null pointer smart pointer dereference of 's'}}
}

int bad_shared_reset_null_mutated_by_later_arg(int& x) {
    int* p = nullptr;
    std::shared_ptr<int> sp;
    sp.reset(p, (p = &x, SnapNoDeleteInt{}));  // expected-warning {{unsequenced modification and access to 'p'}}
    return *sp;  // expected-warning {{[null] definite null pointer smart pointer dereference of 'sp'}}
}

int bad_shared_aliasing_ctor_null_mutated_by_later_arg(int& x) {
    auto owner = std::make_shared<int>(1);
    int* p = &x;
    std::shared_ptr<int> s{(p = nullptr, owner), p};
    return *s;  // expected-warning {{[null] definite null pointer smart pointer dereference of 's'}}
}

int bad_unique_ctor_obj_alias_mutated_by_later_arg(int& x) {
    CastSlot s_obj{&x}, t_obj{&x};
    CastSlot* a = &s_obj;
    std::unique_ptr<CastSlot, CastNoDelete> sp{a, (a = &t_obj, CastNoDelete{})};
    if (!sp || !sp->p) return 0;
    s_obj.p = nullptr;
    return *sp->p;  // expected-warning {{[null] dereference of pointer 'sp.p' that may be null on at least one path}}
}

int ok_unique_ctor_obj_alias_mutated_by_later_arg_other(int& x) {
    CastSlot s_obj{&x}, t_obj{&x};
    CastSlot* a = &s_obj;
    std::unique_ptr<CastSlot, CastNoDelete> sp{a, (a = &t_obj, CastNoDelete{})};
    if (!sp || !sp->p) return 0;
    t_obj.p = nullptr;
    return *sp->p;
}

// -----------------------------------------------------------------------------
// 53. Persistent SAFECPP_NONNULL contracts on mutable escapes & array elements
// -----------------------------------------------------------------------------

extern int g_r41_val;
int* g_r41_nn SAFECPP_NONNULL = &g_r41_val;
int** g_r41_slot = nullptr;

struct R41Slot {
    int* p SAFECPP_NONNULL;
};
struct R41DefaultItem {
    int* p SAFECPP_NONNULL = &g_r41_val;
};
struct R41UninitItem {
    int* p SAFECPP_NONNULL;
};
struct R41UserCtorItem {
    int* p SAFECPP_NONNULL;
    R41UserCtorItem() : p(&g_r41_val) {}
};
struct R41ArrayOwner {
    R41DefaultItem a[2];
};
extern R41DefaultItem g_r41_arr[2];

extern void r41_clear(int*& p) noexcept;
extern void r41_clear_slot(int** pp);
extern void r41_opaque();
extern void r41_takes_slot_ref(R41Slot& s);

void bad_nonnull_global_mutable_ref_escape() {  // expected-warning {{[null] function 'bad_nonnull_global_mutable_ref_escape' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r41_nn'}}
    r41_clear(g_r41_nn);
}

void ok_nonnull_global_mutable_ref_escape_restored(int& x) {
    r41_clear(g_r41_nn);
    g_r41_nn = &x;
}

void ok_nonnull_global_unrelated_opaque_call() {
    r41_opaque();
}

void bad_nonnull_field_mutable_ref_escape(R41Slot& s) {  // expected-warning {{[null] function 'bad_nonnull_field_mutable_ref_escape' exits without upholding non-null contract for SAFECPP_NONNULL field 's.p'}}
    r41_clear(s.p);
}

void ok_nonnull_field_mutable_ref_escape_restored(R41Slot& s, int& x) {
    r41_clear(s.p);
    s.p = &x;
}

void ok_nonnull_record_ref_call(R41Slot& s) {
    r41_takes_slot_ref(s);
}

void bad_nonnull_global_addr_of_escape() {  // expected-warning {{[null] function 'bad_nonnull_global_addr_of_escape' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r41_nn'}}
    r41_clear_slot(&g_r41_nn);
}

void bad_nonnull_global_ptr_slot_escape() {  // expected-warning {{[null] function 'bad_nonnull_global_ptr_slot_escape' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r41_nn'}}
    int** pp = &g_r41_nn;
    r41_clear_slot(pp);
}

int** bad_nonnull_global_return_addr() {
    return &g_r41_nn;  // expected-warning {{[null] escaping mutable address of SAFECPP_NONNULL variable 'g_r41_nn'}}
}

int* const* ok_nonnull_global_return_const_addr() {
    return &g_r41_nn;
}

void bad_nonnull_global_store_addr_global() {
    g_r41_slot = &g_r41_nn;  // expected-warning {{[null] escaping mutable address of SAFECPP_NONNULL variable 'g_r41_nn'}}
}

void bad_nonnull_global_local_ref_escape() {  // expected-warning {{[null] function 'bad_nonnull_global_local_ref_escape' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r41_nn'}}
    int*& r = g_r41_nn;
    r41_clear(r);
}

void bad_nonnull_global_cond_clear(bool c) {  // expected-warning {{[null] function 'bad_nonnull_global_cond_clear' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r41_nn'}}
    if (c) r41_clear(g_r41_nn);
}

void bad_nonnull_global_clear_then_guard_throw() {  // expected-warning {{[null] function 'bad_nonnull_global_clear_then_guard_throw' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r41_nn'}}
    r41_clear(g_r41_nn);
    if (!g_r41_nn) throw 1;
}

void bad_nonnull_global_clear_then_guard_return() {  // expected-warning {{[null] function 'bad_nonnull_global_clear_then_guard_return' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r41_nn'}}
    r41_clear(g_r41_nn);
    if (!g_r41_nn) return;
}

void bad_nonnull_field_escaping_ref_init_capture(R41Slot& s) {  // expected-warning {{[null] function 'bad_nonnull_field_escaping_ref_init_capture' exits without upholding non-null contract for SAFECPP_NONNULL field 's.p'}}
    auto fn = [&r = s.p] { r = nullptr; };
    fn();
}

R41Slot bad_nonnull_field_in_make_return(int& x) {  // expected-warning {{[null] function 'bad_nonnull_field_in_make_return' exits without upholding non-null contract for SAFECPP_NONNULL field 's.p'}}
    R41Slot s{&x};
    r41_clear(s.p);
    return s;
}

struct BadCtorArrayElemClear {
    R41DefaultItem a[1];
    BadCtorArrayElemClear() { r41_clear(a[0].p); }  // expected-warning {{[null] constructor 'BadCtorArrayElemClear' exits without establishing non-null contract for SAFECPP_NONNULL field 'this.a.p'}}
};

struct OkCtorArrayElemDefaultInit {
    R41DefaultItem a[1];
    OkCtorArrayElemDefaultInit() {}
};

struct OkCtorArrayElemUnitRestored {
    int x = 1;
    R41DefaultItem a[1];
    OkCtorArrayElemUnitRestored() {
        r41_clear(a[0].p);
        a[0].p = &x;
    }
};

struct BadCtorArrayElemOmittedUninit {
    R41UninitItem a[1];
    BadCtorArrayElemOmittedUninit() {}  // expected-warning {{[null] constructor 'BadCtorArrayElemOmittedUninit' exits without establishing non-null contract for SAFECPP_NONNULL field 'this.a.p'}}
};

struct BadCtorArrayElemDirectNullAssign {
    R41DefaultItem a[1];
    BadCtorArrayElemDirectNullAssign() {  // expected-warning {{[null] constructor 'BadCtorArrayElemDirectNullAssign' exits without establishing non-null contract for SAFECPP_NONNULL field 'this.a.p'}}
        a[0].p = nullptr;  // expected-warning {{[null] definite null pointer assignment to SAFECPP_NONNULL field 'p'}}
    }
};

struct BadCtorArrayTwoElemsDifferentRestore {
    int x = 1;
    R41DefaultItem a[2];
    BadCtorArrayTwoElemsDifferentRestore() {  // expected-warning {{[null] constructor 'BadCtorArrayTwoElemsDifferentRestore' exits without establishing non-null contract for SAFECPP_NONNULL field 'this.a.p'}}
        r41_clear(a[0].p);
        a[1].p = &x;
    }
};

struct BadCtorArrayElemRefAliasClear {
    R41DefaultItem a[2];
    BadCtorArrayElemRefAliasClear() {  // expected-warning {{[null] constructor 'BadCtorArrayElemRefAliasClear' exits without establishing non-null contract for SAFECPP_NONNULL field 'this.a.p'}}
        int*& r = a[0].p;
        r41_clear(r);
    }
};

struct BadCtorArrayElemRefAliasNullAssign {
    R41DefaultItem a[2];
    BadCtorArrayElemRefAliasNullAssign() {  // expected-warning {{[null] constructor 'BadCtorArrayElemRefAliasNullAssign' exits without establishing non-null contract for SAFECPP_NONNULL field 'this.a.p'}}
        int*& r = a[0].p;
        r = nullptr;  // expected-warning {{[null] definite null pointer assignment to SAFECPP_NONNULL field 'this.a.p' of pointer expression}}
    }
};

struct BadCtorArrayElemPtrSlotClear {
    R41DefaultItem a[2];
    BadCtorArrayElemPtrSlotClear() { r41_clear_slot(&a[0].p); }  // expected-warning {{[null] constructor 'BadCtorArrayElemPtrSlotClear' exits without establishing non-null contract for SAFECPP_NONNULL field 'this.a.p'}}
};

struct BadCtorArrayGridClear {
    R41DefaultItem grid[2][2];
    BadCtorArrayGridClear() { r41_clear(grid[0][1].p); }  // expected-warning {{[null] constructor 'BadCtorArrayGridClear' exits without establishing non-null contract for SAFECPP_NONNULL field 'this.grid.p'}}
};

struct BadCtorArrayGridOmittedUninit {
    R41UninitItem grid[2][2];
    BadCtorArrayGridOmittedUninit() {}  // expected-warning {{[null] constructor 'BadCtorArrayGridOmittedUninit' exits without establishing non-null contract for SAFECPP_NONNULL field 'this.grid.p'}}
};

struct OkCtorArrayUserDefCtorElem {
    R41UserCtorItem a[2];
    OkCtorArrayUserDefCtorElem() {}
};

struct BadCtorArrayElemValueInit {
    R41UninitItem a[1];
    BadCtorArrayElemValueInit() : a{} {}  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p' of pointer expression}}
};

struct OkCtorArrayElemInitList {
    R41UninitItem a[1];
    OkCtorArrayElemInitList() : a{{&g_r41_val}} {}
};

struct OkCtorArrayUnitOmittedInit {
    int x = 1;
    R41UninitItem a[1];
    OkCtorArrayUnitOmittedInit() { a[0].p = &x; }
};

struct BadCtorArrayTwoElemsOmittedOneInit {
    int x = 1;
    R41UninitItem a[2];
    BadCtorArrayTwoElemsOmittedOneInit() { a[0].p = &x; }  // expected-warning {{[null] constructor 'BadCtorArrayTwoElemsOmittedOneInit' exits without establishing non-null contract for SAFECPP_NONNULL field 'this.a.p'}}
};

struct R41NestedUninitArr {
    R41UninitItem a[1];
};
struct BadCtorNestedUninitArray {
    R41NestedUninitArr in;
    BadCtorNestedUninitArray() {}  // expected-warning {{[null] constructor 'BadCtorNestedUninitArray' exits without establishing non-null contract for SAFECPP_NONNULL field 'this.in.a.p'}}
};

struct BadCtorArrayElemStaticCastNullAssign {
    R41DefaultItem a[1];
    BadCtorArrayElemStaticCastNullAssign() {  // expected-warning {{[null] constructor 'BadCtorArrayElemStaticCastNullAssign' exits without establishing non-null contract for SAFECPP_NONNULL field 'this.a.p'}}
        static_cast<int*&>(a[0].p) = nullptr;  // expected-warning {{[null] definite null pointer assignment to SAFECPP_NONNULL field 'p'}}
    }
};

void bad_array_elem_nonnull_field_mutable_ref_escape(R41ArrayOwner& o) {  // expected-warning {{[null] function 'bad_array_elem_nonnull_field_mutable_ref_escape' exits without upholding non-null contract for SAFECPP_NONNULL field 'o.a.p'}}
    r41_clear(o.a[0].p);
}

int bad_array_elem_nonnull_field_deref_after_clear(R41ArrayOwner& o) {  // expected-warning {{[null] function 'bad_array_elem_nonnull_field_deref_after_clear' exits without upholding non-null contract for SAFECPP_NONNULL field 'o.a.p'}}
    r41_clear(o.a[0].p);
    return *o.a[0].p;  // expected-warning {{[null] dereference of nullable pointer 'p' (from 'o.a.p') without null check}}
}

void bad_nonnull_global_array_elem_clear() {  // expected-warning {{[null] function 'bad_nonnull_global_array_elem_clear' exits without upholding non-null contract for SAFECPP_NONNULL field 'g_r41_arr.p'}}
    r41_clear(g_r41_arr[0].p);
}

int*& bad_nonnull_global_return_ref() {
    return g_r41_nn;  // expected-warning {{[null] escaping mutable reference to SAFECPP_NONNULL variable 'g_r41_nn'}}
}

int*& bad_nonnull_field_return_ref(R41Slot& s) {
    return s.p;  // expected-warning {{[null] escaping mutable reference to SAFECPP_NONNULL field 's.p'}}
}

int*& bad_nonnull_array_elem_return_ref(R41ArrayOwner& o) {
    return o.a[0].p;  // expected-warning {{[null] escaping mutable reference to SAFECPP_NONNULL field 'o.a.p'}}
}

int* const& ok_nonnull_global_return_const_ref() {
    return g_r41_nn;
}

struct R41BaseWithUninitArr {
    R41UninitItem a[1];
};
struct BadCtorDerivedOfBaseArray : R41BaseWithUninitArr {
    BadCtorDerivedOfBaseArray() {}  // expected-warning {{[null] constructor 'BadCtorDerivedOfBaseArray' exits without establishing non-null contract for SAFECPP_NONNULL field 'this.a.p'}}
};
struct OkCtorDerivedOfBaseArrayExplicitInit : R41BaseWithUninitArr {
    OkCtorDerivedOfBaseArrayExplicitInit() : R41BaseWithUninitArr{{{&g_r41_val}}} {}
};
struct R41BaseWithUserCtorArr {
    R41UninitItem a[1];
    R41BaseWithUserCtorArr() : a{{&g_r41_val}} {}
};
struct OkCtorDerivedOfBaseUserCtorArray : R41BaseWithUserCtorArr {
    OkCtorDerivedOfBaseUserCtorArray() {}
};

struct R41RepDiamondNN : RepLeftNN, RepRightNN {
    R41RepDiamondNN(int& x) : RepLeftNN(x), RepRightNN(x) {}
};
struct BadCtorArrayRepDiamond {
    R41RepDiamondNN a[1];
    explicit BadCtorArrayRepDiamond(int& x) : a{{x}} {  // expected-warning {{[null] constructor 'BadCtorArrayRepDiamond' exits without establishing non-null contract for SAFECPP_NONNULL field 'this.a.p'}}
        r41_clear(a[0].RepLeftNN::p);
        a[0].RepRightNN::p = &x;
    }
};

// -----------------------------------------------------------------------------
// 54. Placement-new buffer snapshots before initializer side effects
// -----------------------------------------------------------------------------

int ok_placement_new_buf_nulled_by_init() {
    alignas(int) unsigned char storage[sizeof(int)];
    void* buf = storage;
    int* p = new (buf) int((buf = nullptr, 7));  // expected-warning {{unsequenced modification and access to 'buf'}}
    return *p;
}

int bad_placement_new_buf_set_by_init() {
    alignas(int) unsigned char storage[sizeof(int)];
    void* buf = nullptr;
    int* p = new (buf) int((buf = storage, 7));  // expected-warning {{unsequenced modification and access to 'buf'}}
    return *p;  // expected-warning {{[null] definite null pointer dereference of 'p'}}
}

int bad_placement_new_buf_alias_mutated_by_init(int& x) {
    CastSlot s{&x}, t{&x};
    void* buf = &s;
    new (buf) CastSlot{(buf = &t, nullptr)};  // expected-warning {{unsequenced modification and access to 'buf'}}
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int bad_placement_new_buf_escaped_by_init_other(int& x) {
    CastSlot s{&x}, t{&x};
    void* buf = &s;
    new (buf) CastSlot{(buf = &t, nullptr)};  // expected-warning {{unsequenced modification and access to 'buf'}}
    // `buf = &t` escapes `t` to `void*`, so placement new soundly invalidates `t.p` as well.
    return *t.p;  // expected-warning {{[null] dereference of pointer 't.p' that may be null on at least one path}}
}

struct R42NonNullPlaceBox {
    int v = 0;
    static void* operator new(std::size_t, void* p SAFECPP_NONNULL) { return p; }
    static void operator delete(void*, void*) {}
};

void bad_custom_placement_new_nonnull_arg_mutated_by_init() {
    alignas(R42NonNullPlaceBox) unsigned char storage[sizeof(R42NonNullPlaceBox)];
    void* buf = nullptr;
    (void)new (buf) R42NonNullPlaceBox{(buf = storage, 7)};  // expected-warning {{unsequenced modification and access to 'buf'}} expected-warning {{[null] definite null pointer placement argument 1 to non-null parameter of 'operator new' of 'buf'}}
}

struct R42ObjPlaceBox {
    int v = 0;
    static void* operator new(std::size_t, CastSlot* s) {
        if (s) s->p = nullptr;
        return s;
    }
    static void operator delete(void*, CastSlot*) {}
};

int bad_custom_placement_new_obj_alias_mutated_by_init(int& x) {
    CastSlot s{&x}, t{&x};
    CastSlot* a = &s;
    (void)new (a) R42ObjPlaceBox{(a = &t, 7)};  // expected-warning {{unsequenced modification and access to 'a'}}
    return *s.p;  // expected-warning {{[null] dereference of pointer 's.p' that may be null on at least one path}}
}

int ok_custom_placement_new_obj_alias_mutated_by_init_other(int& x) {
    CastSlot s{&x}, t{&x};
    CastSlot* a = &s;
    (void)new (a) R42ObjPlaceBox{(a = &t, 7)};  // expected-warning {{unsequenced modification and access to 'a'}}
    return *t.p;
}

// -----------------------------------------------------------------------------
// 55. Constructor member-initializer CFG evaluation order
// -----------------------------------------------------------------------------

extern int g_r43_val;
extern int r43_consume(int* q SAFECPP_NONNULL);
extern int r43_consume2(int* q SAFECPP_NONNULL, int n);

struct OkCtorInitArgSideEffectBeforeCall {
    int* p;
    int n;
    OkCtorInitArgSideEffectBeforeCall() : p(nullptr), n(r43_consume((p = &g_r43_val, p))) {}
};

struct BadCtorInitArgSideEffectNullBeforeCall {
    int* p;
    int n;
    BadCtorInitArgSideEffectNullBeforeCall()
        : p(&g_r43_val),
          n(r43_consume((p = nullptr, p))) {}  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'r43_consume' of 'this.p'}}
};

struct OkCtorInitDerefAfterCommaAssign {
    int* p;
    int n;
    OkCtorInitDerefAfterCommaAssign() : p(nullptr), n(*(p = &g_r43_val, p)) {}
};

struct BadCtorInitDerefAfterCommaNull {
    int* p;
    int n;
    BadCtorInitDerefAfterCommaNull()
        : p(&g_r43_val),
          n(*(p = nullptr, p)) {}  // expected-warning {{[null] definite null pointer dereference of 'this.p'}}
};

struct BadCtorInitEarlierArgNullLaterMutated {
    int* p;
    int n;
    BadCtorInitEarlierArgNullLaterMutated()
        : p(nullptr),
          n(r43_consume2(p, (p = &g_r43_val, 0))) {}  // expected-warning {{unsequenced modification and access to 'p'}} expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'r43_consume2' of 'this.p'}}
};

struct OkCtorInitTernaryGuard {
    int n;
    explicit OkCtorInitTernaryGuard(int* q) : n(q ? *q : 0) {}
};

struct OkCtorInitCondCallAfterAssign {
    int* p;
    int n;
    explicit OkCtorInitCondCallAfterAssign(bool c)
        : p(nullptr), n(c ? r43_consume((p = &g_r43_val, p)) : 0) {}
};

struct R43AggNN {
    int* p SAFECPP_NONNULL;
    int n;
};
struct BadCtorInitAggEarlierElemNullLaterMutated {
    int* p;
    R43AggNN s;
    BadCtorInitAggEarlierElemNullLaterMutated()  // expected-warning {{[null] constructor 'BadCtorInitAggEarlierElemNullLaterMutated' exits without establishing non-null contract for SAFECPP_NONNULL field 'this.s.p'}}
        : p(nullptr),
          s{p, (p = &g_r43_val, 0)} {}  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'p' of 'this.p'}}
};

struct R43AggPlain {
    int* p;
    int n;
};
struct BadCtorInitPlainAggEarlierElemNullLaterMutated {
    int* p;
    R43AggPlain s;
    BadCtorInitPlainAggEarlierElemNullLaterMutated() : p(nullptr), s{p, (p = &g_r43_val, 0)} {
        (void)*s.p;  // expected-warning {{[null] definite null pointer dereference of 'this.s.p'}}
    }
};

// -----------------------------------------------------------------------------
// 56. Evaluation order & sub-CFG analysis for default args and default inits
// -----------------------------------------------------------------------------

int g_r44_val = 0;
int* g_r44_p = nullptr;
int r44_consume(int* p SAFECPP_NONNULL) { return *p; }
int r44_consume2(int* p SAFECPP_NONNULL, int) { return *p; }

void r44_target_bad(int n = r44_consume((g_r44_p = nullptr, g_r44_p))) { (void)n; }
void r44_target_ok(int n = r44_consume((g_r44_p = &g_r44_val, g_r44_p))) { (void)n; }
void r44_target_deref_bad(int n = *(g_r44_p = nullptr, g_r44_p)) { (void)n; }
void r44_target_deref_ok(int n = *(g_r44_p = &g_r44_val, g_r44_p)) { (void)n; }
void r44_target_ternary(int n = (g_r44_p ? *g_r44_p : 0)) { (void)n; }
void r44_target_twice(int n = r44_consume((g_r44_p = g_r44_p, g_r44_p))) { (void)n; }
int r44_nested_inner(int* p SAFECPP_NONNULL = (g_r44_p = nullptr, g_r44_p)) { return *p; }
void r44_target_nested(int n = r44_nested_inner()) { (void)n; }
void r44_target_ptr_ok(int* p SAFECPP_NONNULL = (g_r44_p = &g_r44_val, g_r44_p)) { (void)*p; }
void r44_target_ptr_cond_bad(int* p SAFECPP_NONNULL = (g_r44_p ? (g_r44_p = nullptr) : &g_r44_val)) { (void)*p; }
void r44_target_earlier_arg_bad(int n = r44_consume2(g_r44_p, (g_r44_p = &g_r44_val, 0))) { (void)n; }  // expected-warning {{unsequenced modification and access to 'g_r44_p'}}

void bad_r44_default_arg_call_side_effect_null() {
    g_r44_p = &g_r44_val;
    r44_target_bad();  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'r44_consume' of 'g_r44_p'}}
    (void)*g_r44_p;    // expected-warning {{[null] dereference of pointer 'g_r44_p' that may be null on at least one path}}
}

void ok_r44_default_arg_call_side_effect_nonnull() {
    g_r44_p = nullptr;
    r44_target_ok();
}

void bad_r44_default_arg_deref_side_effect_null() {
    g_r44_p = &g_r44_val;
    r44_target_deref_bad();  // expected-warning {{[null] definite null pointer dereference of 'g_r44_p'}}
}

void ok_r44_default_arg_deref_side_effect_nonnull() {
    g_r44_p = nullptr;
    r44_target_deref_ok();
}

void ok_r44_default_arg_ternary_guard() {
    g_r44_p = nullptr;
    r44_target_ternary();
}

void bad_r44_default_arg_twice_fresh_snapshot() {
    g_r44_p = &g_r44_val;
    r44_target_twice();
    g_r44_p = nullptr;
    r44_target_twice();  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'r44_consume' of 'g_r44_p'}}
}

void bad_r44_default_arg_nested_default_arg() {
    g_r44_p = &g_r44_val;
    r44_target_nested();  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'r44_nested_inner' of pointer expression}}
}

void ok_r44_default_arg_ptr_param_side_effect_nonnull() {
    g_r44_p = nullptr;
    r44_target_ptr_ok();
}

void bad_r44_default_arg_ptr_param_cond_mutates_cond() {
    g_r44_p = &g_r44_val;
    r44_target_ptr_cond_bad();  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'r44_target_ptr_cond_bad' of pointer expression}}
}

void bad_r44_default_arg_earlier_arg_null_later_mutated() {
    g_r44_p = nullptr;
    r44_target_earlier_arg_bad();  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'r44_consume2' of 'g_r44_p'}}
}

struct R44Fn {
    void operator()(int n = r44_consume((g_r44_p = nullptr, g_r44_p))) { (void)n; }
};
void bad_r44_default_arg_operator_call() {
    g_r44_p = &g_r44_val;
    R44Fn fn;
    fn();  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'r44_consume' of 'g_r44_p'}}
}

struct R44DefaultInitBadCtor {
    int* p = &g_r44_val;
    int n = r44_consume((p = nullptr, p));  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'r44_consume' of 'this.p'}}
    R44DefaultInitBadCtor() {}
};

struct R44DefaultInitOkCtor {
    int* p = nullptr;
    int n = r44_consume((p = &g_r44_val, p));
    R44DefaultInitOkCtor() {}
};

struct R44DefaultInitBadAgg {
    int* p = &g_r44_val;
    int n = r44_consume((p = nullptr, p));
};
struct R44DefaultInitOkAgg {
    int* p = nullptr;
    int n = r44_consume((p = &g_r44_val, p));
};
void test_r44_default_init_agg() {
    R44DefaultInitBadAgg bad{};  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'r44_consume' of 'this.p'}}
    R44DefaultInitOkAgg ok{};
    (void)bad;
    (void)ok;
}

// -----------------------------------------------------------------------------
// 57. Namespace-scope initializer CFG order & exceptional-exit contract checks
// -----------------------------------------------------------------------------

int g_r45_val = 0;
int* g_r45_p = nullptr;
int* g_r45_nn SAFECPP_NONNULL = &g_r45_val;
int r45_consume(int* q SAFECPP_NONNULL) { return *q; }
void r45_clear(int*& p) { p = nullptr; }
void r45_clear_ne(int*& p) noexcept { p = nullptr; }
extern void r45_may_throw();
[[noreturn]] extern void r45_abort_noexcept() noexcept;
[[noreturn]] extern void r45_fail_may_throw();

int g_r45_ok_init = r45_consume((g_r45_p = &g_r45_val, g_r45_p));
int g_r45_bad_init = r45_consume((g_r45_p = &g_r45_val, g_r45_p = nullptr, g_r45_p));  // expected-warning {{[null] definite null pointer argument 1 to non-null parameter of 'r45_consume' of 'g_r45_p'}}
int* g_r45_nn_ok SAFECPP_NONNULL = (g_r45_p = &g_r45_val, g_r45_p);
int* g_r45_nn_bad SAFECPP_NONNULL = (g_r45_p = &g_r45_val, g_r45_p = nullptr, g_r45_p);  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL variable 'g_r45_nn_bad' of 'g_r45_p'}}
int g_r45_bad_escape = (r45_clear_ne(g_r45_nn), 0);  // expected-warning {{[null] initializer for 'g_r45_bad_escape' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r45_nn'}}
int g_r45_ok_escape_restored = (r45_clear_ne(g_r45_nn), g_r45_nn = &g_r45_val, 0);
int g_r45_bad_throw = (r45_clear_ne(g_r45_nn), throw 0, 0);  // expected-warning {{[null] initializer for 'g_r45_bad_throw' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r45_nn'}}

struct R45FieldOkInit {
    int* p SAFECPP_NONNULL = (g_r45_p = &g_r45_val, g_r45_p);
};

struct R45Box {
    int* p SAFECPP_NONNULL = &g_r45_val;
    void break_and_throw() {  // expected-warning {{[null] function 'break_and_throw' exits without upholding non-null contract for SAFECPP_NONNULL field 'this.p'}}
        r45_clear_ne(p);
        throw 0;
    }
};

void bad_r45_throwing_clear_restored() {  // expected-warning {{[null] function 'bad_r45_throwing_clear_restored' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r45_nn'}}
    r45_clear(g_r45_nn);
    g_r45_nn = &g_r45_val;
}

void bad_r45_clear_global_then_throw() {  // expected-warning {{[null] function 'bad_r45_clear_global_then_throw' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r45_nn'}}
    r45_clear_ne(g_r45_nn);
    throw 0;
}

void bad_r45_clear_field_then_throw(R45Box& b) {  // expected-warning {{[null] function 'bad_r45_clear_field_then_throw' exits without upholding non-null contract for SAFECPP_NONNULL field 'b.p'}}
    r45_clear_ne(b.p);
    throw 0;
}

void ok_r45_clear_global_restored_in_throw_operand() {
    r45_clear_ne(g_r45_nn);
    throw (g_r45_nn = &g_r45_val, 0);
}

struct OkR45CtorClearSelfThenThrow {
    int* self_p SAFECPP_NONNULL;
    OkR45CtorClearSelfThenThrow() : self_p(&g_r45_val) {
        r45_clear_ne(self_p);
        throw 0;
    }
};

struct BadR45CtorClearParamThenThrow {
    int* self_p SAFECPP_NONNULL;
    explicit BadR45CtorClearParamThenThrow(R45Box& b) : self_p(&g_r45_val) {  // expected-warning {{[null] function 'BadR45CtorClearParamThenThrow' exits without upholding non-null contract for SAFECPP_NONNULL field 'b.p'}}
        r45_clear_ne(b.p);
        throw 0;
    }
};

struct BadR45CtorClearGlobalThenThrow {
    int* self_p SAFECPP_NONNULL;
    BadR45CtorClearGlobalThenThrow() : self_p(&g_r45_val) {  // expected-warning {{[null] function 'BadR45CtorClearGlobalThenThrow' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r45_nn'}}
        r45_clear_ne(g_r45_nn);
        throw 0;
    }
};

struct BadR45CtorInitClearGlobalThenThrow {
    int n;
    int* self_p SAFECPP_NONNULL;
    BadR45CtorInitClearGlobalThenThrow()  // expected-warning {{[null] function 'BadR45CtorInitClearGlobalThenThrow' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r45_nn'}}
        : n((r45_clear_ne(g_r45_nn), throw 0, 0)), self_p(&g_r45_val) {}
};

struct OkR45CtorInitClearGlobalRestoredInBody {
    int n;
    int* self_p SAFECPP_NONNULL;
    OkR45CtorInitClearGlobalRestoredInBody()
        : n((r45_clear_ne(g_r45_nn), 0)), self_p(&g_r45_val) {
        g_r45_nn = &g_r45_val;
    }
};

void ok_r45_try_clear_throw_catch_restore() {
    try {
        r45_clear_ne(g_r45_nn);
        throw 0;
    } catch (...) {
        g_r45_nn = &g_r45_val;
    }
}

void bad_r45_try_clear_throw_catch_no_restore() {  // expected-warning {{[null] function 'bad_r45_try_clear_throw_catch_no_restore' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r45_nn'}}
    try {
        r45_clear_ne(g_r45_nn);
        throw 0;
    } catch (...) {
    }
}

void ok_r45_try_clear_may_throw_catch_restore() {
    try {
        r45_clear_ne(g_r45_nn);
        r45_may_throw();
        g_r45_nn = &g_r45_val;
    } catch (...) {
        g_r45_nn = &g_r45_val;
    }
}

void bad_r45_try_clear_may_throw_catch_no_restore() {  // expected-warning {{[null] function 'bad_r45_try_clear_may_throw_catch_no_restore' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r45_nn'}}
    try {
        r45_clear_ne(g_r45_nn);
        r45_may_throw();
        g_r45_nn = &g_r45_val;
    } catch (...) {
    }
}

void bad_r45_clear_ne_then_may_throw_then_restore() {  // expected-warning {{[null] function 'bad_r45_clear_ne_then_may_throw_then_restore' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r45_nn'}}
    r45_clear_ne(g_r45_nn);
    r45_may_throw();
    g_r45_nn = &g_r45_val;
}

void ok_r45_clear_then_noexcept_noreturn() {
    r45_clear_ne(g_r45_nn);
    if (!g_r45_nn) r45_abort_noexcept();
}

void bad_r45_clear_then_throwing_noreturn() {  // expected-warning {{[null] function 'bad_r45_clear_then_throwing_noreturn' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r45_nn'}}
    r45_clear_ne(g_r45_nn);
    if (!g_r45_nn) r45_fail_may_throw();
}

void r45_def_throw(int n = (r45_clear_ne(g_r45_nn), throw 0, 0)) { (void)n; }
void bad_r45_default_arg_clear_then_throw() {  // expected-warning {{[null] function 'bad_r45_default_arg_clear_then_throw' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r45_nn'}}
    r45_def_throw();
}

void ok_r45_try_default_arg_catch_restore() {
    try {
        r45_def_throw();
    } catch (...) {
        g_r45_nn = &g_r45_val;
    }
}

void bad_r45_try_default_arg_catch_no_restore() {  // expected-warning {{[null] function 'bad_r45_try_default_arg_catch_no_restore' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r45_nn'}}
    try {
        r45_def_throw();
    } catch (...) {
    }
}

struct R45AggDefInitThrow {
    int n = (r45_clear_ne(g_r45_nn), throw 0, 0);
};
void bad_r45_agg_default_init_clear_then_throw() {  // expected-warning {{[null] function 'bad_r45_agg_default_init_clear_then_throw' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r45_nn'}}
    R45AggDefInitThrow s{};
    (void)s;
}

typedef void (*R45NoRetMayThrow)() __attribute__((noreturn));
typedef void (*R45NoRetNoExcept)() noexcept __attribute__((noreturn));
extern R45NoRetMayThrow g_r45_nr_fp SAFECPP_NONNULL;
extern R45NoRetNoExcept g_r45_nr_ne_fp SAFECPP_NONNULL;

void bad_r45_clear_then_indirect_throwing_noreturn() {  // expected-warning {{[null] function 'bad_r45_clear_then_indirect_throwing_noreturn' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r45_nn'}}
    r45_clear_ne(g_r45_nn);
    if (!g_r45_nn) g_r45_nr_fp();
}

void ok_r45_clear_then_indirect_noexcept_noreturn() {
    r45_clear_ne(g_r45_nn);
    if (!g_r45_nn) g_r45_nr_ne_fp();
}

// --- Section 58: Round 46 — implicit destructor contract re-dirtying & this-dependent field inits ---
int g_r46_val = 46;
int* g_r46_nn SAFECPP_NONNULL = &g_r46_val;
int* g_r46_nn2 SAFECPP_NONNULL = &g_r46_val;

struct R46Box {
    int* p SAFECPP_NONNULL = &g_r46_val;
};

struct R46Reset {
    int*& p;
    void clear() const { p = nullptr; }
    ~R46Reset() { p = nullptr; }
};

struct R46Wrapper {
    R46Reset inner;
};

struct R46Other {
    int x = 0;
    void noop() {}
};

struct R46WrapperSplit {
    R46Reset inner;
    R46Other other;
};

struct R46PtrReset {
    int** pp;
    ~R46PtrReset() {
        if (pp) *pp = nullptr;
    }
};

struct R46VoidPtrReset {
    void* vp;
    ~R46VoidPtrReset() {
        if (vp) *static_cast<int**>(vp) = nullptr;
    }
};

struct R46OpaqueReset {
    int*& p;
    explicit R46OpaqueReset(int*& q) : p(q) {}
    ~R46OpaqueReset() { p = nullptr; }
};

struct R46MemberBindReset {
    int** pp = nullptr;
    void bind(int*& q) { pp = &q; }
    ~R46MemberBindReset() {
        if (pp) *pp = nullptr;
    }
};

struct R46TrivialRef {
    int*& p;
    void clear_const() const noexcept { p = nullptr; }
};

struct R46Guard {
    ~R46Guard();
};

struct R46GuardValArg {
    explicit R46GuardValArg(int*) {}
    ~R46GuardValArg();
};

void bad_r46_agg_reset_dtor_after_restore() {  // expected-warning {{[null] function 'bad_r46_agg_reset_dtor_after_restore' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    R46Reset r{g_r46_nn};
    g_r46_nn = &g_r46_val;
}

void bad_r46_agg_reset_field_after_restore(R46Box& box) {  // expected-warning {{[null] function 'bad_r46_agg_reset_field_after_restore' exits without upholding non-null contract for SAFECPP_NONNULL field 'box.p'}}
    R46Reset r{box.p};
    box.p = &g_r46_val;
}

void bad_r46_agg_reset_throw_after_restore() {  // expected-warning {{[null] function 'bad_r46_agg_reset_throw_after_restore' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    R46Reset r{g_r46_nn};
    g_r46_nn = &g_r46_val;
    throw 0;
}

void bad_r46_agg_reset_return_after_restore(bool early) {  // expected-warning {{[null] function 'bad_r46_agg_reset_return_after_restore' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    R46Reset r{g_r46_nn};
    g_r46_nn = &g_r46_val;
    if (early) return;
}

void bad_r46_nested_wrapper_reset_dtor() {  // expected-warning {{[null] function 'bad_r46_nested_wrapper_reset_dtor' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    R46Wrapper w{{g_r46_nn}};
    g_r46_nn = &g_r46_val;
}

void bad_r46_ptr_reset_dtor() {  // expected-warning {{[null] function 'bad_r46_ptr_reset_dtor' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    R46PtrReset r{&g_r46_nn};
    g_r46_nn = &g_r46_val;
}

void bad_r46_void_ptr_reset_dtor() {  // expected-warning {{[null] function 'bad_r46_void_ptr_reset_dtor' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    R46VoidPtrReset r{&g_r46_nn};
    g_r46_nn = &g_r46_val;
}

void bad_r46_opaque_ctor_reset_dtor() {  // expected-warning {{[null] function 'bad_r46_opaque_ctor_reset_dtor' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    R46OpaqueReset r(g_r46_nn);
    g_r46_nn = &g_r46_val;
}

void bad_r46_member_bind_reset_dtor() {  // expected-warning {{[null] function 'bad_r46_member_bind_reset_dtor' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    R46MemberBindReset r;
    r.bind(g_r46_nn);
    g_r46_nn = &g_r46_val;
}

void bad_r46_copy_ctor_reset_dtor() {  // expected-warning {{[null] function 'bad_r46_copy_ctor_reset_dtor' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    R46Reset r1{g_r46_nn};
    R46Reset r2(r1);
    g_r46_nn = &g_r46_val;
    (void)r2;
}

void bad_r46_copy_assign_ptr_reset_dtor() {  // expected-warning {{[null] function 'bad_r46_copy_assign_ptr_reset_dtor' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    R46PtrReset r1{&g_r46_nn};
    R46PtrReset r2{nullptr};
    r2 = r1;
    g_r46_nn = &g_r46_val;
}

void bad_r46_temp_reset_dtor_after_restore() {  // expected-warning {{[null] function 'bad_r46_temp_reset_dtor_after_restore' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    ((void)R46Reset{g_r46_nn}, g_r46_nn = &g_r46_val);
}

void bad_r46_explicit_dtor_after_restore() {  // expected-warning {{[null] function 'bad_r46_explicit_dtor_after_restore' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    R46Reset r{g_r46_nn};
    g_r46_nn = &g_r46_val;
    r.~R46Reset();
}

void bad_r46_delete_reset_after_restore() {  // expected-warning {{[null] function 'bad_r46_delete_reset_after_restore' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    R46Reset* p = new R46Reset{g_r46_nn};
    g_r46_nn = &g_r46_val;
    delete p;
}

void bad_r46_trivial_ref_const_method_after_restore() {  // expected-warning {{[null] function 'bad_r46_trivial_ref_const_method_after_restore' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    R46TrivialRef r{g_r46_nn};
    g_r46_nn = &g_r46_val;
    r.clear_const();
}

void bad_r46_unique_ptr_reset_dtor_after_restore() {  // expected-warning {{[null] function 'bad_r46_unique_ptr_reset_dtor_after_restore' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    std::unique_ptr<R46Reset> u(new R46Reset{g_r46_nn});
    g_r46_nn = &g_r46_val;
}

void bad_r46_wrapper_split_inner_clear() {  // expected-warning {{[null] function 'bad_r46_wrapper_split_inner_clear' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    R46WrapperSplit w{{g_r46_nn}, {}};
    g_r46_nn = &g_r46_val;
}

void ok_r46_trivial_ref_restored() {
    R46TrivialRef r{g_r46_nn};
    g_r46_nn = &g_r46_val;
}

void ok_r46_unrelated_guard_dtor_after_restore() {
    R46Guard guard;
    r45_clear_ne(g_r46_nn);
    g_r46_nn = &g_r46_val;
}

void ok_r46_guard_value_arg_after_restore() {
    R46GuardValArg guard(g_r46_nn);
    g_r46_nn = &g_r46_val;
}

void ok_r46_nested_scope_reset_then_restore() {
    {
        R46Reset r{g_r46_nn};
    }
    g_r46_nn = &g_r46_val;
}

void ok_r46_temp_reset_destroyed_before_restore() {
    (void)R46Reset{g_r46_nn};
    g_r46_nn = &g_r46_val;
}

void ok_r46_trivial_ref_clear_then_restore() {
    R46TrivialRef r{g_r46_nn};
    r.clear_const();
    g_r46_nn = &g_r46_val;
}

void ok_r46_wrapper_split_other_noop_after_restore() {
    struct TrivialSplit {
        R46TrivialRef ref;
        R46Other other;
    };
    TrivialSplit w{{g_r46_nn}, {}};
    g_r46_nn = &g_r46_val;
    w.other.noop();
}

void ok_r46_try_reset_catch_restore() {
    try {
        R46Reset r{g_r46_nn};
        throw 0;
    } catch (...) {
        g_r46_nn = &g_r46_val;
    }
}

void ok_r46_nested_scope_reset_then_throw() {
    {
        R46Reset r{g_r46_nn};
    }
    g_r46_nn = &g_r46_val;
    throw 0;
}

void bad_r46_ptr_reset_field_assign_after_restore() {  // expected-warning {{[null] function 'bad_r46_ptr_reset_field_assign_after_restore' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    R46PtrReset r{nullptr};
    r.pp = &g_r46_nn;  // expected-warning {{[null] escaping mutable address of SAFECPP_NONNULL variable 'g_r46_nn'}}
    g_r46_nn = &g_r46_val;
}

struct R46DepOkCtor {
    int* p;
    int* q SAFECPP_NONNULL = p;
    R46DepOkCtor() : p(&g_r46_val) {}
};

struct R46DepBadCtorNull {
    int* p;
    int* q SAFECPP_NONNULL = p;  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'q'}}
    R46DepBadCtorNull() : p(nullptr) {}  // expected-warning {{[null] constructor 'R46DepBadCtorNull' exits without establishing non-null contract for SAFECPP_NONNULL field 'q'}}
};

struct R46DepBadCtorUninit {
    int* p;
    int* q SAFECPP_NONNULL = p;  // expected-warning {{[null] initialization of SAFECPP_NONNULL field 'q' of unchecked pointer 'this.p'}} expected-warning {{field 'p' is uninitialized when used here}}
    R46DepBadCtorUninit() {}  // expected-note {{during field initialization in this constructor}}
};

struct R46DepBadDefaulted {
    int* p = nullptr;
    int* q SAFECPP_NONNULL = p;  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'q'}}
};

void bad_r46_use_defaulted_dep() {
    R46DepBadDefaulted d;
    (void)d;
}

void bad_r46_value_init_defaulted_dep() {
    R46DepBadDefaulted d{};  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'q'}}
    (void)d;
}

struct R46AggDep {
    int* p;
    int* q SAFECPP_NONNULL = p;
};

void ok_r46_agg_dep_nonnull() {
    R46AggDep ok{&g_r46_val};
    (void)ok;
}

void bad_r46_agg_dep_null() {
    R46AggDep bad{nullptr};  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'q'}}
    (void)bad;
}

struct R46AggDepChain {
    int* p;
    int* q SAFECPP_NONNULL = p;
    int* r SAFECPP_NONNULL = q;
};

void ok_r46_agg_dep_chain_nonnull() {
    R46AggDepChain ok{&g_r46_val};
    (void)ok;
}

struct R46DepBadIndepField {
    int* p = nullptr;
    int* q SAFECPP_NONNULL = nullptr;  // expected-warning {{[null] definite null pointer initialization of SAFECPP_NONNULL field 'q'}}
};

struct R46DepNestedLocalThisIndep {
    int* q SAFECPP_NONNULL = []() -> int* {  // expected-warning {{[null] initialization of SAFECPP_NONNULL field 'q' of unchecked pointer}}
        struct Local {
            int* x = nullptr;
            int* f() { return this->x; }
        };
        return Local{}.f();
    }();
};

void r46_ne_def_throw(int = (throw 0, 0)) noexcept;
void r46_ne_def_trivial(int = 0) noexcept;

void bad_r46_clear_before_ne_def_throw() {  // expected-warning {{[null] function 'bad_r46_clear_before_ne_def_throw' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    r45_clear_ne(g_r46_nn);
    r46_ne_def_throw();
    g_r46_nn = &g_r46_val;
}

void ok_r46_clear_before_ne_trivial_def_arg() {
    r45_clear_ne(g_r46_nn);
    r46_ne_def_trivial();
    g_r46_nn = &g_r46_val;
}

void bad_r46_agg_reset_may_throw_after_restore() {  // expected-warning {{[null] function 'bad_r46_agg_reset_may_throw_after_restore' exits without upholding non-null contract for SAFECPP_NONNULL variable 'g_r46_nn'}}
    R46Reset r{g_r46_nn};
    g_r46_nn = &g_r46_val;
    r45_may_throw();
}
