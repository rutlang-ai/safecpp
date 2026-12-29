#include "safecpp/tagged_union.h"

using safecpp::tagged_union;

namespace std {
enum class byte : unsigned char {};
template <class To, class From>
To bit_cast(const From&);
template <class T>
struct _tc_rm_ref {
    using type = T;
};
template <class T>
struct _tc_rm_ref<T&> {
    using type = T;
};
template <class T>
struct _tc_rm_ref<T&&> {
    using type = T;
};
template <class T>
typename _tc_rm_ref<T>::type&& move(T&& t) noexcept {
    return static_cast<typename _tc_rm_ref<T>::type&&>(t);
}
template <class T>
T&& forward(typename _tc_rm_ref<T>::type& t) noexcept {
    return static_cast<T&&>(t);
}
template <class T>
constexpr const T& as_const(T& t) noexcept {
    return t;
}
}

using size_t = __SIZE_TYPE__;

void global_new_effect();
alignas(16) static unsigned char global_new_effect_storage[1024];
void* operator new(size_t) {
    global_new_effect();
    return global_new_effect_storage;
}

struct PlacementTarget {
    int v;
    explicit PlacementTarget(int x) noexcept : v(x) {}
    ~PlacementTarget() noexcept {}
    static void* operator new(size_t, void* p) noexcept { return p; }
    static void operator delete(void*, void*) noexcept {}
};

// ============================================================================
// Part A: Untagged union active-member tracking
// ============================================================================

union RawPair {
    int a;
    float b;
};

union AggregateInitUnion {
    int a;
    float b;
};
struct AggregateInitHolder {
    AggregateInitUnion u;
    int n;
};
struct AggregateInitHolderWithDefault {
    AggregateInitUnion u;
    int n;
    int fallback = 0;
};

union BaseDefaultInitUnion {
    int a;
    float b;
};
struct BaseDefaultInitBase {
    BaseDefaultInitUnion u;
};
struct BaseDefaultInitGood : BaseDefaultInitBase {
    int n = u.a;
};
constexpr BaseDefaultInitGood base_default_init_uses_active_base_union{{{.a = 42}}};
static_assert(base_default_init_uses_active_base_union.n == 42);
struct BaseDefaultInitWrapper {
    BaseDefaultInitGood inner;
};
constexpr BaseDefaultInitWrapper nested_base_default_init_uses_active_union{{{{.a = 42}}}};
static_assert(nested_base_default_init_uses_active_union.inner.n == 42);
int ok_base_default_init_copies_source_union() {
    BaseDefaultInitBase source{{.a = 42}};
    BaseDefaultInitGood h{source};
    return h.n;
}

struct BaseDefaultInitBad : BaseDefaultInitBase {
    int n = u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
};
int bad_base_default_init_reads_inactive_base_union() {
    BaseDefaultInitBad h{{{.a = 42}}};
    return h.n;
}

int ok_aggregate_init_reads_earlier_field() {
    AggregateInitHolder h{{.a = 42}, h.u.a};
    return h.n;
}

int ok_aggregate_init_reads_earlier_field_with_default() {
    AggregateInitHolderWithDefault h{{.a = 42}, h.u.a};
    return h.n;
}

int bad_aggregate_init_reads_inactive_earlier_field() {
    AggregateInitHolder h{{.a = 42}, static_cast<int>(h.u.b)};  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return h.n;
}

union AggregateArrayUnion {
    int scalar;
    int values[2];
    float other;
};
float bad_array_union_init_inactive_read() {
    AggregateArrayUnion value{.values = {42, 43}};
    return value.other;  // expected-warning {{[type] union type confusion: reading inactive member 'other' (active member is 'values')}}
}

struct GlobalDtorA {
    int x;
    ~GlobalDtorA() {}
};
struct GlobalDtorB {
    int x;
};
union GlobalDtorUnion {
    GlobalDtorA a;
    GlobalDtorB b;
    GlobalDtorUnion() : a{} {}
    ~GlobalDtorUnion() {}
};
static GlobalDtorUnion global_dtor_union;

int bad_global_read_after_destructor() {
    global_dtor_union.a.x = 1;
    global_dtor_union.a.~GlobalDtorA();
    return global_dtor_union.a.x;  // expected-warning {{[type] read from uninitialized union member 'a'}}
}

int ok_union_write_read() {
    RawPair u;
    u.a = 42;
    return u.a;
}

float ok_union_switch_member() {
    RawPair u;
    u.a = 1;
    u.b = 2.5f;
    return u.b;
}

constexpr int ok_union_copy_temporary() {
    RawPair u{.a = 42};
    return RawPair{u}.a;
}
static_assert(ok_union_copy_temporary() == 42);

float bad_union_copy_temporary_inactive() {
    RawPair u{.a = 42};
    return RawPair{u}.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_union_uninit() {
    RawPair u;
    return u.a;  // expected-warning {{[type] read from uninitialized union member 'a'}}
}

float bad_union_inactive() {
    RawPair u;
    u.a = 7;
    return u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_union_after_switch() {
    RawPair u;
    u.a = 7;
    u.b = 3.0f;
    return u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

int ok_union_init_list() {
    RawPair u{9};
    return u.a;
}

float ok_union_designated_init() {
    RawPair u{.b = 1.5f};
    return u.b;
}

int ok_union_value_init() {
    RawPair u{};
    return u.a;
}

float bad_union_value_init_wrong_member() {
    RawPair u{};
    return u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

union DefaultInitUnion {
    int a;
    float b = 3.0f;
};

float ok_union_default_member_init() {
    DefaultInitUnion u;
    return u.b;
}

int bad_union_default_member_init_wrong() {
    DefaultInitUnion u;
    return u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

union DmiCopyUnion {
    int a;
    float b;
};
struct DmiCopyGood {
    DmiCopyUnion u{.a = 42};
    DmiCopyUnion v = u;
    int n = v.a;
};
constexpr DmiCopyGood dmi_copy_preserves_aggregate_union_facts{};
static_assert(dmi_copy_preserves_aggregate_union_facts.n == 42);

struct DmiCopyBad {
    DmiCopyUnion u{.a = 42};
    DmiCopyUnion v = u;
    float n = v.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
};
DmiCopyBad dmi_copy_bad_instance{};

struct DmiCopyEnclosingSource {
    DmiCopyUnion source;
    struct Nested {
        DmiCopyUnion value;
        DmiCopyUnion copied = value;
        int n = copied.a;
    };
    Nested make() {
        source.a = 17;
        return Nested{source};
    }
};
int ok_dmi_copy_preserves_enclosing_source_facts() {
    DmiCopyEnclosingSource outer{};
    return outer.make().n;
}
int ok_dmi_copy_preserves_named_source_facts() {
    DmiCopyUnion source{.a = 23};
    return DmiCopyEnclosingSource::Nested{source}.n;
}

struct ReseedA {
    int x;
};
struct ReseedB {
    int x;
};
union ReseedUnion {
    ReseedA a;
    ReseedB b;
};
struct ReseedCisGood {
    ReseedUnion u{.a = {42}};
    int n = u.b.x;
};
int ok_reseed_keeps_valid_cis() {
    ReseedCisGood h{};
    return h.n;
}

struct ReseedAfterDtorBad {
    ReseedUnion u{.a = {42}};
    int n = (u.a.~ReseedA(), 0);
};
int bad_reseed_after_dmi_ends_union_lifetime() {
    ReseedAfterDtorBad h{};
    return h.u.a.x;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

union NonTrivialU {
    PlacementTarget obj;
    int raw;
    NonTrivialU() noexcept {}
    ~NonTrivialU() noexcept {}
};

int ok_placement_new_and_dtor() {
    NonTrivialU u;
    new (&u.obj) PlacementTarget(55);
    int v = u.obj.v;
    u.obj.~PlacementTarget();
    return v;
}

int bad_read_after_dtor() {
    NonTrivialU u;
    new (&u.obj) PlacementTarget(55);
    u.obj.~PlacementTarget();
    return u.obj.v;  // expected-warning {{[type] read from uninitialized union member 'obj'}}
}

int bad_read_other_after_placement_new() {
    NonTrivialU u;
    new (&u.obj) PlacementTarget(55);
    return u.raw;  // expected-warning {{[type] union type confusion: reading inactive member 'raw' (active member is 'obj')}}
}

int ok_join_same_member(bool cond) {
    RawPair u;
    if (cond) {
        u.a = 1;
    } else {
        u.a = 2;
    }
    return u.a;
}

int bad_join_conflicting_members(bool cond) {
    RawPair u;
    if (cond) {
        u.a = 1;
    } else {
        u.b = 2.0f;
    }
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_join_partial_init(bool cond) {
    RawPair u;
    if (cond) {
        u.a = 1;
    }
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_early_return_keeps_active(bool bail) {
    RawPair u;
    u.a = 5;
    if (bail) return 0;
    return u.a;
}

int bad_loop_switches_member(int n) {
    RawPair u;
    u.a = 1;
    for (int i = 0; i < n; ++i) {
        u.b = static_cast<float>(i);
    }
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_param_union(const RawPair& u) {
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_ptr_union_switch(RawPair* u) {
    u->a = 1;
    return static_cast<int>(u->b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

void read_const_union(const RawPair&);
void mutate_union(RawPair&);

int ok_const_ref_keeps_active() {
    RawPair u;
    u.a = 10;
    read_const_union(u);
    return u.a;
}

int bad_nonconst_call_invalidates() {
    RawPair u;
    u.a = 10;
    mutate_union(u);
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_addr_of_union_escapes() {
    RawPair u;
    u.a = 10;
    RawPair* p = &u;
    (void)p;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_addr_of_member_escapes() {
    RawPair u;
    u.a = 10;
    int* p = &u.a;
    (void)p;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_nonconst_ref_alias_escapes() {
    RawPair u;
    u.a = 10;
    RawPair& r = u;
    (void)r;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_compound_assign_uninit() {
    RawPair u;
    u.a += 1;  // expected-warning {{[type] read from uninitialized union member 'a'}}
    return u.a;  // expected-warning {{[type] read from uninitialized union member 'a'}}
}

int ok_compound_assign_active() {
    RawPair u;
    u.a = 1;
    u.a += 2;
    ++u.a;
    return u.a;
}

struct HolderNamed {
    int tag;
    RawPair u;
};

int bad_named_member_union() {
    HolderNamed h;
    h.u.a = 1;
    return static_cast<int>(h.u.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

struct HolderAnon {
    int tag;
    union {
        int a;
        float b;
    };
};

int bad_anon_member_union() {
    HolderAnon h;
    h.a = 1;
    return static_cast<int>(h.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_local_anon_union() {
    union {
        int a;
        float b;
    };
    a = 1;
    return static_cast<int>(b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

struct PayloadS {
    int x;
    int y;
};

union StructAndBuf {
    PayloadS s;
    char buf[8];
};

int ok_subobject_write_activates_trivial_struct() {
    StructAndBuf u;
    u.s.x = 1;
    return u.s.x;
}

char bad_array_member_read_inactive() {
    StructAndBuf u;
    u.s = PayloadS{1, 2};
    return u.buf[0];  // expected-warning {{[type] union type confusion: reading inactive member 'buf' (active member is 's')}}
}

char ok_array_member_write_activates_scalar_array() {
    StructAndBuf u;
    u.buf[0] = 'x';
    return u.buf[0];
}

char ok_array_member_read_active() {
    StructAndBuf u{.buf = {'x'}};
    return u.buf[0];
}

// Standard-layout common initial sequence (CIS)
struct CisHdr {
    int kind;
    int len;
};

struct CisMsgA {
    int kind;
    int a_val;
};

struct CisMsgB {
    int kind;
    float b_val;
};

struct CisNestedA {
    CisHdr hdr;
    int extra_a;
};

struct CisNestedB {
    CisHdr hdr;
    float extra_b;
};

union CisUnion {
    CisMsgA a;
    CisMsgB b;
};

union CisNestedUnion {
    CisNestedA a;
    CisNestedB b;
};

int ok_cis_read() {
    CisUnion u;
    u.a = CisMsgA{1, 99};
    return u.b.kind;
}

int bad_cis_read_maybe_uninitialized(bool initialize) {
    CisUnion u;
    if (initialize) u.a = CisMsgA{1, 99};
    return u.b.kind;  // expected-warning {{[type] unproven active union member 'b' on read}}
}

int ok_cis_read_initialized_on_every_path(bool choose_a) {
    CisUnion u;
    if (choose_a) {
        u.a = CisMsgA{1, 99};
    } else {
        u.b = CisMsgB{2, 3.0f};
    }
    return u.b.kind;
}

float bad_cis_read_past_prefix() {
    CisUnion u;
    u.a = CisMsgA{1, 99};
    return u.b.b_val;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_cis_nested_read() {
    CisNestedUnion u;
    u.a = CisNestedA{{2, 16}, 42};
    return u.b.hdr.len;
}

int ok_cis_param_universal(const CisUnion& u) {
    return u.a.kind;
}

int bad_cis_param_past_prefix(const CisUnion& u) {
    return u.a.a_val;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_cis_uninit() {
    CisUnion u;
    return u.a.kind;  // expected-warning {{[type] read from uninitialized union member 'a'}}
}

struct NonStdA {
    int kind;
private:
    int secret = 0;
};

struct NonStdB {
    int kind;
    float other;
};

union NonStdUnion {
    NonStdA a;
    NonStdB b;
};

int bad_non_std_layout_cis() {
    NonStdUnion u{.a = NonStdA{}};
    return u.b.kind;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

size_t ok_unevaluated_sizeof() {
    RawPair u;
    return sizeof(u.b);
}

[[clang::annotate("safecpp.type_confusion_tcb")]] int ok_tcb_union(const RawPair& u) {
    return u.a;
}

enum class SafeTag { Int, Float };
int ok_safecpp_tagged_union() {
    tagged_union<SafeTag, int, float> u;
    u.emplace<0>(42);
    return u.visit([](auto v) { return static_cast<int>(v); });
}

template <typename U>
int template_union_read(U& u) {
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int instantiate_template_union(RawPair& u) {
    return template_union_read(u);
}

#define READ_B(u) ((u).b)
float bad_macro_union_read() {
    RawPair u;
    u.a = 1;
    return READ_B(u);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

// ============================================================================
// Part B: Unsafe downcasts & unrelated record pointer casts
// ============================================================================

enum class NodeKind { Base, Derived, Other };

struct Base {
    NodeKind kind;
    int opcode;
    SAFECPP_TYPE_TAG int tagged_code;

    virtual ~Base() = default;

    SAFECPP_TYPE_GUARD(Derived) bool is_derived() const;
    SAFECPP_TYPE_TAG NodeKind get_kind() const { return kind; }
};

struct Derived : Base {
    int extra = 10;
};

struct Other : Base {
    float value = 2.0f;
};

constexpr Derived* ok_null_static_downcast() {
    return static_cast<Derived*>(static_cast<Base*>(nullptr));
}
static_assert(ok_null_static_downcast() == nullptr);

constexpr Base* null_base_pointer = nullptr;
constexpr Derived* ok_null_static_downcast_from_constexpr_pointer() {
    return static_cast<Derived*>(null_base_pointer);
}
static_assert(ok_null_static_downcast_from_constexpr_pointer() == nullptr);

SAFECPP_TYPE_GUARD(Derived) bool check_is_derived(const Base* b);

struct SecondBase {
    int pad = 0;
    NodeKind kind = NodeKind::Derived;
    virtual ~SecondBase() = default;
};

struct MultiDerived : Base, SecondBase {
    int more = 1;
};

Derived* bad_static_downcast_ptr(Base* b) {
    return static_cast<Derived*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
}

Derived& bad_static_downcast_ref(Base& b) {
    return static_cast<Derived&>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base&' to 'Derived&' via static_cast without verified type-tag guard}}
}

Derived&& bad_static_downcast_rref(Base&& b) {
    return static_cast<Derived&&>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base&&' to 'Derived&&' via static_cast without verified type-tag guard}}
}

Derived* bad_cstyle_downcast_ptr(Base* b) {
    return (Derived*)b;  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via C-style cast without verified type-tag guard}}
}

Derived& bad_cstyle_downcast_ref(Base& b) {
    return (Derived&)b;  // expected-warning {{[type] type confusion: unsafe downcast from 'Base&' to 'Derived&' via C-style cast without verified type-tag guard}}
}

Derived* bad_reinterpret_downcast(Base* b) {
    return reinterpret_cast<Derived*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via reinterpret_cast without verified type-tag guard}}
}

Base* ok_upcast(Derived* d) {
    return static_cast<Base*>(d);
}

Derived* ok_dynamic_cast(Base* b) {
    return dynamic_cast<Derived*>(b);
}

Derived* bad_guard_nonfinal_dynamic_cast_cmp(Base* b) {
    if (dynamic_cast<Derived*>(b) != nullptr) {
        return static_cast<Derived*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

Derived* bad_guard_nonfinal_dynamic_cast_alias(Base* b) {
    if (auto* d = dynamic_cast<Derived*>(b)) {
        (void)d;
        return static_cast<Derived*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

Derived* ok_guard_enum_if(Base* b) {
    if (b->kind == NodeKind::Derived) {
        return static_cast<Derived*>(b);
    }
    return nullptr;
}

Derived* ok_guard_enum_early_return(Base* b) {
    if (b->kind != NodeKind::Derived) return nullptr;
    return static_cast<Derived*>(b);
}

Derived* ok_guard_enum_getter(Base* b) {
    if (b->get_kind() == NodeKind::Derived) {
        return static_cast<Derived*>(b);
    }
    return nullptr;
}

Derived* bad_guard_else_branch(Base* b) {
    if (b->kind == NodeKind::Derived) {
        return nullptr;
    } else {
        return static_cast<Derived*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
}

Derived* bad_guard_inverted(Base* b) {
    if (b->kind != NodeKind::Derived) {
        return static_cast<Derived*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

Derived* bad_guard_wrong_tag(Base* b) {
    if (b->kind == NodeKind::Other) {
        return static_cast<Derived*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

Derived* bad_guard_mutated_tag(Base* b) {
    if (b->kind == NodeKind::Derived) {
        b->kind = NodeKind::Other;
        return static_cast<Derived*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

Derived* bad_guard_reassigned_ptr(Base* b, Base* other) {
    if (b->kind == NodeKind::Derived) {
        b = other;
        return static_cast<Derived*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

Derived* bad_guard_or_unproven(Base* b, bool flag) {
    if (b->kind == NodeKind::Derived || flag) {
        return static_cast<Derived*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

int ok_guard_switch(Base* b) {
    switch (b->kind) {
        case NodeKind::Derived:
            return static_cast<Derived*>(b)->extra;
        case NodeKind::Other:
            return static_cast<int>(static_cast<Other*>(b)->value);
        default:
            return 0;
    }
}

int bad_guard_switch_fallthrough(Base* b) {
    switch (b->kind) {
        case NodeKind::Derived:
        case NodeKind::Other:
            return static_cast<Derived*>(b)->extra;  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
        default:
            return 0;
    }
}

int bad_guard_switch_default(Base* b) {
    switch (b->kind) {
        case NodeKind::Other:
            return 1;
        default:
            return static_cast<Derived*>(b)->extra;  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
}

Derived* ok_guard_method_predicate(Base* b) {
    if (b->is_derived()) {
        return static_cast<Derived*>(b);
    }
    return nullptr;
}

Derived* ok_guard_free_predicate(Base* b) {
    if (!check_is_derived(b)) return nullptr;
    return static_cast<Derived*>(b);
}

Other* bad_guard_predicate_wrong_target(Base* b) {
    if (b->is_derived()) {
        return static_cast<Other*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Other*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

SAFECPP_CHECKED_DOWNCAST Derived* ok_checked_downcast_helper(Base* b) {
    return static_cast<Derived*>(b);
}

MultiDerived* bad_reinterpret_multi_base_even_guarded(SecondBase* sb) {
    if (sb->kind == NodeKind::Derived) {
        // MultiDerived is the target; guard via matching tag is tested with MultiDerived below.
        return nullptr;
    }
    return reinterpret_cast<MultiDerived*>(sb);  // expected-warning {{[type] type confusion: unsafe downcast from 'SecondBase*' to 'MultiDerived*' via reinterpret_cast without verified type-tag guard}}
}

SAFECPP_TYPE_GUARD(MultiDerived) bool is_multi_derived(const SecondBase* sb);

MultiDerived* bad_reinterpret_guarded_nonzero_offset(SecondBase* sb) {
    if (is_multi_derived(sb)) {
        return reinterpret_cast<MultiDerived*>(sb);  // expected-warning {{[type] type confusion: guarded downcast from 'SecondBase' to 'MultiDerived' via reinterpret_cast skips base-subobject offset adjustment}}
    }
    return nullptr;
}

// CRTP must be allowed without false positives.
template <typename Impl>
struct CrtpBase {
    Impl* self_ptr() { return static_cast<Impl*>(this); }
    const Impl* self_cptr() const { return static_cast<const Impl*>(this); }
    Impl& self_ref() { return static_cast<Impl&>(*this); }
    Impl* bad_other(CrtpBase* other) {
        return static_cast<Impl*>(other);  // expected-warning {{[type] type confusion: unsafe downcast from 'CrtpBase*' to 'CrtpImpl*' via static_cast without verified type-tag guard}}
    }
};

struct CrtpImpl : CrtpBase<CrtpImpl> {
    int val = 7;
};

int exercise_crtp(CrtpImpl& x, CrtpBase<CrtpImpl>* other) {
    return x.self_ptr()->val + x.self_cptr()->val + x.self_ref().val + x.bad_other(other)->val;
}

CrtpImpl* bad_external_crtp_downcast(CrtpBase<CrtpImpl>* b) {
    return static_cast<CrtpImpl*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'CrtpBase*' to 'CrtpImpl*' via static_cast without verified type-tag guard}}
}

// Unrelated record pointer/reference reinterpret_cast & void* round-trip
struct Foo {
    int a;
};

struct Bar {
    double b;
};

Bar* bad_unrelated_reinterpret_ptr(Foo* f) {
    return reinterpret_cast<Bar*>(f);  // expected-warning {{[type] type confusion: reinterpret_cast between unrelated record types 'Foo*' and 'Bar*'}}
}

Bar& bad_unrelated_reinterpret_ref(Foo& f) {
    return reinterpret_cast<Bar&>(f);  // expected-warning {{[type] type confusion: reinterpret_cast between unrelated record types 'Foo&' and 'Bar&'}}
}

Bar* bad_unrelated_cstyle_ptr(Foo* f) {
    return (Bar*)f;  // expected-warning {{[type] type confusion: C-style cast between unrelated record types 'Foo*' and 'Bar*'}}
}

Bar* bad_void_roundtrip(Foo* f) {
    return static_cast<Bar*>(static_cast<void*>(f));  // expected-warning {{[type] type confusion: cast from 'Foo*' to 'Bar*' through void*}}
}

void bad_void_roundtrip_all(Foo* f) {
    (void)(Bar*)(void*)f;  // expected-warning {{[type] type confusion: cast from 'Foo*' to 'Bar*' through void*}}
    (void)(Bar*)static_cast<void*>(f);  // expected-warning {{[type] type confusion: cast from 'Foo*' to 'Bar*' through void*}}
    (void)reinterpret_cast<Bar*>(static_cast<void*>(f));  // expected-warning {{[type] type confusion: cast from 'Foo*' to 'Bar*' through void*}}
    (void)reinterpret_cast<Bar*>(reinterpret_cast<void*>(f));  // expected-warning {{[type] type confusion: cast from 'Foo*' to 'Bar*' through void*}}
    (void)static_cast<const Bar*>(static_cast<const void*>(static_cast<const void*>(f)));  // expected-warning {{[type] type confusion: cast from 'Foo*' to 'Bar*' through void*}}
}

Bar* bad_builtin_bit_cast_unrelated(Foo* f) {
    return __builtin_bit_cast(Bar*, f);  // expected-warning {{[type] type confusion: __builtin_bit_cast between unrelated record types 'Foo*' and 'Bar*'}}
}

Derived* bad_builtin_bit_cast_downcast(Base* b) {
    return __builtin_bit_cast(Derived*, b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via __builtin_bit_cast without verified type-tag guard}}
}

int bad_ptr_union_alias_write(RawPair* u, RawPair* alias) {
    u->a = 1;
    alias->b = 2.0f;
    return u->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

Derived* bad_guard_alias_write(Base* b, Base* alias) {
    if (b->kind == NodeKind::Derived) {
        alias->kind = NodeKind::Other;
        return static_cast<Derived*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

int bad_ptr_union_alias_compound_assign(RawPair* u, RawPair* alias) {
    u->a = 1;
    alias->b += 1.0f;  // expected-warning {{[type] unproven active union member 'b' on read}}
    return u->a;       // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_ptr_union_alias_preinc(RawPair* u, RawPair* alias) {
    u->a = 1;
    ++alias->a;   // expected-warning {{[type] unproven active union member 'a' on read}}
    return u->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

struct UnionMutator {
    void operator()(RawPair& u) const { (void)u; }
};

int bad_functor_call_escapes_union() {
    RawPair u;
    u.a = 1;
    UnionMutator mut;
    mut(u);
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

void bad_static_local_cast(Base* b) {
    static Derived* cached = static_cast<Derived*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    (void)cached;
}

enum class StrictKind { OTHER_StrictDerived, SK_StrictDerived, STRICT_KIND_StrictDerived, kStrictDerived };
struct StrictBase {
    StrictKind kind;
    virtual ~StrictBase() = default;
};
struct StrictDerived : StrictBase {
    int v = 1;
};

StrictDerived* bad_enum_prefix_other_derived(StrictBase* b) {
    if (b->kind == StrictKind::OTHER_StrictDerived) {
        return static_cast<StrictDerived*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'StrictBase*' to 'StrictDerived*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

StrictDerived* ok_enum_prefix_strict_matches(StrictBase* b, int sel) {
    if (sel == 0 && b->kind == StrictKind::kStrictDerived) return static_cast<StrictDerived*>(b);
    if (sel == 1 && b->kind == StrictKind::SK_StrictDerived) return static_cast<StrictDerived*>(b);
    if (sel == 2 && b->kind == StrictKind::STRICT_KIND_StrictDerived) return static_cast<StrictDerived*>(b);
    return nullptr;
}

struct CisBfA {
    int a;
    int : 4;
    int tail;
};
struct CisBfB {
    int a;
    int : 8;
    int tail;
};
union CisBfUnion {
    CisBfA a;
    CisBfB b;
};

int bad_cis_unnamed_bitfield_mismatch() {
    CisBfUnion u;
    u.a = CisBfA{1, 2};
    return u.b.tail;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

struct CisAlignA {
    alignas(16) int kind;
    int x;
};
struct CisAlignB {
    int kind;
    float y;
};
union CisAlignUnion {
    CisAlignA a;
    CisAlignB b;
};

int bad_cis_align_mismatch() {
    CisAlignUnion u;
    u.a = CisAlignA{1, 2};
    return u.b.kind;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

// Codex P2 regression 1: indirect non-virtual base offset computation for guarded reinterpret_cast
struct IndirectMidZero : Base {
    int mid = 0;
};
struct IndirectDerived : IndirectMidZero {
    int leaf = 0;
};
SAFECPP_TYPE_GUARD(IndirectDerived) bool is_indirect_derived(const Base* b);

IndirectDerived* ok_reinterpret_guarded_indirect_zero_offset(Base* b) {
    if (is_indirect_derived(b)) {
        return reinterpret_cast<IndirectDerived*>(b);
    }
    return nullptr;
}

struct IndirectPad {
    int pad = 0;
    virtual ~IndirectPad() = default;
};
struct IndirectMidOffset : IndirectPad, Base {
    int mid = 0;
};
struct OffsetIndirectDerived : IndirectMidOffset {
    int leaf = 0;
};
SAFECPP_TYPE_GUARD(OffsetIndirectDerived) bool is_offset_indirect_derived(const Base* b);

OffsetIndirectDerived* bad_reinterpret_guarded_indirect_nonzero_offset(Base* b) {
    if (is_offset_indirect_derived(b)) {
        return reinterpret_cast<OffsetIndirectDerived*>(b);  // expected-warning {{[type] type confusion: guarded downcast from 'Base' to 'OffsetIndirectDerived' via reinterpret_cast skips base-subobject offset adjustment}}
    }
    return nullptr;
}

// Codex P2 regression 2: nested CIS requires layout-compatible outer member struct types
struct IncompatH1 {
    int x;
    int y;
};
struct IncompatH2 {
    int x;
    float y;
};
struct IncompatA {
    IncompatH1 h;
};
struct IncompatB {
    IncompatH2 h;
};
union IncompatNestedU {
    IncompatA a;
    IncompatB b;
};

int bad_cis_incompatible_nested_struct() {
    IncompatNestedU u;
    u.a = IncompatA{{1, 2}};
    return u.b.h.x;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

struct CompatH1 {
    int x;
    int y;
};
struct CompatH2 {
    int a;
    int b;
};
struct CompatA {
    CompatH1 h;
    int tail_a;
};
struct CompatB {
    CompatH2 h;
    float tail_b;
};
union CompatNestedU {
    CompatA a;
    CompatB b;
};

int ok_cis_compatible_nested_struct() {
    CompatNestedU u;
    u.a = CompatA{{1, 2}, 3};
    return u.b.h.a;
}

// Codex P2 regression 3: dereferenced reference downcast matches pointer guard
Derived& bad_ref_downcast_from_nonfinal_dyncast_guard(Base* b, Derived& fallback) {
    if (dynamic_cast<Derived*>(b)) {
        return static_cast<Derived&>(*b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base&' to 'Derived&' via static_cast without verified type-tag guard}}
    }
    return fallback;
}

Derived& ok_ref_downcast_from_tag_guard(Base* b, Derived& fallback) {
    if (b->kind == NodeKind::Derived) {
        return static_cast<Derived&>(*b);
    }
    return fallback;
}

Derived& bad_ref_downcast_from_unguarded_ptr(Base* b) {
    return static_cast<Derived&>(*b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base&' to 'Derived&' via static_cast without verified type-tag guard}}
}

Derived& bad_ref_downcast_after_alias_invalidation(Base* b, Base* alias, Derived& fallback) {
    if (b->kind == NodeKind::Derived) {
        alias->kind = NodeKind::Other;
        return static_cast<Derived&>(*b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base&' to 'Derived&' via static_cast without verified type-tag guard}}
    }
    return fallback;
}

// Codex P2 regression 4: indirect calls (function pointers / member function pointers)
int bad_indirect_fn_ptr_mutates_union(void (*mutate)(RawPair&)) {
    RawPair u{};
    u.a = 1;
    mutate(u);
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_indirect_fn_ptr_const_union(void (*inspect)(const RawPair&)) {
    RawPair u{};
    u.a = 1;
    inspect(u);
    return u.a;
}

struct FnHolder {
    void mutate(RawPair&);
    void inspect(const RawPair&);
};

int bad_member_fn_ptr_mutates_union(FnHolder& h, void (FnHolder::*pmf)(RawPair&)) {
    RawPair u{};
    u.a = 1;
    (h.*pmf)(u);
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

// Codex P2 regression 5: std::bit_cast checked at call site
Bar* bad_std_bit_cast_unrelated(Foo* f) {
    return std::bit_cast<Bar*>(f);  // expected-warning {{[type] type confusion: std::bit_cast between unrelated record types 'Foo*' and 'Bar*'}}
}

Derived* bad_std_bit_cast_downcast(Base* b) {
    return std::bit_cast<Derived*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via std::bit_cast without verified type-tag guard}}
}

Bar* bad_std_bit_cast_void_roundtrip(Foo* f) {
    return std::bit_cast<Bar*>(static_cast<void*>(f));  // expected-warning {{[type] type confusion: cast from 'Foo*' to 'Bar*' through void*}}
}

Bar* bad_std_bit_cast_nested_void_roundtrip(Foo* f) {
    return std::bit_cast<Bar*>(std::bit_cast<void*>(f));  // expected-warning {{[type] type confusion: cast from 'Foo*' to 'Bar*' through void*}}
}

int bad_std_bit_cast_inactive_union_member() {
    RawPair u{};
    u.a = 1;
    return std::bit_cast<int>(u.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

// Codex P2 regression 6: preserve target union active member on subobject writes
union SubObjUnion {
    PayloadS s;
    float f;

    int ok_this_subobject_write() {
        this->s = PayloadS{1, 2};
        this->s.x = 3;
        return this->s.x;
    }
};

int ok_ptr_union_subobject_write(SubObjUnion* p) {
    p->s = PayloadS{1, 2};
    p->s.x = 3;
    return p->s.x;
}

float bad_ptr_union_subobject_write_reactivates_and_invalidates_old(SubObjUnion* p) {
    p->f = 1.0f;
    p->s.x = 3;
    return p->f;  // expected-warning {{[type] union type confusion: reading inactive member 'f' (active member is 's')}}
}

int bad_ptr_union_subobject_write_via_alias(SubObjUnion* p, SubObjUnion* alias) {
    p->s = PayloadS{1, 2};
    alias->s.x = 3;
    return p->s.x;  // expected-warning {{[type] unproven active union member 's' on read}}
}

// Codex P2 regression 7: escaped local unions/guards invalidated on subsequent alias writes
int bad_escaped_local_union_ptr_alias_write() {
    RawPair u{};
    RawPair* p = &u;
    u.a = 1;
    p->b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_escaped_local_union_ref_alias_write() {
    RawPair u{};
    RawPair& r = u;
    u.a = 1;
    r.b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

void bad_ref_param_union_alias_write(RawPair& u, RawPair* alias) {
    u.a = 1;
    alias->b = 2.0f;
    (void)static_cast<int>(u.a);  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_escaped_local_guard_alias_write() {
    Base b{};
    Base* p = &b;
    if (b.kind == NodeKind::Derived) {
        p->kind = NodeKind::Other;
        return static_cast<Derived&>(b).extra;  // expected-warning {{[type] type confusion: unsafe downcast from 'Base&' to 'Derived&' via static_cast without verified type-tag guard}}
    }
    return 0;
}

// Codex P2 regression 8: constructor arguments reading inactive union members / escaping refs
struct CopyStruct {
    int x;
};
union CopyUnion {
    CopyStruct s;
    int i;
};

CopyStruct bad_ctor_copy_inactive_union_member() {
    CopyUnion v{.i = 1};
    CopyStruct copied = v.s;  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'i')}}
    return copied;
}

void take_copy_struct(CopyStruct);
void bad_ctor_byval_arg_inactive_union_member() {
    CopyUnion v{.i = 1};
    take_copy_struct(v.s);  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'i')}}
}

CopyStruct ok_ctor_copy_active_union_member() {
    CopyUnion v{.s = CopyStruct{42}};
    CopyStruct copied = v.s;
    return copied;
}

struct MutRefCtor {
    explicit MutRefCtor(RawPair&);
};

int bad_ctor_nonconst_ref_escapes_union() {
    RawPair u{.a = 1};
    MutRefCtor m(u);
    (void)m;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

// Codex P2 regression 9: propagate nested union facts through implicit copy/move ctors
struct OuterUnionHolder {
    RawPair u;
};

int ok_implicit_copy_nested_union() {
    OuterUnionHolder a{{.a = 7}};
    OuterUnionHolder b = a;
    return b.u.a;
}

int ok_implicit_move_nested_union() {
    OuterUnionHolder a{{.a = 7}};
    OuterUnionHolder b(static_cast<OuterUnionHolder&&>(a));
    return b.u.a;
}

int ok_implicit_functional_copy_nested_union() {
    OuterUnionHolder a{{.a = 7}};
    OuterUnionHolder b = OuterUnionHolder(a);
    return b.u.a;
}

float bad_implicit_copy_nested_union_inactive() {
    OuterUnionHolder a{{.a = 7}};
    OuterUnionHolder b = a;
    return b.u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_implicit_copy_nested_union_uninit() {
    OuterUnionHolder a;
    OuterUnionHolder b = a;
    return b.u.a;  // expected-warning {{[type] read from uninitialized union member 'a'}}
}

struct NestedCopyCisA {
    int x;
};
struct NestedCopyCisB {
    int x;
};
union NestedCopyCisUnion {
    NestedCopyCisA a;
    NestedCopyCisB b;
    NestedCopyCisUnion() : a{1} {}
    NestedCopyCisUnion(const NestedCopyCisUnion&) {}
    NestedCopyCisUnion(NestedCopyCisUnion&) {}
};
struct NestedCopyCisHolder {
    NestedCopyCisUnion u;
};

int bad_implicit_copy_nested_nontrivial_union_uninit() {
    NestedCopyCisHolder src;
    NestedCopyCisHolder dst = src;
    return dst.u.a.x;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

// Codex P2 regression 10: user-provided operator= must not propagate source union facts
struct UserAssignOuter {
    RawPair u;
    UserAssignOuter& operator=(const UserAssignOuter&) {
        u.b = 1.0f;
        return *this;
    }
};

int bad_user_assign_does_not_copy_union() {
    UserAssignOuter a{{.a = 1}};
    UserAssignOuter b{};
    b = a;
    return b.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_default_assign_copies_union() {
    OuterUnionHolder a{{.a = 7}};
    OuterUnionHolder b{};
    b = a;
    return b.u.a;
}

// Codex P2 regression 11: unknown calls invalidate global & escaped local unions
void opaque_mutate();
void save_global_ptr(RawPair*);

static RawPair g_static_union;

float ok_static_local_initializer_reads_before_union_switch() {
    RawPair u{.a = 1};
    static float n = (u.b = static_cast<float>(u.a));
    return n;
}

float bad_static_local_initializer_reads_inactive_union_member() {
    RawPair u{.a = 1};
    static float n = (u.b = 2.0f, static_cast<float>(u.a));  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
    return n;
}

static RawPair g_lambda_capture_union;
static int g_lambda_capture_inactive_read =
    (g_lambda_capture_union.a = 1,
     (void)[x = (g_lambda_capture_union.b = 2.0f)] {},
     g_lambda_capture_union.a);  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}

static RawPair g_lambda_body_union;
static int g_global_init_ignores_uncalled_lambda_body =
    (g_lambda_body_union.a = 1,
     (void)[x = 0] { g_lambda_body_union.b = 2.0f; },
     g_lambda_body_union.a);

int bad_unknown_call_invalidates_global_union() {
    g_static_union.a = 1;
    opaque_mutate();
    return g_static_union.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_unknown_call_invalidates_escaped_local_union() {
    RawPair u{};
    save_global_ptr(&u);
    u.a = 1;
    opaque_mutate();
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_unknown_call_preserves_unescaped_local_union() {
    RawPair u{};
    u.a = 1;
    opaque_mutate();
    return u.a;
}

// Codex P2 regression 12: rvalue-reference bindings to union members
float bad_rvalue_ref_inactive_union_member() {
    RawPair u{};
    u.a = 1;
    float&& r = static_cast<float&&>(u.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return r;
}

float bad_const_rvalue_ref_inactive_union_member() {
    RawPair u{};
    u.a = 1;
    const float&& r = static_cast<const float&&>(u.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return r;
}

int ok_rvalue_ref_active_union_member() {
    RawPair u{};
    u.a = 1;
    int&& r = static_cast<int&&>(u.a);
    return r;
}

// Codex P2 regression 13: user-provided union copy/move ctor must not copy source active member
union UserCopyUnion {
    int a;
    float b;
    UserCopyUnion() = default;
    UserCopyUnion(const UserCopyUnion&) noexcept : b(2.0f) {}
};

int bad_user_union_copy_ctor() {
    UserCopyUnion x;
    x.a = 1;
    UserCopyUnion y(x);
    return y.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

int ok_default_union_copy_ctor() {
    RawPair x;
    x.a = 1;
    RawPair y(x);
    return y.a;
}

union UserEmptyCopyUnion {
    int a;
    float b;
    UserEmptyCopyUnion() = default;
    UserEmptyCopyUnion(const UserEmptyCopyUnion&) noexcept {}
    UserEmptyCopyUnion(UserEmptyCopyUnion&&) noexcept {}
};

int bad_user_empty_union_copy_ctor() {
    UserEmptyCopyUnion src;
    src.a = 1;
    UserEmptyCopyUnion dst(src);
    return dst.a;  // expected-warning {{[type] read from uninitialized union member 'a'}}
}

int bad_user_empty_union_move_ctor() {
    UserEmptyCopyUnion src;
    src.a = 1;
    UserEmptyCopyUnion dst(static_cast<UserEmptyCopyUnion&&>(src));
    return dst.a;  // expected-warning {{[type] read from uninitialized union member 'a'}}
}

union UserInitializedCopyUnion {
    int a;
    float b;
    UserInitializedCopyUnion() = default;
    UserInitializedCopyUnion(const UserInitializedCopyUnion&) noexcept : a(42) {}
};

int ok_user_initialized_union_copy_ctor() {
    UserInitializedCopyUnion src;
    src.b = 1.0f;
    UserInitializedCopyUnion dst(src);
    return dst.a;
}

// Codex P2 regression 14: identity-preserving reference casts unwrap to union member reads
float bad_static_cast_ref_inactive_union_read() {
    RawPair u{.a = 1};
    return static_cast<const float&>(u.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float bad_cstyle_ref_inactive_union_read() {
    RawPair u{.a = 1};
    return (const float&)u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float bad_const_cast_ref_inactive_union_read() {
    RawPair u{.a = 1};
    return const_cast<const float&>(u.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_static_cast_ref_active_union_read() {
    RawPair u{.a = 1};
    return static_cast<const int&>(u.a);
}

// Codex P2 regression 15: copy/assign of union propagates nested union active members
union NestedInnerU {
    int a;
    float b;
};
struct NestedInnerS {
    NestedInnerU i;
};
union NestedOuterU {
    NestedInnerS s;
    int n;
};

float bad_nested_union_assign_stale_member() {
    NestedOuterU x{.s = {.i = {.a = 1}}};
    NestedOuterU y{.s = {.i = {.b = 2.0f}}};
    y = x;
    return y.s.i.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_nested_union_assign_copied_member() {
    NestedOuterU x{.s = {.i = {.a = 1}}};
    NestedOuterU y{.s = {.i = {.b = 2.0f}}};
    y = x;
    return y.s.i.a;
}

float bad_nested_union_copy_init_inactive() {
    NestedOuterU x{.s = {.i = {.a = 1}}};
    NestedOuterU y = x;
    return y.s.i.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

// Codex P2 regression 16: implicit destructors invalidate externally reachable facts
struct ScopeMutator {
    ~ScopeMutator();
};

static RawPair g_dtor_u;

int bad_implicit_dtor_mutates_global() {
    {
        ScopeMutator m;
        g_dtor_u.a = 1;
    }
    return g_dtor_u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_implicit_dtor_mutates_escaped() {
    RawPair u{};
    save_global_ptr(&u);
    {
        ScopeMutator m;
        u.a = 1;
    }
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_implicit_dtor_preserves_unescaped_local() {
    RawPair u{};
    {
        ScopeMutator m;
        u.a = 1;
    }
    return u.a;
}

// Codex P2 regression 17: union constructor member initializer activates `this` union state
union CtorInitUnion {
    int a;
    float b;
    CtorInitUnion() : a(1) {
        int x = a;
        (void)x;
    }
};

union BadCtorInitUnion {
    int a;
    float b;
    BadCtorInitUnion() : a(1) {
        float y = b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
        (void)y;
    }
};

union DelegatingCtorUnion {
    int a;
    float b = 2.0f;
    explicit DelegatingCtorUnion(int x) : a(x) {}
    DelegatingCtorUnion() : DelegatingCtorUnion(1) {
        float y = b;  // expected-warning {{[type] unproven active union member 'b' on read}}
        (void)y;
    }
};

// Codex P2 regression 18: assigning to an inactive class alternative requires
// trivial default-constructibility and trivial destructibility to start lifetime.
struct NonTrivDefaultS {
    NonTrivDefaultS() noexcept : x(0) {}
    int x;
    static void* operator new(size_t, void* p) noexcept { return p; }
    static void operator delete(void*, void*) noexcept {}
};
union NonTrivDefaultU {
    NonTrivDefaultS s;
    int a;
    NonTrivDefaultU() noexcept : a(1) {}
};

int bad_assign_inactive_nontrivial_default_ctor() {
    NonTrivDefaultU u;
    u.a = 1;
    u.s = NonTrivDefaultS{};  // expected-warning {{[type] union type confusion: assigning to inactive non-trivial member 's' does not begin its lifetime; use placement new or safecpp::tagged_union}}
    return u.s.x;             // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'a')}}
}

int ok_assign_active_nontrivial_default_ctor() {
    NonTrivDefaultU u;
    new (&u.s) NonTrivDefaultS();
    u.s = NonTrivDefaultS{};
    return u.s.x;
}

int ok_ptr_assign_active_nontrivial(NonTrivDefaultU* p, const NonTrivDefaultS& val) {
    new (&p->s) NonTrivDefaultS();
    p->s = val;
    return p->s.x;
}

int bad_ptr_assign_nontrivial_after_user_ctor_rhs(NonTrivDefaultU* p) {
    new (&p->s) NonTrivDefaultS();
    // Constructing the RHS via a user-provided ctor may conservatively mutate *p.
    p->s = NonTrivDefaultS{};  // expected-warning {{[type] union type confusion: assigning to inactive non-trivial member 's' does not begin its lifetime; use placement new or safecpp::tagged_union}}
    return p->s.x;             // expected-warning {{[type] unproven active union member 's' on read}}
}

union ThisNonTrivDefaultU {
    NonTrivDefaultS s;
    int a;
    ThisNonTrivDefaultU() noexcept : a(1) {}
    int ok_this_assign_active_nontrivial(const NonTrivDefaultS& val) {
        new (&this->s) NonTrivDefaultS();
        this->s = val;
        return this->s.x;
    }
};

struct DeletedDefaultS {
    DeletedDefaultS() = delete;
    explicit DeletedDefaultS(int v) noexcept : x(v) {}
    int x;
};
struct WrapDeletedDefaultS {
    DeletedDefaultS m;
};
struct DeletedDtorS {
    int x;
    ~DeletedDtorS() = delete;
};
union DeletedDefaultU {
    DeletedDefaultS s;
    WrapDeletedDefaultS w;
    DeletedDtorS d;
    int a;
    DeletedDefaultU() noexcept : a(1) {}
    ~DeletedDefaultU() noexcept {}
};

int bad_assign_inactive_deleted_default_ctor() {
    DeletedDefaultU u;
    u.a = 1;
    u.s = DeletedDefaultS(5);  // expected-warning {{[type] union type confusion: assigning to inactive non-trivial member 's' does not begin its lifetime; use placement new or safecpp::tagged_union}}
    return u.s.x;              // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'a')}}
}

int bad_assign_inactive_wrapped_deleted_default_ctor() {
    DeletedDefaultU u;
    u.a = 1;
    u.w = WrapDeletedDefaultS{DeletedDefaultS(5)};  // expected-warning {{[type] union type confusion: assigning to inactive non-trivial member 'w' does not begin its lifetime; use placement new or safecpp::tagged_union}}
    return u.w.m.x;                                 // expected-warning {{[type] union type confusion: reading inactive member 'w' (active member is 'a')}}
}

int ok_assign_inactive_deleted_dtor(const DeletedDtorS& src) {
    DeletedDefaultU u;
    u.a = 1;
    u.d = src;
    return u.d.x;
}

struct TrivDefaultS {
    int x;
};
union TrivDefaultU {
    TrivDefaultS s;
    int a;
    TrivDefaultU() noexcept : a(1) {}
};

int ok_assign_inactive_trivial_default_ctor() {
    TrivDefaultU u;
    u.s = TrivDefaultS{7};
    return u.s.x;
}

// Codex P2 regression 19: [[no_unique_address]] attribute parity in CIS checks
#if __cplusplus >= 202002L
struct NuaA {
    [[no_unique_address]] int x;
};
struct NuaPlainB {
    int x;
};
union NuaMismatchU {
    NuaA a;
    NuaPlainB b;
};

int bad_cis_no_unique_address_mismatch() {
    NuaMismatchU u{.a = {42}};
    return u.b.x;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

struct NuaOuterA {
    NuaA h;
    int a_tail;
};
struct NuaOuterB {
    NuaPlainB h;
    float b_tail;
};
union NuaNestedMismatchU {
    NuaOuterA a;
    NuaOuterB b;
};

int bad_cis_nested_no_unique_address_mismatch() {
    NuaNestedMismatchU u{.a = {{42}, 1}};
    return u.b.h.x;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

struct NuaMatchB {
    [[no_unique_address]] int x;
};
union NuaMatchU {
    NuaA a;
    NuaMatchB b;
};

int bad_cis_no_unique_address_match() {
    NuaMatchU u{.a = {42}};
    return u.b.x;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}
#endif

// Codex P2 regression 22: scalar pseudo-destructors through glvalue combinators
using PseudoDestructorInt = int;
union PseudoDestructorUnion {
    int a;
    float b;
};

int bad_pseudo_destructor_comma_glvalue() {
    PseudoDestructorUnion u{.a = 1};
    ((void)0, u.a).~PseudoDestructorInt();
    return u.a;  // expected-warning {{[type] read from uninitialized union member 'a'}}
}

int bad_pseudo_destructor_conditional_glvalue(bool choose_a) {
    union TwoIntPseudoDestructorUnion {
        int a;
        int b;
    } u{.a = 1};
    (choose_a ? u.a : u.b).~PseudoDestructorInt();  // expected-warning {{[type] union type confusion: accessing inactive member 'b' (active member is 'a')}}
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_pseudo_destructor_member_wrapped_conditional(bool choose_a) {
    PseudoDestructorUnion u{.a = 1};
    PseudoDestructorUnion v{.a = 2};
    (choose_a ? u : v).a.~PseudoDestructorInt();
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_pseudo_destructor_preserves_sibling_subobject() {
    struct PseudoDestructorSubobject {
        int x;
        int y;
    };
    union PseudoDestructorNestedUnion {
        PseudoDestructorSubobject a;
        int b;
    } u{.a = {1, 2}};
    u.a.x.~PseudoDestructorInt();
    return u.a.y;
}

int ok_pseudo_destructor_direct_target() {
    PseudoDestructorUnion u{.a = 1};
    u.a.~PseudoDestructorInt();
    return 0;
}

// Codex P2 regression 20: non-const member-call receiver must be recorded in escaped_roots
void mutate_saved_escape();
union EscapingMemberUnion {
    int a;
    float b;
    void escape();
};

int bad_nonconst_member_call_escapes_receiver() {
    EscapingMemberUnion v{.a = 1};
    v.escape();
    v.a = 2;
    mutate_saved_escape();
    return v.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_unescaped_union_direct_write_after_call() {
    EscapingMemberUnion v{.a = 1};
    mutate_saved_escape();
    return v.a;
}

// Codex P2 regression 21: clear nested union facts when assignment source is unknown
OuterUnionHolder make_outer_holder();

int bad_assign_outer_from_factory() {
    OuterUnionHolder x{{.a = 1}};
    x = make_outer_holder();
    return x.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_assign_outer_from_ternary(bool cond) {
    OuterUnionHolder x{{.a = 1}};
    x = cond ? OuterUnionHolder{{.a = 1}} : make_outer_holder();
    return x.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_assign_outer_self() {
    OuterUnionHolder x{{.a = 1}};
    x = x;
    return x.u.a;
}

float bad_assign_outer_empty_brace_clears_old() {
    OuterUnionHolder x{{.b = 2.0f}};
    x = {};
    return x.u.b;  // expected-warning {{[type] unproven active union member 'b' on read}}
}

// Codex P2 regression 22: account for base initializers before matching aggregate fields
struct EmptyAggBase {};
struct DerivedEmptyAgg : EmptyAggBase {
    RawPair u;
};

int bad_derived_empty_base_init_wrong_member() {
    DerivedEmptyAgg d{{}, {.b = 2.0f}};
    return d.u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

float ok_derived_empty_base_init_right_member() {
    DerivedEmptyAgg d{{}, {.b = 2.0f}};
    return d.u.b;
}

struct UnionAggBase {
    RawPair bu;
};
struct DerivedUnionAgg : UnionAggBase {
    RawPair u;
};

float ok_derived_union_base_init() {
    DerivedUnionAgg d{{{.b = 2.0f}}, {.a = 1}};
    return d.bu.b + static_cast<float>(d.u.a);
}

int bad_derived_union_base_init_wrong_base_member() {
    DerivedUnionAgg d{{{.b = 2.0f}}, {.a = 1}};
    return d.bu.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

float bad_derived_union_base_init_wrong_derived_member() {
    DerivedUnionAgg d{{{.b = 2.0f}}, {.a = 1}};
    return d.u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_derived_union_base_copy_wrong_member() {
    DerivedUnionAgg d1{{{.b = 2.0f}}, {.a = 1}};
    DerivedUnionAgg d2 = d1;
    return d2.bu.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

float ok_derived_union_base_copy_right_member() {
    DerivedUnionAgg d1{{{.b = 2.0f}}, {.a = 1}};
    DerivedUnionAgg d2 = d1;
    return d2.bu.b;
}

struct OnlyBaseUnionAgg : UnionAggBase {};
OnlyBaseUnionAgg make_only_base_union();

float bad_assign_only_base_union_from_factory() {
    OnlyBaseUnionAgg d{{{.b = 2.0f}}};
    d = make_only_base_union();
    return d.bu.b;  // expected-warning {{[type] unproven active union member 'b' on read}}
}

// Optional polish: nested union with deleted default ctor inside a struct member
union InnerDeletedDefaultU {
    DeletedDefaultS s;
    int a;
};
struct WrapInnerDeletedU {
    InnerDeletedDefaultU u;
};
union OuterWrapInnerDeletedU {
    WrapInnerDeletedU w;
    int a;
    OuterWrapInnerDeletedU() noexcept : a(1) {}
};

int bad_assign_inactive_struct_wrapping_deleted_union(const WrapInnerDeletedU& src) {
    OuterWrapInnerDeletedU outer;
    outer.a = 1;
    outer.w = src;     // expected-warning {{[type] union type confusion: assigning to inactive non-trivial member 'w' does not begin its lifetime; use placement new or safecpp::tagged_union}}
    return outer.w.u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'w' (active member is 'a')}}
}

// Codex P2 regression 23: invalidate pointee guards/aliases stored in pointer/ref fields
struct BasePtrHolder {
    Base* ptr;
};
struct BaseRefHolder {
    Base& ref;
};
struct OuterBasePtrHolder {
    BasePtrHolder inner;
};
struct RefUnionHolder {
    RawPair& uref;
};

Derived* bad_holder_ptr_field_guard_invalidated_by_call(Base* p) {
    BasePtrHolder h{p};
    if (h.ptr->kind == NodeKind::Derived) {
        mutate_saved_escape();
        return static_cast<Derived*>(h.ptr);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

Derived* ok_holder_ptr_field_guard_without_call(Base* p) {
    BasePtrHolder h{p};
    if (h.ptr->kind == NodeKind::Derived) {
        return static_cast<Derived*>(h.ptr);
    }
    return nullptr;
}

Derived* bad_holder_ref_field_guard_invalidated_by_call(Base& b) {
    BaseRefHolder h{b};
    if (h.ref.kind == NodeKind::Derived) {
        mutate_saved_escape();
        return &static_cast<Derived&>(h.ref);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base&' to 'Derived&' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

Derived* ok_holder_ref_field_guard_without_call(Base& b) {
    BaseRefHolder h{b};
    if (h.ref.kind == NodeKind::Derived) {
        return &static_cast<Derived&>(h.ref);
    }
    return nullptr;
}

Derived* bad_nested_holder_ptr_field_guard_invalidated_by_call(Base* p) {
    OuterBasePtrHolder h{{p}};
    if (h.inner.ptr->kind == NodeKind::Derived) {
        mutate_saved_escape();
        return static_cast<Derived*>(h.inner.ptr);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

int bad_holder_ref_union_invalidated_by_call(RawPair& u) {
    RefUnionHolder h{u};
    h.uref.a = 1;
    mutate_saved_escape();
    return h.uref.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

// Codex P2 regression 24: check enclosing union members when binding subobject references
struct RefSubObjBox {
    int x;
};
union RefSubObjUnion {
    RefSubObjBox s;
    float f;
};

int bad_nonconst_ref_to_inactive_union_subobject() {
    RefSubObjUnion u{.f = 1.0f};
    int& r = u.s.x;  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'f')}}
    return r;
}

int bad_const_ref_to_inactive_union_subobject() {
    RefSubObjUnion u{.f = 1.0f};
    const int& r = u.s.x;  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'f')}}
    return r;
}

int bad_rvalue_ref_to_inactive_union_subobject() {
    RefSubObjUnion u{.f = 1.0f};
    int&& r = static_cast<int&&>(u.s.x);  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'f')}}
    return r;
}

int bad_nonconst_ref_to_uninit_union_subobject() {
    RefSubObjUnion u;
    int& r = u.s.x;  // expected-warning {{[type] read from uninitialized union member 's'}}
    return r;
}

int ok_nonconst_ref_to_active_union_subobject() {
    RefSubObjUnion u{.s = {7}};
    int& r = u.s.x;
    return r;
}

int ok_const_ref_to_cis_union_subobject() {
    CisUnion u;
    u.a = CisMsgA{1, 99};
    const int& r = u.b.kind;
    return r;
}

void ok_nonconst_ref_to_whole_union() {
    RawPair u{.a = 1};
    RawPair& r = u;
    (void)r;
}

// Codex P2 regression 25: propagate union state for whole-subobject assignments
struct SubUnionWrapper {
    RawPair u;
};
union OuterSubUnion {
    SubUnionWrapper s;
    int n;
};
RawPair make_raw_pair();

int bad_subobject_union_assign_inactive_read() {
    OuterSubUnion v{.s = {{.a = 1}}};
    RawPair rhs{.b = 2.0f};
    v.s.u = rhs;
    return v.s.u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

float ok_subobject_union_assign_active_read() {
    OuterSubUnion v{.s = {{.a = 1}}};
    RawPair rhs{.b = 2.0f};
    v.s.u = rhs;
    return v.s.u.b;
}

int bad_subobject_union_assign_from_factory() {
    OuterSubUnion v{.s = {{.a = 1}}};
    v.s.u = make_raw_pair();
    return v.s.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

// Codex P2 regression 26: invalidate aliased union facts before placement new
struct PNewInt {
    int v;
    static void* operator new(size_t, void* p) noexcept { return p; }
    static void operator delete(void*, void*) noexcept {}
};
struct PNewFloat {
    float v;
    static void* operator new(size_t, void* p) noexcept { return p; }
    static void operator delete(void*, void*) noexcept {}
};
union PNewPair {
    PNewInt a;
    PNewFloat b;
};
struct PNewSubWrapper {
    PNewPair u;
    static void* operator new(size_t, void* p) noexcept { return p; }
    static void operator delete(void*, void*) noexcept {}
};
union PNewOuterSubUnion {
    PNewSubWrapper s;
    int n;
};

int bad_placement_new_via_alias_invalidates_local() {
    PNewPair u;
    PNewPair* p = &u;
    new (&u.a) PNewInt{1};
    new (&p->b) PNewFloat{2.0f};
    return u.a.v;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

float ok_placement_new_via_alias_read_new_member() {
    PNewPair u;
    PNewPair* p = &u;
    new (&u.a) PNewInt{1};
    new (&p->b) PNewFloat{2.0f};
    return p->b.v;
}

int bad_placement_new_local_invalidates_alias() {
    PNewPair u;
    PNewPair* p = &u;
    new (&p->a) PNewInt{1};
    new (&u.b) PNewFloat{2.0f};
    return p->a.v;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_placement_new_raw_ptr_invalidates_escaped() {
    PNewPair u;
    void* q = &u.b;
    new (&u.a) PNewInt{1};
    new (q) PNewFloat{2.0f};
    return u.a.v;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_placement_new_unescaped_unrelated_union() {
    PNewPair u1;
    new (&u1.a) PNewInt{1};
    PNewPair u2;
    new (&u2.b) PNewFloat{2.0f};
    return u1.a.v;
}

int bad_placement_new_nested_invalidates_alias() {
    PNewOuterSubUnion v;
    PNewOuterSubUnion* p = &v;
    new (&v.s) PNewSubWrapper();
    new (&v.s.u.a) PNewInt{1};
    new (&p->s) PNewSubWrapper();
    return v.s.u.a.v;  // expected-warning {{[type] unproven active union member 's' on read}}
}

float ok_placement_new_nested_preserves_enclosing_read_new() {
    PNewOuterSubUnion v;
    PNewOuterSubUnion* p = &v;
    new (&p->s) PNewSubWrapper();
    new (&p->s.u.b) PNewFloat{2.0f};
    return p->s.u.b.v;
}

// Codex P2 regression 27: check source member before implicit copy/move assignment
struct CopyBox {
    int x;
};
union CopyBoxUnion {
    CopyBox s;
    int n;
};

void bad_copy_assign_from_inactive_union_member() {
    CopyBoxUnion src{.n = 42};
    CopyBoxUnion dst{.s = {0}};
    dst.s = src.s;  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'n')}}
}

void bad_move_assign_from_inactive_union_member() {
    CopyBoxUnion src{.n = 42};
    CopyBoxUnion dst{.s = {0}};
    dst.s = static_cast<CopyBox&&>(src.s);  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'n')}}
}

int bad_copy_ctor_from_inactive_union_member() {
    CopyBoxUnion src{.n = 42};
    CopyBox copy = src.s;  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'n')}}
    return copy.x;
}

int ok_copy_assign_from_active_union_member() {
    CopyBoxUnion src{.s = {7}};
    CopyBoxUnion dst{.s = {0}};
    dst.s = src.s;
    return dst.s.x;
}

// Codex P2 regression 28: validate union-member receivers of overloaded operators
struct OpBox {
    int x;
    int operator()() const { return x; }
    int operator[](int) const { return x; }
    int operator+(int rhs) const { return x + rhs; }
};
union OpBoxUnion {
    OpBox s;
    int n;
};

int bad_overloaded_call_op_on_inactive_union_member() {
    OpBoxUnion u{.n = 42};
    return u.s();  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'n')}}
}

int bad_overloaded_subscript_op_on_inactive_union_member() {
    OpBoxUnion u{.n = 42};
    return u.s[0];  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'n')}}
}

int bad_overloaded_plus_op_on_inactive_union_member() {
    OpBoxUnion u{.n = 42};
    return u.s + 1;  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'n')}}
}

int ok_overloaded_call_op_on_active_union_member() {
    OpBoxUnion u{.s = {42}};
    return u.s();
}

struct UserAssignOpBox {
    int x;
    UserAssignOpBox& operator=(const UserAssignOpBox& o) {
        x = o.x;
        return *this;
    }
};
union UserAssignOpBoxUnion {
    UserAssignOpBox s;
    int n;
};

void bad_user_assign_op_on_inactive_union_member(const UserAssignOpBox& src) {
    UserAssignOpBoxUnion u{.n = 42};
    u.s = src;  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'n')}}
}

// Codex P2 regression 29: do not restore stale short-circuit guards through boolean wrappers
bool mutate_base_ptr_ref(Base*& p);

int bad_wrapped_land_eq_true_mutate(Base* p) {
    if ((p->kind == NodeKind::Derived && mutate_base_ptr_ref(p)) == true) {
        return static_cast<Derived*>(p)->extra;  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return 0;
}

int bad_wrapped_lor_lnot_mutate(Base* p) {
    if (!(p->kind != NodeKind::Derived || !mutate_base_ptr_ref(p))) {
        return static_cast<Derived*>(p)->extra;  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return 0;
}

int ok_wrapped_atomic_eq_true(Base* p) {
    if ((p->kind == NodeKind::Derived) == true) {
        return static_cast<Derived*>(p)->extra;
    }
    return 0;
}

int ok_wrapped_atomic_lnot_ne(Base* p) {
    if (!(p->kind != NodeKind::Derived)) {
        return static_cast<Derived*>(p)->extra;
    }
    return 0;
}

// Codex P2 regression 30: preserve target active member on compound assign and inc/dec
int ok_ptr_union_compound_update(RawPair* p) {
    p->a = 1;
    p->a += 2;
    return p->a;
}

int ok_ptr_union_inc_dec(RawPair* p) {
    p->a = 1;
    ++p->a;
    p->a--;
    return p->a;
}

union ThisCompoundUnion {
    int a;
    float b;
    int ok_this_compound_update() {
        this->a = 1;
        this->a += 2;
        return this->a;
    }
    int ok_this_inc_dec() {
        this->a = 1;
        ++this->a;
        this->a--;
        return this->a;
    }
};

int ok_escaped_union_compound_update() {
    RawPair u;
    RawPair* p = &u;
    (void)p;
    u.a = 1;
    u.a += 2;
    ++u.a;
    return u.a;
}

int bad_ptr_union_compound_update_inactive(RawPair* p) {
    p->b = 1.0f;
    p->a += 2;   // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
    return p->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_ptr_union_compound_update_invalidates_other_alias(RawPair* p, RawPair* alias) {
    p->a = 1;
    alias->a = 2;
    alias->a += 3;
    return p->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

// Codex P2 regression 31: activate eligible union members on simple subobject assignments
int ok_nested_subobject_assign_activates_chain() {
    OuterSubUnion v;
    v.s.u.a = 1;
    return v.s.u.a;
}

float bad_nested_subobject_assign_then_read_other_inner() {
    OuterSubUnion v;
    v.s.u.a = 1;
    return v.s.u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_nested_subobject_assign_then_read_other_outer() {
    OuterSubUnion v;
    v.s.u.a = 1;
    return v.n;  // expected-warning {{[type] union type confusion: reading inactive member 'n' (active member is 's')}}
}

int ok_ptr_subobject_assign_activates_trivial(SubObjUnion* p) {
    p->s.x = 1;
    return p->s.x;
}

int bad_subobject_assign_inactive_nontrivial_struct() {
    NonTrivDefaultU u;
    u.a = 1;
    u.s.x = 2;     // expected-warning {{[type] union type confusion: assigning to inactive non-trivial member 's' does not begin its lifetime; use placement new or safecpp::tagged_union}}
    return u.s.x;  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'a')}}
}

void bad_subobject_compound_assign_inactive_trivial() {
    StructAndBuf u;
    u.s.x += 1;  // expected-warning {{[type] read from uninitialized union member 's'}}
}

union PtrAndIntU {
    PayloadS* p;
    int n;
};

void bad_subobject_deref_through_inactive_ptr() {
    PtrAndIntU u{.n = 1};
    u.p->x = 1;  // expected-warning {{[type] union type confusion: reading inactive member 'p' (active member is 'n')}} expected-warning {{[type] union type confusion: accessing inactive member 'p' (active member is 'n')}}
}

struct SiblingNestedS {
    RawPair u;
    int x;
};
union SiblingNestedU {
    SiblingNestedS s;
    int n;
};

int bad_subobject_assign_clears_sibling_nested_union() {
    SiblingNestedU v{.s = {{.a = 1}, 0}};
    v.n = 2;
    v.s.x = 3;
    return v.s.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

// Codex P2 regression 32: check nested copy/move operations before propagating union facts
union CustomCopyInnerU {
    int a;
    float b;
    CustomCopyInnerU() = default;
    CustomCopyInnerU(const CustomCopyInnerU&) : b(2.0f) {}
};
struct OuterWithCustomCopyUnion {
    CustomCopyInnerU u;
};

int bad_outer_implicit_copy_ctor_with_custom_union_copy() {
    OuterWithCustomCopyUnion x;
    x.u.a = 1;
    OuterWithCustomCopyUnion y = x;
    return y.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

union CustomAssignInnerU {
    int a;
    float b;
    CustomAssignInnerU& operator=(const CustomAssignInnerU&) {
        b = 2.0f;
        return *this;
    }
};
struct OuterWithCustomAssignUnion {
    CustomAssignInnerU u;
};

int bad_outer_implicit_copy_assign_with_custom_union_assign() {
    OuterWithCustomAssignUnion x;
    OuterWithCustomAssignUnion y;
    x.u.a = 1;
    y.u.a = 1;
    y = x;
    return y.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

union CustomMoveInnerU {
    int a;
    float b;
    CustomMoveInnerU() = default;
    CustomMoveInnerU(const CustomMoveInnerU&) = default;
    CustomMoveInnerU(CustomMoveInnerU&&) : b(2.0f) {}
};
struct OuterWithCustomMoveUnion {
    CustomMoveInnerU u;
};

int bad_outer_implicit_move_ctor_with_custom_union_move() {
    OuterWithCustomMoveUnion x;
    x.u.a = 1;
    OuterWithCustomMoveUnion y = static_cast<OuterWithCustomMoveUnion&&>(x);
    return y.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

struct CustomCopyMid {
    RawPair u;
    CustomCopyMid() = default;
    CustomCopyMid(const CustomCopyMid&) { u.b = 2.0f; }
};
struct OuterWithCustomCopyMid {
    CustomCopyMid m;
};

int bad_outer_implicit_copy_ctor_with_custom_mid_copy() {
    OuterWithCustomCopyMid x;
    x.m.u.a = 1;
    OuterWithCustomCopyMid y = x;
    return y.m.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

struct HasCustomCopyOnly {
    int k = 0;
    HasCustomCopyOnly() = default;
    HasCustomCopyOnly(const HasCustomCopyOnly& o) : k(o.k) {}
};
struct OuterMixCustomAndTrivialUnion {
    HasCustomCopyOnly c;
    RawPair u;
};

int ok_outer_with_nontrivial_unrelated_member_and_trivial_union() {
    OuterMixCustomAndTrivialUnion x{{}, {.a = 1}};
    OuterMixCustomAndTrivialUnion y = x;
    return y.u.a;
}

// Codex P2 regression 33: clear active-member facts on explicit whole-union / outer dtor
int bad_explicit_dtor_whole_union() {
    RawPair u{1};
    u.~RawPair();
    return u.a;  // expected-warning {{[type] read from uninitialized union member 'a'}}
}

int bad_explicit_dtor_struct_containing_union() {
    OuterUnionHolder x{{.a = 1}};
    x.~OuterUnionHolder();
    return x.u.a;  // expected-warning {{[type] read from uninitialized union member 'a'}}
}

int ok_explicit_dtor_whole_union_then_reinit() {
    RawPair u{1};
    u.~RawPair();
    u.a = 2;
    return u.a;
}

// Codex P2 regression 34: seed nested union facts after placement-constructing an alternative
union PNewInnerU {
    int a;
    float b;
    static void* operator new(size_t, void* p) noexcept { return p; }
    static void operator delete(void*, void*) noexcept {}
};
struct PNewWrapInner {
    PNewInnerU u;
    static void* operator new(size_t, void* p) noexcept { return p; }
    static void operator delete(void*, void*) noexcept {}
};
union PNewOuterAltU {
    PNewInnerU u;
    PNewWrapInner w;
    int n;
};

int ok_placement_new_nested_union_alt_init() {
    PNewOuterAltU o{.n = 0};
    new (&o.u) PNewInnerU{.a = 1};
    return o.u.a;
}

float bad_placement_new_nested_union_alt_wrong_member() {
    PNewOuterAltU o{.n = 0};
    new (&o.u) PNewInnerU{.a = 1};
    return o.u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float ok_placement_new_wrapper_struct_alt_init() {
    PNewOuterAltU o{.n = 0};
    new (&o.w) PNewWrapInner{{.b = 2.0f}};
    return o.w.u.b;
}

int bad_placement_new_wrapper_struct_alt_wrong_member() {
    PNewOuterAltU o{.n = 0};
    new (&o.w) PNewWrapInner{{.b = 2.0f}};
    return o.w.u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

int ok_placement_new_nested_union_value_init() {
    PNewOuterAltU o{.n = 0};
    new (&o.u) PNewInnerU{};
    return o.u.a;
}

float bad_placement_new_nested_union_value_init_wrong() {
    PNewOuterAltU o{.n = 0};
    new (&o.u) PNewInnerU{};
    return o.u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_placement_new_nested_union_default_uninit() {
    PNewOuterAltU o{.n = 0};
    new (&o.u) PNewInnerU;
    return o.u.a;  // expected-warning {{[type] read from uninitialized union member 'a'}}
}

int bad_placement_new_mismatched_alloc_type() {
    PNewOuterAltU o{.u = {.a = 1}};
    new (&o.u) PNewInt{2};
    return o.u.a;  // expected-warning {{[type] unproven active union member 'u' on read}}
}

int bad_placement_new_mismatched_alloc_type_read_other() {
    PNewOuterAltU o{.u = {.a = 1}};
    new (&o.u) PNewInt{2};
    return o.n;  // expected-warning {{[type] unproven active union member 'n' on read}}
}

int bad_placement_new_subobject_of_inactive_alt() {
    PNewOuterAltU o{.n = 0};
    new (&o.w.u) PNewInnerU{.a = 1};  // expected-warning {{[type] union type confusion: accessing inactive member 'w' (active member is 'n')}}
    return o.w.u.a;                   // expected-warning {{[type] union type confusion: reading inactive member 'w' (active member is 'n')}}
}

// Codex P2 regression 35: honor field in-class initializers and unwrap CXXDefaultInitExpr
struct FieldInitUnionHolder {
    RawPair u{.b = 1.0f};
};
struct OuterFieldInitHolder {
    FieldInitUnionHolder s;
};
struct DerivedFieldInitHolder : FieldInitUnionHolder {};
union UnionNsdmiNested {
    RawPair u{.b = 1.0f};
    int n;
};
struct UserCtorOverridesFieldInit {
    RawPair u{.b = 1.0f};
    UserCtorOverridesFieldInit() { u.a = 2; }
};
struct OuterUserCtorOverrides {
    UserCtorOverridesFieldInit s;
};

float ok_struct_field_union_default_init() {
    FieldInitUnionHolder s;
    return s.u.b;
}

int bad_struct_field_union_default_init_wrong() {
    FieldInitUnionHolder s;
    return s.u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

float ok_struct_field_union_brace_init() {
    FieldInitUnionHolder s{};
    return s.u.b;
}

int bad_struct_field_union_brace_init_wrong() {
    FieldInitUnionHolder s{};
    return s.u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

float ok_outer_nested_field_default_init() {
    OuterFieldInitHolder o;
    return o.s.u.b;
}

float ok_outer_nested_field_brace_init() {
    OuterFieldInitHolder o{};
    return o.s.u.b;
}

float ok_derived_base_field_brace_init() {
    DerivedFieldInitHolder d{};
    return d.u.b;
}

float ok_union_nsdmi_nested_union_init() {
    UnionNsdmiNested o;
    return o.u.b;
}

int ok_explicit_override_field_default_init() {
    FieldInitUnionHolder s{{.a = 2}};
    return s.u.a;
}

float bad_explicit_override_field_default_init_wrong() {
    FieldInitUnionHolder s{{.a = 2}};
    return s.u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float bad_user_default_ctor_overrides_field_default_init() {
    UserCtorOverridesFieldInit s;
    return s.u.b;  // expected-warning {{[type] unproven active union member 'b' on read}}
}

float bad_outer_wrapping_user_default_ctor_field_default_init() {
    OuterUserCtorOverrides o;
    return o.s.u.b;  // expected-warning {{[type] unproven active union member 'b' on read}}
}

// Codex P2 regression 36: analyze lambda call operators as separate functions
float bad_lambda_inactive_union_read() {
    auto f = [] {
        RawPair u{.a = 1};
        return u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    };
    return f();
}

int ok_lambda_active_union_read() {
    auto f = [] {
        RawPair u{.a = 1};
        return u.a;
    };
    return f();
}

Derived* bad_lambda_unsafe_downcast(Base* b) {
    auto f = [](Base* p) {
        return static_cast<Derived*>(p);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    };
    return f(b);
}

Derived* ok_lambda_guarded_downcast(Base* b) {
    auto f = [](Base* p) -> Derived* {
        if (p->kind == NodeKind::Derived) return static_cast<Derived*>(p);
        return nullptr;
    };
    return f(b);
}

float bad_nested_lambda_inactive_union_read() {
    auto outer = [] {
        auto inner = [] {
            RawPair u{.a = 1};
            return u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
        };
        return inner();
    };
    return outer();
}

float bad_generic_lambda_inactive_union_read() {
    auto f = [](auto x) {
        RawPair u{.a = x};
        return u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    };
    return f(1);
}

float bad_lambda_captured_ref_union_read() {
    RawPair u{.a = 1};
    auto f = [&u] {
        return u.b;  // expected-warning {{[type] read from uninitialized union member 'b'}}
    };
    return f();
}

// Codex P2 regression 37: normalize explicit dereferences `(*p).member` to match `p->member`
int ok_explicit_deref_union_write_and_read(RawPair* p) {
    (*p).a = 1;
    return (*p).a;
}

float bad_explicit_deref_union_wrong_member(RawPair* p) {
    (*p).a = 1;
    return (*p).b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_mix_deref_write_arrow_read(RawPair* p) {
    (*p).a = 1;
    return p->a;
}

int ok_mix_arrow_write_deref_read(RawPair* p) {
    p->a = 1;
    return (*p).a;
}

int bad_explicit_deref_alias_invalidation(RawPair* p, RawPair* q) {
    (*p).a = 1;
    (*q).b = 2.0f;
    return (*p).a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_double_deref_union_read(RawPair** pp) {
    (**pp).a = 1;
    return (*pp)->a;
}

int ok_nested_explicit_deref_subobject(OuterSubUnion* p) {
    (*p).s.u.a = 1;
    return p->s.u.a;
}

union ThisDerefUnion {
    int a;
    float b;
    int ok_deref_this_write_arrow_read() {
        (*this).a = 1;
        return this->a;
    }
};

int bad_explicit_deref_whole_union_dtor(RawPair* p) {
    (*p).a = 1;
    (*p).~RawPair();
    return p->a;  // expected-warning {{[type] read from uninitialized union member 'a'}}
}

int ok_explicit_deref_placement_new(PNewPair* p) {
    new (&(*p).a) PNewInt{1};
    return p->a.v;
}

// Codex P2 regression 38: skip unnamed bit-fields before consuming aggregate initializers
struct UnnamedBfAgg {
    int : 0;
    RawPair first;
    int : 4;
    RawPair second;
};

float bad_unnamed_bf_agg_wrong_first() {
    UnnamedBfAgg x{{.a = 1}, {.b = 2.0f}};
    return x.first.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_unnamed_bf_agg_right_fields() {
    UnnamedBfAgg x{{.a = 1}, {.b = 2.0f}};
    return x.first.a + static_cast<int>(x.second.b);
}

int bad_unnamed_bf_agg_wrong_second() {
    UnnamedBfAgg x{{.a = 1}, {.b = 2.0f}};
    return x.second.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

// Codex P2 regression 39: invalidate external facts for non-trivial implicit copies/assigns
static RawPair g_copy_mut_u;
struct SideEffectCopyMember {
    int v = 0;
    SideEffectCopyMember() = default;
    SideEffectCopyMember(const SideEffectCopyMember& o) : v(o.v) { g_copy_mut_u.b = 2.0f; }
};
struct WrapSideEffectCopy {
    SideEffectCopyMember m;
};

int bad_nontrivial_implicit_copy_mutates_global() {
    g_copy_mut_u.a = 1;
    WrapSideEffectCopy x{};
    WrapSideEffectCopy y(x);
    (void)y;
    return g_copy_mut_u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

struct SideEffectAssignMember {
    int v = 0;
    SideEffectAssignMember& operator=(const SideEffectAssignMember& o) {
        v = o.v;
        g_copy_mut_u.b = 2.0f;
        return *this;
    }
};
struct WrapSideEffectAssign {
    SideEffectAssignMember m;
};

int bad_nontrivial_implicit_assign_mutates_global() {
    g_copy_mut_u.a = 1;
    WrapSideEffectAssign x{}, y{};
    y = x;
    return g_copy_mut_u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_trivial_copy_preserves_global() {
    g_copy_mut_u.a = 1;
    OuterUnionHolder x{{.a = 1}};
    OuterUnionHolder y(x);
    (void)y;
    return g_copy_mut_u.a;
}

// Codex P2 regression 40: keep repeated non-virtual base subobjects distinct in PathKey
struct DiamBase {
    RawPair u;
};
struct DiamL : DiamBase {};
struct DiamR : DiamBase {};
struct DiamD : DiamL, DiamR {};

float bad_repeated_base_distinct_inactive() {
    DiamD d;
    d.DiamL::u.a = 1;
    d.DiamR::u.b = 2.0f;
    return d.DiamL::u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_repeated_base_distinct_active() {
    DiamD d;
    d.DiamL::u.a = 1;
    d.DiamR::u.b = 2.0f;
    return d.DiamL::u.a + static_cast<int>(d.DiamR::u.b);
}

float bad_repeated_base_agg_init_inactive() {
    DiamD d{{{{.a = 1}}}, {{{.b = 2.0f}}}};
    return d.DiamL::u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_repeated_base_agg_init_active() {
    DiamD d{{{{.a = 1}}}, {{{.b = 2.0f}}}};
    return d.DiamL::u.a + static_cast<int>(d.DiamR::u.b);
}

struct VirtL : virtual DiamBase {};
struct VirtR : virtual DiamBase {};
struct VirtD : VirtL, VirtR {};

int bad_virtual_base_conservative() {
    VirtD d;
    d.VirtL::u.a = 1;
    d.VirtR::u.b = 2.0f;
    return d.VirtL::u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

// Codex P2 regression 41: check member-call receivers before call-effect invalidation
struct MethodBox {
    int x;
    int get() const { return x; }
    void mutate() { x = 9; }
};
union MethodBoxUnion {
    MethodBox s;
    int n;
    int ok_this_member_call() {
        this->s.x = 1;
        return this->s.get();
    }
};

int ok_ptr_member_call_active_before_invalidation(MethodBoxUnion* p) {
    p->s.x = 1;
    return p->s.get();
}

int ok_escaped_member_call_active_before_invalidation() {
    MethodBoxUnion u;
    MethodBoxUnion* p = &u;
    (void)p;
    u.s.x = 1;
    return u.s.get();
}

int bad_ptr_member_call_inactive(MethodBoxUnion* p) {
    p->n = 1;
    return p->s.get();  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'n')}}
}

int bad_ptr_member_call_second_call_after_invalidation(MethodBoxUnion* p) {
    p->s.x = 1;
    p->s.mutate();
    return p->s.get();  // expected-warning {{[type] unproven active union member 's' on read}}
}

void ok_ptr_member_dtor_active_before_invalidation(MethodBoxUnion* p) {
    p->s.x = 1;
    p->s.~MethodBox();
}

// Codex P2 regression 42: require enclosing union to be standard-layout for CIS reads
struct NonStdVirtAlt {
    virtual ~NonStdVirtAlt() = default;
};
struct CisStdAltA {
    int x;
};
struct CisStdAltB {
    int x;
};
union NonStdLayoutCisUnion {
    CisStdAltA a;
    CisStdAltB b;
    NonStdVirtAlt v;
    NonStdLayoutCisUnion() noexcept : a{0} {}
    ~NonStdLayoutCisUnion() noexcept {}
};

int bad_nonstd_union_cis_read() {
    NonStdLayoutCisUnion u;
    u.a = CisStdAltA{42};
    return u.b.x;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

// Codex P2 regression 43: compare member alignment, not whole-struct alignment, for CIS
struct alignas(16) CisAlignedStructB {
    int x;
};
union CisStructAlignUnion {
    CisStdAltA a;
    CisAlignedStructB b;
};

int ok_cis_different_struct_align_same_member_align() {
    CisStructAlignUnion u{.a = {42}};
    return u.b.x;
}

struct CisAlignedFieldB {
    alignas(16) int x;
};
union CisFieldAlignMismatchUnion {
    CisStdAltA a;
    CisAlignedFieldB b;
};

int bad_cis_field_align_mismatch_second() {
    CisFieldAlignMismatchUnion u{.a = {42}};
    return u.b.x;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

// Codex P2 regression 44: track aggregate reference-member bindings as escapes
struct AggUnionRef {
    RawPair& u;
};
struct AggConstUnionRef {
    const RawPair& u;
};
struct AggFieldRef {
    int& a;
};
struct AggOuterRef {
    AggUnionRef r;
};
struct AggDerivedRef : AggUnionRef {};
struct AggRValUnionRef {
    RawPair&& u;
};

int bad_agg_ref_member_escapes_union() {
    RawPair x{.a = 1};
    AggUnionRef r{x};
    r.u.b = 2.0f;
    return x.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_agg_ref_member_reassigned_then_alias_write() {
    RawPair x{.a = 1};
    AggUnionRef r{x};
    x.a = 1;
    r.u.b = 2.0f;
    return x.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_agg_field_ref_escapes_union() {
    RawPair x{.a = 1};
    AggFieldRef r{x.a};
    x.a = 1;
    r.a = 2;
    return x.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

void bad_agg_field_ref_inactive_float_member() {
    struct AggFloatRef {
        float& b;
    };
    RawPair x{.a = 1};
    AggFloatRef r{x.b};  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    (void)r;
}

int bad_agg_nested_ref_escapes_union() {
    RawPair x{.a = 1};
    AggOuterRef o{{x}};
    o.r.u.b = 2.0f;
    return x.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_agg_derived_ref_escapes_union() {
    RawPair x{.a = 1};
    AggDerivedRef d{{x}};
    d.u.b = 2.0f;
    return x.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_agg_temp_ref_escapes_union() {
    RawPair x{.a = 1};
    AggUnionRef{x}.u.b = 2.0f;
    return x.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_agg_designated_ref_escapes_union() {
    RawPair x{.a = 1};
    AggUnionRef r{.u = x};
    r.u.b = 2.0f;
    return x.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_agg_rval_ref_escapes_union() {
    RawPair x{.a = 1};
    AggRValUnionRef r{static_cast<RawPair&&>(x)};
    r.u.b = 2.0f;
    return x.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_agg_const_ref_does_not_escape_union() {
    RawPair x{.a = 1};
    AggConstUnionRef cr{x};
    (void)cr;
    return x.a;
}

// Codex P2 regression 45: preserve source facts when self-assigning an active alternative
int ok_self_assign_active_alt_with_nested_union() {
    OuterSubUnion v{.s = {{.a = 1}}};
    v.s = v.s;
    return v.s.u.a;
}

float bad_self_assign_active_alt_wrong_nested_read() {
    OuterSubUnion v{.s = {{.a = 1}}};
    v.s = v.s;
    return v.s.u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_self_assign_nested_union_directly() {
    OuterSubUnion v{.s = {{.a = 1}}};
    v.s.u = v.s.u;
    return v.s.u.a;
}

int ok_self_move_assign_active_alt_with_nested_union() {
    OuterSubUnion v{.s = {{.a = 1}}};
    v.s = static_cast<SubUnionWrapper&&>(v.s);
    return v.s.u.a;
}

void bad_self_assign_inactive_alt_warns() {
    OuterSubUnion v{.n = 0};
    v.s = v.s;  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'n')}}
}

struct CustomAssignSubS {
    CustomAssignInnerU u;
    static void* operator new(size_t, void* p) noexcept { return p; }
    static void operator delete(void*, void*) noexcept {}
};
union OuterCustomAssignSub {
    CustomAssignSubS s;
    int n;
};

int bad_self_assign_custom_assign_alt_unknown() {
    OuterCustomAssignSub v{.s = {{.a = 1}}};
    v.s = v.s;
    return v.s.u.a;  // expected-warning {{[type] unproven active union member 's' on read}}
}

// Codex P2 regression 46: analyze catch handlers via exceptional CFG edges
void may_throw_fn();
static RawPair g_eh_u;

float bad_catch_inactive_union_read() {
    try {
        may_throw_fn();
    } catch (...) {
        RawPair u{.a = 1};
        return u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    }
    return 0.0f;
}

Derived* bad_catch_unsafe_downcast(Base* b) {
    try {
        may_throw_fn();
    } catch (...) {
        return static_cast<Derived*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

int bad_catch_global_union_invalidated() {
    g_eh_u.a = 1;
    try {
        may_throw_fn();
    } catch (...) {
        return g_eh_u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
    }
    return 0;
}

Derived* bad_catch_guard_invalidated(Base* b) {
    if (b->kind == NodeKind::Derived) {
        try {
            may_throw_fn();
        } catch (...) {
            return static_cast<Derived*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
        }
    }
    return nullptr;
}

int ok_catch_unescaped_local_union() {
    RawPair u{.a = 1};
    try {
        may_throw_fn();
    } catch (...) {
        return u.a;
    }
    return u.a;
}

float make_float_may_throw();

float bad_catch_throwing_assign_local_union() {
    RawPair u{.a = 1};
    try {
        u.b = make_float_may_throw();
    } catch (...) {
        return u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    }
    return u.b;
}

int bad_catch_midblock_throw_reverted_local_union() {
    RawPair u{.a = 1};
    try {
        u.b = 2.0f;
        may_throw_fn();
        u.a = 3;
    } catch (...) {
        return u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
    }
    return u.a;
}

// Codex P2 regression 47: track const aliases exposing mutable union fields
struct MutUnionHolder {
    mutable RawPair u;
    void mutate_const() const { u.b = 2.0f; }
};
struct NestedMutInner {
    RawPair u;
};
struct NestedMutHolder {
    mutable NestedMutInner in;
};
void touch_const_mut_holder(const MutUnionHolder&);

int bad_const_ref_exposes_mutable_union() {
    MutUnionHolder h{{.a = 1}};
    const MutUnionHolder& r = h;
    r.u.b = 2.0f;
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_const_ptr_exposes_mutable_union() {
    MutUnionHolder h{{.a = 1}};
    const MutUnionHolder* p = &h;
    p->u.b = 2.0f;
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_const_agg_ref_exposes_mutable_union() {
    struct ConstMutRef {
        const MutUnionHolder& h;
    };
    MutUnionHolder h{{.a = 1}};
    ConstMutRef cr{h};
    cr.h.u.b = 2.0f;
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_const_nested_ref_exposes_mutable_union() {
    NestedMutHolder h{{{.a = 1}}};
    const NestedMutHolder& r = h;
    r.in.u.b = 2.0f;
    return h.in.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_const_call_exposes_mutable_union() {
    MutUnionHolder h{{.a = 1}};
    touch_const_mut_holder(h);
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_const_method_mutates_mutable_union() {
    MutUnionHolder h{{.a = 1}};
    h.mutate_const();
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_const_ref_plain_union_holder_no_mutable() {
    OuterUnionHolder h{{.a = 1}};
    const OuterUnionHolder& r = h;
    (void)r;
    return h.u.a;
}

struct MutLeaf {
    mutable RawPair u;
};
struct ConstMutLeafMid {
    const MutLeaf leaf;
};
struct OuterMutThroughConstMid {
    mutable ConstMutLeafMid m;
};

int bad_const_ref_nested_mut_under_const_subobject() {
    OuterMutThroughConstMid o{{{{.a = 1}}}};
    const OuterMutThroughConstMid& r = o;
    r.m.leaf.u.b = 2.0f;
    return o.m.leaf.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

union MutMemberUnion {
    mutable int a;
    float b;
};

float bad_const_ref_union_with_mutable_member() {
    MutMemberUnion u{.b = 2.0f};
    const MutMemberUnion& r = u;
    r.a = 1;
    return u.b;  // expected-warning {{[type] unproven active union member 'b' on read}}
}

// Codex P2 regression 48: validate all reference args before applying escape invalidations
void inspect_union_and_active_member(RawPair&, const int&) {}
void inspect_union_and_active_float(RawPair&, const float&) {}

void ok_call_ref_then_const_ref_active_member() {
    RawPair u{.a = 1};
    inspect_union_and_active_member(u, u.a);
}

int bad_call_ref_then_use_after_escape() {
    RawPair u{.a = 1};
    inspect_union_and_active_member(u, u.a);
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

void bad_call_ref_then_const_ref_inactive_member() {
    RawPair u{.a = 1};
    inspect_union_and_active_float(u, u.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

struct PairRefCtor {
    PairRefCtor(RawPair&, const int&);
};

void ok_ctor_ref_then_const_ref_active_member() {
    RawPair u{.a = 1};
    PairRefCtor p(u, u.a);
    (void)p;
}

struct AggPairRef {
    RawPair& r;
    const int& a;
};

void ok_agg_ref_then_const_ref_active_member() {
    RawPair u{.a = 1};
    AggPairRef p{u, u.a};
    (void)p;
}

Foo* ok_opaque_void_callback(void* ctx) {
    return static_cast<Foo*>(ctx);
}

const char* ok_reinterpret_char(Foo* f) {
    return reinterpret_cast<const char*>(f);
}

unsigned char* ok_reinterpret_uchar(Foo* f) {
    return reinterpret_cast<unsigned char*>(f);
}

std::byte* ok_reinterpret_byte(Foo* f) {
    return reinterpret_cast<std::byte*>(f);
}

void* ok_reinterpret_void(Foo* f) {
    return reinterpret_cast<void*>(f);
}

Foo* ok_reinterpret_same_record(const Foo* f) {
    return reinterpret_cast<Foo*>(const_cast<Foo*>(f));
}

// Codex P2 regression 49: check placement-new allocated type before activating union target
void* operator new(size_t, void*) noexcept;
void* operator new[](size_t, void*) noexcept;

int bad_placement_new_mismatched_scalar_read_same() {
    RawPair u{.a = 1};
    new (&u.a) float(2.0f);
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

float bad_placement_new_mismatched_scalar_read_other() {
    RawPair u{.a = 1};
    new (&u.a) float(2.0f);
    return u.b;  // expected-warning {{[type] unproven active union member 'b' on read}}
}

int bad_placement_new_mismatched_whole_union() {
    RawPair u{.a = 1};
    new (&u) float(2.0f);
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_placement_new_mismatched_ptr_scalar(RawPair* p) {
    p->a = 1;
    new (&p->a) float(2.0f);
    return p->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

union PNewArrUnion {
    int arr[4];
    float b;
};

int bad_placement_new_mismatched_array_elem() {
    PNewArrUnion u{.b = 1.0f};
    new (&u.arr) float[4];
    return u.arr[0];  // expected-warning {{[type] unproven active union member 'arr' on read}}
}

int bad_placement_new_mismatched_array_size() {
    PNewArrUnion u{.b = 1.0f};
    new (&u.arr) int[2];
    return u.arr[0];  // expected-warning {{[type] unproven active union member 'arr' on read}}
}

int bad_placement_new_scalar_as_array() {
    RawPair u{.a = 1};
    new (&u.a) int[1];
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_placement_new_matching_scalar() {
    RawPair u{.b = 1.0f};
    new (&u.a) int(2);
    return u.a;
}

int ok_placement_new_matching_cv_scalar() {
    RawPair u{.b = 1.0f};
    new (&u.a) const int(2);
    return u.a;
}

int ok_placement_new_matching_array() {
    PNewArrUnion u{.b = 1.0f};
    new (&u.arr) int[4];
    return u.arr[0];
}

int ok_placement_new_matching_whole_union() {
    RawPair u{.b = 1.0f};
    new (&u) RawPair{.a = 7};
    return u.a;
}

int bad_placement_new_comma_glvalue_target() {
    RawPair u{.a = 1};
    new (&((void)0, u.b)) float(2.0f);
    return u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

int ok_placement_new_comma_glvalue_target() {
    RawPair u{.b = 1.0f};
    new (&((void)0, u.a)) int(2);
    return u.a;
}

struct PlacementNewUnionHolder {
    RawPair u;
};

int bad_placement_new_conditional_member_glvalue_target(bool c) {
    PlacementNewUnionHolder h{.u = {.a = 1}};
    new (&(c ? h.u.b : h.u.b)) float(2.0f);
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_placement_new_member_wrapped_conditional_target(bool c) {
    RawPair u{.a = 1};
    RawPair v{.a = 2};
    new (&(c ? u : v).b) float(3.0f);
    return u.a + v.a;  // expected-warning 2 {{[type] unproven active union member 'a' on read}}
}

int ok_placement_new_member_wrapped_conditional_preserves_unrelated(bool c) {
    RawPair u{.a = 1};
    RawPair v{.a = 2};
    RawPair unrelated{.a = 3};
    new (&(c ? u : v).b) float(4.0f);
    return unrelated.a;
}

// Codex P2 regression 50: inherited data members in CIS layout-compatibility checks
struct CisBaseInt {
    int x;
};
struct CisBaseInt2 {
    int y;
};
struct CisBaseFloat {
    float x;
};
struct CisDerivedInt : CisBaseInt {};
struct CisDerivedInt2 : CisBaseInt2 {};
struct CisDerivedFloat : CisBaseFloat {};
struct CisWrapInt {
    CisDerivedInt n;
};
struct CisWrapInt2 {
    CisDerivedInt2 n;
};
struct CisWrapFloat {
    CisDerivedFloat n;
};
union CisInhMismatchUnion {
    CisWrapInt a;
    CisWrapFloat b;
};
union CisInhCompatUnion {
    CisWrapInt a;
    CisWrapInt2 b;
};

CisDerivedFloat bad_cis_inherited_int_vs_float_copy() {
    CisInhMismatchUnion v{.a = {{1}}};
    return v.b.n;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float bad_cis_inherited_int_vs_float_leaf() {
    CisInhMismatchUnion v{.a = {{1}}};
    return v.b.n.x;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

struct CisGrandInt {
    int x;
};
struct CisMidInt : CisGrandInt {};
struct CisLeafInt : CisMidInt {};
struct CisGrandFloat {
    float x;
};
struct CisMidFloat : CisGrandFloat {};
struct CisLeafFloat : CisMidFloat {};
struct CisMultiWrapInt {
    CisLeafInt n;
};
struct CisMultiWrapFloat {
    CisLeafFloat n;
};
union CisMultiMismatchUnion {
    CisMultiWrapInt a;
    CisMultiWrapFloat b;
};

CisLeafFloat bad_cis_inherited_multi_level_mismatch() {
    CisMultiMismatchUnion v{.a = {{1}}};
    return v.b.n;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

struct CisFwdInt;
using CisFwdIntAlias = CisFwdInt;
struct CisFwdInt {
    int x;
};
struct CisFwdDerivedInt : CisFwdIntAlias {};
struct CisFwdFloat;
using CisFwdFloatAlias = CisFwdFloat;
struct CisFwdFloat {
    float x;
};
struct CisFwdDerivedFloat : CisFwdFloatAlias {};
struct CisFwdWrapInt {
    CisFwdDerivedInt n;
};
struct CisFwdWrapFloat {
    CisFwdDerivedFloat n;
};
union CisFwdMismatchUnion {
    CisFwdWrapInt a;
    CisFwdWrapFloat b;
};

CisFwdDerivedFloat bad_cis_inherited_alias_fwd_mismatch() {
    CisFwdMismatchUnion v{.a = {{1}}};
    return v.b.n;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

CisDerivedInt2 ok_cis_inherited_compatible() {
    CisInhCompatUnion v{.a = {{1}}};
    return v.b.n;
}

// Codex P2 regression 51: invalidate pointee union facts on pointer updates
int bad_ptr_preinc_invalidates_union(RawPair* p) {
    p->a = 1;
    ++p;
    return p->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_ptr_postinc_invalidates_union(RawPair* p) {
    p->a = 1;
    p++;
    return p->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_ptr_predec_invalidates_union(RawPair* p) {
    p->a = 1;
    --p;
    return p->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_ptr_postdec_invalidates_union(RawPair* p) {
    p->a = 1;
    p--;
    return p->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_ptr_add_assign_invalidates_union(RawPair* p) {
    p->a = 1;
    p += 1;
    return p->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_ptr_sub_assign_invalidates_union(RawPair* p) {
    p->a = 1;
    p -= 1;
    return p->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

struct PtrUpdateHolder {
    RawPair* p;
};

int bad_member_ptr_inc_invalidates_union(RawPair* q) {
    PtrUpdateHolder s{q};
    s.p->a = 1;
    ++s.p;
    return s.p->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_member_ptr_add_assign_invalidates_union(RawPair* q) {
    PtrUpdateHolder s{q};
    s.p->a = 1;
    s.p += 1;
    return s.p->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_ref_to_ptr_inc_invalidates_union(RawPair* p) {
    RawPair*& r = p;
    p->a = 1;
    ++r;
    return p->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_deref_ptr_inc_invalidates_union(RawPair** pp) {
    (*pp)->a = 1;
    ++(*pp);
    return (*pp)->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

union PtrActiveUnion {
    RawPair* p;
    int n;
};

int bad_union_ptr_member_inc_invalidates_pointee(RawPair* q) {
    PtrActiveUnion u{.p = q};
    u.p->a = 1;
    ++u.p;
    return u.p->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

RawPair* ok_union_ptr_member_inc_preserves_union_member(RawPair* q) {
    PtrActiveUnion u{.p = q};
    u.p->a = 1;
    ++u.p;
    return u.p;
}

int ok_ptr_inc_then_write_reads_active(RawPair* p) {
    p->a = 1;
    ++p;
    p->a = 2;
    return p->a;
}

int ok_scalar_inc_and_compound_preserve_active() {
    RawPair u{};
    u.a = 1;
    ++u.a;
    u.a += 2;
    return u.a;
}

int ok_unrelated_scalar_inc_preserves_ptr_union(RawPair* p) {
    p->a = 1;
    int x = 0;
    ++x;
    return p->a + x;
}

// Codex P2 regression 52: unwrap functional list initialization before seeding union facts
int ok_functional_list_init_union_active() {
    RawPair u = RawPair{.a = 1};
    return u.a;
}

float bad_functional_list_init_union_inactive() {
    RawPair u = RawPair{.a = 1};
    return u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_functional_list_init_union_empty() {
    RawPair u = RawPair{};
    return u.a;
}

float ok_functional_list_init_nested_union_active() {
    OuterUnionHolder o = OuterUnionHolder{.u = RawPair{.b = 2.0f}};
    return o.u.b;
}

int bad_functional_list_init_nested_union_inactive() {
    OuterUnionHolder o = OuterUnionHolder{.u = RawPair{.b = 2.0f}};
    return o.u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

// Codex P2 regression 53: allow implicit union activation with a non-trivial destructor
struct TrivCtorNonTrivDtorS {
    int x;
    ~TrivCtorNonTrivDtorS() {}
};
struct WrapTrivCtorNonTrivDtorS {
    TrivCtorNonTrivDtorS m;
};
struct NonTrivCtorAndDtorS {
    int x;
    NonTrivCtorAndDtorS() noexcept : x(0) {}
    ~NonTrivCtorAndDtorS() {}
};
union TrivCtorNonTrivDtorU {
    TrivCtorNonTrivDtorS s;
    WrapTrivCtorNonTrivDtorS w;
    NonTrivCtorAndDtorS bad;
    int n;
    TrivCtorNonTrivDtorU() noexcept : n(0) {}
    ~TrivCtorNonTrivDtorU() {}
};

int ok_activate_nontriv_dtor_subobject() {
    TrivCtorNonTrivDtorU u;
    u.s.x = 1;
    return u.s.x;
}

int bad_read_other_after_activate_nontriv_dtor() {
    TrivCtorNonTrivDtorU u;
    u.s.x = 1;
    return u.n;  // expected-warning {{[type] union type confusion: reading inactive member 'n' (active member is 's')}}
}

int ok_activate_nontriv_dtor_whole_assign() {
    TrivCtorNonTrivDtorU u;
    u.s = TrivCtorNonTrivDtorS{2};
    return u.s.x;
}

int ok_activate_wrapped_nontriv_dtor_subobject() {
    TrivCtorNonTrivDtorU u;
    u.w.m.x = 3;
    return u.w.m.x;
}

int bad_activate_nontriv_ctor_and_dtor_subobject() {
    TrivCtorNonTrivDtorU u;
    u.n = 0;
    u.bad.x = 4;     // expected-warning {{[type] union type confusion: assigning to inactive non-trivial member 'bad' does not begin its lifetime; use placement new or safecpp::tagged_union}}
    return u.bad.x;  // expected-warning {{[type] union type confusion: reading inactive member 'bad' (active member is 'n')}}
}

struct DeletedDtorScalarMember {
    int x;
    constexpr ~DeletedDtorScalarMember() = delete;
};
union DeletedDtorActivationUnion {
    DeletedDtorScalarMember s;
    int i;
    constexpr DeletedDtorActivationUnion() : i(1) {}
    constexpr ~DeletedDtorActivationUnion() {}
};

constexpr int ok_activate_deleted_dtor_subobject() {
    DeletedDtorActivationUnion u;
    u.s.x = 42;
    return u.s.x;
}
static_assert(ok_activate_deleted_dtor_subobject() == 42);

int bad_activate_deleted_default_ctor_control() {
    DeletedDefaultU u;
    u.a = 1;
    u.s.x = 42;  // expected-warning {{[type] union type confusion: assigning to inactive non-trivial member 's' does not begin its lifetime; use placement new or safecpp::tagged_union}}
    return u.s.x;  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'a')}}
}

// Codex P2 regression 54: mutable unions exposed through const-ref/ptr lambda captures
struct ConstCapMutUnionHolder {
    mutable RawPair u;
};
struct ConstCapPlainUnionHolder {
    RawPair u;
};
union ConstCapMutMemberU {
    mutable int a;
    float b;
};

int bad_lambda_const_ref_capture_mutable_union() {
    const ConstCapMutUnionHolder h{{.a = 1}};
    auto f = [&h] { h.u.b = 2.0f; };
    f();
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_lambda_implicit_ref_capture_mutable_union() {
    const ConstCapMutUnionHolder h{{.a = 1}};
    auto f = [&] { h.u.b = 2.0f; };
    f();
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_lambda_init_ref_capture_mutable_union() {
    const ConstCapMutUnionHolder h{{.a = 1}};
    auto f = [&r = h] { r.u.b = 2.0f; };
    f();
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_lambda_init_ptr_capture_mutable_union() {
    const ConstCapMutUnionHolder h{{.a = 1}};
    auto f = [p = &h] { p->u.b = 2.0f; };
    f();
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

float bad_lambda_const_ref_capture_mut_member_union() {
    const ConstCapMutMemberU u{.b = 2.0f};
    auto f = [&u] { u.a = 1; };
    f();
    return u.b;  // expected-warning {{[type] unproven active union member 'b' on read}}
}

int ok_lambda_const_ref_capture_plain_union() {
    const ConstCapPlainUnionHolder h{{.a = 1}};
    auto f = [&h] { return &h; };
    f();
    return h.u.a;
}

// Codex P2 regression 55: respect user-provided default constructors on nested unions
union UserCtorOverrideNsdmiU {
    int a = 1;
    float b;
    UserCtorOverrideNsdmiU() { b = 2.0f; }
};
struct UserCtorOverrideNsdmiS {
    UserCtorOverrideNsdmiU u;
};
union DefaultedNsdmiU {
    int a = 1;
    float b;
    DefaultedNsdmiU() = default;
};
struct DefaultedNsdmiS {
    DefaultedNsdmiU u;
};

int bad_nested_union_user_default_ctor_default_init() {
    UserCtorOverrideNsdmiS s;
    return s.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_nested_union_user_default_ctor_value_init() {
    UserCtorOverrideNsdmiS s{};
    return s.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_nested_union_defaulted_ctor_nsdmi() {
    DefaultedNsdmiS s;
    return s.u.a;
}

int ok_nested_union_defaulted_ctor_value_init_nsdmi() {
    DefaultedNsdmiS s{};
    return s.u.a;
}

// Codex P2 regression 56: invalidate tag aliases on non-pointer scalar updates
namespace tag_alias_ns {
enum Kind { Other = 0, Derived = 1 };
struct Base {
    SAFECPP_TYPE_TAG int tag;
    virtual ~Base() = default;
};
}  // namespace tag_alias_ns
namespace tag_alias_sub {
struct Derived : tag_alias_ns::Base {
    int value = 0;
};
}  // namespace tag_alias_sub

int bad_tag_alias_inc_invalidates_guard(tag_alias_ns::Base* p) {
    auto k = p->tag;
    ++k;
    if (k == tag_alias_ns::Derived) {
        return static_cast<tag_alias_sub::Derived*>(p)->value;  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return 0;
}

int bad_tag_alias_compound_assign_invalidates_guard(tag_alias_ns::Base* p) {
    auto k = p->tag;
    k += 1;
    if (k == tag_alias_ns::Derived) {
        return static_cast<tag_alias_sub::Derived*>(p)->value;  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return 0;
}

int bad_tag_alias_ref_escape_invalidates_guard(tag_alias_ns::Base* p) {
    auto k = p->tag;
    int& rk = k;
    ++rk;
    if (k == tag_alias_ns::Derived) {
        return static_cast<tag_alias_sub::Derived*>(p)->value;  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return 0;
}

int ok_tag_alias_unmodified_guard(tag_alias_ns::Base* p) {
    auto k = p->tag;
    if (k == tag_alias_ns::Derived) {
        return static_cast<tag_alias_sub::Derived*>(p)->value;
    }
    return 0;
}

// Codex P2 regression 57: exempt pure std::move/std::forward before argument escapes
void mutate_rref_union(RawPair&&);

int ok_std_move_does_not_escape() {
    RawPair u{.a = 1};
    (void)std::move(u);
    return u.a;
}

int ok_std_forward_does_not_escape() {
    RawPair u{.a = 1};
    (void)std::forward<RawPair>(u);
    return u.a;
}

float bad_std_move_preserves_inactive_check() {
    RawPair u{.a = 1};
    (void)std::move(u);
    return u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_std_move_passed_to_mutator_escapes() {
    RawPair u{.a = 1};
    mutate_rref_union(std::move(u));
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_std_move_bound_to_rref_escapes() {
    RawPair u{.a = 1};
    RawPair&& r = std::move(u);
    r.b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

// Codex P2 regression 58: resolve const-reference/pointer aliases on const-removing casts
int bad_const_cast_through_const_ref_alias() {
    RawPair u{.a = 1};
    const RawPair& q = u;
    RawPair& r = const_cast<RawPair&>(q);
    r.b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_const_cast_through_chained_const_ref_alias() {
    RawPair u{.a = 1};
    const RawPair& q1 = u;
    const RawPair& q2 = q1;
    RawPair& r = const_cast<RawPair&>(q2);
    r.b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_const_cast_through_const_ref_member() {
    OuterUnionHolder h{.u = {.a = 1}};
    const OuterUnionHolder& q = h;
    RawPair& r = const_cast<RawPair&>(q.u);
    r.b = 2.0f;
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_const_cast_through_const_ptr_alias() {
    RawPair u{.a = 1};
    const RawPair* p = &u;
    RawPair* mp = const_cast<RawPair*>(p);
    mp->b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_const_cast_through_reassigned_const_ptr_alias() {
    RawPair u{.a = 1};
    const RawPair* p = nullptr;
    p = &u;
    RawPair* mp = const_cast<RawPair*>(p);
    mp->b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_const_cast_through_builtin_addressof() {
    RawPair u{.a = 1};
    const RawPair* p = __builtin_addressof(u);
    RawPair* mp = const_cast<RawPair*>(p);
    mp->b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_cstyle_const_removal_through_const_ref_alias() {
    RawPair u{.a = 1};
    const RawPair& q = u;
    RawPair& r = (RawPair&)q;
    r.b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_const_ref_alias_without_const_cast() {
    RawPair u{.a = 1};
    const RawPair& q = u;
    (void)q;
    return u.a;
}

// Codex P2 regression 59: preserve external facts across trivial default construction
struct EmptyTrivialCtor {};
struct NonTrivialDefaultCtor {
    NonTrivialDefaultCtor();
};

int ok_trivial_default_ctor_preserves_ptr_union(RawPair* p) {
    p->a = 1;
    EmptyTrivialCtor e;
    (void)e;
    return p->a;
}

int bad_nontrivial_default_ctor_invalidates_ptr_union(RawPair* p) {
    p->a = 1;
    NonTrivialDefaultCtor e;
    (void)e;
    return p->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

// Codex P2 regression 60: reject value-changing conversions when recognizing tag aliases
namespace tag_narrow_ns {
enum Kind { Derived = 0, Other = 256 };
enum BigKind : unsigned int { BigZero = 0, BigMax = 0xFFFFFFFFu };
struct Base {
    SAFECPP_TYPE_TAG int tag;
    virtual ~Base() = default;
};
}  // namespace tag_narrow_ns
namespace tag_narrow_sub {
struct Derived : tag_narrow_ns::Base {
    int value = 0;
};
}  // namespace tag_narrow_sub

int bad_tag_alias_narrow_uchar(tag_narrow_ns::Base* p) {
    unsigned char k = static_cast<unsigned char>(p->tag);
    if (k == tag_narrow_ns::Derived) {
        return static_cast<tag_narrow_sub::Derived*>(p)->value;  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return 0;
}

int bad_tag_alias_implicit_narrow_uchar(tag_narrow_ns::Base* p) {
    unsigned char k = p->tag;
    if (k == tag_narrow_ns::Derived) {
        return static_cast<tag_narrow_sub::Derived*>(p)->value;  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return 0;
}

int bad_tag_alias_signed_to_unsigned(tag_narrow_ns::Base* p) {
    unsigned int k = p->tag;
    if (k == tag_narrow_ns::Derived) {
        return static_cast<tag_narrow_sub::Derived*>(p)->value;  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return 0;
}

int bad_tag_direct_explicit_narrow(tag_narrow_ns::Base* p) {
    if (static_cast<unsigned char>(p->tag) == tag_narrow_ns::Derived) {
        return static_cast<tag_narrow_sub::Derived*>(p)->value;  // expected-warning {{[type] type confusion: unsafe downcast from 'Base*' to 'Derived*' via static_cast without verified type-tag guard}}
    }
    return 0;
}

int ok_tag_alias_widening_long_long(tag_narrow_ns::Base* p) {
    long long k = p->tag;
    if (k == tag_narrow_ns::Derived) {
        return static_cast<tag_narrow_sub::Derived*>(p)->value;
    }
    return 0;
}

int ok_tag_alias_same_type_int(tag_narrow_ns::Base* p) {
    int k = p->tag;
    if (k == tag_narrow_ns::Derived) {
        return static_cast<tag_narrow_sub::Derived*>(p)->value;
    }
    return 0;
}

// Codex P2 regression 61: track reference escapes in C++20 parenthesized aggregate init
struct ParenRefWrap {
    RawPair& u;
};
struct ParenConstMutRefWrap {
    const ConstCapMutUnionHolder& h;
};
struct ParenConstRefWrap {
    const RawPair& u;
};

int bad_paren_agg_ref_member_escape() {
    RawPair x{.a = 1};
    ParenRefWrap r(x);
    r.u.b = 2.0f;
    return x.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_paren_agg_const_ref_mut_union_escape() {
    const ConstCapMutUnionHolder h{{.a = 1}};
    ParenConstMutRefWrap r(h);
    r.h.u.b = 2.0f;
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_paren_agg_const_ref_const_cast_escape() {
    RawPair x{.a = 1};
    ParenConstRefWrap r(x);
    const_cast<RawPair&>(r.u).b = 2.0f;
    return x.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_paren_agg_const_ref_no_escape() {
    RawPair x{.a = 1};
    ParenConstRefWrap r(x);
    (void)r;
    return x.a;
}

float ok_paren_agg_holder_union_init() {
    OuterUnionHolder h(RawPair{.b = 2.0f});
    return h.u.b;
}

int bad_paren_agg_holder_union_inactive() {
    OuterUnionHolder h(RawPair{.b = 2.0f});
    return h.u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

// Codex P2 regression 62: verify placement operator new returns supplied storage
struct CustomAllocBufS {
    int x = 0;
    static void* operator new(size_t, CustomAllocBufS*);
    static void operator delete(void*, CustomAllocBufS*) noexcept {}
};
struct CustomConstAllocBufS {
    int x = 0;
    static void* operator new(size_t, const CustomConstAllocBufS*);
    static void operator delete(void*, const CustomConstAllocBufS*) noexcept {}
};
struct CustomOpaqueVoidNewS {
    int x = 0;
    static void* operator new(size_t, void*);
    static void operator delete(void*, void*) noexcept {}
};
union CustomAllocBufU {
    CustomAllocBufS s;
    CustomConstAllocBufS cs;
    CustomOpaqueVoidNewS vs;
    int n;
};

int bad_custom_placement_new_nonconst_target() {
    CustomAllocBufU u{.n = 1};
    new (&u.s) CustomAllocBufS{};
    return u.s.x;  // expected-warning {{[type] unproven active union member 's' on read}}
}

int bad_custom_placement_new_const_target() {
    CustomAllocBufU u{.n = 1};
    new (&u.cs) CustomConstAllocBufS{};
    return u.cs.x;  // expected-warning {{[type] unproven active union member 'cs' on read}}
}

int bad_custom_placement_new_const_obj_const_target() {
    const CustomAllocBufU u{.n = 1};
    new (&u.cs) CustomConstAllocBufS{};  // expected-warning {{[type] union type confusion: reading inactive member 'cs' (active member is 'n')}}
    return u.cs.x;                       // expected-warning {{[type] union type confusion: reading inactive member 'cs' (active member is 'n')}}
}

int bad_custom_placement_new_opaque_void() {
    CustomAllocBufU u{.n = 1};
    new (&u.vs) CustomOpaqueVoidNewS{};
    return u.vs.x;  // expected-warning {{[type] unproven active union member 'vs' on read}}
}

// Codex P2 regression 63: resolve structured bindings in union path extractors
int ok_structured_binding_value_read_active() {
    OuterUnionHolder s{{.a = 1}};
    auto [u] = s;
    return u.a;
}

float bad_structured_binding_value_read_inactive() {
    OuterUnionHolder s{{.a = 1}};
    auto [u] = s;
    return u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_structured_binding_ref_write_read() {
    OuterUnionHolder s{{.a = 1}};
    auto& [u] = s;
    u.a = 2;
    return u.a;
}

int bad_structured_binding_ref_mutation_invalidates_source() {
    OuterUnionHolder s{{.a = 1}};
    auto& [u] = s;
    u.b = 2.0f;
    return s.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_structured_binding_const_ref_const_cast_invalidates_source() {
    OuterUnionHolder s{{.a = 1}};
    const auto& [u] = s;
    const_cast<RawPair&>(u).b = 2.0f;
    return s.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

// Codex P2 regression 64: record const aliases passed to constructors and calls
struct CtorConstRefHolder {
    const RawPair& ref;
    explicit CtorConstRefHolder(const RawPair& u) : ref(u) {}
};
struct CtorConstPtrHolder {
    const RawPair* ptr;
    explicit CtorConstPtrHolder(const RawPair* p) : ptr(p) {}
};
const RawPair& identity_const_ref_union(const RawPair& u);
struct ConstMethodRefHolder {
    RawPair u;
    const RawPair& get_ref() const { return u; }
};

int bad_ctor_const_ref_alias_const_cast() {
    RawPair u{.a = 1};
    CtorConstRefHolder h(u);
    const_cast<RawPair&>(h.ref).b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_ctor_const_ptr_alias_const_cast() {
    const RawPair u{.a = 1};
    CtorConstPtrHolder h(&u);
    const_cast<RawPair*>(h.ptr)->b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_call_const_ref_alias_const_cast() {
    RawPair u{.a = 1};
    const_cast<RawPair&>(identity_const_ref_union(u)).b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_const_method_ref_const_cast() {
    ConstMethodRefHolder h{{.a = 1}};
    const_cast<RawPair&>(h.get_ref()).b = 2.0f;
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_ctor_const_ref_without_const_cast() {
    RawPair u{.a = 1};
    CtorConstRefHolder h(u);
    (void)h;
    return u.a;
}

// Codex P2 regression 65: preserve enclosing union facts when updating a pointer member
union PtrElemUnion {
    int* p;
    int n;
};
union RawPairPtrUnion {
    RawPair* p;
    int n;
};
struct NestedPtrElemBox {
    PtrElemUnion inner;
};
union OuterNestedPtrElemUnion {
    NestedPtrElemBox box;
    int n;
};

int* ok_ptr_union_member_preinc(PtrElemUnion* u, int* q) {
    u->p = q;
    ++u->p;
    return u->p;
}

int* ok_ptr_union_member_postinc(PtrElemUnion* u, int* q) {
    u->p = q;
    u->p++;
    return u->p;
}

int* ok_ptr_union_member_predec(PtrElemUnion* u, int* q) {
    u->p = q;
    --u->p;
    return u->p;
}

int* ok_ptr_union_member_add_assign(PtrElemUnion* u, int* q) {
    u->p = q;
    u->p += 1;
    return u->p;
}

int* ok_ptr_union_member_sub_assign(PtrElemUnion* u, int* q) {
    u->p = q;
    u->p -= 1;
    return u->p;
}

int* ok_nested_ptr_union_member_inc(OuterNestedPtrElemUnion* o, int* q) {
    o->box.inner.p = q;
    ++o->box.inner.p;
    return o->box.inner.p;
}

int* bad_ptr_union_member_inc_inactive(PtrElemUnion* u) {
    u->n = 1;
    ++u->p;       // expected-warning {{[type] union type confusion: reading inactive member 'p' (active member is 'n')}}
    return u->p;  // expected-warning {{[type] unproven active union member 'p' on read}}
}

int bad_ptr_union_member_inc_invalidates_pointee(RawPairPtrUnion* u, RawPair* q) {
    u->p = q;
    u->p->a = 1;
    ++u->p;
    return u->p->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

RawPair* ok_rawpair_ptr_union_member_inc_preserves_outer(RawPairPtrUnion* u, RawPair* q) {
    u->p = q;
    u->p->a = 1;
    ++u->p;
    return u->p;
}

// Codex P2 regression 66: layout-compatible enum types in CIS checks
enum CisEnumInt1 : int { CisE1_A = 0 };
enum CisEnumInt2 : int { CisE2_B = 1 };
enum CisEnumUint : unsigned int { CisEU_C = 2 };
enum class CisScopedInt1 : int { A = 0 };
enum class CisScopedInt2 : int { B = 1 };

struct CisEnumS1 {
    CisEnumInt1 kind;
    int x;
};
struct CisEnumS2 {
    CisEnumInt2 kind;
    float y;
};
struct CisEnumSInt {
    int kind;
    float y;
};
struct CisEnumSUint {
    CisEnumUint kind;
    float y;
};
struct CisScopedS1 {
    CisScopedInt1 kind;
    int x;
};
struct CisScopedS2 {
    CisScopedInt2 kind;
    float y;
};
union CisEnumCompatU {
    CisEnumS1 a;
    CisEnumS2 b;
};
union CisEnumVsIntU {
    CisEnumS1 a;
    CisEnumSInt b;
};
union CisEnumDiffUnderU {
    CisEnumS1 a;
    CisEnumSUint b;
};
union CisScopedCompatU {
    CisScopedS1 a;
    CisScopedS2 b;
};

CisEnumInt2 ok_cis_compatible_enums() {
    CisEnumCompatU u{.a = {CisE1_A, 1}};
    return u.b.kind;
}

CisScopedInt2 ok_cis_compatible_scoped_enums() {
    CisScopedCompatU u{.a = {CisScopedInt1::A, 1}};
    return u.b.kind;
}

int bad_cis_enum_vs_int() {
    CisEnumVsIntU u{.a = {CisE1_A, 1}};
    return u.b.kind;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

CisEnumUint bad_cis_enum_diff_underlying() {
    CisEnumDiffUnderU u{.a = {CisE1_A, 1}};
    return u.b.kind;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

// Codex P2 regression 67: analyze constructor initializer branches through the CFG
struct CtorInitTernaryS {
    int x;
    CtorInitTernaryS(RawPair& u, bool c) : x(c ? (u.a = 1, 0) : (u.b = 2.0f, 0)) {
        float y = u.b;  // expected-warning {{[type] unproven active union member 'b' on read}}
        (void)y;
    }
};
struct CtorInitShortCircuitS {
    int x;
    CtorInitShortCircuitS(RawPair& u, bool c) : x(c && (u.b = 2.0f, 1)) {
        float y = u.b;  // expected-warning {{[type] unproven active union member 'b' on read}}
        (void)y;
    }
};
struct CtorInitUncondS {
    int x;
    explicit CtorInitUncondS(RawPair& u) : x((u.b = 2.0f, 0)) {
        float y = u.b;
        (void)y;
    }
};
struct CtorInitUnionMemberOkS {
    RawPair u;
    CtorInitUnionMemberOkS() : u{.a = 1} {}
    int get_a() {
        u.a = 1;
        return u.a;
    }
};
struct CtorInitUnionMemberCheckS {
    RawPair u;
    CtorInitUnionMemberCheckS() : u{.a = 1} {
        int ok = u.a;
        (void)ok;
        float bad = u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
        (void)bad;
    }
};

// Codex P2 regression 68: skip unnamed bit-fields when selecting default union member
union LeadingUnnamedBfZeroU {
    int : 0;
    int a;
    float b;
};
union LeadingUnnamedBfWidthU {
    int : 3;
    int a;
    float b;
};

int ok_leading_unnamed_bf_zero_value_init() {
    LeadingUnnamedBfZeroU u{};
    return u.a;
}

float bad_leading_unnamed_bf_zero_value_init_inactive() {
    LeadingUnnamedBfZeroU u{};
    return u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_leading_unnamed_bf_width_value_init() {
    LeadingUnnamedBfWidthU u{};
    return u.a;
}

float bad_leading_unnamed_bf_width_value_init_inactive() {
    LeadingUnnamedBfWidthU u{};
    return u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_leading_unnamed_bf_paren_init() {
    LeadingUnnamedBfZeroU u(1);
    return u.a;
}

// Codex P2 regression 69: require trivial assignment before activating inactive alternative
struct NonTrivAssignLeaf {
    int x;
    NonTrivAssignLeaf& operator=(const NonTrivAssignLeaf& r) {
        x = r.x;
        return *this;
    }
};
struct NonTrivAssignWrap {
    NonTrivAssignLeaf t;
};
union NonTrivAssignU {
    NonTrivAssignWrap s;
    int n;
};
struct TrivAssignWrap {
    int x;
};
union TrivAssignU {
    TrivAssignWrap s;
    int n;
};

int bad_nontriv_implicit_assign_activates_inactive() {
    NonTrivAssignU u{.n = 1};
    NonTrivAssignWrap v{};
    u.s = v;         // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'n')}}
    return u.s.t.x;  // expected-warning {{[type] unproven active union member 's' on read}}
}

int ok_nontriv_implicit_assign_already_active() {
    NonTrivAssignU u{.s = {}};
    NonTrivAssignWrap v{};
    u.s = v;
    return u.s.t.x;
}

int bad_nontriv_implicit_assign_then_unknown_call() {
    NonTrivAssignU u{.s = {}};
    NonTrivAssignWrap v{};
    u.s = v;
    mutate_saved_escape();
    return u.s.t.x;  // expected-warning {{[type] unproven active union member 's' on read}}
}

int ok_triv_assign_activates_inactive() {
    TrivAssignU u{.n = 1};
    u.s = TrivAssignWrap{42};
    return u.s.x;
}

union EvilAssignU;
struct EvilAssignLeaf {
    int x;
    EvilAssignLeaf& operator=(EvilAssignU& outer);
    EvilAssignLeaf& operator=(EvilAssignU* outer);
};
union EvilAssignU {
    EvilAssignLeaf s;
    int n;
};
EvilAssignLeaf& EvilAssignLeaf::operator=(EvilAssignU& outer) {
    outer.n = 1;
    return *this;
}
EvilAssignLeaf& EvilAssignLeaf::operator=(EvilAssignU* outer) {
    outer->n = 1;
    return *this;
}

int bad_nontriv_assign_switches_outer_via_arg() {
    EvilAssignU u{.s = {0}};
    u.s = u;
    return u.s.x;  // expected-warning {{[type] unproven active union member 's' on read}}
}

int bad_nontriv_assign_switches_outer_via_ptr_arg() {
    EvilAssignU u{.s = {0}};
    u.s = &u;
    return u.s.x;  // expected-warning {{[type] unproven active union member 's' on read}}
}

int bad_nontriv_assign_switches_outer_via_ref_arg() {
    EvilAssignU u{.s = {0}};
    EvilAssignU& r = u;
    u.s = r;       // expected-warning {{[type] unproven active union member 's' on read}}
    return u.s.x;  // expected-warning {{[type] unproven active union member 's' on read}}
}

// Codex P2 regression 72: unwrap std::move / std::forward before copying union facts
int ok_union_move_ctor_preserves_active() {
    RawPair src{.a = 1};
    RawPair dst = std::move(src);
    return dst.a;
}

float bad_union_move_ctor_diagnoses_inactive() {
    RawPair src{.a = 1};
    RawPair dst = std::move(src);
    return dst.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_union_forward_ctor_preserves_active() {
    RawPair src{.a = 1};
    RawPair dst = std::forward<RawPair>(src);
    return dst.a;
}

int ok_union_move_assign_preserves_active() {
    RawPair src{.a = 1};
    RawPair dst{.b = 2.0f};
    dst = std::move(src);
    return dst.a;
}

float bad_union_move_assign_diagnoses_inactive() {
    RawPair src{.a = 1};
    RawPair dst{.b = 2.0f};
    dst = std::move(src);
    return dst.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_struct_move_ctor_preserves_nested_union() {
    OuterUnionHolder src{{.a = 1}};
    OuterUnionHolder dst = std::move(src);
    return dst.u.a;
}

int ok_aggregate_brace_move_union() {
    RawPair src{.a = 1};
    OuterUnionHolder dst{std::move(src)};
    return dst.u.a;
}

int ok_aggregate_paren_move_union() {
    RawPair src{.a = 1};
    OuterUnionHolder dst(std::move(src));
    return dst.u.a;
}

// Codex P2 regression 70: snapshot enclosing union facts before pointer-assignment invalidation
struct PtrFieldNonTrivS {
    int* p;
    PtrFieldNonTrivS() : p(nullptr) {}
    static void* operator new(size_t, void* ptr) noexcept { return ptr; }
    static void operator delete(void*, void*) noexcept {}
};
union PtrFieldNonTrivU {
    PtrFieldNonTrivS s;
    int n;
    explicit PtrFieldNonTrivU(int* q) : s() { s.p = q; }
    PtrFieldNonTrivU(int* q, int) : n(1) {
        s.p = q;  // expected-warning {{[type] union type confusion: assigning to inactive non-trivial member 's' does not begin its lifetime; use placement new or safecpp::tagged_union}}
    }
};

void ok_ptr_rooted_nontriv_ptr_field_assign(PtrFieldNonTrivU* u, int* q) {
    new (&u->s) PtrFieldNonTrivS();
    u->s.p = q;
}

int bad_ptr_field_assign_invalidates_pointee(RawPairPtrUnion* u, RawPair* q1, RawPair* q2) {
    u->p = q1;
    u->p->a = 1;
    u->p = q2;
    return u->p->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

// Codex P2 regression 71: seed union facts from base-class constructor initializers
struct CtorBaseWithUnion {
    RawPair u;
};
struct CtorBaseWithUserCtor {
    RawPair u;
    CtorBaseWithUserCtor();
};
struct CtorDerivedInitBaseOk : CtorBaseWithUnion {
    CtorDerivedInitBaseOk() : CtorBaseWithUnion{{.a = 1}} {
        int x = u.a;
        (void)x;
    }
};
struct CtorDerivedInitBaseBad : CtorBaseWithUnion {
    CtorDerivedInitBaseBad() : CtorBaseWithUnion{{.a = 1}} {
        float y = u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
        (void)y;
    }
};
struct CtorDerivedParenInitBaseOk : CtorBaseWithUnion {
    explicit CtorDerivedParenInitBaseOk(int) : CtorBaseWithUnion({.a = 1}) {
        int x = u.a;
        (void)x;
    }
};
struct CtorDerivedUserCtorBase : CtorBaseWithUserCtor {
    CtorDerivedUserCtorBase() : CtorBaseWithUserCtor() {
        int x = u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
        (void)x;
    }
};

// Codex P2 regression 73: preserve escapes and const-aliases established in a variable's own initializer
struct SelfPtrHolder {
    RawPair u;
    RawPair* p;
};
struct SelfConstPtrHolder {
    RawPair u;
    const RawPair* cp;
};
struct SelfRefHolder {
    RawPair u;
    RawPair& r;
};
struct SelfConstRefHolder {
    RawPair u;
    const RawPair& r;
};
struct SelfCtorHolder {
    RawPair u;
    RawPair* p;
    explicit SelfCtorHolder(RawPair* q) : u{.a = 1}, p(q) {}
};
RawPair* mutate_and_return_null(RawPair* p);
void escape_raw_pair_loop(RawPair* p);

int bad_self_ref_struct_agg_init_alias_write() {
    SelfPtrHolder h{{.a = 1}, &h.u};
    h.p->b = 2.0f;
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_self_ref_struct_agg_init_no_write() {
    SelfPtrHolder h{{.a = 1}, &h.u};
    return h.u.a;
}

int bad_self_ref_struct_const_ptr_const_cast() {
    SelfConstPtrHolder h{{.a = 1}, &h.u};
    const_cast<RawPair*>(h.cp)->b = 2.0f;
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_self_ref_member_ref_alias_write() {
    SelfRefHolder r{{.a = 1}, r.u};
    r.r.b = 2.0f;
    return r.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_self_ref_const_ref_const_cast() {
    SelfConstRefHolder r{{.a = 1}, r.u};
    const_cast<RawPair&>(r.r).b = 2.0f;
    return r.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_self_ref_init_helper_mutates_member() {
    SelfPtrHolder h{{.a = 1}, mutate_and_return_null(&h.u)};
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_self_ref_init_comma_assign() {
    SelfPtrHolder h{{.a = 1}, (h.u.b = 2.0f, &h.u)};
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_self_ref_ctor_escapes_member() {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wuninitialized"
    SelfCtorHolder h(&h.u);
#pragma clang diagnostic pop
    h.p->b = 2.0f;
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_self_ref_func_cast_agg_init() {
    SelfPtrHolder h = SelfPtrHolder{{.a = 1}, &h.u};
    h.p->b = 2.0f;
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_self_ref_paren_agg_init() {
    SelfPtrHolder h({.a = 1}, &h.u);
    h.p->b = 2.0f;
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_self_ref_addressof_alias_write() {
    SelfPtrHolder h{{.a = 1}, __builtin_addressof(h.u)};
    h.p->b = 2.0f;
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_loop_redecl_clears_prior_escape(RawPair* raw) {
    int sum = 0;
    for (int i = 0; i < 2; ++i) {
        RawPair u{.a = 1};
        if (i == 0) {
            escape_raw_pair_loop(&u);
        } else {
            raw->b = 2.0f;
            sum += u.a;
        }
    }
    return sum;
}

struct SelfMemMethod {
    RawPair u;
    int x;
    int mutate() {
        u.b = 2.0f;
        return 0;
    }
};
struct MutateFunctor {
    int operator()(RawPair* p) const {
        p->b = 2.0f;
        return 0;
    }
};
struct TempMutator {
    explicit TempMutator(RawPair* p) { p->b = 2.0f; }
};

int bad_self_ref_member_call_in_init() {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wuninitialized"
    SelfMemMethod h{{.a = 1}, h.mutate()};
#pragma clang diagnostic pop
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_self_ref_functor_call_in_init(MutateFunctor f) {
    SelfPtrHolder h{{.a = 1}, (f(&h.u), &h.u)};
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_self_ref_temp_ctor_in_init() {
    SelfPtrHolder h{{.a = 1}, (TempMutator(&h.u), &h.u)};
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_self_ref_compound_assign_in_init() {
    SelfPtrHolder h{{.a = 1}, (h.u.a += 1, &h.u)};  // expected-warning {{[type] read from uninitialized union member 'a'}}
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_self_ref_assign_to_other_ptr_in_init(RawPair** out) {
    SelfPtrHolder h{{.a = 1}, (*out = &h.u, &h.u)};
    return h.u.a;
}

// Codex P2 regression 74: snapshot copy-source union facts before aliased-write invalidation
int ok_ptr_union_copy_assign(RawPair* p, RawPair* q) {
    p->a = 1;
    *q = *p;
    return q->a;
}

int ok_ptr_union_self_assign(RawPair* p) {
    p->a = 1;
    *p = *p;
    return p->a;
}

int ok_ptr_union_move_assign(RawPair* p, RawPair* q) {
    p->a = 1;
    *q = std::move(*p);
    return q->a;
}

int ok_ref_union_copy_assign(RawPair& r1, RawPair& r2) {
    r1.a = 1;
    r2 = r1;
    return r2.a;
}

int ok_ptr_struct_nested_union_copy_assign(OuterUnionHolder* sa, OuterUnionHolder* sb) {
    sa->u.a = 1;
    *sb = *sa;
    return sb->u.a;
}

struct NestedInnerWrap {
    RawPair i;
};
union NestedOuterAlt {
    NestedInnerWrap s;
    int n;
};

int ok_ptr_nested_union_alt_copy_assign(NestedOuterAlt* pa, NestedOuterAlt* pb) {
    pa->s.i.a = 1;
    *pb = *pa;
    return pb->s.i.a;
}

float bad_ptr_nested_union_alt_copy_assign_inactive(NestedOuterAlt* pa, NestedOuterAlt* pb) {
    pa->s.i.a = 1;
    *pb = *pa;
    return pb->s.i.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_escaped_local_to_ptr_copy_assign(RawPair* q) {
    RawPair u{.a = 1};
    RawPair* alias = &u;
    (void)alias;
    u.a = 1;
    *q = u;
    return q->a;
}

int bad_ptr_union_copy_assign_wrong_member(RawPair* p, RawPair* q) {
    p->b = 2.0f;
    *q = *p;
    return q->a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

int bad_ptr_union_copy_assign_invalidates_third_ptr(RawPair* p, RawPair* q, RawPair* r) {
    r->a = 1;
    p->b = 2.0f;
    *q = *p;
    return r->a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_ptr_union_nontrivial_copy_assign(UserAssignOuter* p, UserAssignOuter* q) {
    p->u.a = 1;
    q->u.a = 1;
    *q = *p;
    return q->u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

// Codex P2 regression 75: seed subobject union assignments under aliased enclosing unions
struct SubobjUnionBox {
    RawPair u;
};
union SubobjUnionOuter {
    SubobjUnionBox box;
    int n;
};
struct NonTrivSubobjBox {
    RawPair u;
    NonTrivSubobjBox() : u{.a = 0} {}
};
union NonTrivSubobjOuter {
    NonTrivSubobjBox box;
    int n;
};

int ok_ptr_enclosing_union_subobject_copy_assign(SubobjUnionOuter* p) {
    SubobjUnionBox rhs{{.a = 1}};
    p->box.u.a = 0;
    p->box.u = rhs.u;
    return p->box.u.a;
}

int ok_ptr_enclosing_union_subobject_self_assign(SubobjUnionOuter* p) {
    p->box.u.a = 1;
    p->box.u = p->box.u;
    return p->box.u.a;
}

int ok_ref_enclosing_union_subobject_copy_assign(SubobjUnionOuter& r) {
    SubobjUnionBox rhs{{.a = 1}};
    r.box.u.a = 0;
    r.box.u = rhs.u;
    return r.box.u.a;
}

int bad_ptr_enclosing_union_subobject_copy_assign_wrong_member(SubobjUnionOuter* p) {
    SubobjUnionBox rhs{{.b = 2.0f}};
    p->box.u.a = 0;
    p->box.u = rhs.u;
    return p->box.u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

void bad_ptr_enclosing_union_subobject_copy_assign_inactive_nontriv(NonTrivSubobjOuter* p) {
    SubobjUnionBox rhs{{.a = 1}};
    p->n = 1;
    p->box.u = rhs.u;  // expected-warning {{[type] union type confusion: assigning to inactive non-trivial member 'box' does not begin its lifetime; use placement new or safecpp::tagged_union}}
}

// Codex P2 regression 76: detect const removal at deeper pointer/reference levels
int bad_const_cast_double_ptr_alias() {
    RawPair u{.a = 1};
    const RawPair& r = u;
    const RawPair* p = &r;
    const RawPair** pp = &p;
    RawPair** q = const_cast<RawPair**>(pp);
    (*q)->b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_cstyle_cast_double_ptr_alias() {
    RawPair u{.a = 1};
    const RawPair& r = u;
    const RawPair* p = &r;
    const RawPair** pp = &p;
    RawPair** q = (RawPair**)pp;
    (*q)->b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_func_cast_double_ptr_alias() {
    using MutPairPP = RawPair**;
    RawPair u{.a = 1};
    const RawPair& r = u;
    const RawPair* p = &r;
    const RawPair** pp = &p;
    RawPair** q = MutPairPP(pp);
    (*q)->b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_const_cast_triple_ptr_alias() {
    RawPair u{.a = 1};
    const RawPair& r = u;
    const RawPair* p = &r;
    const RawPair** pp = &p;
    const RawPair*** ppp = &pp;
    RawPair*** q = const_cast<RawPair***>(ppp);
    (**q)->b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_const_cast_ptr_ref_alias() {
    RawPair u{.a = 1};
    const RawPair& r = u;
    const RawPair* p = &r;
    const RawPair* const& pr = p;
    RawPair*& qr = const_cast<RawPair*&>(pr);
    qr->b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_const_cast_unrelated_bool_and_void() {
    RawPair u{.a = 1};
    const RawPair& r = u;
    const RawPair* p = &r;
    (void)p;
    bool ok = bool(p);
    return ok ? u.a : 0;
}

int bad_cstyle_void_ptr_collapse_const_pp() {
    RawPair u{.a = 1};
    const RawPair& r = u;
    const RawPair* p = &r;
    const RawPair** pp = &p;
    void* vp = (void*)pp;
    (*static_cast<RawPair**>(vp))->b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_cstyle_record_ptr_collapse_const_pp() {
    RawPair u{.a = 1};
    const RawPair& r = u;
    const RawPair* p = &r;
    const RawPair** pp = &p;
    RawPair* qp = (RawPair*)pp;
    qp->b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_static_cast_void_ptr_collapse_const_pp() {
    RawPair u{.a = 1};
    const RawPair& r = u;
    const RawPair* p = &r;
    const RawPair** pp = &p;
    void* vp = static_cast<void*>(pp);
    (*static_cast<RawPair**>(vp))->b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_implicit_void_ptr_collapse_const_pp() {
    RawPair u{.a = 1};
    const RawPair& r = u;
    const RawPair* p = &r;
    const RawPair** pp = &p;
    void* vp = pp;
    (*static_cast<RawPair**>(vp))->b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_cstyle_const_void_ptr_from_const_pp() {
    RawPair u{.a = 1};
    const RawPair& r = u;
    const RawPair* p = &r;
    const RawPair** pp = &p;
    const void* vp = (const void*)pp;
    (void)vp;
    return u.a;
}

// Codex P2 regression 77: check union reads through glvalue comma and conditional expressions
union SameTypePair {
    int a;
    int b;
};

float bad_glvalue_comma_union_read() {
    RawPair u{.a = 1};
    return ((void)0, u.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float ok_glvalue_comma_union_write_then_read() {
    RawPair u{.a = 1};
    return (u.b = 2.0f, u.b);
}

float bad_glvalue_cond_both_inactive(bool cond) {
    RawPair u{.a = 1};
    return cond ? u.b : u.b;  // expected-warning 2 {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_glvalue_cond_one_arm_inactive(bool cond) {
    SameTypePair u{.a = 1};
    return cond ? u.a : u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_glvalue_cond_branch_local_activation(bool cond) {
    SameTypePair u{};
    return cond ? (u.a = 1, u.a) : (u.b = 2, u.b);
}

void bad_glvalue_cond_compound_update(bool cond) {
    RawPair u{.a = 1};
    (cond ? u.b : u.b) += 1.0f;  // expected-warning 2 {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_glvalue_cond_increment(bool cond) {
    SameTypePair u{.a = 1};
    ++(cond ? u.a : u.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

void ok_glvalue_cond_increment_active(bool cond) {
    SameTypePair u{.a = 1};
    ++(cond ? u.a : u.a);
}

struct GlvalueNestedMember { float x; };
union GlvalueNestedUnion {
    GlvalueNestedMember s;
    int a;
};

void bad_glvalue_nested_cond_compound_update(bool cond) {
    GlvalueNestedUnion u{.a = 1};
    (cond ? u.s : u.s).x += 1.0f;  // expected-warning 2 {{[type] union type confusion: reading inactive member 's' (active member is 'a')}}
}

void bad_glvalue_nested_cond_increment(bool cond) {
    GlvalueNestedUnion u{.a = 1};
    ++(cond ? u.s : u.s).x;  // expected-warning 2 {{[type] union type confusion: reading inactive member 's' (active member is 'a')}}
}

void ok_glvalue_nested_cond_updates(bool cond) {
    GlvalueNestedUnion u{.s = {1.0f}};
    (cond ? u.s : u.s).x += 1.0f;
}

void ok_glvalue_nested_cond_increment(bool cond) {
    GlvalueNestedUnion u{.s = {1.0f}};
    ++(cond ? u.s : u.s).x;
}

void bad_glvalue_comma_wrapped_cond_compound_update(bool cond) {
    SameTypePair u{.a = 1};
    ((void)0, (cond ? u.b : u.a)) += 1;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

struct GlvalueUnionWrap {
    RawPair u;
};
union GlvalueOuterUnion {
    GlvalueUnionWrap w;
    int n;
};

GlvalueUnionWrap bad_glvalue_comma_union_copy_ctor() {
    GlvalueOuterUnion o{.n = 1};
    return ((void)0, o.w);  // expected-warning {{[type] union type confusion: reading inactive member 'w' (active member is 'n')}}
}

// Codex P2 regression 78: join conditional effects in namespace-scope initializers
extern bool g_init_choose;
RawPair g_init_cond_u;
float g_bad_ns_init_cond =
    (g_init_choose ? (g_init_cond_u.a = 1, 0) : (g_init_cond_u.b = 2.0f, 0),
     g_init_cond_u.b + 0.0f);  // expected-warning {{[type] unproven active union member 'b' on read}}
float g_bad_ns_init_short_circuit =
    ((void)(g_init_choose && (g_init_cond_u.b = 2.0f, true)),
     g_init_cond_u.b + 0.0f);  // expected-warning {{[type] unproven active union member 'b' on read}}
float g_ok_ns_init_const_true =
    ((void)(true ? (g_init_cond_u.b = 2.0f, 0) : (g_init_cond_u.a = 1, 0)),
     g_init_cond_u.b + 0.0f);

// Codex P2 regression 79: recognize layout-compatible union types in CIS checks
union CisUnion1 {
    int x;
    float y;
};
union CisUnion2 {
    float y;
    int x;
};
union CisUnionDiffType {
    int x;
    double z;
};
union CisUnionDiffCount {
    int x;
};
struct CisWrap1 {
    CisUnion1 v;
};
struct CisWrap2 {
    CisUnion2 v;
};
struct CisWrapDiffType {
    CisUnionDiffType v;
};
struct CisWrapDiffCount {
    CisUnionDiffCount v;
};
union CisUnionOuterOk {
    CisWrap1 a;
    CisWrap2 b;
};
union CisUnionOuterDiffType {
    CisWrap1 a;
    CisWrapDiffType b;
};
union CisUnionOuterDiffCount {
    CisWrap1 a;
    CisWrapDiffCount b;
};

CisUnion2 ok_cis_layout_compatible_union_copy() {
    CisUnionOuterOk o{.a = {{.x = 1}}};
    CisUnion2 copy = o.b.v;
    return copy;
}

float bad_cis_layout_compatible_union_inactive_inner_read() {
    CisUnionOuterOk o{.a = {{.x = 1}}};
    return o.b.v.y;  // expected-warning {{[type] read from uninitialized union member 'y'}}
}

CisUnionDiffType bad_cis_incompatible_union_type_copy() {
    CisUnionOuterDiffType o{.a = {{.x = 1}}};
    CisUnionDiffType copy = o.b.v;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return copy;
}

CisUnionDiffCount bad_cis_incompatible_union_count_copy() {
    CisUnionOuterDiffCount o{.a = {{.x = 1}}};
    CisUnionDiffCount copy = o.b.v;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return copy;
}

// Codex P2 regression 80: propagate escapes and const-aliases through glvalue combinators
void mutate_raw_pair_ref(RawPair& u);

int bad_escape_comma_ref_bind() {
    RawPair u{.a = 1};
    RawPair& r = ((void)0, u);
    r.b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_escape_cond_ref_bind(bool cond) {
    RawPair u{.a = 1};
    RawPair u2{.a = 1};
    RawPair& r = cond ? u : u2;
    r.b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_escape_comma_mut_call_arg() {
    RawPair u{.a = 1};
    mutate_raw_pair_ref(((void)0, u));
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_escape_cond_mut_call_arg(bool cond) {
    RawPair u{.a = 1};
    RawPair u2{.a = 1};
    mutate_raw_pair_ref(cond ? u : u2);
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_escape_comma_addr_of() {
    RawPair u{.a = 1};
    RawPair* p = &((void)0, u);
    p->b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_const_alias_comma_ref_const_cast() {
    RawPair u{.a = 1};
    const RawPair& cr = ((void)0, u);
    const_cast<RawPair&>(cr).b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_escape_assign_expr_ref_bind() {
    RawPair u{.a = 1};
    RawPair u2{.a = 1};
    RawPair& r = (u = u2);
    r.b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_const_alias_comma_without_const_cast() {
    RawPair u{.a = 1};
    const RawPair& cr = ((void)0, u);
    (void)cr;
    return u.a;
}

// Codex P2 regression 81: resolve glvalue assignment targets before updating union state
int bad_glvalue_comma_union_assign() {
    RawPair u{.a = 1};
    ((void)0, u.b) = 2.0f;
    return u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

float ok_glvalue_comma_union_assign_then_read() {
    RawPair u{.a = 1};
    ((void)0, u.b) = 2.0f;
    return u.b;
}

int bad_glvalue_cond_union_assign(bool cond) {
    SameTypePair u{.a = 1};
    (cond ? u.b : u.a) = 2;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_glvalue_cond_two_unions_assign(bool cond) {
    SameTypePair u1{.a = 1};
    SameTypePair u2{.a = 1};
    (cond ? u1.b : u2.b) = 2;
    return u1.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_glvalue_cond_union_base_assign(bool cond) {
    RawPair u1{.a = 1};
    RawPair u2{.a = 1};
    (cond ? u1 : u2).b = 2.0f;
    return u1.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_glvalue_comma_union_base_assign() {
    RawPair u{.a = 1};
    ((void)0, u).b = 2.0f;
    return u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

int bad_glvalue_comma_union_object_assign() {
    RawPair u{.a = 1};
    RawPair other{.b = 2.0f};
    ((void)0, u) = other;
    return u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

int bad_glvalue_cond_union_object_assign(bool cond) {
    RawPair u1{.a = 1};
    RawPair u2{.a = 1};
    RawPair other{.b = 2.0f};
    (cond ? u1 : u2) = other;
    return u1.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_glvalue_comma_compound_assign() {
    RawPair u{.a = 1};
    ((void)0, u.b) += 1.0f;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return u.a;
}

int bad_glvalue_cond_compound_assign(bool cond) {
    SameTypePair u{.a = 1};
    (cond ? u.b : u.a) += 1;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_glvalue_comma_inc() {
    RawPair u{.a = 1};
    ++((void)0, u.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return u.a;
}

// Codex P2 regression 82: propagate receiver escapes through glvalue expressions
union MutMethodUnion {
    int a;
    float b;
    void mutate() { b = 2.0f; }
    int inspect() const;
};
struct MutMethodWrap {
    MutMethodUnion u;
};

int bad_glvalue_comma_receiver_escape() {
    MutMethodUnion u{.a = 1};
    ((void)0, u).mutate();
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_glvalue_cond_receiver_escape(bool cond) {
    MutMethodUnion u1{.a = 1};
    MutMethodUnion u2{.a = 1};
    (cond ? u1 : u2).mutate();
    return u1.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_glvalue_comma_base_member_receiver_escape() {
    MutMethodWrap w{{.a = 1}};
    ((void)0, w).u.mutate();
    return w.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_glvalue_comma_arrow_receiver_escape() {
    MutMethodUnion u{.a = 1};
    ((void)0, &u)->mutate();
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_glvalue_cond_arrow_receiver_escape(bool cond) {
    MutMethodUnion u1{.a = 1};
    MutMethodUnion u2{.a = 1};
    (cond ? &u1 : &u2)->mutate();
    return u1.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_glvalue_comma_const_receiver() {
    MutMethodUnion u{.a = 1};
    (void)((void)0, u).inspect();
    return u.a;
}

int bad_glvalue_comma_dtor_receiver() {
    MutMethodUnion u{.a = 1};
    ((void)0, u).~MutMethodUnion();
    return u.a;  // expected-warning {{[type] read from uninitialized union member 'a'}}
}

// Codex P2 regression 83: sequence operands before assignment/call effects in namespace-scope initializers
RawPair g_seq_u;
RawPair g_seq_u2;
int g_seq_consume_and_mutate(RawPair& u, int v);
void g_seq_mutate_ptr(RawPair* u);

float g_bad_ns_init_nested_assign_order =
    (g_seq_u.a = (g_seq_u.b = 2.0f, 3),
     g_seq_u.b + 0.0f);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
int g_ok_ns_init_read_rhs_before_assign =
    (g_seq_u.b = 2.0f, g_seq_u.a = static_cast<int>(g_seq_u.b));
int g_ok_ns_init_call_arg_before_invalidate =
    (g_seq_u.a = 1, g_seq_consume_and_mutate(g_seq_u, g_seq_u.a));
int g_ok_ns_init_escape_rhs_before_assign =
    (g_seq_u.a = (g_seq_mutate_ptr(&g_seq_u), 1), g_seq_u.a);
int g_ok_ns_init_union_assign_order =
    (g_seq_u.b = 2.0f, g_seq_u2 = (g_seq_u.a = 1, g_seq_u), g_seq_u2.a);
float g_bad_ns_init_union_assign_order =
    (g_seq_u.b = 2.0f, g_seq_u2 = (g_seq_u.a = 1, g_seq_u),
     g_seq_u2.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
int g_ok_ns_init_comma_glvalue_assign_read =
    ((void)0, g_seq_u.a = 1);

// Codex P2 regression 84: check union reads and writes through data-member pointers
struct PtrMemStruct {
    int x;
};
union PtrMemUnion {
    int a;
    float b;
    PtrMemStruct s;
};
struct PtrMemCisA {
    int x;
    int y;
};
struct PtrMemCisB {
    int x;
    float z;
};
union PtrMemCisUnion {
    PtrMemCisA a;
    PtrMemCisB b;
};

float bad_ptrmem_dynamic_union_read() {
    PtrMemUnion u{.a = 1};
    float PtrMemUnion::* member = &PtrMemUnion::b;
    return u.*member;  // expected-warning {{[type] unproven active union member via member pointer on read}}
}

float bad_ptrmem_arrow_dynamic_union_read(PtrMemUnion* p) {
    p->a = 1;
    float PtrMemUnion::* member = &PtrMemUnion::b;
    return p->*member;  // expected-warning {{[type] unproven active union member via member pointer on read}}
}

float bad_ptrmem_direct_inactive_read() {
    PtrMemUnion u{.a = 1};
    return u.*(&PtrMemUnion::b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float bad_ptrmem_const_inactive_read() {
    PtrMemUnion u{.a = 1};
    float PtrMemUnion::* const member = &PtrMemUnion::b;
    return u.*member;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_ptrmem_direct_active_read() {
    PtrMemUnion u{.a = 1};
    return u.*(&PtrMemUnion::a);
}

int ok_ptrmem_const_active_read() {
    PtrMemUnion u{.a = 1};
    int PtrMemUnion::* const member = &PtrMemUnion::a;
    return u.*member;
}

int ok_ptrmem_cis_read() {
    PtrMemCisUnion u{.a = {1, 2}};
    return (u.*(&PtrMemCisUnion::b)).x;
}

int bad_ptrmem_dynamic_write_invalidates_union() {
    PtrMemUnion u{.a = 1};
    float PtrMemUnion::* member = &PtrMemUnion::b;
    u.*member = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_ptrmem_resolved_write_switches_member() {
    PtrMemUnion u{.a = 1};
    u.*(&PtrMemUnion::b) = 2.0f;
    return u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

int bad_ptrmem_nested_dynamic_forbids_cis() {
    PtrMemCisUnion u{.a = {1, 2}};
    int PtrMemCisB::* member = &PtrMemCisB::x;
    return u.b.*member;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

// Codex P2 regression 85: follow glvalue combinators beneath member/subscript/arrow bases
struct BaseCombS1 {
    int x;
    int y;
};
struct BaseCombS2 {
    int x;
    float z;
};
struct BaseCombArr {
    int arr[2];
};
union BaseCombUnion {
    BaseCombS1 s1;
    BaseCombS2 s2;
    BaseCombArr a;
    float b;
};

int bad_comma_base_member_read() {
    BaseCombUnion u{.b = 2.0f};
    return ((void)0, u.s1).x;  // expected-warning {{[type] union type confusion: reading inactive member 's1' (active member is 'b')}}
}

int bad_cond_base_member_read(bool cond) {
    BaseCombUnion u{.b = 2.0f};
    BaseCombS1 other{1, 2};
    return (cond ? u.s1 : other).x;  // expected-warning {{[type] union type confusion: reading inactive member 's1' (active member is 'b')}}
}

int bad_cond_base_multi_member_read(bool cond) {
    BaseCombUnion u1{.b = 2.0f};
    BaseCombUnion u2{.s1 = {1, 2}};
    return (cond ? u1 : u2).s1.x;  // expected-warning {{[type] union type confusion: reading inactive member 's1' (active member is 'b')}}
}

int bad_comma_base_multi_member_read() {
    BaseCombUnion u{.b = 2.0f};
    return ((void)0, u).s1.x;  // expected-warning {{[type] union type confusion: reading inactive member 's1' (active member is 'b')}}
}

int ok_comma_base_cis_member_read() {
    BaseCombUnion u{.s2 = {1, 2.0f}};
    return ((void)0, u.s1).x;
}

int ok_cond_base_branch_local_activation(bool cond) {
    BaseCombUnion u{};
    BaseCombS1 other{3, 4};
    return (cond ? (u.s1.x = 1, u.s1) : other).x;
}

int bad_comma_base_subscript_read() {
    BaseCombUnion u{.b = 2.0f};
    return ((void)0, u.a.arr)[0];  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

int bad_comma_base_arrow_member_read(BaseCombUnion* p) {
    p->b = 2.0f;
    return ((void)0, p)->s1.x;  // expected-warning {{[type] union type confusion: reading inactive member 's1' (active member is 'b')}}
}

int ok_comma_base_arrow_cis_read(BaseCombUnion* p) {
    p->s2.x = 1;
    return ((void)0, p)->s1.x;
}

// Sol Round 43 regression: addr-of combinator and combinator + unresolved member pointer
int bad_addr_of_comma_arrow_member_read() {
    BaseCombUnion u{.b = 2.0f};
    return (&((void)0, u))->s1.x;  // expected-warning {{[type] union type confusion: reading inactive member 's1' (active member is 'b')}}
}

int bad_addr_of_cond_arrow_member_read(bool cond) {
    BaseCombUnion u1{.b = 2.0f};
    BaseCombUnion u2{.b = 2.0f};
    return (&(cond ? u1 : u2))->s1.x;  // expected-warning 2 {{[type] union type confusion: reading inactive member 's1' (active member is 'b')}}
}

float bad_comma_ptrmem_dynamic_union_read() {
    PtrMemUnion u{.a = 1};
    float PtrMemUnion::* member = &PtrMemUnion::b;
    return ((void)0, u).*member;  // expected-warning {{[type] unproven active union member via member pointer on read}}
}

float bad_cond_ptrmem_dynamic_union_read(bool cond) {
    PtrMemUnion u1{.a = 1};
    PtrMemUnion u2{.a = 1};
    float PtrMemUnion::* member = &PtrMemUnion::b;
    return (cond ? u1 : u2).*member;  // expected-warning {{[type] unproven active union member via member pointer on read}}
}

float bad_comma_arrow_ptrmem_dynamic_union_read(PtrMemUnion* p) {
    p->a = 1;
    float PtrMemUnion::* member = &PtrMemUnion::b;
    return ((void)0, p)->*member;  // expected-warning {{[type] unproven active union member via member pointer on read}}
}

int bad_comma_nested_ptrmem_dynamic_forbids_cis() {
    PtrMemCisUnion u{.a = {1, 2}};
    int PtrMemCisB::* member = &PtrMemCisB::x;
    return ((void)0, u.b).*member;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_comma_ptrmem_dynamic_member_base_read() {
    PtrMemUnion u{.a = 1};
    PtrMemStruct PtrMemUnion::* member = &PtrMemUnion::s;
    return (((void)0, u).*member).x;  // expected-warning {{[type] unproven active union member via member pointer on read}}
}

// 86. Round 44: whole-object reference escapes through same-type explicit casts
struct CastRefWrap {
    RawPair u;
};

union CastMutUnion {
    int a;
    float b;
    void mutate() { b = 2.0f; }
};

int bad_static_cast_ref_escape() {
    RawPair u{.a = 1};
    RawPair& r = static_cast<RawPair&>(u);
    r.b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_cstyle_ref_escape() {
    RawPair u{.a = 1};
    RawPair& r = (RawPair&)u;
    r.b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_static_cast_member_union_ref_escape() {
    CastRefWrap w{{.a = 1}};
    RawPair& r = static_cast<RawPair&>(w.u);
    r.b = 2.0f;
    return w.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_static_cast_const_ref_then_const_cast() {
    RawPair u{.a = 1};
    const RawPair& cr = static_cast<const RawPair&>(u);
    const_cast<RawPair&>(cr).b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_static_cast_member_mutate() {
    CastMutUnion u{.a = 1};
    static_cast<CastMutUnion&>(u).mutate();
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_static_cast_assign_target() {
    RawPair u{.a = 1};
    RawPair other{.b = 2.0f};
    static_cast<RawPair&>(u) = other;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_comma_static_cast_ref_escape() {
    RawPair u{.a = 1};
    RawPair& r = ((void)0, static_cast<RawPair&>(u));
    r.b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_static_cast_const_ref_no_mutation() {
    RawPair u{.a = 1};
    const RawPair& cr = static_cast<const RawPair&>(u);
    (void)cr;
    return u.a;
}

// 87. Round 44: glvalue combinator receivers on member and operator calls
struct RecvS {
    int x;
    int get() const { return x; }
    void mutate() { x = 42; }
    int operator()() const { return x; }
};

union RecvUnion {
    RecvS s;
    float b;
};

struct NonTrivAssignS {
    int x;
    NonTrivAssignS& operator=(const NonTrivAssignS& rhs) {
        x = rhs.x;
        return *this;
    }
};

union NonTrivAssignUnion {
    NonTrivAssignS s;
    float b;
};

int bad_comma_receiver_const_method() {
    RecvUnion u{.b = 2.0f};
    return ((void)0, u.s).get();  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'b')}}
}

int bad_cond_receiver_const_method(bool cond) {
    RecvUnion u{.b = 2.0f};
    RecvS other{3};
    return (cond ? u.s : other).get();  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'b')}}
}

int bad_comma_base_member_receiver_method() {
    RecvUnion u{.b = 2.0f};
    return ((void)0, u).s.get();  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'b')}}
}

int bad_comma_arrow_member_receiver_method(RecvUnion* p) {
    p->b = 2.0f;
    return ((void)0, p)->s.get();  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'b')}}
}

int bad_comma_addr_arrow_receiver_method() {
    RecvUnion u{.b = 2.0f};
    return ((void)0, &u.s)->get();  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'b')}}
}

int bad_addr_comma_arrow_receiver_method() {
    RecvUnion u{.b = 2.0f};
    return (&((void)0, u.s))->get();  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'b')}}
}

void bad_comma_receiver_mutate_inactive() {
    RecvUnion u{.b = 2.0f};
    ((void)0, u.s).mutate();  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'b')}}
}

int bad_comma_receiver_operator_call() {
    RecvUnion u{.b = 2.0f};
    return ((void)0, u.s)();  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'b')}}
}

void bad_comma_receiver_explicit_dtor() {
    RecvUnion u{.b = 2.0f};
    ((void)0, u.s).~RecvS();  // expected-warning {{[type] union type confusion: accessing inactive member 's' (active member is 'b')}}
}

int bad_comma_receiver_ptrmem_arrow_call() {
    RecvUnion u{.b = 2.0f};
    int (RecvS::*mfn)() const = &RecvS::get;
    return (((void)0, &u.s)->*mfn)();  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'b')}}
}

void bad_comma_receiver_nontriv_assign() {
    NonTrivAssignUnion u{.b = 2.0f};
    NonTrivAssignS rhs{5};
    ((void)0, u.s) = rhs;  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'b')}}
}

int ok_comma_receiver_active_call() {
    RecvUnion u{.s = {7}};
    return ((void)0, u.s).get();
}

int ok_cond_receiver_branch_local_call(bool cond) {
    RecvUnion u{};
    RecvS other{9};
    return (cond ? (u.s.x = 1, u.s) : other).get();
}

void ok_comma_receiver_active_dtor() {
    RecvUnion u{.s = {7}};
    ((void)0, u.s).~RecvS();
}

// 88. Round 45: distinguish cross-casts from sound static downcasts
struct CrossBase {
    virtual ~CrossBase() = default;
};

struct CrossD : CrossBase {
    int x = 0;
};

struct CrossOther : CrossBase {
    int y = 0;
};

struct CrossMost : CrossD, CrossOther {};

struct CrossFinalMost final : CrossD, CrossOther {};

struct CrossFinalD final : CrossBase {
    int x = 0;
};

struct CrossMid : CrossBase {
    int m = 0;
};

struct CrossFinalSub final : CrossMid {
    int z = 0;
};

struct CrossVBase : virtual CrossBase {};
struct CrossMixedFinal final : CrossD, CrossVBase {};

CrossD* bad_dyncast_crosscast_static_downcast(CrossMost* m) {
    CrossBase* b = static_cast<CrossOther*>(m);
    if (dynamic_cast<CrossD*>(b)) {
        return static_cast<CrossD*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'CrossBase*' to 'CrossD*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

CrossD* bad_dyncast_final_most_ambiguous_base(CrossBase* b) {
    if (dynamic_cast<CrossFinalMost*>(b)) {
        return static_cast<CrossD*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'CrossBase*' to 'CrossD*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

CrossOther* bad_dyncast_final_most_other_ambiguous_base(CrossBase* b) {
    if (dynamic_cast<CrossFinalMost*>(b)) {
        return static_cast<CrossOther*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'CrossBase*' to 'CrossOther*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

CrossD* bad_dyncast_mixed_virtual_nonvirtual_final(CrossBase* b) {
    if (dynamic_cast<CrossMixedFinal*>(b)) {
        return static_cast<CrossD*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'CrossBase*' to 'CrossD*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

CrossD* bad_dyncast_alias_compare_wrong_base(CrossBase* b, CrossBase* other_b) {
    auto* d = dynamic_cast<CrossD*>(b);
    if (d == other_b) {
        return static_cast<CrossD*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'CrossBase*' to 'CrossD*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

CrossD* bad_dyncast_alias_ne_compare(CrossBase* b) {
    auto* d = dynamic_cast<CrossD*>(b);
    if (d != b) {
        return static_cast<CrossD*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'CrossBase*' to 'CrossD*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

CrossFinalD* ok_dyncast_final_unique_base(CrossBase* b) {
    if (dynamic_cast<CrossFinalD*>(b) != nullptr) {
        return static_cast<CrossFinalD*>(b);
    }
    return nullptr;
}

CrossFinalD* ok_dyncast_final_alias(CrossBase* b) {
    if (auto* d = dynamic_cast<CrossFinalD*>(b)) {
        (void)d;
        return static_cast<CrossFinalD*>(b);
    }
    return nullptr;
}

CrossFinalD& ok_dyncast_final_ref_downcast(CrossBase* b, CrossFinalD& fallback) {
    if (dynamic_cast<CrossFinalD*>(b)) {
        return static_cast<CrossFinalD&>(*b);
    }
    return fallback;
}

CrossMid* ok_dyncast_final_sub_to_mid(CrossBase* b) {
    if (dynamic_cast<CrossFinalSub*>(b)) {
        return static_cast<CrossMid*>(b);
    }
    return nullptr;
}

CrossD* ok_dyncast_subobject_identity_explicit_cast(CrossBase* b) {
    if (auto* d = dynamic_cast<CrossD*>(b)) {
        if (static_cast<const CrossBase*>(d) == b) {
            return static_cast<CrossD*>(b);
        }
    }
    return nullptr;
}

CrossD* ok_dyncast_subobject_identity_implicit_cmp(CrossBase* b) {
    auto* d = dynamic_cast<CrossD*>(b);
    if (b == d) {
        return static_cast<CrossD*>(b);
    }
    return nullptr;
}

CrossD* ok_dyncast_inline_identity_cmp(CrossBase* b) {
    if (dynamic_cast<CrossD*>(b) == b) {
        return static_cast<CrossD*>(b);
    }
    return nullptr;
}

const CrossD* ok_dyncast_const_identity_cmp(const CrossBase* b) {
    if (const auto* d = dynamic_cast<const CrossD*>(b)) {
        if (static_cast<const CrossBase*>(d) == b) {
            return static_cast<const CrossD*>(b);
        }
    }
    return nullptr;
}

CrossD* ok_dyncast_direct_use_without_static_cast(CrossBase* b) {
    if (auto* d = dynamic_cast<CrossD*>(b)) {
        return d;
    }
    return nullptr;
}

CrossD* bad_dyncast_identity_lost_after_reassign_alias(CrossBase* b, CrossD* other_d) {
    auto* d = dynamic_cast<CrossD*>(b);
    d = other_d;
    if (d == b) {
        return static_cast<CrossD*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'CrossBase*' to 'CrossD*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

CrossD* bad_dyncast_identity_lost_after_reassign_base(CrossBase* b, CrossBase* other_b) {
    auto* d = dynamic_cast<CrossD*>(b);
    b = other_b;
    if (d == b) {
        return static_cast<CrossD*>(b);  // expected-warning {{[type] type confusion: unsafe downcast from 'CrossBase*' to 'CrossD*' via static_cast without verified type-tag guard}}
    }
    return nullptr;
}

// 89. Round 46: validate glvalue combinator leaves of reference call and ctor arguments
float read_const_float_ref(const float& v) { return v; }
void mutate_float_ref(float& v) { v = 3.0f; }
int read_const_int_ref(const int& v) { return v; }
void mutate_int_ref(int& v) { v = 42; }
float take_float_rval_ref(float&& v) { return v; }

struct RefArgMethod {
    float take_ref(const float& v) const { return v; }
};

struct RefArgCtor {
    float v;
    explicit RefArgCtor(const float& r) : v(r) {}
};

struct MutRefArgCtor {
    explicit MutRefArgCtor(float& r) { r = 4.0f; }
};

float bad_comma_const_ref_call_arg() {
    RawPair u{.a = 1};
    return read_const_float_ref(((void)0, u.b));  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float bad_cond_const_ref_call_arg(bool cond) {
    RawPair u{.a = 1};
    float other = 2.0f;
    return read_const_float_ref(cond ? u.b : other);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

void bad_comma_mut_ref_call_arg() {
    RawPair u{.a = 1};
    mutate_float_ref(((void)0, u.b));  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float bad_comma_indirect_fn_ref_arg() {
    RawPair u{.a = 1};
    float (*fp)(const float&) = &read_const_float_ref;
    return fp(((void)0, u.b));  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float bad_comma_member_call_ref_arg() {
    RawPair u{.a = 1};
    RefArgMethod s{};
    return s.take_ref(((void)0, u.b));  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float bad_comma_ctor_const_ref_arg() {
    RawPair u{.a = 1};
    RefArgCtor c(((void)0, u.b));  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return c.v;
}

float bad_cond_ctor_const_ref_arg(bool cond) {
    RawPair u{.a = 1};
    float other = 2.0f;
    RefArgCtor c(cond ? u.b : other);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return c.v;
}

void bad_comma_ctor_mut_ref_arg() {
    RawPair u{.a = 1};
    MutRefArgCtor c(((void)0, u.b));  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    (void)c;
}

float bad_comma_rvalue_ref_arg() {
    RawPair u{.a = 1};
    return take_float_rval_ref(((void)0, std::move(u.b)));  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

void bad_comma_nontriv_assign_rhs_ref_arg() {
    NonTrivAssignUnion u{.b = 2.0f};
    NonTrivAssignS rhs{5};
    rhs = ((void)0, u.s);  // expected-warning {{[type] union type confusion: reading inactive member 's' (active member is 'b')}}
}

void bad_comma_mut_ref_arg_cis_forbidden() {
    BaseCombUnion u{.s1 = {1, 2}};
    mutate_int_ref(((void)0, u.s2.x));  // expected-warning {{[type] union type confusion: reading inactive member 's2' (active member is 's1')}}
}

float ok_comma_const_ref_active_call_arg() {
    RawPair u{.b = 2.0f};
    return read_const_float_ref(((void)0, u.b));
}

float ok_cond_const_ref_branch_local_call_arg(bool cond) {
    RawPair u{.a = 1};
    float other = 2.0f;
    return read_const_float_ref(cond ? (u.b = 3.0f, u.b) : other);
}

int ok_comma_const_ref_cis_call_arg() {
    BaseCombUnion u{.s1 = {1, 2}};
    return read_const_int_ref(((void)0, u.s2.x));
}

float ok_comma_ctor_active_ref_arg() {
    RawPair u{.b = 2.0f};
    RefArgCtor c(((void)0, u.b));
    return c.v;
}

// 90. Round 47: identity reference casts over glvalue combinators and aggregate/var ref inits
float bad_static_cast_ref_cond_read(bool c) {
    RawPair u{.a = 1};
    return static_cast<float&>(c ? u.b : u.b);  // expected-warning 2 {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float bad_static_cast_const_ref_comma_read() {
    RawPair u{.a = 1};
    return static_cast<const float&>(((void)0, u.b));  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float bad_static_cast_rref_comma_read() {
    RawPair u{.a = 1};
    return static_cast<float&&>(((void)0, u.b));  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float bad_const_cast_ref_cond_read(bool c) {
    RawPair u{.a = 1};
    return const_cast<float&>(c ? u.b : u.b);  // expected-warning 2 {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float bad_cstyle_ref_cond_read(bool c) {
    RawPair u{.a = 1};
    return (float&)(c ? u.b : u.b);  // expected-warning 2 {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_static_cast_nonconst_ref_cond_cis_forbidden(bool c) {
    BaseCombUnion u{.s1 = {1, 2}};
    return static_cast<int&>(c ? u.s2.x : u.s2.x);  // expected-warning 2 {{[type] union type confusion: reading inactive member 's2' (active member is 's1')}}
}

int ok_static_cast_const_ref_cond_cis_read(bool c) {
    BaseCombUnion u{.s1 = {1, 2}};
    return static_cast<const int&>(c ? u.s2.x : u.s2.x);
}

float ok_static_cast_ref_cond_branch_local_activation(bool c) {
    RawPair u{.a = 1};
    return static_cast<float&>(c ? (u.b = 1.0f, u.b) : (u.b = 2.0f, u.b));
}

struct AggConstRefH {
    const float& r;
};

struct AggMutRefH {
    float& r;
};

struct AggMutIntRefH {
    int& r;
};

float bad_agg_initlist_cond_const_ref(bool c) {
    RawPair u{.a = 1};
    AggConstRefH h{c ? u.b : u.b};  // expected-warning 2 {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return h.r;
}

float bad_agg_initlist_comma_const_ref() {
    RawPair u{.a = 1};
    AggConstRefH h{((void)0, u.b)};  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return h.r;
}

int bad_agg_initlist_comma_mut_ref_cis_forbidden() {
    BaseCombUnion u{.s1 = {1, 2}};
    AggMutIntRefH h{((void)0, u.s2.x)};  // expected-warning {{[type] union type confusion: reading inactive member 's2' (active member is 's1')}}
    return h.r;
}

float bad_agg_initlist_static_cast_cond_ref(bool c) {
    RawPair u{.a = 1};
    AggConstRefH h{static_cast<const float&>(c ? u.b : u.b)};  // expected-warning 2 {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return h.r;
}

float ok_agg_initlist_cond_branch_local_activation(bool c) {
    RawPair u{.a = 1};
    AggConstRefH h{c ? (u.b = 1.0f, u.b) : (u.b = 2.0f, u.b)};
    return h.r;
}

float ok_agg_initlist_comma_active_ref() {
    RawPair u{.b = 2.0f};
    AggConstRefH h{((void)0, u.b)};
    return h.r;
}

#if __cplusplus >= 202002L
float bad_agg_paren_init_cond_const_ref(bool c) {
    RawPair u{.a = 1};
    AggConstRefH h(c ? u.b : u.b);  // expected-warning 2 {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return h.r;
}

float bad_agg_paren_init_comma_mut_ref() {
    RawPair u{.a = 1};
    AggMutRefH h(((void)0, u.b));  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return h.r;
}
#endif

float bad_local_ref_vardecl_cond(bool c) {
    RawPair u{.a = 1};
    const float& r = (c ? u.b : u.b);  // expected-warning 2 {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return r;
}

float bad_local_ref_vardecl_comma() {
    RawPair u{.a = 1};
    float& r = ((void)0, u.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return r;
}

struct MemberRefCtorCond {
    RawPair u;
    const float& r;
    explicit MemberRefCtorCond(bool c) : u{.a = 1}, r(c ? u.b : u.b) {}  // expected-warning 2 {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
};

// 91. Round 48: direct/defaulted ref-member ctor initializers and CIS pointer dereferences
struct BadDirectRefMemberCtor {
    RawPair u;
    const float& r;
    BadDirectRefMemberCtor()
        : u{.a = 1},
          r(u.b) {}  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
};

struct OkDirectRefMemberCtor {
    RawPair u;
    const int& r;
    OkDirectRefMemberCtor() : u{.a = 1}, r(u.a) {}
};

struct BadMutRefMemberCisCtor {
    BaseCombUnion u;
    int& r;
    BadMutRefMemberCisCtor()
        : u{.s1 = {1, 2}},
          r(u.s2.x) {}  // expected-warning {{[type] union type confusion: reading inactive member 's2' (active member is 's1')}}
};

struct OkConstRefMemberCisCtor {
    BaseCombUnion u;
    const int& r;
    OkConstRefMemberCisCtor() : u{.s1 = {1, 2}}, r(u.s2.x) {}
};

struct BadDefaultedRefMemberCtor {
    RawPair u;
    const float& r = u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    BadDefaultedRefMemberCtor() : u{.a = 1} {}
};

struct BadMutRefMemberEscapesInCtorBody {
    RawPair u;
    int& r;
    BadMutRefMemberEscapesInCtorBody() : u{.a = 1}, r(u.a) {
        int x = u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
        (void)x;
    }
};

struct CisPtrA {
    const int* p;
};
struct CisPtrB {
    const int* p;
};
union CisPtrU {
    CisPtrA a;
    CisPtrB b;
};

struct CisMutPtrA {
    int* p;
};
struct CisMutPtrB {
    int* p;
};
union CisMutPtrU {
    CisMutPtrA a;
    CisMutPtrB b;
};

struct CisDoublePtrA {
    const int* const* pp;
};
struct CisDoublePtrB {
    const int* const* pp;
};
union CisDoublePtrU {
    CisDoublePtrA a;
    CisDoublePtrB b;
};

struct CisStructTarget {
    int field;
};
struct CisStructPtrA {
    CisStructTarget* p;
};
struct CisStructPtrB {
    CisStructTarget* p;
};
union CisStructPtrU {
    CisStructPtrA a;
    CisStructPtrB b;
};

struct NonCisPtrA {
    int x;
};
struct NonCisPtrB {
    const int* p;
};
union NonCisPtrU {
    NonCisPtrA a;
    NonCisPtrB b;
};

struct NonCisMutPtrA {
    int x;
};
struct NonCisMutPtrB {
    int* p;
};
union NonCisMutPtrU {
    NonCisMutPtrA a;
    NonCisMutPtrB b;
};

struct CisUnionPtrA {
    RawPair* p;
};
struct CisUnionPtrB {
    RawPair* p;
};
union CisUnionPtrU {
    CisUnionPtrA a;
    CisUnionPtrB b;
};

int ok_cis_ptr_deref() {
    int x = 3;
    CisPtrU v{.a = {&x}};
    return *v.b.p;
}

int ok_cis_ptr_double_deref() {
    int x = 3;
    const int* p = &x;
    CisDoublePtrU v{.a = {&p}};
    return **v.b.pp;
}

int ok_cis_ptr_subscript() {
    int arr[2] = {3, 4};
    CisPtrU v{.a = {arr}};
    return v.b.p[0];
}

int ok_cis_ptr_write_through() {
    int x = 3;
    CisMutPtrU v{.a = {&x}};
    *v.b.p = 4;
    return x;
}

int ok_cis_ptr_subscript_write() {
    int arr[2] = {3, 4};
    CisMutPtrU v{.a = {arr}};
    v.b.p[0] = 5;
    return arr[0];
}

int ok_cis_ptr_arrow_field() {
    CisStructTarget s{7};
    CisStructPtrU v{.a = {&s}};
    return v.b.p->field;
}

void bad_cis_ptr_bind_mut_ref_to_ptr() {
    int x = 3;
    CisMutPtrU v{.a = {&x}};
    int*& r = v.b.p;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    (void)r;
}

int bad_non_cis_ptr_deref() {
    NonCisPtrU v{.a = {1}};
    return *v.b.p;  // expected-warning 2 {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

void bad_non_cis_ptr_write_through() {
    NonCisMutPtrU v{.a = {1}};
    *v.b.p = 4;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}} expected-warning {{[type] union type confusion: accessing inactive member 'b' (active member is 'a')}}
}

float bad_cis_ptr_to_inner_union() {
    RawPair inner{.a = 1};
    CisUnionPtrU v{.a = {&inner}};
    return v.b.p->b;  // expected-warning {{[type] unproven active union member 'b' on read}}
}

int bad_uninit_cis_ptr_deref() {
    CisPtrU v;
    return *v.b.p;  // expected-warning 2 {{[type] read from uninitialized union member 'b'}}
}

// 92. Round 49: CXXDefaultInitExpr / CXXDefaultArgExpr effects and pointer-interconvertible upcasts
static RawPair g_def_u;

struct DefMutAgg {
    int x = (g_def_u.b = 2.0f, 0);
};

struct DefReadAgg {
    float x = g_def_u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
};

struct DefParenAgg {
    int first;
    int x = (g_def_u.b = 2.0f, 0);
};

struct DefCombReadAgg {
    bool c;
    float x = c ? g_def_u.b : g_def_u.b;  // expected-warning 2 {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
};

int bad_agg_default_init_mutates_global() {
    g_def_u.a = 1;
    DefMutAgg s{};
    (void)s;
    return g_def_u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

float bad_agg_default_init_reads_inactive_global() {
    g_def_u.a = 1;
    DefReadAgg s{};
    return s.x;
}

#if __cplusplus >= 202002L
int bad_agg_paren_default_init_mutates_global() {
    g_def_u.a = 1;
    DefParenAgg s(1);
    (void)s;
    return g_def_u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}
#endif

float bad_agg_default_init_comb_reads_inactive_global(bool c) {
    g_def_u.a = 1;
    DefCombReadAgg s{c};
    return s.x;
}

struct OuterPreservesThisWithInnerAgg {
    RawPair u;
    int m() {
        struct Inner {
            RawPair iu{.a = 1};
            int x = iu.a;
        };
        u.a = 7;
        Inner in{};
        (void)in;
        return u.a;
    }
};

void take_def_mut_arg(int x = (g_def_u.b = 2.0f, 0));
void take_def_read_arg(float x = g_def_u.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
void take_def_seq_arg(int x = (g_def_u.b = 2.0f, g_def_u.a));  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}

int bad_default_arg_mutates_global() {
    g_def_u.a = 1;
    take_def_mut_arg();
    return g_def_u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

void bad_default_arg_reads_inactive_global() {
    g_def_u.a = 1;
    take_def_read_arg();
}

void bad_default_arg_mut_then_reads_old_member() {
    g_def_u.a = 1;
    take_def_seq_arg();
}

struct PiBase {
    int x;
};
struct PiDerived : PiBase {};
struct PiGrand : PiDerived {};
struct PiNonStd : PiBase {
    int y;
};
struct PiB1 {
    int a;
};
struct PiB2 {
    int b;
};
struct PiMI : PiB1, PiB2 {};
struct PiVirt : virtual PiBase {};
struct PiPolyBase {
    virtual ~PiPolyBase() = default;
};
struct PiPolyDerived : PiPolyBase {};

PiBase* ok_reinterpret_pi_upcast_ptr(PiDerived* d) {
    return reinterpret_cast<PiBase*>(d);
}

const PiBase* ok_reinterpret_pi_upcast_const_ptr(const PiDerived* d) {
    return reinterpret_cast<const PiBase*>(d);
}

PiBase& ok_reinterpret_pi_upcast_ref(PiDerived& d) {
    return reinterpret_cast<PiBase&>(d);
}

PiBase* ok_reinterpret_pi_upcast_indirect(PiGrand* g) {
    return reinterpret_cast<PiBase*>(g);
}

PiBase* bad_reinterpret_non_std_layout_upcast(PiNonStd* d) {
    return reinterpret_cast<PiBase*>(d);  // expected-warning {{[type] type confusion: reinterpret_cast upcast from 'PiNonStd' to 'PiBase' is not pointer-interconvertible (or skips base-subobject offset adjustment)}}
}

PiB2* bad_reinterpret_nonzero_offset_upcast(PiMI* d) {
    return reinterpret_cast<PiB2*>(d);  // expected-warning {{[type] type confusion: reinterpret_cast upcast from 'PiMI' to 'PiB2' is not pointer-interconvertible (or skips base-subobject offset adjustment)}}
}

PiBase* bad_reinterpret_virtual_base_upcast(PiVirt* d) {
    return reinterpret_cast<PiBase*>(d);  // expected-warning {{[type] type confusion: reinterpret_cast upcast from 'PiVirt' to 'PiBase' is not pointer-interconvertible (or skips base-subobject offset adjustment)}}
}

PiPolyBase* bad_reinterpret_poly_upcast(PiPolyDerived* d) {
    return reinterpret_cast<PiPolyBase*>(d);  // expected-warning {{[type] type confusion: reinterpret_cast upcast from 'PiPolyDerived' to 'PiPolyBase' is not pointer-interconvertible (or skips base-subobject offset adjustment)}}
}

// Sol Round 49 regressions: non-call mutation in inner default init, ctor default-arg
// sequencing, and InitListExpr field-before-aggregate ordering.
static RawPair* g_def_ptr = nullptr;

struct OuterMutViaGlobalPtr {
    RawPair u;
    int m() {
        g_def_ptr = &u;
        u.a = 1;
        struct Inner {
            int x = (g_def_ptr->b = 2.0f, 0);
        };
        Inner in{};
        (void)in;
        return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
    }
};

struct DefArgCtorMut {
    explicit DefArgCtorMut(int x = (g_def_u.b = 2.0f, 0));
};

float bad_ctor_default_arg_then_read() {
    g_def_u.a = 1;
    DefArgCtorMut s;
    (void)s;
    return g_def_u.b;  // expected-warning {{[type] unproven active union member 'b' on read}}
}

struct AggRefOrderAfterDefInit {
    int a = (g_def_u.b = 2.0f, 0);
    const int& r = g_def_u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
};

int bad_agg_initlist_ref_after_def_init_mut() {
    g_def_u.a = 1;
    AggRefOrderAfterDefInit s{};
    return s.r;
}

// 93. Round 50: CIS array-field reads and aggregate default-init self-mutations
struct CisArrA {
    int x[2];
};
struct CisArrB {
    int x[2];
};
union CisArrU {
    CisArrA a;
    CisArrB b;
};

struct CisArr2DA {
    int m[2][2];
};
struct CisArr2DB {
    int m[2][2];
};
union CisArr2DU {
    CisArr2DA a;
    CisArr2DB b;
};

struct CisArrElem {
    int y;
};
struct CisStructArrA {
    CisArrElem arr[2];
};
struct CisStructArrB {
    CisArrElem arr[2];
};
union CisStructArrU {
    CisStructArrA a;
    CisStructArrB b;
};

struct CisPtrArrA {
    int* parr[2];
};
struct CisPtrArrB {
    int* parr[2];
};
union CisPtrArrU {
    CisPtrArrA a;
    CisPtrArrB b;
};

struct NonCisArrTypeA {
    int x[2];
};
struct NonCisArrTypeB {
    float x[2];
};
union NonCisArrTypeU {
    NonCisArrTypeA a;
    NonCisArrTypeB b;
};

struct NonCisArrBoundA {
    int x[2];
};
struct NonCisArrBoundB {
    int x[3];
};
union NonCisArrBoundU {
    NonCisArrBoundA a;
    NonCisArrBoundB b;
};

struct CisUnionArrA {
    RawPair arr[2];
};
struct CisUnionArrB {
    RawPair arr[2];
};
union CisUnionArrU {
    CisUnionArrA a;
    CisUnionArrB b;
};

union BareArrU {
    int a[2];
    float b[2];
};

int ok_cis_array_elem_read() {
    CisArrU v{.a = {{3, 4}}};
    return v.b.x[0];
}

int ok_cis_2d_array_elem_read() {
    CisArr2DU v{.a = {{{1, 2}, {3, 4}}}};
    return v.b.m[0][1];
}

int ok_cis_struct_array_member_read() {
    CisStructArrU v{.a = {{{1}, {2}}}};
    return v.b.arr[0].y;
}

int ok_cis_array_const_ref_bind() {
    CisArrU v{.a = {{3, 4}}};
    const int& r = v.b.x[0];
    return r;
}

int ok_cis_ptr_array_deref() {
    int x = 3, y = 4;
    CisPtrArrU v{.a = {{&x, &y}}};
    return *v.b.parr[0];
}

int ok_cis_ptr_array_subscript() {
    int arr[2] = {3, 4};
    CisPtrArrU v{.a = {{arr, arr}}};
    return v.b.parr[0][0];
}

int ok_cis_ptr_array_write_through() {
    int x = 3, y = 4;
    CisPtrArrU v{.a = {{&x, &y}}};
    *v.b.parr[0] = 9;
    return x;
}

void bad_cis_array_mut_ref_bind() {
    CisArrU v{.a = {{3, 4}}};
    int& r = v.b.x[0];  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    (void)r;
}

float bad_non_cis_array_type_mismatch() {
    NonCisArrTypeU v{.a = {{1, 2}}};
    return v.b.x[0];  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_non_cis_array_bound_mismatch() {
    NonCisArrBoundU v{.a = {{1, 2}}};
    return v.b.x[0];  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float bad_cis_array_of_unions_inner_read() {
    CisUnionArrU v{.a = {{{.a = 1}, {.a = 2}}}};
    return v.b.arr[0].b;  // expected-warning {{[type] unproven active union member 'b' on read}}
}

float bad_bare_union_array_read() {
    BareArrU u{.a = {1, 2}};
    return u.b[0];  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

struct AggMutSelf {
    RawPair u{.a = 1};
    int x = (u.b = 2.0f, 0);
};

int bad_agg_def_init_mutates_earlier_union_field() {
    AggMutSelf s{};
    return s.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

struct WrapAggMutSelf {
    AggMutSelf s{};
};

int bad_nested_agg_def_init_mutates_earlier_union_field() {
    WrapAggMutSelf w{};
    return w.s.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

struct AggMutSelfRead {
    RawPair u{.a = 1};
    int x = (u.b = 2.0f, 0);
    int y = u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
};

int bad_agg_def_init_intra_read_after_mut() {
    AggMutSelfRead s{};
    return s.y;
}

void escape_raw_pair(RawPair&);

struct AggEscSelf {
    RawPair u{.a = 1};
    int x = (escape_raw_pair(u), 0);
};

int bad_agg_def_init_escape_call() {
    AggEscSelf s{};
    return s.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

struct AggAddrEscSelf {
    RawPair u{.a = 1};
    RawPair* p = &u;
};

int bad_agg_def_init_addr_escape() {
    AggAddrEscSelf s{};
    return s.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

struct AggReadSelfOk {
    RawPair u{.a = 1};
    int x = u.a;
};

int ok_agg_def_init_pure_read_earlier_union() {
    AggReadSelfOk s{};
    return s.u.a;
}

#if __cplusplus >= 202002L
struct AggParenMutSelf {
    int tag;
    RawPair u{.a = 1};
    int x = (u.b = 2.0f, 0);
};

int bad_agg_paren_def_init_mutates_earlier_union_field() {
    AggParenMutSelf s(1);
    return s.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}
#endif

// Sol Round 50 regressions: const_cast / pointer-escape default inits, post-escape
// union fields, and escaped_roots propagation across reactivation.
struct AggConstCastPtrEscape {
    const RawPair u{.a = 1};
    RawPair* p = const_cast<RawPair*>(&u);
};

int bad_agg_def_init_const_cast_ptr() {
    AggConstCastPtrEscape s{};
    s.p->b = 2.0f;
    return s.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

struct AggEscThisBeforeUnion;
static AggEscThisBeforeUnion* g_self = nullptr;

struct AggEscThisBeforeUnion {
    AggEscThisBeforeUnion* self = (g_self = this);
    RawPair v{.a = 1};
};

int bad_agg_esc_this_before_union() {
    AggEscThisBeforeUnion s{};
    g_self->v.b = 2.0f;
    return s.v.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_agg_addr_esc_reactivate() {
    AggAddrEscSelf s{};
    s.u.a = 1;
    s.p->b = 2.0f;
    return s.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

struct AggSelfPtr {
    AggSelfPtr* self = this;
    RawPair v{.a = 1};
};

int bad_agg_bare_this_ptr_field() {
    AggSelfPtr s{};
    s.self->v.b = 2.0f;
    return s.v.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

// 94. Round 51: unwrap identity lvalue-reference casts when copying union facts
int ok_union_copy_ctor_static_cast_const_lref() {
    RawPair src{.a = 1};
    RawPair dst = static_cast<const RawPair&>(src);
    return dst.a;
}

float bad_union_copy_ctor_static_cast_const_lref_inactive() {
    RawPair src{.a = 1};
    RawPair dst = static_cast<const RawPair&>(src);
    return dst.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_union_copy_assign_static_cast_const_lref() {
    RawPair src{.a = 1};
    RawPair dst{};
    dst = static_cast<const RawPair&>(src);
    return dst.a;
}

float bad_union_copy_assign_static_cast_const_lref_inactive() {
    RawPair src{.a = 1};
    RawPair dst{};
    dst = static_cast<const RawPair&>(src);
    return dst.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_union_copy_ctor_cstyle_const_lref() {
    RawPair src{.a = 1};
    RawPair dst = (const RawPair&)src;
    return dst.a;
}

int ok_union_copy_ctor_static_cast_lref() {
    RawPair src{.a = 1};
    RawPair dst = static_cast<RawPair&>(src);
    return dst.a;
}

float bad_union_copy_ctor_static_cast_lref_inactive() {
    RawPair src{.a = 1};
    RawPair dst = static_cast<RawPair&>(src);
    return dst.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

struct CopyCastWrap {
    RawPair u;
};

int ok_struct_copy_ctor_static_cast_const_lref() {
    CopyCastWrap s1{.u = {.a = 1}};
    CopyCastWrap s2 = static_cast<const CopyCastWrap&>(s1);
    return s2.u.a;
}

float bad_struct_copy_assign_static_cast_const_lref_inactive() {
    CopyCastWrap s1{.u = {.a = 1}};
    CopyCastWrap s2{};
    s2 = static_cast<const CopyCastWrap&>(s1);
    return s2.u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

union OtherCopyRawPair {
    int a;
    float b;
};

int bad_union_copy_ctor_reinterpret_non_identity() {
    RawPair src{.a = 1};
    OtherCopyRawPair dst = reinterpret_cast<OtherCopyRawPair&>(src);  // expected-warning {{[type] type confusion: reinterpret_cast between unrelated record types 'RawPair&' and 'OtherCopyRawPair&'}}
    return dst.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

// Sol Round 51 regression: inner move/rvalue cast inside copy/lvalue-ref/const-rref
// must not flip `is_move = true`.
union CustomCopyDefaultMoveU {
    int a;
    float b;
    CustomCopyDefaultMoveU() = default;
    CustomCopyDefaultMoveU(const CustomCopyDefaultMoveU&) : b(2.0f) {}
    CustomCopyDefaultMoveU(CustomCopyDefaultMoveU&&) = default;
};

struct CustomCopyDefaultMoveOuter {
    CustomCopyDefaultMoveU u;
};

int bad_struct_copy_lref_wrapping_std_move() {
    CustomCopyDefaultMoveOuter src{};
    src.u.a = 1;
    CustomCopyDefaultMoveOuter dst = static_cast<const CustomCopyDefaultMoveOuter&>(std::move(src));
    return dst.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_struct_copy_lref_wrapping_rref_cast() {
    CustomCopyDefaultMoveOuter src{};
    src.u.a = 1;
    CustomCopyDefaultMoveOuter dst =
        static_cast<const CustomCopyDefaultMoveOuter&>(static_cast<CustomCopyDefaultMoveOuter&&>(src));
    return dst.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_struct_copy_const_rref_cast() {
    CustomCopyDefaultMoveOuter src{};
    src.u.a = 1;
    CustomCopyDefaultMoveOuter dst = static_cast<const CustomCopyDefaultMoveOuter&&>(src);
    return dst.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_struct_real_move_with_custom_copy() {
    CustomCopyDefaultMoveOuter src{};
    src.u.a = 1;
    CustomCopyDefaultMoveOuter dst = std::move(src);
    return dst.u.a;
}

// Round 52 regression 1: std::as_const is a pure identity reference cast in call-effect handling.
int ok_as_const_copy_union() {
    RawPair src{.a = 1};
    RawPair dst = std::as_const(src);
    return dst.a;
}

int ok_as_const_copy_union_ptr(RawPair* p) {
    p->a = 1;
    RawPair dst = std::as_const(*p);
    return dst.a;
}

int ok_as_const_copy_struct() {
    struct Outer {
        RawPair u;
    };
    Outer src{};
    src.u.a = 1;
    Outer dst = std::as_const(src);
    return dst.u.a;
}

int bad_as_const_then_const_cast() {
    RawPair u{.a = 1};
    RawPair& mr = const_cast<RawPair&>(std::as_const(u));
    mr.b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_as_const_stored_then_const_cast() {
    RawPair u{.a = 1};
    const RawPair& cr = std::as_const(u);
    RawPair& mr = const_cast<RawPair&>(cr);
    mr.b = 2.0f;
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int bad_as_const_mutable_union_field() {
    struct MutableHolder {
        mutable RawPair u;
    };
    MutableHolder h{{.a = 1}};
    const MutableHolder& r = std::as_const(h);
    r.u.b = 2.0f;
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

float bad_as_const_inactive_member_read() {
    RawPair u{.a = 1};
    return std::as_const(u.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float bad_as_const_member_access_inactive() {
    RawPair u{.a = 1};
    return std::as_const(u).b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

namespace fake_as_const_ns {
const RawPair& as_const(RawPair& u) {
    u.b = 2.0f;
    return u;
}
}  // namespace fake_as_const_ns

int bad_fake_as_const_non_std() {
    RawPair u{.a = 1};
    RawPair dst = fake_as_const_ns::as_const(u);
    return dst.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

namespace std {
inline const RawPair& as_const(RawPair& u, int) {
    u.b = 2.0f;
    return u;
}
}  // namespace std

int bad_fake_std_as_const_two_arg() {
    RawPair u{.a = 1};
    (void)std::as_const(u, 0);
    return u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

// Round 52 regression 2: validate union-member sources of __builtin_bit_cast.
unsigned ok_builtin_bit_cast_active_member() {
    RawPair u{.a = 1};
    return __builtin_bit_cast(unsigned, u.a);
}

int bad_builtin_bit_cast_inactive_member() {
    RawPair u{.a = 1};
    return __builtin_bit_cast(int, u.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_builtin_bit_cast_comma() {
    RawPair u{.a = 1};
    return __builtin_bit_cast(int, ((void)0, u.b));  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_builtin_bit_cast_cond_glvalue(bool c) {
    RawPair u{.a = 1};
    return __builtin_bit_cast(int, c ? u.b : u.b);  // expected-warning 2 {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_builtin_bit_cast_cond_prvalue(bool c) {
    RawPair u{.a = 1};
    return __builtin_bit_cast(int, c ? u.a : u.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int ok_builtin_bit_cast_cond_branch_sensitive(bool c) {
    union SameFloatPair {
        float a;
        float b;
    };
    SameFloatPair u{.a = 1.0f};
    return __builtin_bit_cast(int, c ? (u.b = 2.0f, u.b) : u.a);
}

int bad_builtin_bit_cast_refcast() {
    RawPair u{.a = 1};
    return __builtin_bit_cast(int, static_cast<float&>(u.b));  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_builtin_bit_cast_refcast_cond_glvalue(bool c) {
    RawPair u{.a = 1};
    return __builtin_bit_cast(int, static_cast<float&>(c ? u.b : u.b));  // expected-warning 2 {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

unsigned ok_builtin_bit_cast_cis() {
    struct A {
        int x;
    };
    struct B {
        int x;
    };
    union V {
        A a;
        B b;
    };
    V v{.a = {1}};
    return __builtin_bit_cast(unsigned, v.b.x);
}

int bad_builtin_bit_cast_cis_whole_struct() {
    struct A {
        int x;
    };
    struct B {
        int x;
    };
    union V {
        A a;
        B b;
    };
    V v{.a = {1}};
    return __builtin_bit_cast(int, v.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_builtin_bit_cast_as_const_single_diag() {
    RawPair u{.a = 1};
    return __builtin_bit_cast(int, std::as_const(u.b));  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_builtin_bit_cast_move_single_diag() {
    RawPair u{.a = 1};
    return __builtin_bit_cast(int, std::move(u.b));  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_builtin_bit_cast_comma_as_const_single_diag() {
    RawPair u{.a = 1};
    return __builtin_bit_cast(int, ((void)0, std::as_const(u.b)));  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_builtin_bit_cast_ptr_inactive(RawPair* p) {
    p->a = 1;
    return __builtin_bit_cast(int, p->b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_builtin_bit_cast_nested_inactive() {
    struct Wrap {
        RawPair inner;
    };
    union Outer {
        Wrap w;
        int n;
    };
    Outer o{.w = {{.a = 1}}};
    return __builtin_bit_cast(int, o.w.inner.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

// Round 53 regression: exempt pointer-interconvertible standard-layout outer* -> void* -> inner*
// round-trips while keeping reverse, union-member, non-first, and non-standard-layout rejections.
namespace pic_void_rt {
struct M {
    int x;
};
struct Other {
    int y;
};
struct W {
    M first;
    int tail;
};
struct Mid {
    M inner;
};
struct Outer {
    Mid mid;
};
struct Empty {};
struct Base {
    int x;
};
struct Derived : Base {};
struct BaseWithM {
    M first;
};
struct DerivedFromBaseWithM : BaseWithM {};
struct WithEmptyBase : Empty {
    M first;
};
union U {
    M a;
    Other b;
};
struct WithUnion {
    U first;
};
struct WithPad {
    int pad;
    M second;
};
struct NonStdVirtual {
    virtual ~NonStdVirtual() = default;
    M first;
};
struct NonStdMixed {
    M first;

   private:
    int secret;
};
struct WithArray {
    M arr[2];
};
struct WithNuaEmpty {
    [[no_unique_address]] Empty e;
    M second;
};
struct WithConstM {
    const M first;
};
struct WithVolM {
    volatile M first;
};
struct OuterConstMid {
    const Mid mid;
};

M* ok_first_member(W* p) {
    return static_cast<M*>(static_cast<void*>(p));
}

M* ok_first_member_spellings(W* p) {
    (void)reinterpret_cast<M*>(static_cast<void*>(p));
    (void)(M*)(void*)p;
    return std::bit_cast<M*>(std::bit_cast<void*>(p));
}

const M* ok_first_member_const(const W* p) {
    return static_cast<const M*>(static_cast<const void*>(p));
}

const M* ok_const_field_const_ptr(const WithConstM* p) {
    return static_cast<const M*>(static_cast<const void*>(p));
}

M* ok_transitive_first_member(Outer* p) {
    return static_cast<M*>(static_cast<void*>(p));
}

Base* ok_std_layout_base(Derived* p) {
    return static_cast<Base*>(static_cast<void*>(p));
}

M* ok_base_with_first_member(DerivedFromBaseWithM* p) {
    return static_cast<M*>(static_cast<void*>(p));
}

M* ok_first_member_after_empty_base(WithEmptyBase* p) {
    return static_cast<M*>(static_cast<void*>(p));
}

U* ok_first_member_is_union(WithUnion* p) {
    return static_cast<U*>(static_cast<void*>(p));
}

W* bad_reverse_first_member(M* p) {
    return static_cast<W*>(static_cast<void*>(p));  // expected-warning {{[type] type confusion: cast from 'M*' to 'W*' through void*}}
}

Derived* bad_reverse_base(Base* p) {
    return static_cast<Derived*>(static_cast<void*>(p));  // expected-warning {{[type] type confusion: cast from 'Base*' to 'Derived*' through void*}}
}

M* bad_second_member(WithPad* p) {
    return static_cast<M*>(static_cast<void*>(p));  // expected-warning {{[type] type confusion: cast from 'WithPad*' to 'M*' through void*}}
}

M* bad_into_union_member(WithUnion* p) {
    return static_cast<M*>(static_cast<void*>(p));  // expected-warning {{[type] type confusion: cast from 'WithUnion*' to 'M*' through void*}}
}

M* bad_union_to_member(U* p) {
    return static_cast<M*>(static_cast<void*>(p));  // expected-warning {{[type] type confusion: cast from 'U*' to 'M*' through void*}}
}

M* bad_non_std_virtual(NonStdVirtual* p) {
    return static_cast<M*>(static_cast<void*>(p));  // expected-warning {{[type] type confusion: cast from 'NonStdVirtual*' to 'M*' through void*}}
}

M* bad_non_std_mixed(NonStdMixed* p) {
    return static_cast<M*>(static_cast<void*>(p));  // expected-warning {{[type] type confusion: cast from 'NonStdMixed*' to 'M*' through void*}}
}

M* bad_array_first_member(WithArray* p) {
    return static_cast<M*>(static_cast<void*>(p));  // expected-warning {{[type] type confusion: cast from 'WithArray*' to 'M*' through void*}}
}

M* bad_after_nua_empty(WithNuaEmpty* p) {
    return static_cast<M*>(static_cast<void*>(p));  // expected-warning {{[type] type confusion: cast from 'WithNuaEmpty*' to 'M*' through void*}}
}

Empty* ok_empty_base_with_member(WithEmptyBase* p) {
    return static_cast<Empty*>(static_cast<void*>(p));
}

// Sol Round 53 fixup: preserve const/volatile qualifiers on outer pointer and first members.
const M* ok_const_field_from_mut_wrapper(WithConstM* p) {
    return static_cast<const M*>(static_cast<void*>(p));
}

volatile M* ok_volatile_field_from_mut_wrapper(WithVolM* p) {
    return static_cast<volatile M*>(static_cast<void*>(p));
}

const volatile M* ok_cv_field_from_mut_wrapper(WithVolM* p) {
    return static_cast<const volatile M*>(static_cast<void*>(p));
}

M* bad_const_strip_via_first_member(WithConstM* p) {
    (void)std::bit_cast<M*>(std::bit_cast<void*>(p));  // expected-warning {{[type] type confusion: cast from 'WithConstM*' to 'M*' through void*}}
    return static_cast<M*>(static_cast<void*>(p));  // expected-warning {{[type] type confusion: cast from 'WithConstM*' to 'M*' through void*}}
}

M* bad_volatile_strip_via_first_member(WithVolM* p) {
    return static_cast<M*>(static_cast<void*>(p));  // expected-warning {{[type] type confusion: cast from 'WithVolM*' to 'M*' through void*}}
}

M* bad_const_strip_transitive(OuterConstMid* p) {
    return static_cast<M*>(static_cast<void*>(p));  // expected-warning {{[type] type confusion: cast from 'OuterConstMid*' to 'M*' through void*}}
}

M* bad_const_strip_outer_via_cstyle_void(const W* p) {
    (void)std::bit_cast<M*>(std::bit_cast<void*>(p));  // expected-warning {{[type] type confusion: cast from 'W*' to 'M*' through void*}}
    return (M*)(void*)p;  // expected-warning {{[type] type confusion: cast from 'W*' to 'M*' through void*}}
}

// Round 54 regression: exempt direct reinterpret/C-style/bit_cast casts to
// pointer-interconvertible initial subobjects with the same direction and cv rules.
M* ok_direct_reinterpret_first_member(W* p) {
    return reinterpret_cast<M*>(p);
}

M* ok_direct_first_member_spellings(W* p) {
    (void)(M*)p;
    (void)__builtin_bit_cast(M*, p);
    return std::bit_cast<M*>(p);
}

M& ok_direct_reinterpret_ref_first_member(W& w) {
    return reinterpret_cast<M&>(w);
}

const M& ok_direct_reinterpret_const_ref_first_member(const W& w) {
    return reinterpret_cast<const M&>(w);
}

M&& ok_direct_reinterpret_rref_first_member(W&& w) {
    return reinterpret_cast<M&&>(std::move(w));
}

const M* ok_direct_const_field_from_mut_wrapper(WithConstM* p) {
    return reinterpret_cast<const M*>(p);
}

volatile M* ok_direct_volatile_field_from_mut_wrapper(WithVolM* p) {
    return reinterpret_cast<volatile M*>(p);
}

M* ok_direct_transitive_first_member(Outer* p) {
    return reinterpret_cast<M*>(p);
}

U* ok_direct_first_member_is_union(WithUnion* p) {
    return reinterpret_cast<U*>(p);
}

W* bad_direct_reverse_first_member(M* p) {
    return reinterpret_cast<W*>(p);  // expected-warning {{[type] type confusion: reinterpret_cast between unrelated record types 'M*' and 'W*'}}
}

W& bad_direct_reverse_ref_first_member(M& m) {
    return reinterpret_cast<W&>(m);  // expected-warning {{[type] type confusion: reinterpret_cast between unrelated record types 'M&' and 'W&'}}
}

M* bad_direct_const_strip_first_member(WithConstM* p) {
    (void)std::bit_cast<M*>(p);  // expected-warning {{[type] type confusion: std::bit_cast between unrelated record types 'WithConstM*' and 'M*'}}
    return reinterpret_cast<M*>(p);  // expected-warning {{[type] type confusion: reinterpret_cast between unrelated record types 'WithConstM*' and 'M*'}}
}

M& bad_direct_const_strip_ref_first_member(WithConstM& w) {
    return reinterpret_cast<M&>(w);  // expected-warning {{[type] type confusion: reinterpret_cast between unrelated record types 'WithConstM&' and 'M&'}}
}

M* bad_direct_const_strip_outer_cstyle(const W* p) {
    (void)(M&)*p;  // expected-warning {{[type] type confusion: C-style cast between unrelated record types 'W&' and 'M&'}}
    return (M*)p;  // expected-warning {{[type] type confusion: C-style cast between unrelated record types 'W*' and 'M*'}}
}

M* bad_direct_volatile_strip_first_member(WithVolM* p) {
    return reinterpret_cast<M*>(p);  // expected-warning {{[type] type confusion: reinterpret_cast between unrelated record types 'WithVolM*' and 'M*'}}
}

M* bad_direct_second_member(WithPad* p) {
    return reinterpret_cast<M*>(p);  // expected-warning {{[type] type confusion: reinterpret_cast between unrelated record types 'WithPad*' and 'M*'}}
}

M* bad_direct_into_union_member(WithUnion* p) {
    return reinterpret_cast<M*>(p);  // expected-warning {{[type] type confusion: reinterpret_cast between unrelated record types 'WithUnion*' and 'M*'}}
}

M* bad_direct_union_to_member(U* p) {
    return reinterpret_cast<M*>(p);  // expected-warning {{[type] type confusion: reinterpret_cast between unrelated record types 'U*' and 'M*'}}
}

M* bad_direct_non_std_virtual(NonStdVirtual* p) {
    return reinterpret_cast<M*>(p);  // expected-warning {{[type] type confusion: reinterpret_cast between unrelated record types 'NonStdVirtual*' and 'M*'}}
}

M* bad_direct_array_first_member(WithArray* p) {
    return reinterpret_cast<M*>(p);  // expected-warning {{[type] type confusion: reinterpret_cast between unrelated record types 'WithArray*' and 'M*'}}
}

// Codex review regressions: allocation and reference-return effects participate in union flow.
static RawPair g_new_effect_union;
static RawPair g_ref_return_union;
union RefFloatPair {
    float a;
    float b;
};
static RefFloatPair g_conditional_ref_return_union;
static CisUnion g_cis_ref_return_union;
struct NewMutatesGlobalUnion {
    int initialized;
    static void* operator new(size_t);
    static void* operator new[](size_t);
    static void* operator new(size_t, int);
};
alignas(NewMutatesGlobalUnion) static unsigned char new_effect_storage[sizeof(NewMutatesGlobalUnion)];
void* NewMutatesGlobalUnion::operator new(size_t) {
    g_new_effect_union.b = 2.0f;
    return new_effect_storage;
}

void* NewMutatesGlobalUnion::operator new(size_t, int) {
    g_new_effect_union.b = 2.0f;
    return new_effect_storage;
}

void* NewMutatesGlobalUnion::operator new[](size_t) {
    g_new_effect_union.b = 2.0f;
    return new_effect_storage;
}

void ok_class_new_placement_arg_precedes_allocation() {
    g_new_effect_union.a = 1;
    (void)new (g_new_effect_union.a) NewMutatesGlobalUnion{0};
}

void ok_class_new_array_bound_precedes_allocation() {
    g_new_effect_union.a = 1;
    (void)new NewMutatesGlobalUnion[g_new_effect_union.a];
}

void bad_class_new_invalidates_before_initializer_read() {
    g_new_effect_union.a = 1;
    (void)new NewMutatesGlobalUnion{g_new_effect_union.a};  // expected-warning {{[type] unproven active union member 'a' on read}}
}

float ok_class_new_preserves_initializer_write() {
    (void)new NewMutatesGlobalUnion{(g_new_effect_union.a = 3)};
    return g_new_effect_union.a;
}

float ok_class_new_custom_placement_preserves_initializer_write() {
    (void)new (0) NewMutatesGlobalUnion{(g_new_effect_union.a = 3)};
    return g_new_effect_union.a;
}

int bad_class_new_invalidates_global_union() {
    g_new_effect_union.a = 1;
    (void)new NewMutatesGlobalUnion;
    return g_new_effect_union.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_class_new_preserves_unescaped_local_union() {
    RawPair local{};
    local.a = 1;
    (void)new NewMutatesGlobalUnion;
    return local.a;
}

static RawPair g_global_new_effect_union;

int bad_global_new_invalidates_global_union() {
    g_global_new_effect_union.a = 1;
    (void)new int;
    return g_global_new_effect_union.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_global_new_preserves_unescaped_local_union() {
    RawPair local{};
    local.a = 1;
    (void)new int;
    return local.a;
}

static RawPair g_delete_effect_union;
struct DeleteMutatesGlobalUnion {
    static void operator delete(void*) noexcept { g_delete_effect_union.b = 2.0f; }
};

int bad_class_delete_invalidates_global_union(DeleteMutatesGlobalUnion* p) {
    g_delete_effect_union.a = 1;
    delete p;
    return g_delete_effect_union.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

int ok_class_delete_preserves_unescaped_local_union(DeleteMutatesGlobalUnion* p) {
    RawPair local{};
    local.a = 1;
    delete p;
    return local.a;
}

const float& bad_reference_return_inactive_union_member() {
    g_ref_return_union.a = 1;
    return g_ref_return_union.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

const int& ok_reference_return_active_union_member() {
    g_ref_return_union.a = 1;
    return g_ref_return_union.a;
}

const int& ok_const_cis_reference_return_direct() {
    g_cis_ref_return_union.a = CisMsgA{1, 99};
    return g_cis_ref_return_union.b.kind;
}

const int& ok_const_cis_reference_return_conditional(bool c) {
    g_cis_ref_return_union.a = CisMsgA{1, 99};
    return c ? g_cis_ref_return_union.a.kind : g_cis_ref_return_union.b.kind;
}

const float& bad_conditional_reference_return_inactive_union_member(bool c) {
    g_conditional_ref_return_union.a = 1.0f;
    return c ? g_conditional_ref_return_union.a
             : g_conditional_ref_return_union.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

const float& ok_conditional_reference_return_branch_sensitive(bool c) {
    return c ? (g_conditional_ref_return_union.a = 1.0f)
             : (g_conditional_ref_return_union.b = 2.0f);
}
}  // namespace pic_void_rt

// Review regressions: explicit union temporaries, comma/conditional destruction,
// and zero-offset bases in a data-bearing standard-layout derived class.
namespace review22_regressions {
union DefaultRefUnion { int a; float b; };
struct StaticLocalAggregate {
    DefaultRefUnion u;
    int n;
};
int ok_static_local_aggregate_initializer_reads_prior_union_field() {
    static constexpr StaticLocalAggregate h{{.a = 42}, h.u.a};
    return h.n;
}
int bad_static_local_aggregate_initializer_reads_inactive_union_field() {
    static const StaticLocalAggregate h{{.a = 42}, static_cast<int>(h.u.b)};  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return h.n;
}

struct DefaultRefAggregate {
    DefaultRefUnion u{.a = 1};
    const int& r = u.a;
};
struct DefaultSiblingCopy {
    DefaultRefUnion u{.a = 42};
    DefaultRefUnion v = u;
};
int ok_default_sibling_union_copy() {
    DefaultSiblingCopy h;
    return h.v.a;
}
constexpr int constexpr_default_sibling_union_copy() {
    DefaultSiblingCopy h;
    return h.v.a;
}
static_assert(constexpr_default_sibling_union_copy() == 42);
int bad_default_sibling_union_copy_inactive_member() {
    DefaultSiblingCopy h;
    return h.v.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}
struct DefaultSiblingCopyInner {
    DefaultRefUnion u{.a = 43};
    DefaultRefUnion v = u;
};
struct DefaultSiblingCopyOuter {
    DefaultSiblingCopyInner inner;
};
int ok_nested_default_sibling_union_copy() {
    DefaultSiblingCopyOuter h;
    return h.inner.v.a;
}
int bad_nested_default_sibling_union_copy_inactive_member() {
    DefaultSiblingCopyOuter h;
    return h.inner.v.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}
struct DefaultSiblingCopyWrapper {
    DefaultRefUnion v;
};
struct DefaultSiblingCopyWrapped {
    DefaultRefUnion u{.a = 44};
    DefaultSiblingCopyWrapper wrapped{u};
};
int ok_braced_wrapper_default_sibling_union_copy() {
    DefaultSiblingCopyWrapped h;
    return h.wrapped.v.a;
}
int bad_braced_wrapper_default_sibling_union_copy_inactive_member() {
    DefaultSiblingCopyWrapped h;
    return h.wrapped.v.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}
int ok_default_ref_aggregate_uses_prior_union_state() {
    DefaultRefAggregate h{};
    return h.r;
}
constexpr int constexpr_default_ref_aggregate_uses_prior_union_state() {
    DefaultRefAggregate h{};
    return h.r;
}
static_assert(constexpr_default_ref_aggregate_uses_prior_union_state() == 1);

struct ExplicitRefAggregate {
    DefaultRefUnion u{.a = 1};
    const float& r = u.b;
    int ok_explicit_binding_uses_enclosing_state() {
        u.b = 2.0f;
        ExplicitRefAggregate h{.r = this->u.b};
        return 0;
    }
    int bad_explicit_binding_uses_enclosing_state() {
        u.a = 1;
        ExplicitRefAggregate h{.r = this->u.b};  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
        return 0;
    }
};

struct BadDefaultRefAggregate {
    DefaultRefUnion u{.a = 1};
    const float& r = u.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
};
float bad_default_ref_aggregate_inactive_member() {
    BadDefaultRefAggregate h{};
    return 0;
}

static DefaultRefUnion namespace_ref_union{.a = 1};
const float& bad_namespace_ref_binding = (namespace_ref_union.a = 1, namespace_ref_union.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
const int& ok_namespace_ref_binding = (namespace_ref_union.a = 1, namespace_ref_union.a);
float read_bad_namespace_ref_binding() { return bad_namespace_ref_binding; }
int read_ok_namespace_ref_binding() { return ok_namespace_ref_binding; }

union TempUnion { int a; float b; };
constexpr int initialized_temporary_read() { return TempUnion{.a = 42}.a; }
static_assert(initialized_temporary_read() == 42);

int inactive_initialized_temporary_read() {
    return TempUnion{.a = 42}.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

struct A { int x; };
union V { A a; A other; };
int comma_destroyed_alternative_is_dead() {
    V v{.a = {1}};
    ((void)0, v.a).~A();
    return v.a.x;  // expected-warning {{[type] read from uninitialized union member 'a'}}
}
int conditional_destroy_may_end_lifetime(bool cond) {
    V left{.a = {1}};
    V right{.a = {2}};
    (cond ? left.a : right.a).~A();
    return left.a.x;  // expected-warning {{[type] unproven active union member 'a' on read}}
}
int nested_conditional_destroy_may_end_lifetime(bool c, bool d) {
    V left{.a = {1}};
    V middle{.a = {2}};
    V right{.a = {3}};
    (c ? left.a : (d ? middle.a : right.a)).~A();
    return middle.a.x;  // expected-warning {{[type] unproven active union member 'a' on read}}
}
int nested_conditional_destroy_control(bool c, bool d) {
    V left{.a = {1}};
    V middle{.a = {2}};
    V right{.a = {3}};
    (c ? left.a : (d ? middle.a : right.a)).~A();
    return 0;
}

struct MemberWrappedDestroyB { int x; };
union MemberWrappedDestroyU { A a; MemberWrappedDestroyB b; };
int member_wrapped_conditional_destroy_may_end_lifetime(bool cond) {
    MemberWrappedDestroyU left{.a = {1}};
    MemberWrappedDestroyU right{.a = {2}};
    (cond ? left : right).a.~A();
    return left.a.x;  // expected-warning {{[type] unproven active union member 'a' on read}}
}
int comma_wrapped_conditional_destroy_may_end_lifetime(bool cond) {
    MemberWrappedDestroyU left{.a = {1}};
    MemberWrappedDestroyU right{.a = {2}};
    ((void)0, (cond ? left : right)).a.~A();
    return left.a.x;  // expected-warning {{[type] unproven active union member 'a' on read}}
}
int member_wrapped_conditional_destroy_read_control(bool cond) {
    MemberWrappedDestroyU left{.a = {1}};
    MemberWrappedDestroyU right{.a = {2}};
    return (cond ? left : right).a.x;
}
int conditional_arrow_member_destroy(bool cond) {
    MemberWrappedDestroyU left{.a = {1}};
    MemberWrappedDestroyU right{.a = {2}};
    MemberWrappedDestroyU* p = &left;
    MemberWrappedDestroyU* q = &right;
    q->a.x = 4;
    p->a.x = 3;
    int before = p->a.x;
    (cond ? p->a : q->a).~A();  // expected-warning {{[type] unproven active union member 'a' on destroy}}
    return before + p->a.x;  // expected-warning {{[type] unproven active union member 'a' on read}}
}
int conditional_pointer_arrow_member_destroy(bool cond) {
    MemberWrappedDestroyU left{.a = {1}};
    MemberWrappedDestroyU right{.a = {2}};
    MemberWrappedDestroyU* p = &left;
    MemberWrappedDestroyU* q = &right;
    q->a.x = 4;
    p->a.x = 3;
    int before = p->a.x;
    (cond ? p : q)->a.~A();  // expected-warning {{[type] unproven active union member 'a' on destroy}}
    return before + p->a.x;  // expected-warning {{[type] unproven active union member 'a' on read}}
}
struct MemberWrappedInner { int value; ~MemberWrappedInner() {} };
struct MemberWrappedOuter { MemberWrappedInner inner; int sibling; };
union MemberWrappedSubobjectU { MemberWrappedOuter a; int b; ~MemberWrappedSubobjectU() {} };
int member_wrapped_conditional_subobject_destroy_preserves_sibling(bool cond) {
    MemberWrappedSubobjectU left{.a = {.inner = {1}, .sibling = 2}};
    MemberWrappedSubobjectU right{.a = {.inner = {3}, .sibling = 4}};
    (cond ? left : right).a.inner.~MemberWrappedInner();
    return left.a.sibling;
}

struct MemberWrappedInnerWithUnion { V nested; ~MemberWrappedInnerWithUnion() {} };
struct MemberWrappedOuterWithUnion { MemberWrappedInnerWithUnion inner; int sibling; };
union MemberWrappedNestedU {
    MemberWrappedOuterWithUnion a;
    int b;
    ~MemberWrappedNestedU() {}
};
int member_wrapped_conditional_subobject_destroy_invalidates_nested_union(bool cond) {
    MemberWrappedNestedU left{.a = {.inner = {.nested = {.a = {1}}}, .sibling = 2}};
    MemberWrappedNestedU right{.a = {.inner = {.nested = {.a = {3}}}, .sibling = 4}};
    (cond ? left : right).a.inner.~MemberWrappedInnerWithUnion();
    return left.a.inner.nested.a.x;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

union WholeU { int a; float b; };
int conditional_destroy_whole_union(bool cond) {
    WholeU left{.a = 1};
    WholeU right{.a = 2};
    (cond ? left : right).~WholeU();
    return left.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}
int nested_conditional_destroy_whole_union(bool c, bool d) {
    WholeU left{.a = 1};
    WholeU middle{.a = 2};
    WholeU right{.a = 3};
    (c ? left : (d ? middle : right)).~WholeU();
    return middle.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

struct TrivialWholeA { int x; };
struct TrivialWholeB { int x; };
union TrivialWholeV { TrivialWholeA a; TrivialWholeB b; };
static TrivialWholeV trivial_whole_global{.a = {1}};
int trivial_whole_destructor_ends_global_lifetime() {
    trivial_whole_global.a.x = 1;
    trivial_whole_global.~TrivialWholeV();
    return trivial_whole_global.a.x;  // expected-warning {{[type] read from uninitialized union member 'a'}}
}
int trivial_whole_destructor_preserves_local_control() {
    TrivialWholeV local{.a = {1}};
    local.~TrivialWholeV();
    return local.a.x;  // expected-warning {{[type] read from uninitialized union member 'a'}}
}

union NamespacePrefixU { int a; float b; };
union StaticLocalReferenceU { int a; float b; };
StaticLocalReferenceU static_local_reference_global;
int static_local_reference_ok() {
    static_local_reference_global.a = 1;
    static const int& ref = static_local_reference_global.a;
    return ref;
}
float static_local_reference_bad() {
    static_local_reference_global.a = 1;
    static const float& ref = static_local_reference_global.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return ref;
}
float static_local_reference_bad_after_cfg_side_effect() {
    static const float& ref = (static_local_reference_global.a = 1,
                               static_local_reference_global.b);  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
    return ref;
}
struct NamespacePrefixH { NamespacePrefixU u; int n; };
constexpr NamespacePrefixH namespace_prefix_ok{{.a = 42}, namespace_prefix_ok.u.a};
static_assert(namespace_prefix_ok.n == 42);
struct EmptyAggregateBase {};
struct AggregateWithBase : EmptyAggregateBase { NamespacePrefixU u; int n; };
constexpr AggregateWithBase namespace_base_prefix_ok{{}, {.a = 42}, namespace_base_prefix_ok.u.a};
static_assert(namespace_base_prefix_ok.n == 42);
int local_base_prefix_ok() {
    AggregateWithBase h{{}, {.a = 42}, h.u.a};
    return h.n;
}
struct AggregateBaseWithUnion { NamespacePrefixU u; };
struct AggregateWithPopulatedBase : AggregateBaseWithUnion { int n; };
constexpr AggregateWithPopulatedBase namespace_populated_base_prefix_ok{
    {{.a = 42}}, namespace_populated_base_prefix_ok.u.a};
static_assert(namespace_populated_base_prefix_ok.n == 42);
int local_populated_base_prefix_ok() {
    AggregateWithPopulatedBase h{{{.a = 42}}, h.u.a};
    return h.n;
}
struct NamespacePrefixFloatH { NamespacePrefixU u; float n; };
const NamespacePrefixFloatH namespace_prefix_bad{{.a = 42}, namespace_prefix_bad.u.b};  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}

struct NamespaceDefaultPrefixH { NamespacePrefixU u{.a = 42}; int n; };
constexpr NamespaceDefaultPrefixH namespace_default_prefix_ok{.n = namespace_default_prefix_ok.u.a};
static_assert(namespace_default_prefix_ok.n == 42);
struct NamespaceDefaultSiblingPrefixH { NamespacePrefixU u{.a = 42}; NamespacePrefixU v = u; int n; };
constexpr NamespaceDefaultSiblingPrefixH namespace_default_sibling_prefix_ok{
    .n = namespace_default_sibling_prefix_ok.v.a};
static_assert(namespace_default_sibling_prefix_ok.n == 42);
struct NamespaceDefaultPrefixFloatH { NamespacePrefixU u{.a = 42}; float n; };
const NamespaceDefaultPrefixFloatH namespace_default_prefix_bad{
    .n = namespace_default_prefix_bad.u.b};  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}

struct NestedBox { V inner; };
int conditional_destroy_record_with_union(bool cond) {
    NestedBox left{.inner = {.a = {1}}};
    NestedBox right{.inner = {.a = {2}}};
    (cond ? left : right).~NestedBox();
    return left.inner.a.x;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

struct NontrivialA { int x; ~NontrivialA() {} };
union GlobalV { NontrivialA a; NontrivialA other; ~GlobalV() {} };
static GlobalV global_a{.a = {1}};
static GlobalV global_b{.a = {2}};
int conditional_nontrivial_global_destroy(bool cond) {
    (cond ? global_a.a : global_b.a).~NontrivialA();  // expected-warning 2 {{[type] unproven active union member 'a' on destroy}}
    return global_a.a.x;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

// Generic calls must not erase an ended global union lifetime; a later write
// starts the member lifetime again and should remain readable.
struct CallAfterDestroyA { int x; };
struct CallAfterDestroyB { int x; };
union CallAfterDestroyU { CallAfterDestroyA a; CallAfterDestroyB b; };
static CallAfterDestroyU call_after_destroy_union;
void call_after_destroy_ping() {}
int bad_global_cis_read_after_destroy_and_call() {
    call_after_destroy_union.a.x = 1;
    call_after_destroy_union.~CallAfterDestroyU();
    call_after_destroy_ping();
    return call_after_destroy_union.a.x;  // expected-warning {{[type] unproven active union member 'a' on read}}
}
int ok_global_cis_reactivated_after_destroy_and_call() {
    call_after_destroy_union.a.x = 1;
    call_after_destroy_union.~CallAfterDestroyU();
    call_after_destroy_ping();
    ::new (&call_after_destroy_union) CallAfterDestroyU{.a = {2}};
    return call_after_destroy_union.a.x;
}

// Codex P2 regression 22: end the replaced member lifetime before its initializer.
float bad_placement_new_initializer_reads_replaced_member() {
    PNewPair u{.a = {1}};
    new (&u.b) PNewFloat{static_cast<float>(u.a.v)};  // expected-warning {{[type] read from uninitialized union member 'a'}}
    return u.b.v;
}

float ok_placement_new_initializer_activates_new_member() {
    PNewPair u{.a = {1}};
    new (&u.b) PNewFloat{2.0f};
    return u.b.v;
}

float ok_placement_new_argument_reads_before_reuse() {
    PNewPair u{.a = {1}};
    new (&(static_cast<void>(u.a.v), u.b)) PNewFloat{2.0f};
    return u.b.v;
}

float bad_placement_new_initializer_cis_after_reuse() {
    CisUnion u{.a = {1, 2}};
    new (&u.b) CisMsgB{u.a.kind, 2.0f};  // expected-warning {{[type] read from uninitialized union member 'a'}}
    return u.b.b_val;
}

float ok_placement_new_initializer_keeps_unrelated_write() {
    PNewPair u{.a = {1}};
    PNewPair other{.b = {2.0f}};
    PNewPair* p = &u;
    new (&p->b) PNewFloat{(other.b.v = 3.0f)};
    return other.b.v;
}

struct PNewPlacementInnerFields {
    int x;
    int y;
};
union PNewPlacementFieldsU {
    PNewPlacementInnerFields a;
    float b;
};

int ok_placement_new_subfield_keeps_sibling_lifetime() {
    PNewPlacementFieldsU u{.a = {1, 2}};
    new (&u.a.x) int(u.a.y);
    return u.a.y;
}

PNewPlacementFieldsU placement_global_fields;
int ok_placement_new_global_subfield_keeps_sibling_lifetime() {
    placement_global_fields.a.y = 1;
    int before = placement_global_fields.a.y;
    new (&placement_global_fields.a.x) int(placement_global_fields.a.y);
    return before + placement_global_fields.a.y;
}

struct EmptyBase {};
struct DataDerived : EmptyBase { int n; };
EmptyBase* interconvertible_empty_base(DataDerived* p) {
    return static_cast<EmptyBase*>(static_cast<void*>(p));
}
int reject_conditional_pointer_destructor_targets(bool c) {
    union {
        struct A { int x; } a;
        struct B { int x; } b;
    } u{.a = {1}}, v{.a = {2}};
    (c ? &u : &v)->a.~A();
    return u.a.x;  // expected-warning {{unproven active union member 'a' on read}}
}

int reject_dereferenced_conditional_pointer_destructor_targets(bool c) {
    union {
        struct A { int x; } a;
        struct B { int x; } b;
    } u{.a = {1}}, v{.a = {2}};
    (*(c ? &u : &v)).a.~A();
    return u.a.x;  // expected-warning {{unproven active union member 'a' on read}}
}

int ok_conditional_pointer_member_access(bool c) {
    union {
        struct A { int x; } a;
        struct B { int x; } b;
    } u{.a = {1}}, v{.a = {2}};
    return (c ? &u : &v)->a.x;
}

int ok_dereferenced_conditional_pointer_member_access(bool c) {
    union {
        struct A { int x; } a;
        struct B { int x; } b;
    } u{.a = {1}}, v{.a = {2}};
    return (*(c ? &u : &v)).a.x;
}
union ConditionalThisUnion {
    struct A { int x; } a;
    struct B { int x; } b;

    int reject_dereferenced_this_target(bool c, ConditionalThisUnion& other) {
        (c ? *this : other).a.~A();  // expected-warning 2 {{[type] unproven active union member 'a' on destroy}}
        return a.x;  // expected-warning {{unproven active union member 'a' on read}}
    }

    int reject_arrow_this_target(bool c, ConditionalThisUnion& other) {
        (c ? this : &other)->a.~A();  // expected-warning 2 {{[type] unproven active union member 'a' on destroy}}
        return a.x;  // expected-warning {{unproven active union member 'a' on read}}
    }
};

struct ArrowDtorA { int x; };
struct ArrowDtorB { int x; };
union ArrowDtorUnion {
    ArrowDtorA a;
    ArrowDtorB b;
    int reject_arrow_whole_destructor() {
        this->~ArrowDtorUnion();
        return a.x;  // expected-warning {{read from uninitialized union member 'a'}}
    }
};

int reject_pointer_whole_destructor(ArrowDtorUnion* p) {
    p->a.x = 1;
    p->~ArrowDtorUnion();
    return p->a.x;  // expected-warning {{read from uninitialized union member 'a'}}
}

int reject_address_whole_destructor(ArrowDtorUnion& u) {
    u.a.x = 1;
    (&u)->~ArrowDtorUnion();
    return u.a.x;  // expected-warning {{unproven active union member 'a' on read}}
}

int reject_dereferenced_address_alternative_destructor() {
    union {
        struct A { int x; } a;
        struct B { int x; } b;
    } u{.a = {1}};
    (*(&u.a)).~A();
    return u.a.x;  // expected-warning {{unproven active union member 'a' on read}}
}

int ok_dereferenced_address_alternative_access() {
    union {
        struct A { int x; } a;
        struct B { int x; } b;
    } u{.a = {1}};
    return (*(&u.a)).x;
}

int reject_repeated_dereferenced_address_whole_destructor() {
    ArrowDtorUnion u{.a = {1}};
    (*(&(*(&u)))).~ArrowDtorUnion();
    return u.a.x;  // expected-warning {{unproven active union member 'a' on read}}
}

int reject_conditional_pointer_whole_destructor(bool c, ArrowDtorUnion* p,
                                                 ArrowDtorUnion* q) {
    p->a.x = 1;
    q->a.x = 2;
    (c ? p : q)->~ArrowDtorUnion();
    return p->a.x;  // expected-warning {{unproven active union member 'a' on read}}
}

int ok_pointer_whole_destructor_control(ArrowDtorUnion* p) {
    p->a.x = 1;
    return p->a.x;
}

int reject_comma_whole_destructor() {
    ArrowDtorUnion u{.a = {1}};
    ((void)0, u).~ArrowDtorUnion();
    return u.a.x;  // expected-warning {{read from uninitialized union member 'a'}}
}

int reject_comma_pointer_whole_destructor(ArrowDtorUnion* p) {
    p->a.x = 1;
    ((void)0, p)->~ArrowDtorUnion();
    return p->a.x;  // expected-warning {{read from uninitialized union member 'a'}}
}

int reject_comma_address_whole_destructor(ArrowDtorUnion& u) {
    u.a.x = 1;
    ((void)0, &u)->~ArrowDtorUnion();
    return u.a.x;  // expected-warning {{read from uninitialized union member 'a'}}
}

int reject_identity_cast_whole_destructor() {
    ArrowDtorUnion u{.a = {1}};
    static_cast<ArrowDtorUnion&>(u).~ArrowDtorUnion();
    return u.a.x;  // expected-warning {{read from uninitialized union member 'a'}}
}

int reject_comma_identity_cast_whole_destructor() {
    ArrowDtorUnion u{.a = {1}};
    static_cast<ArrowDtorUnion&>((void)0, u).~ArrowDtorUnion();
    return u.a.x;  // expected-warning {{read from uninitialized union member 'a'}}
}

int reject_deep_comma_identity_cast_whole_destructor() {
    ArrowDtorUnion u{.a = {1}};
    static_cast<ArrowDtorUnion&>(
        (void)0, ((void)0, ((void)0, ((void)0, ((void)0,
        ((void)0, ((void)0, ((void)0, ((void)0, u)))))))))
        .~ArrowDtorUnion();
    return u.a.x;  // expected-warning {{read from uninitialized union member 'a'}}
}

int ok_identity_cast_whole_destructor_receiver_control(ArrowDtorUnion& u) {
    return static_cast<ArrowDtorUnion&>(u).a.x;
}

int reject_std_move_whole_destructor() {
    ArrowDtorUnion u{.a = {1}};
    std::move(u).~ArrowDtorUnion();
    return u.a.x;  // expected-warning {{read from uninitialized union member 'a'}}
}

int ok_std_move_whole_destructor_receiver_control(ArrowDtorUnion& u) {
    return std::move(u).a.x;
}

int reject_std_move_conditional_whole_destructor(bool c) {
    ArrowDtorUnion left{.a = {1}};
    ArrowDtorUnion right{.a = {2}};
    std::move(c ? left : right).~ArrowDtorUnion();
    return left.a.x;  // expected-warning {{unproven active union member 'a' on read}}
}

int ok_comma_whole_destructor_control() {
    ArrowDtorUnion u{.a = {1}};
    return ((void)0, u.a.x);
}

struct ConstructorCisA { int x; };
struct ConstructorCisB { int x; };
union ConstructorCisU {
    ConstructorCisA a;
    ConstructorCisB b;
    ConstructorCisU() : a{42} {}
};

int ok_constructor_established_common_sequence() {
    ConstructorCisU u;
    return u.b.x;
}

union ConstructorUninitializedU {
    struct A { int x; } a;
    struct B { float x; } b;
    ConstructorUninitializedU() {}
};

int reject_constructor_without_established_member() {
    ConstructorUninitializedU u;
    return u.a.x;  // expected-warning {{read from uninitialized union member 'a'}}
}

union ConstructorOpaqueCisU {
    struct A { int x; } a;
    struct B { int x; } b;
    ConstructorOpaqueCisU() { (void)0; }
};

int reject_opaque_constructor_common_sequence() {
    ConstructorOpaqueCisU u;
    return u.a.x;  // expected-warning {{unproven active union member 'a' on read}}
}

union ConstructorArgumentCisU {
    struct A { int x; } a;
    struct B { int x; } b;
    ConstructorArgumentCisU(int = 0) {}
};

int reject_argument_constructor_common_sequence() {
    ConstructorArgumentCisU u;
    return u.a.x;  // expected-warning {{read from uninitialized union member 'a'}}
}

union ConstructorArgumentInitializedCisU {
    struct A { int x; } a;
    struct B { int x; } b;
    ConstructorArgumentInitializedCisU(int) : a{42} {}
};

int ok_argument_constructor_established_common_sequence() {
    ConstructorArgumentInitializedCisU u(1);
    return u.b.x;
}

struct NestedConstructorUninitializedHolder {
    ConstructorUninitializedU u;
};

int reject_nested_default_constructor_without_active_member() {
    NestedConstructorUninitializedHolder h;
    return h.u.a.x;  // expected-warning {{read from uninitialized union member 'a'}}
}

struct NestedConstructorInitializedHolder {
    ConstructorCisU u;
};

int ok_nested_default_constructor_established_common_sequence() {
    NestedConstructorInitializedHolder h;
    return h.u.b.x;
}

struct NestedConstructorOpaqueHolder {
    ConstructorOpaqueCisU u;
};

int reject_nested_opaque_constructor_common_sequence() {
    NestedConstructorOpaqueHolder h;
    return h.u.a.x;  // expected-warning {{unproven active union member 'a' on read}}
}

struct EnclosingCtorA { int x; };
struct EnclosingCtorB { int x; };
union EnclosingCtorU {
    EnclosingCtorA a;
    EnclosingCtorB b;
};
struct EnclosingCtorEndedLifetime {
    EnclosingCtorU u;
    EnclosingCtorEndedLifetime() : u{.a = {42}} { u.a.~EnclosingCtorA(); }
};

int reject_enclosing_constructor_ended_union_lifetime() {
    EnclosingCtorEndedLifetime h;
    return h.u.a.x;  // expected-warning {{unproven active union member 'a' on read}}
}

struct EnclosingCtorEstablished {
    EnclosingCtorU u;
    EnclosingCtorEstablished() : u{.a = {42}} {}
};

int ok_enclosing_constructor_established_common_sequence() {
    EnclosingCtorEstablished h;
    return h.u.b.x;
}

union RecordCtorCopyU { int a; float b; };
struct RecordCtorCopyHolder {
    RecordCtorCopyU u;
    RecordCtorCopyU v;
    constexpr RecordCtorCopyHolder() : u{.a = 42}, v(u) {}
};

constexpr int ok_record_constructor_copy_sibling_union() {
    RecordCtorCopyHolder h;
    return h.v.a;
}
static_assert(ok_record_constructor_copy_sibling_union() == 42);

int reject_record_constructor_copy_sibling_inactive() {
    RecordCtorCopyHolder h;
    return h.v.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

union EnclosingCtorWriteU { int a; float b; };
struct EnclosingCtorLaterInitializerWrite {
    EnclosingCtorWriteU u;
    int n;
    EnclosingCtorLaterInitializerWrite() : u{.a = 1}, n((u.b = 2.0f, 0)) {}
};

int reject_enclosing_constructor_later_initializer_write() {
    EnclosingCtorLaterInitializerWrite h;
    return h.u.a;  // expected-warning {{unproven active union member 'a' on read}}
}

union ConstructorAnonymousMemberU {
    union {
        int a;
        float b;
    };
    double c;
    constexpr ConstructorAnonymousMemberU() : a(42) {}
};

constexpr int ok_constructor_indirect_anonymous_member() {
    ConstructorAnonymousMemberU u;
    return u.a;
}
static_assert(ok_constructor_indirect_anonymous_member() == 42);

struct EnclosingRecordAnonymousMemberH {
    union {
        int a;
        float b;
    };
    constexpr EnclosingRecordAnonymousMemberH() : a(42) {}
};

constexpr int ok_enclosing_record_indirect_anonymous_member() {
    EnclosingRecordAnonymousMemberH h;
    return h.a;
}
static_assert(ok_enclosing_record_indirect_anonymous_member() == 42);

int reject_enclosing_record_indirect_inactive_anonymous_member() {
    EnclosingRecordAnonymousMemberH h;
    return h.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

union ConstructorMultipleAnonymousMemberU {
    struct {
        union {
            int a;
            float b;
        };
        union {
            int c;
            float d;
        };
    };
    long other;
    constexpr ConstructorMultipleAnonymousMemberU() : a(1), c(2) {}
};

constexpr int ok_constructor_multiple_indirect_anonymous_members() {
    ConstructorMultipleAnonymousMemberU u;
    return u.a + u.c;
}
static_assert(ok_constructor_multiple_indirect_anonymous_members() == 3);

union ConstructorAnonymousUninitializedU {
    union {
        int a;
        float b;
    };
    double c;
    ConstructorAnonymousUninitializedU(int = 0) {}
};

int reject_constructor_indirect_anonymous_member() {
    ConstructorAnonymousUninitializedU u;
    return u.a;  // expected-warning {{read from uninitialized union member}}
}

union NonTrivialDtorInitU {
    int a;
    float b;
    constexpr ~NonTrivialDtorInitU() {}
};

constexpr int ok_nontrivial_dtor_union_temporary_active_member() {
    return NonTrivialDtorInitU{.a = 42}.a;
}
static_assert(ok_nontrivial_dtor_union_temporary_active_member() == 42);

float bad_nontrivial_dtor_union_temporary_inactive_member() {
    return NonTrivialDtorInitU{.a = 42}.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

union ScalarDmiU { int a; float b; };
struct ScalarDmiH {
    ScalarDmiU u{.a = 1};
    int n = (u.b = 2.0f, 0);
};

float ok_scalar_default_member_initializer_switches_union() {
    ScalarDmiH h;
    return h.u.b;
}

int bad_scalar_default_member_initializer_switches_union() {
    ScalarDmiH h;
    return h.u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

struct RecordDmiS {
    constexpr explicit RecordDmiS(float) {}
};
struct RecordDmiH {
    ScalarDmiU u{.a = 1};
    RecordDmiS s{(u.b = 2.0f)};
};

int bad_record_default_member_initializer_switches_union() {
    RecordDmiH h;
    return h.u.a;  // expected-warning {{[type] union type confusion: reading inactive member 'a' (active member is 'b')}}
}

float ok_record_default_member_initializer_switches_union() {
    RecordDmiH h;
    return h.u.b;
}

struct MutatingRecordDmiS {
    MutatingRecordDmiS(ScalarDmiU& u) { u.b = 2.0f; }
};
struct MutatingRecordDmiH {
    ScalarDmiU u{.a = 1};
    MutatingRecordDmiS s{u};
};

int bad_record_constructor_default_member_initializer() {
    MutatingRecordDmiH h;
    return h.u.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

struct ConditionalScalarDmiH {
    ScalarDmiU u{.a = 1};
    bool choose_b = false;
    int n = choose_b ? (u.b = 2.0f, 0) : 0;
};

float bad_conditional_scalar_default_member_initializer() {
    ConditionalScalarDmiH h;
    return h.u.b;  // expected-warning {{[type] unproven active union member 'b' on read}}
}

struct SideEffectingLhsScalarDmiH {
    ScalarDmiU u{.a = 1};
    ScalarDmiU other{.a = 1};
    int n = (((other.b = 2.0f), u.b) = 3.0f, 0);
};

int bad_side_effecting_lhs_scalar_default_member_initializer() {
    SideEffectingLhsScalarDmiH h;
    return h.other.a;  // expected-warning {{[type] unproven active union member 'a' on read}}
}

union RecursiveSeedV { int a; float b; };
union RecursiveSeedW { RecursiveSeedV v; double d; };
struct RecursiveSeedX { RecursiveSeedW w; };

constexpr int ok_recursively_seed_zero_initialized_union_alternatives() {
    RecursiveSeedX x = RecursiveSeedX();
    return x.w.v.a;
}
static_assert(ok_recursively_seed_zero_initialized_union_alternatives() == 0);

constexpr int ok_direct_value_initialized_nested_union() {
    RecursiveSeedW w = RecursiveSeedW();
    return w.v.a;
}
static_assert(ok_direct_value_initialized_nested_union() == 0);

float bad_recursively_seed_zero_initialized_union_alternatives() {
    RecursiveSeedX x = RecursiveSeedX();
    return x.w.v.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

float bad_direct_value_initialized_nested_union() {
    RecursiveSeedW w = RecursiveSeedW();
    return w.v.b;  // expected-warning {{[type] union type confusion: reading inactive member 'b' (active member is 'a')}}
}

int bad_direct_default_initialized_nested_union() {
    RecursiveSeedW w;
    return w.v.a;  // expected-warning {{[type] read from uninitialized union member 'v'}}
}

}  // namespace review22_regressions

void global_new_effect() {
    pic_void_rt::g_global_new_effect_union.b = 2.0f;
}
