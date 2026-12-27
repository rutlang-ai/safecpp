#include "safecpp/tagged_union.h"

using safecpp::tagged_union;

namespace std {
enum class byte : unsigned char {};
}

using size_t = __SIZE_TYPE__;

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

void bad_subobject_write_uninit() {
    StructAndBuf u;
    u.s.x = 1;  // expected-warning {{[type] write from uninitialized union member 's'}}
}

char bad_array_member_read_inactive() {
    StructAndBuf u;
    u.s = PayloadS{1, 2};
    return u.buf[0];  // expected-warning {{[type] union type confusion: reading inactive member 'buf' (active member is 's')}}
}

char bad_array_member_uninit() {
    StructAndBuf u;
    u.buf[0] = 'x';  // expected-warning {{[type] write from uninitialized union member 'buf'}}
    return u.buf[0]; // expected-warning {{[type] read from uninitialized union member 'buf'}}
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
    NonStdUnion() noexcept {}
};

int bad_non_std_layout_cis() {
    NonStdUnion u;
    u.a = NonStdA{};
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

Derived* ok_guard_dynamic_cast_cmp(Base* b) {
    if (dynamic_cast<Derived*>(b) != nullptr) {
        return static_cast<Derived*>(b);
    }
    return nullptr;
}

Derived* ok_guard_dynamic_cast_alias(Base* b) {
    if (auto* d = dynamic_cast<Derived*>(b)) {
        (void)d;
        return static_cast<Derived*>(b);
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
