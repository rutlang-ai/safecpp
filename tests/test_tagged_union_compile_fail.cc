#include "safecpp/tagged_union.h"

using safecpp::tagged_union;

enum class Tag { A, B };

struct MoveOnly {
    int v;
    explicit MoveOnly(int x) : v(x) {}
    MoveOnly(const MoveOnly&) = delete;
    MoveOnly(MoveOnly&&) = default;
};

struct Pinned {
    int v;
    explicit Pinned(int x) : v(x) {}
    Pinned(const Pinned&) = delete;
    Pinned(Pinned&&) = delete;
};

struct NotATag {
    int x;
};

void reject_copy_move_only() {
    tagged_union<Tag, int, MoveOnly> a;
    tagged_union<Tag, int, MoveOnly> b(a);  // expected-error {{call to implicitly-deleted copy constructor}}
}

void reject_move_pinned() {
    tagged_union<Tag, int, Pinned> a;
    tagged_union<Tag, int, Pinned> b(static_cast<tagged_union<Tag, int, Pinned>&&>(a));  // expected-error {{call to implicitly-deleted copy constructor}}
}

struct AltA {
    int x;
};
struct AltB {
    int y;
};

struct PartialVisitor {
    int operator()(const AltA& a) const { return a.x; }
};

void reject_non_exhaustive_visit(tagged_union<Tag, AltA, AltB>& u) {
    (void)u.visit(PartialVisitor{});  // expected-error@* 1+ {{no matching function for call}}
}

struct MismatchVisitor {
    int operator()(int x) const { return x; }
    double operator()(double d) const { return d; }
};

void reject_mismatched_visit_return(tagged_union<Tag, int, double>& u) {
    (void)u.visit(MismatchVisitor{});  // expected-error@* {{visitor must return the same type}}
}

void reject_oob_index(tagged_union<Tag, int, double>& u) {
    (void)u.is<2>();  // expected-error@* {{index out of range}}
}

void reject_bad_tag_type() {
    tagged_union<NotATag, int> u;  // expected-error@* {{TagEnum must be an enum or non-bool integral type}}
    (void)u;
}

enum class BoolBackedTag : bool { Off, On };
enum class TinySignedTag : signed char { A, B };

void reject_bool_tag_type() {
    tagged_union<bool, int, long, float> u;  // expected-error@* {{TagEnum must be an enum or non-bool integral type}}
    (void)u;
}

void reject_bool_backed_enum_tag_type() {
    tagged_union<BoolBackedTag, int, long, float> u;  // expected-error@* {{TagEnum must be an enum or non-bool integral type}}
    (void)u;
}

template <typename Tag, typename... Ts>
struct repeat8 {
    using type = tagged_union<Tag, Ts..., Ts..., Ts..., Ts..., Ts..., Ts..., Ts..., Ts...>;
};

template <typename Tag, typename... Ts>
struct repeat129 {
    using type = tagged_union<
        Tag,
        int,
        Ts..., Ts..., Ts..., Ts..., Ts..., Ts..., Ts..., Ts...,
        Ts..., Ts..., Ts..., Ts..., Ts..., Ts..., Ts..., Ts...>;
};

void reject_overflowing_signed_char_tag() {
    repeat129<signed char, char, char, char, char, char, char, char, char>::type u;  // expected-error@* {{TagEnum cannot represent every alternative index distinctly}}
    (void)u;
}

void reject_overflowing_tiny_enum_tag() {
    repeat129<TinySignedTag, char, char, char, char, char, char, char, char>::type u;  // expected-error@* {{TagEnum cannot represent every alternative index distinctly}}
    (void)u;
}

enum UnfixedTag { UnfixedA, UnfixedB };

void reject_unfixed_unscoped_enum_tag() {
    tagged_union<UnfixedTag, int, long, float> u;  // expected-error@* {{enum TagEnum must have a fixed underlying type}}
    (void)u;
}

void reject_const_unfixed_unscoped_enum_tag() {
    tagged_union<const UnfixedTag, int, long, float> u;  // expected-error@* {{enum TagEnum must have a fixed underlying type}}
    (void)u;
}

void reject_void_alternative() {
    tagged_union<Tag, void> u;  // expected-error@* {{alternatives cannot be void or reference types}}
    (void)u;
}

void reject_discarded_results(tagged_union<Tag, int, double>& u) {
    u.has_value();  // expected-error {{ignoring return value}}
    u.is<0>();      // expected-error {{ignoring return value}}
    u.try_get<0>(); // expected-error {{ignoring return value}}
    Tag t = Tag::A;
    u.try_tag(&t);  // expected-error {{ignoring return value}}
}
