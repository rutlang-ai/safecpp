#include <stdio.h>

#include "safecpp/tagged_union.h"

namespace {

int failures = 0;

#define EXPECT(cond)                                                        \
    do {                                                                    \
        if (!(cond)) {                                                      \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond); \
            ++failures;                                                     \
        }                                                                   \
    } while (0)

struct Lifecycle {
    int id;
    int* live;
    int* dtors;

    Lifecycle(int id_in, int* live_in, int* dtors_in) noexcept
        : id(id_in), live(live_in), dtors(dtors_in) {
        ++(*live);
    }
    Lifecycle(const Lifecycle& o) noexcept : id(o.id), live(o.live), dtors(o.dtors) {
        ++(*live);
    }
    Lifecycle(Lifecycle&& o) noexcept : id(o.id), live(o.live), dtors(o.dtors) {
        o.id = -1;
        ++(*live);
    }
    Lifecycle& operator=(const Lifecycle&) = delete;
    Lifecycle& operator=(Lifecycle&&) = delete;
    ~Lifecycle() noexcept {
        --(*live);
        ++(*dtors);
    }
};

struct MoveOnly {
    int value;
    int* dtors;

    explicit MoveOnly(int v, int* d) noexcept : value(v), dtors(d) {}
    MoveOnly(const MoveOnly&) = delete;
    MoveOnly& operator=(const MoveOnly&) = delete;
    MoveOnly(MoveOnly&& o) noexcept : value(o.value), dtors(o.dtors) { o.value = -99; }
    MoveOnly& operator=(MoveOnly&&) = delete;
    ~MoveOnly() noexcept {
        if (dtors) ++(*dtors);
    }
};

struct Pinned {
    int value;
    int* dtors;

    explicit Pinned(int v, int* d) noexcept : value(v), dtors(d) {}
    Pinned(const Pinned&) = delete;
    Pinned& operator=(const Pinned&) = delete;
    Pinned(Pinned&&) = delete;
    Pinned& operator=(Pinned&&) = delete;
    ~Pinned() noexcept {
        if (dtors) ++(*dtors);
    }
};

struct CopyOnly {
    int value;
    int* copies;
    int* dtors;

    explicit CopyOnly(int v, int* c, int* d) noexcept : value(v), copies(c), dtors(d) {}
    CopyOnly(const CopyOnly& o) noexcept : value(o.value), copies(o.copies), dtors(o.dtors) {
        if (copies) ++(*copies);
    }
    CopyOnly& operator=(const CopyOnly&) = delete;
    CopyOnly(CopyOnly&&) = delete;
    CopyOnly& operator=(CopyOnly&&) = delete;
    ~CopyOnly() noexcept {
        if (dtors) ++(*dtors);
    }
};

struct ThrowingCopyOnly {
    int v = 0;
    ThrowingCopyOnly() noexcept = default;
    ThrowingCopyOnly(const ThrowingCopyOnly& o) noexcept(false) : v(o.v) {}
    ThrowingCopyOnly(ThrowingCopyOnly&&) = delete;
};

struct alignas(64) OverAligned {
    unsigned long long words[8];
    explicit OverAligned(unsigned long long seed) noexcept {
        for (int i = 0; i < 8; ++i) words[i] = seed + static_cast<unsigned long long>(i);
    }
};

struct OverloadedAddrOf {
    int x;
    explicit OverloadedAddrOf(int v) noexcept : x(v) {}
    OverloadedAddrOf* operator&() = delete;
    const OverloadedAddrOf* operator&() const = delete;
};

enum class ValueTag : unsigned char { Int = 0, Life = 1, Aligned = 2 };
enum class MoveTag : unsigned char { EmptyVal = 0, Only = 1 };
enum class DupTag { First = 0, Second = 1 };

struct SumVisitor {
    int operator()(int v) const noexcept { return v; }
    int operator()(const Lifecycle& l) const noexcept { return l.id; }
    int operator()(const OverAligned& a) const noexcept { return static_cast<int>(a.words[0]); }
};

struct VoidVisitor {
    int* out;
    void operator()(int& v) const noexcept {
        v += 10;
        *out = v;
    }
    void operator()(Lifecycle& l) const noexcept {
        l.id += 10;
        *out = l.id;
    }
    void operator()(OverAligned& a) const noexcept {
        a.words[0] += 10;
        *out = static_cast<int>(a.words[0]);
    }
};

static_assert(!__is_constructible(safecpp::tagged_union<MoveTag, int, MoveOnly>,
                                  const safecpp::tagged_union<MoveTag, int, MoveOnly>&),
              "move-only tagged_union must not be copy-constructible");
static_assert(__is_constructible(safecpp::tagged_union<MoveTag, int, MoveOnly>,
                                 safecpp::tagged_union<MoveTag, int, MoveOnly>&&),
              "move-only tagged_union must be move-constructible");
static_assert(!__is_constructible(safecpp::tagged_union<MoveTag, int, Pinned>,
                                  const safecpp::tagged_union<MoveTag, int, Pinned>&),
              "pinned tagged_union must not be copy-constructible");
static_assert(!__is_constructible(safecpp::tagged_union<MoveTag, int, Pinned>,
                                  safecpp::tagged_union<MoveTag, int, Pinned>&&),
              "pinned tagged_union must not be move-constructible");
static_assert(__is_constructible(safecpp::tagged_union<MoveTag, int, CopyOnly>,
                                 const safecpp::tagged_union<MoveTag, int, CopyOnly>&),
              "copy-only tagged_union must be copy-constructible");
static_assert(__is_constructible(safecpp::tagged_union<MoveTag, int, CopyOnly>,
                                 safecpp::tagged_union<MoveTag, int, CopyOnly>&&),
              "copy-only tagged_union must be move-constructible via copy-and-reset");
static_assert(!__is_constructible(safecpp::tagged_union<MoveTag, MoveOnly, CopyOnly>,
                                  const safecpp::tagged_union<MoveTag, MoveOnly, CopyOnly>&),
              "move-only + copy-only tagged_union must not be copy-constructible");
static_assert(__is_constructible(safecpp::tagged_union<MoveTag, MoveOnly, CopyOnly>,
                                 safecpp::tagged_union<MoveTag, MoveOnly, CopyOnly>&&),
              "move-only + copy-only tagged_union must be move-constructible");
static_assert(
    !noexcept(safecpp::tagged_union<MoveTag, int, ThrowingCopyOnly>(
        safecpp::tagged_union_detail::declval_impl<
            safecpp::tagged_union<MoveTag, int, ThrowingCopyOnly>&&>())),
    "move of throwing copy-only tagged_union must not be noexcept");

struct ThrowingCopyMove {
    int v = 0;
    ThrowingCopyMove() noexcept = default;
    ThrowingCopyMove(const ThrowingCopyMove& o) noexcept(false) : v(o.v) {}
    ThrowingCopyMove(ThrowingCopyMove&& o) noexcept(false) : v(o.v) {}
};

using NothrowUnion = safecpp::tagged_union<DupTag, int, Lifecycle>;
using ThrowingTailUnion = safecpp::tagged_union<DupTag, int, ThrowingCopyMove>;
static_assert(noexcept(NothrowUnion(safecpp::tagged_union_detail::declval_impl<const NothrowUnion&>())),
              "all-noexcept tagged_union copy ctor must be noexcept");
static_assert(noexcept(NothrowUnion(safecpp::tagged_union_detail::declval_impl<NothrowUnion&&>())),
              "all-noexcept tagged_union move ctor must be noexcept");
static_assert(
    !noexcept(ThrowingTailUnion(safecpp::tagged_union_detail::declval_impl<const ThrowingTailUnion&>())),
    "tagged_union copy ctor must not be noexcept when tail alternative may throw");
static_assert(
    !noexcept(ThrowingTailUnion(safecpp::tagged_union_detail::declval_impl<ThrowingTailUnion&&>())),
    "tagged_union move ctor must not be noexcept when tail alternative may throw");
static_assert(
    !noexcept(safecpp::tagged_union_detail::lifecycle_ops<0, int, ThrowingCopyMove>::copy_construct(
        0, nullptr, nullptr)),
    "lifecycle_ops::copy_construct must include tail alternatives in noexcept");
static_assert(
    !noexcept(safecpp::tagged_union_detail::lifecycle_ops<0, int, ThrowingCopyMove>::move_construct(
        0, nullptr, nullptr)),
    "lifecycle_ops::move_construct must include tail alternatives in noexcept");

}  // namespace

int main() {
    using safecpp::tagged_union;

    // 1. Default empty state + try_tag / is / try_get
    {
        using U = tagged_union<ValueTag, int, Lifecycle, OverAligned>;
        U u;
        EXPECT(!u.has_value());
        EXPECT(u.index() == U::npos);
        EXPECT(!u.is<0>() && !u.is<1>() && !u.is<2>());
        EXPECT(u.try_get<0>() == nullptr);
        EXPECT(u.try_get<1>() == nullptr);
        EXPECT(u.try_get<2>() == nullptr);
        ValueTag t = ValueTag::Life;
        EXPECT(!u.try_tag(&t));
        EXPECT(!u.try_tag(nullptr));
        EXPECT(t == ValueTag::Life);

        u.reset();  // idempotent on empty
        EXPECT(!u.has_value());
    }

    // 2. Non-trivial emplace, switch, copy, move, self-assign, destruction counts
    {
        int live = 0;
        int dtors = 0;
        {
            using U = tagged_union<ValueTag, int, Lifecycle, OverAligned>;
            U a;
            a.emplace<1>(101, &live, &dtors);
            EXPECT(live == 1 && dtors == 0);
            EXPECT(a.has_value() && a.is<1>());
            ValueTag t = ValueTag::Int;
            EXPECT(a.try_tag(&t) && t == ValueTag::Life);
            EXPECT(a.tag_or_trap() == ValueTag::Life);
            EXPECT(a.get_or_trap<1>().id == 101);
            EXPECT(a.try_get<0>() == nullptr);
            EXPECT(a.visit(SumVisitor{}) == 101);

            const U& ca = a;
            EXPECT(ca.try_get<1>() != nullptr && ca.try_get<1>()->id == 101);
            EXPECT(ca.get_or_trap<1>().id == 101);
            EXPECT(ca.visit(SumVisitor{}) == 101);

            int seen = 0;
            a.visit(VoidVisitor{&seen});
            EXPECT(seen == 111 && a.get_or_trap<1>().id == 111);

            // Copy construct
            U b(a);
            EXPECT(live == 2 && b.is<1>() && b.get_or_trap<1>().id == 111);

            // Self copy assign (must not destroy or corrupt)
            U& b_alias = b;
            b = b_alias;
            EXPECT(live == 2 && b.is<1>() && b.get_or_trap<1>().id == 111);

            // Copy assign from empty destroys target
            U empty;
            b = empty;
            EXPECT(!b.has_value() && live == 1);

            // Copy assign into empty
            b = a;
            EXPECT(b.is<1>() && live == 2);

            // Move construct leaves source empty and destroys moved-from element
            U c(static_cast<U&&>(b));
            EXPECT(!b.has_value() && c.is<1>() && c.get_or_trap<1>().id == 111);
            EXPECT(live == 2);

            // Self move assign
            U& c_alias = c;
            c = static_cast<U&&>(c_alias);
            EXPECT(c.is<1>() && c.get_or_trap<1>().id == 111 && live == 2);

            // Switching active member destroys previous Lifecycle
            c.emplace<0>(7);
            EXPECT(c.is<0>() && c.get_or_trap<0>() == 7 && live == 1);

            // Over-aligned alternative
            c.emplace<2>(500ULL);
            EXPECT(c.is<2>());
            EXPECT((reinterpret_cast<unsigned long long>(c.try_get<2>()) % 64ULL) == 0ULL);
            EXPECT(c.visit(SumVisitor{}) == 500);

            // Copy assign Lifecycle over OverAligned
            c = a;
            EXPECT(c.is<1>() && c.get_or_trap<1>().id == 111 && live == 2);

            // Move assign over active Lifecycle
            U d;
            d.emplace<1>(202, &live, &dtors);
            EXPECT(live == 3);
            c = static_cast<U&&>(d);
            EXPECT(!d.has_value() && c.is<1>() && c.get_or_trap<1>().id == 202 && live == 2);
        }
        EXPECT(live == 0);
        EXPECT(dtors > 0);
    }

    // 3. Move-only alternative
    {
        int dtors = 0;
        {
            using MU = tagged_union<MoveTag, int, MoveOnly>;
            auto m1 = MU::make<1>(44, &dtors);
            EXPECT(m1.is<1>() && m1.get_or_trap<1>().value == 44);
            MU m2(static_cast<MU&&>(m1));
            EXPECT(!m1.has_value() && m2.is<1>() && m2.get_or_trap<1>().value == 44);
            MU m3;
            m3 = static_cast<MU&&>(m2);
            EXPECT(!m2.has_value() && m3.is<1>() && m3.get_or_trap<1>().value == 44);
        }
        EXPECT(dtors == 3);
    }

    // 4. Pinned (non-copyable, non-movable) alternative
    {
        int dtors = 0;
        {
            using PU = tagged_union<MoveTag, int, Pinned>;
            PU p;
            p.emplace<1>(88, &dtors);
            EXPECT(p.is<1>() && p.get_or_trap<1>().value == 88);
            p.reset();
            EXPECT(!p.has_value() && dtors == 1);
        }
        EXPECT(dtors == 1);
    }

    // 4b. Copy-only alternative (deleted move ctor/assign): move copies and empties source
    {
        int copies = 0;
        int dtors = 0;
        {
            using CU = tagged_union<MoveTag, int, CopyOnly>;
            auto i1 = CU::make<0>(7);
            CU i2(static_cast<CU&&>(i1));
            EXPECT(!i1.has_value() && i2.is<0>() && i2.get_or_trap<0>() == 7);
            CU i3;
            i3 = static_cast<CU&&>(i2);
            EXPECT(!i2.has_value() && i3.is<0>() && i3.get_or_trap<0>() == 7);

            auto c1 = CU::make<1>(55, &copies, &dtors);
            CU c2(static_cast<CU&&>(c1));
            EXPECT(!c1.has_value() && c2.is<1>() && c2.get_or_trap<1>().value == 55);
            EXPECT(copies == 1 && dtors == 1);
            CU c3;
            c3 = static_cast<CU&&>(c2);
            EXPECT(!c2.has_value() && c3.is<1>() && c3.get_or_trap<1>().value == 55);
            EXPECT(copies == 2 && dtors == 2);
        }
        EXPECT(copies == 2 && dtors == 3);

        int mc_copies = 0;
        int mc_dtors = 0;
        {
            using MCU = tagged_union<MoveTag, MoveOnly, CopyOnly>;
            auto m1 = MCU::make<0>(12, &mc_dtors);
            MCU m2(static_cast<MCU&&>(m1));
            EXPECT(!m1.has_value() && m2.is<0>() && m2.get_or_trap<0>().value == 12);
            auto co1 = MCU::make<1>(34, &mc_copies, &mc_dtors);
            m2 = static_cast<MCU&&>(co1);
            EXPECT(!co1.has_value() && m2.is<1>() && m2.get_or_trap<1>().value == 34);
            EXPECT(mc_copies == 1);
        }
        EXPECT(mc_dtors == 4);
    }

    // 5. Duplicate alternative types + overloaded operator&
    {
        tagged_union<DupTag, int, int> dup;
        dup.emplace<1>(17);
        EXPECT(!dup.is<0>() && dup.is<1>());
        EXPECT(dup.try_get<0>() == nullptr);
        EXPECT(dup.try_get<1>() != nullptr && *dup.try_get<1>() == 17);

        tagged_union<DupTag, OverloadedAddrOf, int> evil;
        evil.emplace<0>(99);
        EXPECT(evil.try_get<0>() != nullptr && evil.try_get<0>()->x == 99);
    }

    // 6. Narrow tag types that can represent all alternatives distinctly
    {
        enum class NarrowSigned : signed char { A, B, C };
        tagged_union<NarrowSigned, int, long, float> nu;
        nu.emplace<2>(3.5f);
        EXPECT(nu.tag_or_trap() == NarrowSigned::C);
        NarrowSigned t = NarrowSigned::A;
        EXPECT(nu.try_tag(&t) && t == NarrowSigned::C);

        tagged_union<unsigned char, int, double> uu;
        uu.emplace<1>(2.5);
        EXPECT(uu.tag_or_trap() == 1);

        static_assert(safecpp::tagged_union_detail::max_tag_value<signed char>() == 127ULL,
                      "signed char max tag value");
        static_assert(safecpp::tagged_union_detail::max_tag_value<unsigned char>() == 255ULL,
                      "unsigned char max tag value");
        static_assert(
            safecpp::tagged_union_detail::tag_can_represent_count<signed char, 128>::value,
            "128 alternatives fit in signed char");
        static_assert(
            !safecpp::tagged_union_detail::tag_can_represent_count<signed char, 129>::value,
            "129 alternatives overflow signed char");
        static_assert(
            safecpp::tagged_union_detail::tag_can_represent_count<unsigned char, 256>::value,
            "256 alternatives fit in unsigned char");
        static_assert(
            !safecpp::tagged_union_detail::tag_can_represent_count<unsigned char, 257>::value,
            "257 alternatives overflow unsigned char");
        static_assert(!safecpp::tagged_union_detail::tag_can_represent_count<bool, 2>::value,
                      "bool rejected as tag type");

        enum class ConstBoolEnum : bool { Off, On };
        static_assert(safecpp::tagged_union_detail::is_bool_tag<const ConstBoolEnum>::value,
                      "const bool-backed enum detected as bool tag");
        static_assert(
            !safecpp::tagged_union_detail::tag_can_represent_count<const ConstBoolEnum, 2>::value,
            "const bool-backed enum rejected");
        static_assert(
            safecpp::tagged_union_detail::tag_can_represent_count<const NarrowSigned, 128>::value,
            "const narrow enum accepts 128 alternatives");
        static_assert(
            !safecpp::tagged_union_detail::tag_can_represent_count<const NarrowSigned, 129>::value,
            "const narrow enum rejects 129 alternatives");

        enum UnfixedLocal { UL0, UL1 };
        static_assert(!safecpp::tagged_union_detail::has_valid_enum_range<UnfixedLocal>::value,
                      "unfixed unscoped enum rejected");
        static_assert(
            !safecpp::tagged_union_detail::has_valid_enum_range<const UnfixedLocal>::value,
            "const unfixed unscoped enum rejected");
#if __cplusplus >= 201703L
        enum FixedUnscoped : unsigned char { FU0, FU1 };
        tagged_union<FixedUnscoped, int, long, float> fu;
        fu.emplace<2>(1.5f);
        EXPECT(fu.tag_or_trap() == static_cast<FixedUnscoped>(2));
#endif
    }

    return failures == 0 ? 0 : 1;
}
