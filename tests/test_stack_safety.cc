#include <stdio.h>

#include "safecpp/stack_safety.h"

namespace {

int failures = 0;

#define EXPECT(cond)                                                        \
    do {                                                                    \
        if (!(cond)) {                                                      \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond); \
            ++failures;                                                     \
        }                                                                   \
    } while (0)

constexpr safecpp::u32 constexpr_budget_test() noexcept {
    using Budget = safecpp::recursion_budget<4>;
    Budget root = Budget::root();
    Budget next;
    if (!root.try_descend(&next)) return 99;
    if (!next.try_descend(&next)) return 98;
    return next.remaining();
}

int sum_countdown(safecpp::recursion_budget<16> budget, int acc) noexcept {
    safecpp::recursion_budget<16> next;
    if (!budget.try_descend(&next)) return acc;
    return sum_countdown(next, acc + 1);
}

}  // namespace

int main() {
    using safecpp::depth_budget;
    using safecpp::recursion_budget;
    using safecpp::recursion_guard;

    // 1. Default construction is fail-closed (exhausted).
    recursion_budget<8> empty;
    EXPECT(empty.remaining() == 0);
    EXPECT(empty.exhausted());
    EXPECT(empty.max_depth() == 8);

    depth_budget<8> next = recursion_budget<8>::root();
    EXPECT(!empty.try_descend(&next));
    EXPECT(next.exhausted());
    EXPECT(next.remaining() == 0);

    // 2. root() & try_descend() step strictly downward and guard null output.
    auto root = recursion_budget<4>::root();
    EXPECT(root.remaining() == 4);
    EXPECT(!root.exhausted());
    EXPECT(!root.try_descend(nullptr));

    recursion_budget<4> step;
    EXPECT(root.try_descend(&step));
    EXPECT(step.remaining() == 3);
    EXPECT(root.remaining() == 4);

    // Aliasing `step.try_descend(&step)` succeeds until exhausted.
    EXPECT(step.try_descend(&step));
    EXPECT(step.remaining() == 2);
    EXPECT(step.try_descend(&step));
    EXPECT(step.remaining() == 1);
    EXPECT(step.try_descend(&step));
    EXPECT(step.remaining() == 0);
    EXPECT(step.exhausted());
    EXPECT(!step.try_descend(&step));
    EXPECT(step.remaining() == 0);

    // 3. try_create() validates null and upper bound fail-closed.
    EXPECT(!recursion_budget<8>::try_create(4, nullptr));
    auto created = recursion_budget<8>::root();
    EXPECT(!recursion_budget<8>::try_create(9, &created));
    EXPECT(created.exhausted());
    EXPECT(recursion_budget<8>::try_create(0, &created));
    EXPECT(created.exhausted());
    EXPECT(recursion_budget<8>::try_create(5, &created));
    EXPECT(created.remaining() == 5);

    // 4. Constexpr verification.
    static_assert(constexpr_budget_test() == 2, "constexpr try_descend");
    static_assert(recursion_budget<16>::max_depth() == 16, "constexpr max_depth");

    // 5. Practical recursion bound enforcement.
    recursion_budget<16> limited;
    EXPECT(recursion_budget<16>::try_create(6, &limited));
    EXPECT(sum_countdown(limited, 0) == 6);

    // 6. recursion_guard RAII depth tracking.
    safecpp::u32 depth = 0;
    EXPECT(!recursion_guard::try_enter(nullptr, 2));
    {
        auto g1 = recursion_guard::try_enter(&depth, 2);
        EXPECT(g1.entered());
        EXPECT(static_cast<bool>(g1));
        EXPECT(depth == 1);
        {
            auto g2 = recursion_guard::try_enter(&depth, 2);
            EXPECT(g2.entered());
            EXPECT(depth == 2);
            auto g3 = recursion_guard::try_enter(&depth, 2);
            EXPECT(!g3.entered());
            EXPECT(!static_cast<bool>(g3));
            EXPECT(depth == 2);

            auto moved = static_cast<recursion_guard&&>(g2);
            EXPECT(!g2.entered());
            EXPECT(moved.entered());
            EXPECT(depth == 2);
        }
        EXPECT(depth == 1);
    }
    EXPECT(depth == 0);

    return failures == 0 ? 0 : 1;
}
