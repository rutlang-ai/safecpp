#include "safecpp/stack_safety.h"

using safecpp::recursion_budget;
using safecpp::recursion_guard;

void reject_zero_depth() {
    recursion_budget<0> b;  // expected-error@safecpp/stack_safety.h:* {{static assertion failed}}
    (void)b;
}

void reject_excessive_depth() {
    recursion_budget<1025> b;  // expected-error@safecpp/stack_safety.h:* {{static assertion failed}}
    (void)b;
}

void reject_cross_max_depth_enlarge() {
    auto small = recursion_budget<8>::root();
    recursion_budget<16> big = small;  // expected-error {{no viable conversion}}
    (void)big;
}

void reject_raw_u32_construct() {
    recursion_budget<8> b(4);  // expected-error {{calling a private constructor}}
    (void)b;
}

void reject_guard_copy() {
    safecpp::u32 depth = 0;
    auto g = recursion_guard::try_enter(&depth, 4);
    auto copy = g;  // expected-error {{call to deleted constructor}}
    (void)copy;
}

void reject_discarded_results(recursion_budget<8>& b) {
    recursion_budget<8> next;
    b.try_descend(&next);  // expected-error {{ignoring return value}}
    recursion_budget<8>::try_create(4, &next);  // expected-error {{ignoring return value}}
    recursion_budget<8>::root();  // expected-error {{ignoring return value}}
    safecpp::u32 depth = 0;
    recursion_guard::try_enter(&depth, 4);  // expected-error {{ignoring return value}}
}
