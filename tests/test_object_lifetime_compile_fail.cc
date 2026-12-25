#include "safecpp/object_lifetime.h"

struct NonTrivial {
    int x = 0;
    ~NonTrivial() {}
};

void reject_nontrivial_byte_ops(const safecpp::u8 (&buf)[sizeof(NonTrivial)], NonTrivial* out) {
    // expected-error@+1 {{no matching function for call to 'try_load_bytes'}}
    (void)safecpp::try_load_bytes<NonTrivial>(buf, out);
}

void reject_nontrivial_start_lifetime(void* storage, size_t len) {
    // expected-error@+1 {{no matching function for call to 'try_start_lifetime_as'}}
    (void)safecpp::try_start_lifetime_as<NonTrivial>(storage, len);
}

void reject_typed_slot_copy(safecpp::typed_slot<int>& a) {
    // expected-error@+1 {{call to deleted constructor}}
    safecpp::typed_slot<int> b(a);
    (void)b;
}
