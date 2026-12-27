#include "safecpp/crypto_safety.h"

struct TagA {};
struct TagB {};

void reject_mismatched_sensitive_tags(const safecpp::sensitive_value<TagA>& a,
                                      const safecpp::sensitive_value<TagB>& b) {
    // expected-error@+1 {{no matching function for call to 'constant_time_equal'}}
    (void)safecpp::constant_time_equal(a, b);
}

void reject_mismatched_secret_buffer_sizes(const safecpp::secret_buffer<16>& a,
                                           const safecpp::secret_buffer<32>& b) {
    // expected-error@+1 {{no matching function for call to 'constant_time_equal'}}
    (void)safecpp::constant_time_equal(a, b);
}

void reject_signed_and_pointer_select(bool cond, int sa, int sb, const safecpp::u8* pa,
                                      const safecpp::u8* pb) {
    // expected-error@+1 {{no matching function for call to 'constant_time_select'}}
    (void)safecpp::constant_time_select(cond, sa, sb);
    // expected-error@+1 {{no matching function for call to 'constant_time_select'}}
    (void)safecpp::constant_time_select(cond, pa, pb);
}

void reject_secure_zero_const(const safecpp::u8 (&ro_buf)[16], const int& ro_obj) {
    // expected-error@+1 {{cannot initialize a parameter of type 'void *' with an lvalue of type 'const safecpp::u8[16]'}}
    safecpp::secure_zero(ro_buf, sizeof(ro_buf));
    // expected-error@+1 {{no matching function for call to 'secure_zero_object'}}
    safecpp::secure_zero_object(ro_obj);
}

void reject_secure_zero_pointer(safecpp::u8* ptr, safecpp::u8* const cptr) {
    // expected-error@+1 {{no matching function for call to 'secure_zero_object'}}
    safecpp::secure_zero_object(ptr);
    // expected-error@+1 {{no matching function for call to 'secure_zero_object'}}
    safecpp::secure_zero_object(cptr);
}
