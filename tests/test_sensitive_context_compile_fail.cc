#include "safecpp/sensitive_context.h"

struct AuthTag {};

void log_raw(const char*);

void reject_implicit_raw_exposure(safecpp::sensitive_value<AuthTag> auth) {
    // expected-error@+1 {{no matching function for call to 'log_raw'}}
    log_raw(auth);
}

void reject_secret_buffer_copy(safecpp::secret_buffer<16>& a) {
    // expected-error@+1 {{call to deleted constructor}}
    safecpp::secret_buffer<16> b(a);
    (void)b;
}
