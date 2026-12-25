#include "safecpp/sensitive_context.h"

namespace sensitive_cases {

struct AuthHeaderTag {};

SAFECPP_LOG_SINK void log_entry(const char* label, ...);
void audit_field(const char* label, const char* msg SAFECPP_LOG_SINK);
SAFECPP_REDACTED const char* redact_raw(const char* secret);

struct AuditRecord {
    SAFECPP_LOG_SINK const char* summary;
};

struct RequestSecrets {
    SAFECPP_SENSITIVE const char* bearer_token;
    const char* public_path;
};

void good_logging(const safecpp::sensitive_value<AuthHeaderTag>& auth,
                  const RequestSecrets& req,
                  AuditRecord& rec) {
    auto red = auth.redact();
    log_entry("auth", red.text, red.original_size);
    audit_field("token", redact_raw(req.bearer_token));
    log_entry("path", req.public_path);
    rec.summary = redact_raw(req.bearer_token);
}

void bad_logging(const safecpp::sensitive_value<AuthHeaderTag>& auth,
                 const RequestSecrets& req,
                 const safecpp::secret_buffer<32>& secret_buf,
                 AuditRecord& rec) {
    // expected-warning@+1 {{[sensitive] unredacted sensitive value passed to log sink}}
    log_entry("auth", auth);
    // expected-warning@+1 {{[sensitive] unredacted sensitive value passed to log sink}}
    audit_field("token", req.bearer_token);
    // expected-warning@+1 {{[sensitive] unredacted sensitive value passed to log sink}}
    log_entry("buf", secret_buf.size());
    // expected-warning@+1 {{[sensitive] unredacted sensitive value assigned to log sink field}}
    rec.summary = req.bearer_token;
}

void bad_conditional_leak(const RequestSecrets& req, bool use_secret) {
    // expected-warning@+1 {{[sensitive] unredacted sensitive value passed to log sink}}
    audit_field("field", use_secret ? req.bearer_token : req.public_path);
}

}  // namespace sensitive_cases
