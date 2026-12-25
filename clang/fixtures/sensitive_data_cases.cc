#include "safecpp/sensitive_context.h"

namespace sensitive_cases {

struct AuthHeaderTag {};

SAFECPP_LOG_SINK void log_entry(const char* label, ...);
void audit_field(const char* label, const char* msg SAFECPP_LOG_SINK);
SAFECPP_REDACTED const char* redact_raw(const char* secret);

struct Logger {
    SAFECPP_LOG_SINK void info(const char* msg) const;
    void record(const char* tag, const char* detail SAFECPP_LOG_SINK) const;
};

struct AuditRecord {
    SAFECPP_LOG_SINK const char* summary;
    const char* public_note;
};

struct RequestSecrets {
    SAFECPP_SENSITIVE const char* bearer_token;
    const char* public_path;
};

void good_logging(const safecpp::sensitive_value<AuthHeaderTag>& auth,
                  const RequestSecrets& req,
                  const Logger& logger,
                  AuditRecord& rec) {
    auto red = auth.redact();
    log_entry("auth", red.text, red.original_size);
    audit_field("token", redact_raw(req.bearer_token));
    logger.info(redact_raw(req.bearer_token));
    logger.record("path", req.public_path);
    log_entry("path", req.public_path);
    rec.summary = redact_raw(req.bearer_token);
    AuditRecord ok{redact_raw(req.bearer_token), req.public_path};
    (void)ok;
}

void good_taint_cleared_by_overwrite(const RequestSecrets& req) {
    const char* value = req.bearer_token;
    value = req.public_path;
    log_entry("safe", value);
}

void bad_logging(const safecpp::sensitive_value<AuthHeaderTag>& auth,
                 const RequestSecrets& req,
                 const safecpp::secret_buffer<32>& secret_buf,
                 const Logger& logger,
                 AuditRecord& rec) {
    // expected-warning@+1 {{[sensitive] unredacted sensitive value passed to log sink}}
    log_entry("auth", auth);
    // expected-warning@+1 {{[sensitive] unredacted sensitive value passed to log sink}}
    audit_field("token", req.bearer_token);
    // expected-warning@+1 {{[sensitive] unredacted sensitive value passed to log sink}}
    logger.info(req.bearer_token);
    // expected-warning@+1 {{[sensitive] unredacted sensitive value passed to log sink}}
    logger.record("token", req.bearer_token);
    // expected-warning@+1 {{[sensitive] unredacted sensitive value passed to log sink}}
    log_entry("buf", secret_buf.size());
    // expected-warning@+1 {{[sensitive] unredacted sensitive value assigned to log sink field}}
    rec.summary = req.bearer_token;
    // expected-warning@+1 {{[sensitive] unredacted sensitive value assigned to log sink field}}
    AuditRecord init_leak{req.bearer_token, req.public_path};
    (void)init_leak;
}

void bad_local_alias_propagation(const RequestSecrets& req, bool branch) {
    const char* alias = req.bearer_token;
    const char* second = alias;
    // expected-warning@+1 {{[sensitive] unredacted sensitive value passed to log sink}}
    log_entry("aliased", second);

    const char* merged = req.public_path;
    if (branch) merged = req.bearer_token;
    // Tainted on one branch -> must still be rejected after join.
    // expected-warning@+1 {{[sensitive] unredacted sensitive value passed to log sink}}
    audit_field("merged", merged);
}

void bad_forwarded_out_param_logged(const safecpp::sensitive_value<AuthHeaderTag>& auth,
                                    const safecpp::origin_authority& orig) {
    const safecpp::u8* raw_ptr = nullptr;
    size_t raw_len = 0;
    if (auth.try_forward(orig, orig, safecpp::forward_policy::SameOriginOnly, &raw_ptr,
                         &raw_len) == safecpp::forward_outcome::Forwarded) {
        // expected-warning@+1 {{[sensitive] unredacted sensitive value passed to log sink}}
        log_entry("forwarded", raw_ptr);
    }
}

void bad_lambda_capture_leak(const RequestSecrets& req) {
    const char* alias = req.bearer_token;
    auto by_ref = [&] {
        // expected-warning@+1 {{[sensitive] unredacted sensitive value passed to log sink}}
        log_entry("ref-lambda", alias);
    };
    auto by_init = [copy = req.bearer_token] {
        // expected-warning@+1 {{[sensitive] unredacted sensitive value passed to log sink}}
        audit_field("init-lambda", copy);
    };
    by_ref();
    by_init();
}

void bad_conditional_leak(const RequestSecrets& req, bool use_secret) {
    // expected-warning@+1 {{[sensitive] unredacted sensitive value passed to log sink}}
    audit_field("field", use_secret ? req.bearer_token : req.public_path);
}

}  // namespace sensitive_cases
