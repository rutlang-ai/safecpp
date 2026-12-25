#include "safecpp/linear_type.h"

#include <span>

namespace reentrant_cases {

struct SAFECPP_SLOT SAFECPP_OWNER_KIND(Conn) ConnSlot {
    SAFECPP_VIEW const char* header() const;
    SAFECPP_VIEW std::span<const char> payload() const;
};

struct SAFECPP_SLOT SAFECPP_OWNER_KIND(Config) ConfigSlot {
    SAFECPP_VIEW const char* value() const;
};

struct SAFECPP_STABLE_LEASE ConnPin {
    explicit ConnPin(ConnSlot&);
    SAFECPP_INVALIDATES void release();
};

SAFECPP_MAY_REENTER(Conn) void dispatch_conn_events();
SAFECPP_MAY_REENTER_ALL void dispatch_any_event();

// Transitive helper in the same TU: automatically summarized as may_reenter(Conn).
void transitive_dispatch() { dispatch_conn_events(); }

char good_pinned_across_reenter(ConnSlot& conn) {
    ConnPin pin(conn);
    const char* h = conn.header();
    dispatch_conn_events();
    return *h;
}

char good_pinned_span_across_reenter(ConnSlot& conn) {
    ConnPin pin(conn);
    auto body = conn.payload();
    dispatch_conn_events();
    return body.front();
}

char good_fresh_lookup_after_reenter(ConnSlot& conn) {
    const char* h = conn.header();
    (void)h;
    dispatch_conn_events();
    h = conn.header();
    return *h;
}

char good_unrelated_kind_preserved(ConfigSlot& cfg) {
    const char* v = cfg.value();
    dispatch_conn_events();
    return *v;
}

char bad_unpinned_after_direct_reenter(ConnSlot& conn) {
    const char* h = conn.header();
    dispatch_conn_events();
    // expected-warning@+1 {{after owning lease/slot}}
    return *h;
}

char bad_unpinned_span_after_transitive_reenter(ConnSlot& conn) {
    auto body = conn.payload();
    transitive_dispatch();
    // expected-warning@+1 {{after owning lease/slot}}
    return body.front();
}

char bad_other_conn_not_pinned(ConnSlot& pinned, ConnSlot& other) {
    ConnPin pin(pinned);
    const char* h_pinned = pinned.header();
    const char* h_other = other.header();
    dispatch_conn_events();
    (void)*h_pinned;
    // expected-warning@+1 {{after owning lease/slot}}
    return *h_other;
}

char bad_pin_scope_ended(ConnSlot& conn) {
    const char* h = conn.header();
    {
        ConnPin pin(conn);
        dispatch_conn_events();
        (void)*h;
    }
    dispatch_conn_events();
    // expected-warning@+1 {{after owning lease/slot}}
    return *h;
}

char bad_pin_released_early(ConnSlot& conn) {
    ConnPin pin(conn);
    const char* h = conn.header();
    pin.release();
    dispatch_conn_events();
    // expected-warning@+1 {{after owning lease/slot}}
    return *h;
}

char bad_conditional_reenter_branch_join(ConnSlot& conn, bool notify) {
    const char* h = conn.header();
    if (notify) dispatch_conn_events();
    // expected-warning@+1 {{after owning lease/slot}}
    return *h;
}

using ReenterCallback = void (*)();
char bad_indirect_reentrant_callback(ConnSlot& conn, ReenterCallback cb SAFECPP_MAY_REENTER(Conn)) {
    const char* h = conn.header();
    cb();
    // expected-warning@+1 {{after owning lease/slot}}
    return *h;
}

char bad_reenter_all_invalidates_config(ConfigSlot& cfg) {
    const char* v = cfg.value();
    dispatch_any_event();
    // expected-warning@+1 {{after owning lease/slot}}
    return *v;
}

SAFECPP_NO_REENTER void bad_no_reenter_calls_reentrant() {
    // expected-warning@+1 {{SAFECPP_NO_REENTER function invokes reentrant call}}
    transitive_dispatch();
}

}  // namespace reentrant_cases
