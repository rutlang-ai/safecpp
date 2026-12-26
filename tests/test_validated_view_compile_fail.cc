#include "safecpp/validated_view.h"

struct PathTag {};
struct PolicyA {};
struct PolicyB {};

void require_normalized(safecpp::normalized_view<PathTag>);
void require_policy_a(safecpp::authorized_view<PathTag, PolicyA>);

void reject_dropped_continuation(safecpp::input_version v, safecpp::policy_epoch e, bool abort) {
    auto cont = safecpp::suspend_decision(42, v, e);
    if (abort) {
        // expected-error@+1 {{invalid invocation of method '~continuation_state' on object 'cont' while it is in the 'unconsumed' state}}
        return;
    }
    int out = 0;
    (void)cont.try_resume(v, e, &out);
}

void reject_double_resume(safecpp::input_version v, safecpp::policy_epoch e) {
    auto cont = safecpp::suspend_decision(7, v, e);
    int out = 0;
    (void)cont.try_resume(v, e, &out);
    // expected-error@+1 {{invalid invocation of method 'try_resume' on object 'cont' while it is in the 'consumed' state}}
    (void)cont.try_resume(v, e, &out);
}

void reject_stage_bypass(safecpp::raw_view<PathTag> raw,
                         safecpp::parsed_view<PathTag> parsed,
                         safecpp::authorized_view<PathTag, PolicyB> auth_b) {
    // expected-error@+1 {{no matching function for call to 'require_normalized'}}
    require_normalized(raw);
    // expected-error@+1 {{no matching function for call to 'require_normalized'}}
    require_normalized(parsed);
    // expected-error@+1 {{no matching function for call to 'require_policy_a'}}
    require_policy_a(auth_b);
}

void reject_forged_authorized_view(const safecpp::u8* p,
                                   safecpp::input_version v,
                                   safecpp::policy_epoch e) {
    // expected-error@+1 {{calling a private constructor of class 'safecpp::authorized_view<PathTag, PolicyA>'}}
    safecpp::authorized_view<PathTag, PolicyA> forged(p, 4, v, e);
    (void)forged;
}
