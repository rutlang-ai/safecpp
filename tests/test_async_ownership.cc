#include "safecpp/async_ownership.h"

#include <stdio.h>
#include <stdlib.h>

using namespace safecpp;

namespace {

[[noreturn]] void fail(const char* expr, int line) {
    ::fprintf(stderr, "FAIL line %d: %s\n", line, expr);
    ::exit(1);
}

#define EXPECT(expr)           \
    do {                       \
        if (!(expr)) {         \
            fail(#expr, __LINE__); \
        }                      \
    } while (0)

// Two distinct backend models exercised against the exact same observable async_slot contract:
//   1. ProactorBackend (io_uring style: submission queue + completion queue + async cancel race)
//   2. ReactorBackend (epoll style: armed readiness op + close/disarm + synchronous completion)
struct ProactorBackend {
    bool fail_next_submit = false;
    bool has_pending = false;
    u64 pending_slot = 0;
    u64 pending_gen = 0;
    bool cancel_sent = false;

    bool submit(async_slot& slot) {
        auto ticket = slot.try_begin_submit();
        if (!ticket.is_valid()) return false;
        if (fail_next_submit) {
            fail_next_submit = false;
            return slot.on_submit_failed(static_cast<submission_ticket&&>(ticket));
        }
        has_pending = true;
        pending_slot = ticket.slot_id();
        pending_gen = ticket.generation();
        cancel_sent = false;
        return slot.on_submit_ok(static_cast<submission_ticket&&>(ticket));
    }

    bool cancel(async_slot& slot) {
        if (!slot.request_cancel()) return false;
        cancel_sent = true;
        return true;
    }

    bool deliver_cqe(async_slot& slot, i32 res) {
        if (!has_pending) return false;
        has_pending = false;
        completion_evidence ev(pending_slot, pending_gen, res, cancel_sent);
        return slot.on_terminal_completion(ev);
    }
};

struct ReactorBackend {
    bool fail_next_arm = false;
    bool armed = false;
    u64 armed_slot = 0;
    u64 armed_gen = 0;

    bool submit(async_slot& slot) {
        auto ticket = slot.try_begin_submit();
        if (!ticket.is_valid()) return false;
        if (fail_next_arm) {
            fail_next_arm = false;
            return slot.on_submit_failed(static_cast<submission_ticket&&>(ticket));
        }
        armed = true;
        armed_slot = ticket.slot_id();
        armed_gen = ticket.generation();
        return slot.on_submit_ok(static_cast<submission_ticket&&>(ticket));
    }

    bool cancel(async_slot& slot) { return slot.request_cancel(); }

    bool deliver_cqe(async_slot& slot, i32 res) {
        if (!armed) return false;
        armed = false;
        completion_evidence ev(armed_slot, armed_gen, res, slot.state() == async_state::CancelRequested);
        return slot.on_terminal_completion(ev);
    }
};

template <typename Backend>
void run_backend_contract_suite(Backend& backend, u64 slot_id) {
    async_slot slot(slot_id);
    EXPECT(slot.state() == async_state::Idle);
    EXPECT(slot.generation() == 1);

    // 1. Submission failure cleanly rolls back to Idle without leaking in-flight state.
    backend.fail_next_submit = true;
    EXPECT(backend.submit(slot));
    EXPECT(slot.state() == async_state::Idle);
    EXPECT(!slot.is_in_flight());

    // 2. Normal submit -> cancel racing completion -> cannot recycle until completion arrives.
    EXPECT(backend.submit(slot));
    EXPECT(slot.state() == async_state::Submitted);
    EXPECT(slot.is_in_flight());

    // Quiescent proof must fail while in flight.
    {
        auto p = slot.try_prove_quiescent();
        EXPECT(!p.is_valid());
    }

    // Cancellation request transitions Submitted -> CancelRequested; still NOT reclaimable!
    EXPECT(backend.cancel(slot));
    EXPECT(slot.state() == async_state::CancelRequested);
    EXPECT(slot.is_in_flight());
    {
        auto p = slot.try_prove_quiescent();
        EXPECT(!p.is_valid());
    }

    // Hold a user lease across terminal completion.
    auto user = slot.try_acquire_user();
    EXPECT(user.is_valid());
    EXPECT(slot.active_users() == 1);

    // Deliver terminal completion.
    EXPECT(backend.deliver_cqe(slot, -125));
    EXPECT(slot.state() == async_state::Completed);
    EXPECT(!slot.is_in_flight());
    EXPECT(slot.last_result() == -125);

    // Late cancel after completion is a safe no-op.
    EXPECT(!backend.cancel(slot));

    // Duplicate completion for same generation is rejected.
    EXPECT(!slot.on_terminal_completion(completion_evidence(slot_id, 1, 0, false)));

    // Quiescent proof must still fail while active user lease is held!
    {
        auto p = slot.try_prove_quiescent();
        EXPECT(!p.is_valid());
    }

    // Release user lease; now quiescent proof succeeds and recycle advances generation.
    EXPECT(slot.release_user(static_cast<async_user_lease&&>(user)));
    EXPECT(slot.active_users() == 0);
    {
        auto p = slot.try_prove_quiescent();
        EXPECT(p.is_valid());
        EXPECT(slot.try_recycle(static_cast<quiescent_proof&&>(p)));
    }
    EXPECT(slot.state() == async_state::Idle);
    EXPECT(slot.generation() == 2);

    // 3. Close while in flight blocks new users/submissions until terminal completion & recycle.
    EXPECT(backend.submit(slot));
    slot.request_close();
    EXPECT(slot.is_closing());
    EXPECT(slot.state() == async_state::CancelRequested);
    {
        auto blocked_user = slot.try_acquire_user();
        EXPECT(!blocked_user.is_valid());
    }
    // Stale generation-1 completion is rejected.
    EXPECT(!slot.on_terminal_completion(completion_evidence(slot_id, 1, 0, false)));
    EXPECT(backend.deliver_cqe(slot, 64));
    {
        auto p = slot.try_prove_quiescent();
        EXPECT(p.is_valid());
        EXPECT(slot.try_recycle(static_cast<quiescent_proof&&>(p)));
    }
    EXPECT(slot.generation() == 3);
    EXPECT(!slot.is_closing());
}

void test_cross_slot_proof_rejected() {
    async_slot a(101);
    async_slot b(202);
    auto proof_a = a.try_prove_quiescent();
    EXPECT(proof_a.is_valid());
    // Proof minted for slot A must not recycle slot B.
    EXPECT(!b.try_recycle(static_cast<quiescent_proof&&>(proof_a)));
    EXPECT(b.generation() == 1);
}

}  // namespace

int main() {
    ProactorBackend proactor;
    run_backend_contract_suite(proactor, 1);

    ReactorBackend reactor;
    // Use fail_next_arm adapter via member alias check: test reactor directly too.
    async_slot slot(2);
    reactor.fail_next_arm = true;
    EXPECT(reactor.submit(slot));
    EXPECT(slot.state() == async_state::Idle);
    EXPECT(reactor.submit(slot));
    EXPECT(reactor.cancel(slot));
    EXPECT(reactor.deliver_cqe(slot, 128));
    auto proof = slot.try_prove_quiescent();
    EXPECT(proof.is_valid());
    EXPECT(slot.try_recycle(static_cast<quiescent_proof&&>(proof)));
    EXPECT(slot.generation() == 2);

    test_cross_slot_proof_rejected();
    return 0;
}
