#include "safecpp/linear_type.h"

#include <span>

namespace storage_invalidation_cases {

struct SAFECPP_SLOT SplitBuffer {
    SAFECPP_VIEW const char* whole() const;
    SAFECPP_VIEW_REGION(head) std::span<const char> head() const;
    SAFECPP_VIEW_REGION(tail) std::span<const char> tail() const;
    SAFECPP_VIEW_REGION(head) const char* head_ptr() const;
    SAFECPP_VIEW_REGION(tail) const char* tail_ptr() const;

    SAFECPP_INVALIDATES_REGION(head) void consume_head(unsigned n);
    SAFECPP_INVALIDATES_REGION(tail) void truncate_tail(unsigned n);
    SAFECPP_REBINDS void rebind();
    SAFECPP_INVALIDATES_REGION(all) void arena_reset();
};

void consume_head_free(SplitBuffer& buf SAFECPP_INVALIDATES_REGION(head));
void rebind_free(SplitBuffer& buf SAFECPP_REBINDS);

struct PairView {
    std::span<const char> header;
    std::span<const char> body;
};

char good_disjoint_tail_preserved(SplitBuffer& buf) {
    auto h = buf.head();
    auto t = buf.tail();
    (void)h;
    buf.consume_head(4);
    // Tail has a proven disjoint region and survives consuming head.
    return t.front();
}

char good_disjoint_ptr_preserved(SplitBuffer& buf) {
    const char* t = buf.tail_ptr();
    consume_head_free(buf);
    return *t;
}

char good_unrelated_owner(SplitBuffer& a, SplitBuffer& b) {
    auto h = a.head();
    b.consume_head(4);
    b.rebind();
    b.arena_reset();
    return h.front();
}

char good_fresh_lookup_after_consume(SplitBuffer& buf) {
    auto h = buf.head();
    (void)h;
    buf.consume_head(4);
    h = buf.head();
    return h.front();
}

char bad_head_used_after_consume_head(SplitBuffer& buf) {
    auto h = buf.head();
    buf.consume_head(4);
    // expected-warning@+1 {{after owning lease/slot}}
    return h.front();
}

char bad_head_subspan_used_after_consume(SplitBuffer& buf) {
    auto sub = buf.head().subspan(1);
    consume_head_free(buf);
    // expected-warning@+1 {{after owning lease/slot}}
    return sub.front();
}

char bad_unclassified_view_invalidated_by_region_consume(SplitBuffer& buf) {
    // Plain SAFECPP_VIEW has no proven disjoint region; any region change invalidates it.
    const char* p = buf.whole();
    buf.consume_head(1);
    // expected-warning@+1 {{after owning lease/slot}}
    return *p;
}

char bad_rebind_invalidates_disjoint_region(SplitBuffer& buf) {
    auto t = buf.tail();
    buf.rebind();
    // expected-warning@+1 {{after owning lease/slot}}
    return t.front();
}

char bad_arena_reset_invalidates_disjoint_region(SplitBuffer& buf) {
    auto t = buf.tail();
    buf.arena_reset();
    // expected-warning@+1 {{after owning lease/slot}}
    return t.front();
}

char bad_free_rebind_invalidates_region(SplitBuffer& buf) {
    const char* t = buf.tail_ptr();
    rebind_free(buf);
    // expected-warning@+1 {{after owning lease/slot}}
    return *t;
}

char bad_branch_join_mixes_regions(SplitBuffer& buf, bool pick_head) {
    std::span<const char> view = pick_head ? buf.head() : buf.tail();
    buf.consume_head(2);
    // May point into head on one path; must be invalidated.
    // expected-warning@+1 {{after owning lease/slot}}
    return view.front();
}

char aggregate_preserves_disjoint_sibling(SplitBuffer& buf) {
    PairView pair{buf.head(), buf.tail()};
    buf.consume_head(2);
    return pair.body.front();
}

char aggregate_invalidates_consumed_member(SplitBuffer& buf) {
    PairView pair{buf.head(), buf.tail()};
    buf.consume_head(2);
    // expected-warning@+1 {{after owning lease/slot}}
    return pair.header.front();
}

}  // namespace storage_invalidation_cases
