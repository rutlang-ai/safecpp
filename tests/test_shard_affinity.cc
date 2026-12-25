#include "safecpp/shard_affinity.h"

#include <stdio.h>
#include <stdlib.h>

using namespace safecpp;

namespace {

void expect(bool cond, const char* expr, int line) {
    if (!cond) {
        ::fprintf(stderr, "FAIL line %d: %s\n", line, expr);
        ::exit(1);
    }
}

#define EXPECT(expr) expect((expr), #expr, __LINE__)

struct TransferPayload {
    u64 request_id;
    u32 bytes;
};

void test_shard_id_and_local() {
    shard_id s0 = shard_id::constant<0>();
    shard_id s1;
    EXPECT(shard_id::try_from(1, &s1));
    EXPECT(!shard_id::try_from(UINT32_MAX, &s1));
    EXPECT(s0.is_valid() && s1.is_valid() && s0 != s1);
    EXPECT(!shard_id::invalid().is_valid());

    shard_local<int> counter(s0, 10);
    EXPECT(counter.owner_shard() == s0);
    EXPECT(counter.belongs_to(s0));
    EXPECT(!counter.belongs_to(s1));
    EXPECT(counter.try_access(s1) == nullptr);
    EXPECT(counter.try_access(shard_id::invalid()) == nullptr);

    int* val = counter.try_access(s0);
    EXPECT(val != nullptr && *val == 10);
    *val = 25;
    EXPECT(counter.access_or_trap(s0) == 25);
}

void test_shard_message() {
    shard_id src = shard_id::constant<0>();
    shard_id dst = shard_id::constant<3>();

    shard_message<TransferPayload> msg;
    EXPECT(!shard_message<TransferPayload>::try_make(shard_id::invalid(), dst, {1, 2}, &msg));
    EXPECT(!shard_message<TransferPayload>::try_make(src, shard_id::invalid(), {1, 2}, &msg));
    EXPECT(shard_message<TransferPayload>::try_make(src, dst, {77, 128}, &msg));
    EXPECT(msg.source_shard() == src && msg.target_shard() == dst);

    // Wrong shard cannot open the payload.
    EXPECT(msg.try_open(src) == nullptr);
    EXPECT(msg.try_open(shard_id::invalid()) == nullptr);
    EXPECT(msg.try_open_mut(src) == nullptr);

    // Target shard opens payload safely.
    const TransferPayload* opened = msg.try_open(dst);
    EXPECT(opened != nullptr && opened->request_id == 77 && opened->bytes == 128);
    TransferPayload* mut = msg.try_open_mut(dst);
    EXPECT(mut != nullptr);
    mut->bytes = 256;
    EXPECT(msg.try_open(dst)->bytes == 256);
}

}  // namespace

int main() {
    test_shard_id_and_local();
    test_shard_message();
    return 0;
}
