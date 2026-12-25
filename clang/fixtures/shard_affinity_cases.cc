#include "safecpp/shard_affinity.h"

#include <span>

namespace shard_cases {

struct SAFECPP_SHARD_LOCAL LocalCache {
    int entries = 0;
};

struct SAFECPP_SHARD_MESSAGE GoodMessage {
    safecpp::u64 request_id;
    safecpp::u32 status;
};

struct SAFECPP_SHARD_MESSAGE BadPointerMessage {
    safecpp::u64 request_id;
    // expected-warning@+1 {{[shard] transferable message embeds raw pointer or reference field 'payload'}}
    const char* payload;
};

struct NestedBorrow {
    std::span<const char> view;
};

struct SAFECPP_SHARD_MESSAGE BadNestedViewMessage {
    // expected-warning@+1 {{[shard] transferable message embeds borrowed view field 'nested.view'}}
    NestedBorrow nested;
};

struct SAFECPP_SHARD_MESSAGE BadShardLocalMessage {
    // expected-warning@+1 {{[shard] transferable message embeds shard-local field 'cache'}}
    LocalCache cache;
};

struct NestedPtr {
    int* p;
};

void instantiate_bad_envelope() {
    // expected-warning@+1 {{[shard] transferable message embeds raw pointer or reference field 'payload_.p'}}
    safecpp::shard_message<NestedPtr> msg;
    (void)msg;
}

// expected-warning@+1 {{[shard] shard-local object 'shared_cache' cannot have shared global or static storage}}
LocalCache shared_cache;

// thread_local shard-local state is allowed.
thread_local LocalCache per_thread_cache;

void good_local_and_envelope() {
    safecpp::shard_local<int> local(safecpp::shard_id::constant<1>(), 42);
    safecpp::shard_message<GoodMessage> msg;
    (void)local;
    (void)msg;
}

}  // namespace shard_cases
