#include "safecpp/linear_type.h"
#include "safecpp/shard_affinity.h"

#include <array>
#include <span>
#include <string_view>

namespace shard_cases {

struct SAFECPP_SHARD_LOCAL LocalCache {
    int entries = 0;
};

struct DerivedLocalBase : safecpp::shard_local_tag {
    int x = 0;
};
struct DeepDerivedLocal : DerivedLocalBase {
    int y = 0;
};

struct SAFECPP_LEASE LeaseHandle {
    int id = 0;
};

struct SAFECPP_BORROW_GUARD GuardHandle {
    int id = 0;
};

struct SAFECPP_SHARD_MESSAGE GoodMessage {
    safecpp::u64 request_id;
    safecpp::u32 status;
    std::array<safecpp::u32, 4> counts;
};

struct SAFECPP_SHARD_MESSAGE BadPointerMessage {
    safecpp::u64 request_id;
    // expected-warning@+1 {{[shard] transferable message embeds raw pointer or reference field 'payload'}}
    const char* payload;
};

struct SAFECPP_SHARD_MESSAGE BadPointerArrayMessage {
    // expected-warning@+1 {{[shard] transferable message embeds raw pointer or reference field 'ptrs'}}
    int* ptrs[4];
};

union UnsafeUnion {
    safecpp::u64 id;
    int* raw_ptr;
};

struct SAFECPP_SHARD_MESSAGE BadUnionMessage {
    // expected-warning@+1 {{[shard] transferable message embeds raw pointer or reference field 'u.raw_ptr'}}
    UnsafeUnion u;
};

struct NestedBorrow {
    std::span<const char> view;
};

struct SAFECPP_SHARD_MESSAGE BadNestedViewMessage {
    // expected-warning@+1 {{[shard] transferable message embeds borrowed view field 'nested.view'}}
    NestedBorrow nested;
};

struct SAFECPP_SHARD_MESSAGE BadStringViewMessage {
    // expected-warning@+1 {{[shard] transferable message embeds borrowed view field 'sv'}}
    std::string_view sv;
};

struct SAFECPP_SHARD_MESSAGE BadLeaseAndGuardMessage {
    // expected-warning@+1 {{[shard] transferable message embeds borrowed view field 'lease'}}
    LeaseHandle lease;
    // expected-warning@+1 {{[shard] transferable message embeds borrowed view field 'guard'}}
    GuardHandle guard;
};

struct SAFECPP_SHARD_MESSAGE BadShardLocalMessage {
    // expected-warning@+1 {{[shard] transferable message embeds shard-local field 'cache'}}
    LocalCache cache;
    // expected-warning@+1 {{[shard] transferable message embeds shard-local field 'deep'}}
    DeepDerivedLocal deep;
};

struct NestedPtr {
    int* p;
};

struct OptInBad {
    int* hidden;
    ~OptInBad() {}
};

}  // namespace shard_cases

template <>
struct safecpp::enable_shard_transfer<shard_cases::OptInBad> {
    static constexpr bool value = true;
};

namespace shard_cases {

void instantiate_bad_envelopes() {
    // expected-warning@+1 {{[shard] transferable message embeds raw pointer or reference field 'payload_.p'}}
    safecpp::shard_message<NestedPtr> msg;
    (void)msg;

    // Even an explicit enable_shard_transfer specialization is audited for hidden pointers.
    // expected-warning@+1 {{[shard] transferable message embeds raw pointer or reference field 'payload_.hidden'}}
    safecpp::shard_message<OptInBad> opt_in;
    (void)opt_in;
}

// expected-warning@+1 {{[shard] shard-local object 'shared_cache' cannot have shared global or static storage}}
LocalCache shared_cache;

// expected-warning@+1 {{[shard] shard-local object 'shared_cache_array' cannot have shared global or static storage}}
LocalCache shared_cache_array[4];

// expected-warning@+1 {{[shard] shard-local object 'shared_cache_matrix' cannot have shared global or static storage}}
LocalCache shared_cache_matrix[2][3];

using LocalCacheArray = LocalCache[2];
// expected-warning@+1 {{[shard] shard-local object 'shared_cache_alias_array' cannot have shared global or static storage}}
LocalCacheArray shared_cache_alias_array;

// expected-warning@+1 {{[shard] shard-local object 'shared_cache_extern_array' cannot have shared global or static storage}}
extern LocalCache shared_cache_extern_array[];

// thread_local shard-local state (including arrays) is allowed.
thread_local LocalCache per_thread_cache;
thread_local LocalCache per_thread_cache_array[4];
thread_local LocalCache per_thread_cache_matrix[2][2];

void function_local_static() {
    // expected-warning@+1 {{[shard] shard-local object 'local_static' cannot have shared global or static storage}}
    static LocalCache local_static;
    // expected-warning@+1 {{[shard] shard-local object 'local_static_array' cannot have shared global or static storage}}
    static LocalCache local_static_array[4];
    // expected-warning@+1 {{[shard] shard-local object 'local_static_matrix' cannot have shared global or static storage}}
    static LocalCache local_static_matrix[2][2];
    // expected-warning@+1 {{[shard] shard-local object 'local_derived_array' cannot have shared global or static storage}}
    static DerivedLocalBase local_derived_array[2];
    thread_local LocalCache local_tls;
    thread_local LocalCache local_tls_array[4];
    (void)local_static;
    (void)local_static_array;
    (void)local_static_matrix;
    (void)local_derived_array;
    (void)local_tls;
    (void)local_tls_array;
}

void good_local_and_envelope() {
    safecpp::shard_local<int> local(safecpp::shard_id::constant<1>(), 42);
    safecpp::shard_message<GoodMessage> msg;
    (void)local;
    (void)msg;
}

struct Holder {
    LocalCache state;
};

struct DerivedFromHolder : Holder {};

struct OuterHolder {
    struct Inner {
        LocalCache caches[2];
    } inner;
};

struct StdArrayHolder {
    std::array<LocalCache, 2> caches;
};

struct AnnotatedMemberHolder {
    SAFECPP_SHARD_LOCAL int count = 0;
};

union LocalUnion {
    int id;
    LocalCache state;
};

struct PtrOnlyHolder {
    LocalCache* ptr = nullptr;
};

struct SAFECPP_SHARD_MESSAGE BadHolderMessage {
    // expected-warning@+1 {{[shard] transferable message embeds shard-local field 'holder.state'}}
    Holder holder;
};

// expected-warning@+1 {{[shard] shard-local object 'shared_holder' cannot have shared global or static storage}}
Holder shared_holder;

// expected-warning@+1 {{[shard] shard-local object 'shared_holder_array' cannot have shared global or static storage}}
Holder shared_holder_array[2];

// expected-warning@+1 {{[shard] shard-local object 'shared_extern_holder' cannot have shared global or static storage}}
extern Holder shared_extern_holder;

// expected-warning@+1 {{[shard] shard-local object 'shared_derived_holder' cannot have shared global or static storage}}
DerivedFromHolder shared_derived_holder;

// expected-warning@+1 {{[shard] shard-local object 'shared_outer_holder' cannot have shared global or static storage}}
OuterHolder shared_outer_holder;

// expected-warning@+1 {{[shard] shard-local object 'shared_std_array_holder' cannot have shared global or static storage}}
StdArrayHolder shared_std_array_holder;

// expected-warning@+1 {{[shard] shard-local object 'shared_annotated_member_holder' cannot have shared global or static storage}}
AnnotatedMemberHolder shared_annotated_member_holder;

// expected-warning@+1 {{[shard] shard-local object 'shared_local_union' cannot have shared global or static storage}}
LocalUnion shared_local_union{0};

// Pointers, thread_local storage, and stack locals containing shard-local types are allowed.
PtrOnlyHolder shared_ptr_only_holder;
thread_local Holder tls_holder;
thread_local OuterHolder tls_outer_holder;

void function_local_embedded_static() {
    // expected-warning@+1 {{[shard] shard-local object 'fn_static_holder' cannot have shared global or static storage}}
    static Holder fn_static_holder;
    // expected-warning@+1 {{[shard] shard-local object 'fn_static_outer' cannot have shared global or static storage}}
    static OuterHolder fn_static_outer[2];
    Holder stack_holder;
    thread_local Holder fn_tls_holder;
    (void)fn_static_holder;
    (void)fn_static_outer;
    (void)stack_holder;
    (void)fn_tls_holder;
}

}  // namespace shard_cases
