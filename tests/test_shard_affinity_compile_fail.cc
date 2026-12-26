#include "safecpp/shard_affinity.h"

void reject_non_transferable_messages() {
    // expected-error@+1 {{constraints not satisfied for class template 'shard_message'}}
    safecpp::shard_message<int*> ptr_msg;
    (void)ptr_msg;

    // expected-error@+1 {{constraints not satisfied for class template 'shard_message'}}
    safecpp::shard_message<safecpp::shard_local<int>> local_msg;
    (void)local_msg;
}

void reject_shard_local_copy(safecpp::shard_local<int>& a) {
    // expected-error@+1 {{call to deleted constructor}}
    safecpp::shard_local<int> b(a);
    (void)b;
}
