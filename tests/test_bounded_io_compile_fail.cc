#include "safecpp/bounded_io.h"

using namespace safecpp;

void unchecked(i64 count) {
    u8 buffer[8]{};
    u8 bytes[4]{};
    bounded_reader reader(buffer);
    bounded_writer writer(buffer);
    // expected-error@+1 {{ignoring return value}}
    reader.try_limit(count);
    // expected-error@+1 {{ignoring return value}}
    reader.try_read(bytes, count);
    // expected-error@+1 {{ignoring return value}}
    writer.try_write(bytes, count);
}

bounded_reader dangling() {
    u8 buffer[8]{};
    // expected-error@+1 {{stack memory associated with local variable 'buffer'}}
    return bounded_reader(buffer);
}
