#include "safecpp/object_lifetime.h"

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

struct PacketHeader {
    u32 magic;
    u32 length;
};

struct TrackedOwner {
    int* destroy_count;
    int value;

    TrackedOwner(int* counter, int v) noexcept : destroy_count(counter), value(v) {}
    TrackedOwner(const TrackedOwner&) = delete;
    TrackedOwner& operator=(const TrackedOwner&) = delete;
    ~TrackedOwner() noexcept { ++(*destroy_count); }
};

void test_byte_load_store() {
    PacketHeader in{0x12345678u, 64u};
    u8 exact[sizeof(PacketHeader)]{};
    store_exact_bytes(exact, in);

    PacketHeader out = load_exact_bytes<PacketHeader>(exact);
    EXPECT(out.magic == 0x12345678u && out.length == 64u);

    u8 small[4]{};
    EXPECT(!try_store_bytes(small, in));
    EXPECT(!try_load_bytes(small, &out));
    EXPECT(!try_load_bytes<PacketHeader>(nullptr, sizeof(PacketHeader), &out));
    EXPECT(!try_store_bytes<PacketHeader>(nullptr, sizeof(PacketHeader), in));

    u8 padded[sizeof(PacketHeader) + 3]{};
    EXPECT(try_store_bytes(padded + 1, sizeof(PacketHeader), in));
    PacketHeader unaligned_out{0, 0};
    EXPECT(try_load_bytes(padded + 1, sizeof(PacketHeader), &unaligned_out));
    EXPECT(unaligned_out.magic == in.magic && unaligned_out.length == in.length);
}

void test_start_lifetime_as() {
    alignas(PacketHeader) u8 buf[sizeof(PacketHeader) + 4]{};
    PacketHeader orig{0xCAFEBABEu, 128u};
    EXPECT(try_store_bytes(buf, sizeof(buf), orig));

    PacketHeader* live = try_start_lifetime_as<PacketHeader>(buf, sizeof(buf));
    EXPECT(live != nullptr);
    EXPECT(live->magic == 0xCAFEBABEu && live->length == 128u);

    // Unaligned address must be rejected.
    EXPECT(try_start_lifetime_as<PacketHeader>(buf + 1, sizeof(PacketHeader)) == nullptr);
    // Undersized buffer must be rejected.
    EXPECT(try_start_lifetime_as<PacketHeader>(buf, sizeof(PacketHeader) - 1) == nullptr);
    // Null buffer must be rejected.
    EXPECT(try_start_lifetime_as<PacketHeader>(static_cast<void*>(nullptr), sizeof(PacketHeader)) ==
           nullptr);

    const PacketHeader* clive =
        try_start_lifetime_as<PacketHeader>(static_cast<const void*>(buf), sizeof(buf));
    EXPECT(clive != nullptr && clive->length == 128u);
}

void test_typed_slot() {
    int destroyed = 0;
    {
        typed_slot<TrackedOwner> slot;
        EXPECT(!slot.is_constructed());
        EXPECT(slot.try_get() == nullptr);
        EXPECT(!slot.try_destroy());

        EXPECT(slot.try_emplace(&destroyed, 99));
        EXPECT(slot.is_constructed());
        EXPECT(slot.try_get() != nullptr && slot.try_get()->value == 99);
        // Second emplace must fail while live to prevent overwriting an owner.
        EXPECT(!slot.try_emplace(&destroyed, 100));
        EXPECT(slot.try_get()->value == 99);
        EXPECT(destroyed == 0);

        EXPECT(slot.try_destroy());
        EXPECT(destroyed == 1);
        EXPECT(!slot.is_constructed());
        EXPECT(slot.try_get() == nullptr);

        // Re-construct and let RAII destructor clean up.
        EXPECT(slot.try_emplace(&destroyed, 7));
        EXPECT(slot.get_or_trap().value == 7);
    }
    EXPECT(destroyed == 2);
}

}  // namespace

int main() {
    test_byte_load_store();
    test_start_lifetime_as();
    test_typed_slot();
    return 0;
}
