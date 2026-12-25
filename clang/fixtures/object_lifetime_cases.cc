#include "safecpp/object_lifetime.h"

#include <cstddef>
#include <cstring>

extern "C" {
void bzero(void*, size_t);
void bcopy(const void*, void*, size_t);
}

namespace lifetime_cases {

struct TrivialHeader {
    safecpp::u32 magic;
    safecpp::u32 length;
};

struct alignas(8) AlignedHeader {
    safecpp::u64 id;
    safecpp::u64 flags;
};

struct NonTrivialOwner {
    int fd = -1;
    ~NonTrivialOwner() {}
};

struct PolymorphicBase {
    virtual ~PolymorphicBase() = default;
    int tag = 0;
};

struct BufferHolder {
    alignas(8) unsigned char aligned[16];
    unsigned char small[4];
};

// Opaque C callback void* context casts must NOT trigger false positives.
NonTrivialOwner* good_c_callback_void_ctx(void* user_ctx) {
    auto* a = reinterpret_cast<NonTrivialOwner*>(user_ctx);
    auto* b = (NonTrivialOwner*)user_ctx;
    return a ? a : b;
}

void good_trivial_byte_ops(BufferHolder& holder) {
    TrivialHeader a{1, 2}, b{0, 0};
    std::memcpy(&b, &a, sizeof(TrivialHeader));
    std::memmove(&b, &a, sizeof(TrivialHeader));
    std::memset(&b, 0, sizeof(TrivialHeader));
    __builtin_memcpy(&b, &a, sizeof(TrivialHeader));
    bzero(&b, sizeof(TrivialHeader));
    bcopy(&a, &b, sizeof(TrivialHeader));

    alignas(TrivialHeader) safecpp::u8 aligned_buf[sizeof(TrivialHeader)]{};
    auto* p = reinterpret_cast<TrivialHeader*>(aligned_buf);
    (void)p;

    // Aligned offset inside an aligned byte buffer is accepted.
    alignas(8) std::byte std_bytes[24]{};
    auto* at_zero = reinterpret_cast<AlignedHeader*>(std_bytes);
    auto* at_eight = reinterpret_cast<AlignedHeader*>(std_bytes + 8);
    (void)at_zero;
    (void)at_eight;

    auto* holder_hdr = reinterpret_cast<AlignedHeader*>(holder.aligned);
    (void)holder_hdr;

    auto* safe = safecpp::try_start_lifetime_as<TrivialHeader>(aligned_buf, sizeof(aligned_buf));
    (void)safe;

    safecpp::typed_slot<NonTrivialOwner> slot;
    if (slot.try_emplace(NonTrivialOwner{42})) {
        (void)slot.try_get();
        (void)slot.try_destroy();
    }
}

template <typename T>
void template_copy(T& dst, const T& src) {
    // expected-warning@+1 {{[lifetime] bytewise copy of non-trivially-copyable type}}
    std::memcpy(&dst, &src, sizeof(T));
}

void instantiate_template_copy() {
    TrivialHeader ta{1, 2}, tb{3, 4};
    template_copy(ta, tb);  // Trivial: clean!
    NonTrivialOwner na{1}, nb{2};
    template_copy(na, nb);  // Non-trivial: flagged!
}

void bad_nontrivial_byte_ops() {
    NonTrivialOwner a{1}, b{2};
    // expected-warning@+1 {{[lifetime] bytewise copy of non-trivially-copyable type}}
    std::memcpy(&b, &a, sizeof(NonTrivialOwner));
    // expected-warning@+1 {{[lifetime] bytewise copy of non-trivially-copyable type}}
    std::memmove(&b, &a, sizeof(NonTrivialOwner));
    // expected-warning@+1 {{[lifetime] bytewise copy of non-trivially-copyable type}}
    __builtin_memcpy(&b, &a, sizeof(NonTrivialOwner));
    // expected-warning@+1 {{[lifetime] bytewise copy of non-trivially-copyable type}}
    bcopy(&a, &b, sizeof(NonTrivialOwner));
    // expected-warning@+1 {{[lifetime] bytewise fill of non-trivially-copyable or polymorphic type}}
    std::memset(&b, 0, sizeof(NonTrivialOwner));
    // expected-warning@+1 {{[lifetime] bytewise fill of non-trivially-copyable or polymorphic type}}
    bzero(&b, sizeof(NonTrivialOwner));
    // Casting through void* does not bypass the gate.
    // expected-warning@+1 {{[lifetime] bytewise copy of non-trivially-copyable type}}
    std::memcpy(static_cast<void*>(&b), static_cast<const void*>(&a), sizeof(NonTrivialOwner));

    PolymorphicBase poly;
    // expected-warning@+1 {{[lifetime] bytewise fill of non-trivially-copyable or polymorphic type}}
    std::memset(&poly, 0, sizeof(PolymorphicBase));
}

void bad_overrun_byte_ops(BufferHolder& holder) {
    TrivialHeader a{1, 2}, b{0, 0};
    // expected-warning@+2 {{[lifetime] bytewise operation size exceeds destination storage}}
    // expected-warning@+1 {{[lifetime] bytewise operation size exceeds source storage}}
    std::memcpy(&b, &a, sizeof(TrivialHeader) + 4);
    safecpp::u8 small[4]{};
    // expected-warning@+1 {{[lifetime] bytewise operation size exceeds destination storage}}
    std::memset(small, 0, 8);
    // Member array overrun + reversed bcopy argument order.
    safecpp::u8 eight[8]{};
    // expected-warning@+1 {{[lifetime] bytewise operation size exceeds destination storage}}
    bcopy(eight, holder.small, 8);
    // expected-warning@+1 {{[lifetime] bytewise operation size exceeds source storage}}
    bcopy(holder.small, eight, 8);
}

void bad_raw_storage_casts(BufferHolder& holder) {
    alignas(NonTrivialOwner) unsigned char raw_owner[sizeof(NonTrivialOwner)]{};
    // expected-warning@+1 {{[lifetime] raw storage cast to non-implicit-lifetime type}}
    auto* owner = reinterpret_cast<NonTrivialOwner*>(raw_owner);
    (void)owner;

    // Routing raw byte array through void* must still be rejected.
    // expected-warning@+1 {{[lifetime] raw storage cast to non-implicit-lifetime type}}
    auto* owner_via_void = reinterpret_cast<NonTrivialOwner*>(static_cast<void*>(raw_owner));
    (void)owner_via_void;

    unsigned char unaligned[sizeof(TrivialHeader)]{};
    // expected-warning@+1 {{[lifetime] raw storage cast from under-aligned storage to}}
    auto* hdr = reinterpret_cast<TrivialHeader*>(unaligned);
    (void)hdr;

    // Unaligned constant offset inside an aligned buffer.
    alignas(8) unsigned char aligned_big[32]{};
    // expected-warning@+1 {{[lifetime] raw storage cast from under-aligned storage to}}
    auto* misaligned_off = reinterpret_cast<AlignedHeader*>(aligned_big + 1);
    (void)misaligned_off;
    // expected-warning@+1 {{[lifetime] raw storage cast from under-aligned storage to}}
    auto* misaligned_sub = reinterpret_cast<AlignedHeader*>(&aligned_big[2]);
    (void)misaligned_sub;

    // Aligned offset but insufficient remaining bytes.
    // expected-warning@+1 {{[lifetime] raw storage cast from undersized storage to}}
    auto* tail_too_small = reinterpret_cast<AlignedHeader*>(aligned_big + 24);
    (void)tail_too_small;

    alignas(TrivialHeader) unsigned char undersized[sizeof(TrivialHeader) - 1]{};
    // expected-warning@+1 {{[lifetime] raw storage cast from undersized storage to}}
    auto* small_hdr = (TrivialHeader*)undersized;
    (void)small_hdr;

    // Member byte array undersized.
    // expected-warning@+1 {{[lifetime] raw storage cast from undersized storage to}}
    auto* member_small = reinterpret_cast<TrivialHeader*>(holder.small);
    (void)member_small;
}

}  // namespace lifetime_cases
