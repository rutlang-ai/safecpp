#include "safecpp/object_lifetime.h"

#include <stddef.h>

extern "C" {
void* memcpy(void*, const void*, size_t);
void* memmove(void*, const void*, size_t);
void* memset(void*, int, size_t);
void bzero(void*, size_t);
}

namespace lifetime_cases {

struct TrivialHeader {
    safecpp::u32 magic;
    safecpp::u32 length;
};

struct NonTrivialOwner {
    int fd = -1;
    ~NonTrivialOwner() {}
};

struct PolymorphicBase {
    virtual ~PolymorphicBase() = default;
    int tag = 0;
};

void good_trivial_byte_ops() {
    TrivialHeader a{1, 2}, b{0, 0};
    memcpy(&b, &a, sizeof(TrivialHeader));
    memmove(&b, &a, sizeof(TrivialHeader));
    memset(&b, 0, sizeof(TrivialHeader));
    bzero(&b, sizeof(TrivialHeader));

    alignas(TrivialHeader) safecpp::u8 aligned_buf[sizeof(TrivialHeader)]{};
    auto* p = reinterpret_cast<TrivialHeader*>(aligned_buf);
    (void)p;

    auto* safe = safecpp::try_start_lifetime_as<TrivialHeader>(aligned_buf, sizeof(aligned_buf));
    (void)safe;

    safecpp::typed_slot<NonTrivialOwner> slot;
    if (slot.try_emplace(NonTrivialOwner{42})) {
        (void)slot.try_get();
        (void)slot.try_destroy();
    }
}

void bad_nontrivial_byte_ops() {
    NonTrivialOwner a{1}, b{2};
    // expected-warning@+1 {{[lifetime] bytewise copy of non-trivially-copyable type}}
    memcpy(&b, &a, sizeof(NonTrivialOwner));
    // expected-warning@+1 {{[lifetime] bytewise copy of non-trivially-copyable type}}
    memmove(&b, &a, sizeof(NonTrivialOwner));
    // expected-warning@+1 {{[lifetime] bytewise fill of non-trivially-copyable or polymorphic type}}
    memset(&b, 0, sizeof(NonTrivialOwner));
    // expected-warning@+1 {{[lifetime] bytewise fill of non-trivially-copyable or polymorphic type}}
    bzero(&b, sizeof(NonTrivialOwner));

    // expected-warning@+1 {{[lifetime] bytewise copy of non-trivially-copyable type}}
    memcpy(static_cast<void*>(&b), static_cast<const void*>(&a), sizeof(NonTrivialOwner));

    PolymorphicBase poly;
    // expected-warning@+1 {{[lifetime] bytewise fill of non-trivially-copyable or polymorphic type}}
    memset(&poly, 0, sizeof(PolymorphicBase));
}

void bad_overrun_byte_ops() {
    TrivialHeader a{1, 2}, b{0, 0};
    // expected-warning@+2 {{[lifetime] bytewise operation size exceeds destination storage}}
    // expected-warning@+1 {{[lifetime] bytewise operation size exceeds source storage}}
    memcpy(&b, &a, sizeof(TrivialHeader) + 4);
    safecpp::u8 small[4]{};
    // expected-warning@+1 {{[lifetime] bytewise operation size exceeds destination storage}}
    memset(small, 0, 8);
}

void bad_raw_storage_casts() {
    alignas(NonTrivialOwner) unsigned char raw_owner[sizeof(NonTrivialOwner)]{};
    // expected-warning@+1 {{[lifetime] raw storage cast to non-implicit-lifetime type}}
    auto* owner = reinterpret_cast<NonTrivialOwner*>(raw_owner);
    (void)owner;

    unsigned char unaligned[sizeof(TrivialHeader)]{};
    // expected-warning@+1 {{[lifetime] raw storage cast from under-aligned storage to}}
    auto* hdr = reinterpret_cast<TrivialHeader*>(unaligned);
    (void)hdr;

    alignas(TrivialHeader) unsigned char undersized[sizeof(TrivialHeader) - 1]{};
    // expected-warning@+1 {{[lifetime] raw storage cast from undersized storage to}}
    auto* small_hdr = (TrivialHeader*)undersized;
    (void)small_hdr;
}

}  // namespace lifetime_cases
