#include <inttypes.h>
#include <stdio.h>

#include "safecpp/bounded_io.h"
#include "safecpp/checked_arithmetic.h"
#include "safecpp/cstring_view.h"
#include "safecpp/integer_conversion.h"
#include "safecpp/integer_conversion_base.h"

namespace {

using safecpp::i64;
using safecpp::u16;
using safecpp::u32;
using safecpp::u64;
using safecpp::u8;

constexpr u64 kInt64MaxU64 = 0x7fffffffffffffffULL;
constexpr u64 kInt64MinU64 = 0x8000000000000000ULL;

constexpr u64 kU64EdgeValues[] = {
    0ULL,
    1ULL,
    2ULL,
    7ULL,
    0x7fffffffULL,
    0x80000000ULL,
    0xffffffffULL,
    0x100000000ULL,
    0x7ffffffffffffffeULL,
    kInt64MaxU64,
    kInt64MinU64,
    0x8000000000000001ULL,
    0xfffffffffffffffeULL,
    0xffffffffffffffffULL,
};

u64 i64_to_u64_bits(i64 value) {
    return static_cast<u64>(value);
}

template <i64 Max>
void emit_try_u64_to_i64() {
    for (u64 v : kU64EdgeValues) {
        i64 out = 0;
        if (safecpp::try_u64_to_i64<Max>(v, &out)) {
            printf("try_u64_to_i64\t%" PRIu64 "\t%" PRIu64 "\tSOME %" PRIu64 "\n",
                   static_cast<u64>(Max), v, i64_to_u64_bits(out));
        } else {
            printf("try_u64_to_i64\t%" PRIu64 "\t%" PRIu64 "\tNONE\n",
                   static_cast<u64>(Max), v);
        }
    }
}

}  // namespace

int main() {
    // 1. try_u64_to_i64<INT64_MAX>, <100>, <0>
    emit_try_u64_to_i64<INT64_MAX>();
    emit_try_u64_to_i64<100>();
    emit_try_u64_to_i64<0>();

    // 2. try_signed_magnitude
    constexpr bool kNegs[] = {false, true};
    for (bool neg : kNegs) {
        for (u64 mag : kU64EdgeValues) {
            i64 out = 0;
            if (safecpp::try_signed_magnitude(mag, neg, &out)) {
                printf("try_signed_magnitude\t%" PRIu64 "\t%s\tSOME %" PRIu64 "\n",
                       mag, neg ? "true" : "false", i64_to_u64_bits(out));
            } else {
                printf("try_signed_magnitude\t%" PRIu64 "\t%s\tNONE\n",
                       mag, neg ? "true" : "false");
            }
        }
    }

    // 3. fits_bytes<i64> (64-bit size_t)
    constexpr u64 kAvailValues[] = {0ULL, 1ULL, 64ULL, kInt64MaxU64, 0xffffffffffffffffULL};
    for (u64 c_bits : kU64EdgeValues) {
        const i64 c = static_cast<i64>(c_bits);
        for (u64 avail : kAvailValues) {
            const bool ok = safecpp::detail::fits_bytes(c, static_cast<size_t>(avail));
            printf("fits_bytes_i64\t%" PRIu64 "\t%" PRIu64 "\t%s\n",
                   c_bits, avail, ok ? "true" : "false");
        }
    }

    // 4. try_add_to / try_subtract_from on u64
    constexpr u64 kAddA[] = {
        0ULL, 1ULL, kInt64MaxU64, kInt64MinU64, 0xfffffffffffffffeULL, 0xffffffffffffffffULL,
    };
    constexpr u64 kAddB[] = {
        0ULL, 1ULL, 2ULL, kInt64MaxU64, kInt64MinU64, 0xffffffffffffffffULL,
    };
    for (u64 a : kAddA) {
        for (u64 b : kAddB) {
            u64 sum = a;
            if (safecpp::try_add_to(&sum, b)) {
                printf("try_add_u64\t%" PRIu64 "\t%" PRIu64 "\tSOME %" PRIu64 "\n", a, b, sum);
            } else {
                printf("try_add_u64\t%" PRIu64 "\t%" PRIu64 "\tNONE\n", a, b);
            }

            u64 diff = a;
            if (safecpp::try_subtract_from(&diff, b)) {
                printf("try_sub_u64\t%" PRIu64 "\t%" PRIu64 "\tSOME %" PRIu64 "\n", a, b, diff);
            } else {
                printf("try_sub_u64\t%" PRIu64 "\t%" PRIu64 "\tNONE\n", a, b);
            }
        }
    }

    // 5. bounded_cstring_writer append guard (cap, len, n)
    constexpr u64 kCaps[] = {0ULL, 1ULL, 4ULL, 16ULL};
    constexpr u64 kLens[] = {0ULL, 1ULL, 3ULL, 15ULL};
    constexpr u64 kAppendNs[] = {
        0ULL, 1ULL, 2ULL, 3ULL, 16ULL, kInt64MaxU64, 0xffffffffffffffffULL,
    };
    const char src[16] = {
        'a', 'a', 'a', 'a', 'a', 'a', 'a', 'a',
        'a', 'a', 'a', 'a', 'a', 'a', 'a', 'a',
    };
    for (u64 cap : kCaps) {
        for (u64 len : kLens) {
            char buf[16] = {};
            safecpp::bounded_cstring_writer w0(buf, static_cast<size_t>(cap));
            if (w0.is_valid() && len <= w0.capacity()) {
                for (u64 n : kAppendNs) {
                    char case_buf[16] = {};
                    safecpp::bounded_cstring_writer w(case_buf, static_cast<size_t>(cap));
                    for (u64 i = 0; i < len; ++i) {
                        if (!w.try_push_char('x')) return 2;
                    }
                    const bool ok = w.try_append_chars(src, static_cast<size_t>(n));
                    printf("writer_can_append\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%s\n",
                           cap, len, n, ok ? "true" : "false");
                }
            } else if (!w0.is_valid() && len == 0ULL) {
                constexpr u64 kInvalidNs[] = {0ULL, 1ULL};
                for (u64 n : kInvalidNs) {
                    char case_buf[16] = {};
                    safecpp::bounded_cstring_writer w(case_buf, static_cast<size_t>(cap));
                    const bool ok = w.try_append_chars(src, static_cast<size_t>(n));
                    printf("writer_can_append\t%" PRIu64 "\t0\t%" PRIu64 "\t%s\n",
                           cap, n, ok ? "true" : "false");
                }
            }
        }
    }

    // 6. Big-endian byte decoders
    const u8 be_bytes[8] = {0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef};
    const u8 be16_bytes[2] = {0x12, 0x34};
    const u8 be32_bytes[4] = {0x12, 0x34, 0x56, 0x78};
    u16 v16 = 0;
    u32 v32 = 0;
    u64 v64 = 0;
    safecpp::bounded_reader r16(be16_bytes);
    safecpp::bounded_reader r32(be32_bytes);
    safecpp::bounded_reader r64(be_bytes);
    if (!r16.try_read_be16(&v16) || !r32.try_read_be32(&v32) || !r64.try_read_be64(&v64)) {
        return 3;
    }
    printf("read_be16\t%" PRIu32 "\n", static_cast<u32>(v16));
    printf("read_be32\t%" PRIu32 "\n", v32);
    printf("read_be64\t%" PRIu64 "\n", v64);
    return 0;
}
