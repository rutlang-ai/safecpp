#pragma once

#include "safecpp/linear_type.h"
#include "safecpp/range_int.h"

namespace safecpp::detail {

// Only bounded_io_span.h opts in std::span. The core needs no C++ library.
template <typename T>
inline constexpr bool is_io_span = false;

template <typename T, typename Byte>
concept IoSpan = is_io_span<T> && requires(T view) {
    static_cast<Byte*>(view.data());
};

// Compare before narrowing, including on targets with a 32-bit size_t.
template <RangeSetSource Count>
[[nodiscard]] constexpr bool fits_bytes(Count count, size_t available) {
    if constexpr (SignedAbiInteger<Count>) {
        if (count < 0) return false;
    }
    return static_cast<u64>(count) <= available;
}

template <typename Byte>
    requires(__is_same(Byte, u8) || __is_same(Byte, const u8))
class byte_cursor {
    Byte* next_;
    size_t remaining_;

    static constexpr bool reading = __is_same(Byte, const u8);

    template <typename Other, RangeSetSource Count>
    [[nodiscard]] bool transfer(Other* other, size_t extent, Count count) noexcept {
        if (!fits_bytes(count, remaining_) || !fits_bytes(count, extent)) return false;
        const auto n = static_cast<size_t>(count);
        if (n == 0) return true;  // Empty spans may have a null data pointer.
        if constexpr (reading)
            __builtin_memmove(other, next_, n);
        else
            __builtin_memmove(next_, other, n);
        next_ += n;
        remaining_ -= n;
        return true;
    }

public:
    constexpr byte_cursor() noexcept : next_(nullptr), remaining_(0) {}

    template <size_t N>
    explicit constexpr byte_cursor(Byte (&buffer SAFECPP_LIFETIMEBOUND)[N]) noexcept
        : next_(buffer), remaining_(N) {}

    template <size_t N>
    byte_cursor(Byte (&&)[N]) = delete;

    template <IoSpan<Byte> Span>
    explicit constexpr byte_cursor(Span buffer SAFECPP_LIFETIMEBOUND) noexcept
        : next_(buffer.data()), remaining_(buffer.size()) {}

    byte_cursor(const byte_cursor&) = delete;
    byte_cursor& operator=(const byte_cursor&) = delete;

    [[nodiscard]] constexpr size_t remaining() const noexcept { return remaining_; }

    // Shrink the unconsumed suffix. A failed limit never changes the cursor.
    template <RangeSetSource Count>
    [[nodiscard]] constexpr bool try_limit(Count count) noexcept {
        if (!fits_bytes(count, remaining_)) return false;
        remaining_ = static_cast<size_t>(count);
        return true;
    }

    // Advance past `count` unread/unwritten bytes without exposing raw pointer math.
    template <RangeSetSource Count>
    [[nodiscard]] constexpr bool try_skip(Count count) noexcept {
        if (!fits_bytes(count, remaining_)) return false;
        const auto n = static_cast<size_t>(count);
        if (n == 0) return true;
        next_ += n;
        remaining_ -= n;
        return true;
    }

    // Split off a bounded sub-reader of exact length `count` (e.g. DNS label or
    // MP4/TLV atom) and advance this cursor past it. Fails closed without mutation.
    template <RangeSetSource Count>
    [[nodiscard]] constexpr bool try_sub_reader(Count count, byte_cursor* out) noexcept
        requires reading
    {
        if (out == nullptr || out == this || !fits_bytes(count, remaining_)) return false;
        const auto n = static_cast<size_t>(count);
        out->next_ = next_;
        out->remaining_ = n;
        if (n > 0) {
            next_ += n;
            remaining_ -= n;
        }
        return true;
    }

    [[nodiscard]] constexpr bool try_read_u8(u8* out) noexcept requires reading {
        if (out == nullptr || remaining_ < 1) return false;
        *out = *next_;
        ++next_;
        --remaining_;
        return true;
    }

    [[nodiscard]] constexpr bool try_write_u8(u8 value) noexcept requires (!reading) {
        if (remaining_ < 1) return false;
        *next_ = value;
        ++next_;
        --remaining_;
        return true;
    }

    [[nodiscard]] constexpr bool try_read_be16(u16* out) noexcept requires reading {
        if (out == nullptr || remaining_ < 2) return false;
        *out = static_cast<u16>((static_cast<u16>(next_[0]) << 8u) | static_cast<u16>(next_[1]));
        next_ += 2;
        remaining_ -= 2;
        return true;
    }

    [[nodiscard]] constexpr bool try_read_be32(u32* out) noexcept requires reading {
        if (out == nullptr || remaining_ < 4) return false;
        *out = (static_cast<u32>(next_[0]) << 24u) | (static_cast<u32>(next_[1]) << 16u) |
               (static_cast<u32>(next_[2]) << 8u) | static_cast<u32>(next_[3]);
        next_ += 4;
        remaining_ -= 4;
        return true;
    }

    [[nodiscard]] constexpr bool try_read_be64(u64* out) noexcept requires reading {
        if (out == nullptr || remaining_ < 8) return false;
        *out = (static_cast<u64>(next_[0]) << 56u) | (static_cast<u64>(next_[1]) << 48u) |
               (static_cast<u64>(next_[2]) << 40u) | (static_cast<u64>(next_[3]) << 32u) |
               (static_cast<u64>(next_[4]) << 24u) | (static_cast<u64>(next_[5]) << 16u) |
               (static_cast<u64>(next_[6]) << 8u) | static_cast<u64>(next_[7]);
        next_ += 8;
        remaining_ -= 8;
        return true;
    }

    template <size_t N, RangeSetSource Count = size_t>
    [[nodiscard]] bool try_read(u8 (&out)[N], Count count = N) noexcept requires reading {
        return transfer(out, N, count);
    }

    template <size_t N, RangeSetSource Count = size_t>
    [[nodiscard]] bool try_write(const u8 (&in)[N], Count count = N) noexcept requires (!reading) {
        return transfer(in, N, count);
    }

    template <IoSpan<u8> Span, RangeSetSource Count>
    [[nodiscard]] bool try_read(Span out, Count count) noexcept requires reading {
        return transfer(out.data(), out.size(), count);
    }

    template <IoSpan<u8> Span>
    [[nodiscard]] bool try_read(Span out) noexcept requires reading {
        return try_read(out, out.size());
    }

    template <IoSpan<const u8> Span, RangeSetSource Count>
    [[nodiscard]] bool try_write(Span in, Count count) noexcept requires (!reading) {
        return transfer(in.data(), in.size(), count);
    }

    template <IoSpan<const u8> Span>
    [[nodiscard]] bool try_write(Span in) noexcept requires (!reading) {
        return try_write(in, in.size());
    }
};

}  // namespace safecpp::detail

namespace safecpp {

using bounded_reader = detail::byte_cursor<const u8>;
using bounded_writer = detail::byte_cursor<u8>;

}  // namespace safecpp
