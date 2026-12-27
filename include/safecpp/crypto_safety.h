#pragma once

#include "safecpp/sensitive_context.h"

#if defined(__clang__)
#define SAFECPP_CONSTANT_TIME [[clang::annotate("safecpp.constant_time")]]
#define SAFECPP_SECURE_ZERO [[clang::annotate("safecpp.secure_zero")]]
#else
#define SAFECPP_CONSTANT_TIME
#define SAFECPP_SECURE_ZERO
#endif

namespace safecpp {

namespace detail {

template <typename T>
struct is_ct_unsigned {
    static constexpr bool value = false;
};
template <>
struct is_ct_unsigned<unsigned char> {
    static constexpr bool value = true;
};
template <>
struct is_ct_unsigned<unsigned short> {
    static constexpr bool value = true;
};
template <>
struct is_ct_unsigned<unsigned int> {
    static constexpr bool value = true;
};
template <>
struct is_ct_unsigned<unsigned long> {
    static constexpr bool value = true;
};
template <>
struct is_ct_unsigned<unsigned long long> {
    static constexpr bool value = true;
};

template <typename T>
struct is_const_type {
    static constexpr bool value = false;
};
template <typename T>
struct is_const_type<const T> {
    static constexpr bool value = true;
};

template <typename T>
struct is_pointer_type {
    static constexpr bool value = false;
};
template <typename T>
struct is_pointer_type<T*> {
    static constexpr bool value = true;
};
template <typename T>
struct is_pointer_type<T* const> {
    static constexpr bool value = true;
};
template <typename T>
struct is_pointer_type<T* volatile> {
    static constexpr bool value = true;
};
template <typename T>
struct is_pointer_type<T* const volatile> {
    static constexpr bool value = true;
};

struct crypto_access {
    template <typename Tag>
    static constexpr const u8* data(const sensitive_value<Tag>& v) noexcept {
        return v.data_;
    }

    template <size_t Capacity>
    static constexpr const u8* bytes(const secret_buffer<Capacity>& buf) noexcept {
        return buf.bytes_;
    }
};

}  // namespace detail

// Freestanding constant-time comparison, branchless selection, and DSE-safe
// secret erasure primitives (C++14+, zero C++ stdlib, no exceptions/RTTI).

SAFECPP_CONSTANT_TIME SAFECPP_NODISCARD inline bool constant_time_equal(const u8* a,
                                                                        const u8* b,
                                                                        size_t len) noexcept {
    if (len == 0) return true;
    if (a == nullptr || b == nullptr) return false;
    u32 diff = 0;
    for (size_t i = 0; i < len; ++i) {
        diff |= static_cast<u32>(a[i] ^ b[i]);
        __asm__ volatile("" : "+r"(diff) : : "memory");
    }
    __asm__ volatile("" : "+r"(diff) : : "memory");
    return ((diff - 1u) >> 31) != 0u;
}

template <size_t N>
SAFECPP_CONSTANT_TIME SAFECPP_NODISCARD inline bool constant_time_equal(
    const u8 (&a)[N],
    const u8 (&b)[N]) noexcept {
    return constant_time_equal(static_cast<const u8*>(a), static_cast<const u8*>(b), N);
}

// Compares two sensitive_value views with the same Tag. Length mismatches return
// early because sensitive_value::size() is public metadata; use secret_buffer<N>
// when secret length itself must not leak via early return.
template <typename Tag>
SAFECPP_CONSTANT_TIME SAFECPP_NODISCARD inline bool constant_time_equal(
    const sensitive_value<Tag>& a,
    const sensitive_value<Tag>& b) noexcept {
    const size_t len_a = a.size();
    const size_t len_b = b.size();
    if (len_a != len_b) return false;
    return constant_time_equal(detail::crypto_access::data(a), detail::crypto_access::data(b),
                               len_a);
}

template <size_t N>
SAFECPP_CONSTANT_TIME SAFECPP_NODISCARD inline bool constant_time_equal(
    const secret_buffer<N>& a,
    const secret_buffer<N>& b) noexcept {
    const size_t len_diff = a.size() ^ b.size();
    const bool bytes_eq =
        constant_time_equal(detail::crypto_access::bytes(a), detail::crypto_access::bytes(b), N);
    size_t combined = len_diff | static_cast<size_t>(!bytes_eq);
    __asm__ volatile("" : "+r"(combined) : : "memory");
    return combined == 0;
}

SAFECPP_CONSTANT_TIME SAFECPP_NODISCARD inline bool constant_time_is_zero(const u8* data,
                                                                          size_t len) noexcept {
    if (len == 0) return true;
    if (data == nullptr) return false;
    u32 acc = 0;
    for (size_t i = 0; i < len; ++i) {
        acc |= static_cast<u32>(data[i]);
        __asm__ volatile("" : "+r"(acc) : : "memory");
    }
    __asm__ volatile("" : "+r"(acc) : : "memory");
    return ((acc - 1u) >> 31) != 0u;
}

template <size_t N>
SAFECPP_CONSTANT_TIME SAFECPP_NODISCARD inline bool constant_time_is_zero(
    const u8 (&data)[N]) noexcept {
    return constant_time_is_zero(static_cast<const u8*>(data), N);
}

template <size_t N>
SAFECPP_CONSTANT_TIME SAFECPP_NODISCARD inline bool constant_time_is_zero(
    const secret_buffer<N>& buf) noexcept {
    const size_t len = buf.size();
    const bool bytes_zero = constant_time_is_zero(detail::crypto_access::bytes(buf), N);
    size_t combined = len | static_cast<size_t>(!bytes_zero);
    __asm__ volatile("" : "+r"(combined) : : "memory");
    return combined == 0;
}

template <typename T, typename = typename detail::enable_if<detail::is_ct_unsigned<T>::value>::type>
SAFECPP_CONSTANT_TIME SAFECPP_NODISCARD inline T constant_time_select(bool cond,
                                                                      T a,
                                                                      T b) noexcept {
    u64 flag = static_cast<u64>(cond);
    __asm__ volatile("" : "+r"(flag) : : "memory");
    const u64 mask = u64{0} - flag;
    const u64 av = static_cast<u64>(a);
    const u64 bv = static_cast<u64>(b);
    u64 res = bv ^ (mask & (av ^ bv));
    __asm__ volatile("" : "+r"(res) : : "memory");
    return static_cast<T>(res);
}

SAFECPP_SECURE_ZERO inline void secure_zero(void* ptr, size_t len) noexcept {
    explicit_zero(static_cast<u8*>(ptr), len);
}

template <typename T,
          typename = typename detail::enable_if<!detail::is_const_type<T>::value &&
                                                !detail::is_pointer_type<T>::value>::type>
SAFECPP_SECURE_ZERO inline void secure_zero_object(T& obj) noexcept {
    explicit_zero(
        static_cast<u8*>(const_cast<void*>(static_cast<const volatile void*>(__builtin_addressof(obj)))),
        sizeof(T));
}

}  // namespace safecpp
