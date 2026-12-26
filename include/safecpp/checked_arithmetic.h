#pragma once

#ifndef SAFECPP_NODISCARD
#if defined(__has_cpp_attribute) && __cplusplus >= 201703L
#if __has_cpp_attribute(nodiscard) >= 201603L
#define SAFECPP_NODISCARD [[nodiscard]]
#endif
#endif
#ifndef SAFECPP_NODISCARD
#if defined(__GNUC__) || defined(__clang__)
#define SAFECPP_NODISCARD __attribute__((warn_unused_result))
#else
#define SAFECPP_NODISCARD
#endif
#endif
#endif

namespace safecpp {

// Return true if the mathematical result does not fit in Result. Like the
// compiler builtins, these operations always write the result bits. Callers
// must handle overflow before using the output as an exact value.
template <typename Left, typename Right, typename Result>
SAFECPP_NODISCARD [[gnu::always_inline]] constexpr bool add_overflow(Left left,
                                                                     Right right,
                                                                     Result* out) {
    return __builtin_add_overflow(left, right, out);
}

template <typename Left, typename Right, typename Result>
SAFECPP_NODISCARD [[gnu::always_inline]] constexpr bool sub_overflow(Left left,
                                                                     Right right,
                                                                     Result* out) {
    return __builtin_sub_overflow(left, right, out);
}

template <typename Left, typename Right, typename Result>
SAFECPP_NODISCARD [[gnu::always_inline]] constexpr bool mul_overflow(Left left,
                                                                     Right right,
                                                                     Result* out) {
    return __builtin_mul_overflow(left, right, out);
}

// Accumulate an exact result. A failed addition leaves the counter unchanged.
template <typename Result, typename Increment>
SAFECPP_NODISCARD [[gnu::always_inline]] constexpr bool try_add_to(Result* total,
                                                                   Increment increment) {
    Result next{};
    if (add_overflow(*total, increment, &next)) return false;
    *total = next;
    return true;
}

// Subtract an exact amount, preserving the original counter on rejection.
template <typename Result, typename Decrement>
SAFECPP_NODISCARD [[gnu::always_inline]] constexpr bool try_subtract_from(Result* total,
                                                                          Decrement decrement) {
    Result next{};
    if (sub_overflow(*total, decrement, &next)) return false;
    *total = next;
    return true;
}

#if defined(__cpp_concepts) && __cpp_concepts >= 201907L

namespace detail {
__extension__ using unsigned_int128_t = unsigned __int128;

template <typename T>
concept WrappingInteger = __is_same(T, unsigned char) || __is_same(T, unsigned short) ||
                          __is_same(T, unsigned int) || __is_same(T, unsigned long) ||
                          __is_same(T, unsigned long long) || __is_same(T, unsigned_int128_t);
}  // namespace detail

template <detail::WrappingInteger T>
class ModularBits;

template <typename Tag, detail::WrappingInteger T>
class WrapSeq;

template <detail::WrappingInteger T>
class TelemetryCounter;

namespace detail {
// Restrict raw modular arithmetic primitives to the typed modular domain
// wrappers so arbitrary lengths, offsets, or capacities cannot call them.
class ModularAccess {
    template <WrappingInteger T>
    friend class ::safecpp::ModularBits;
    template <typename Tag, WrappingInteger T>
    friend class ::safecpp::WrapSeq;
    template <WrappingInteger T>
    friend class ::safecpp::TelemetryCounter;

    template <WrappingInteger T>
    [[nodiscard, gnu::always_inline]] static constexpr T add(T left, T right) {
        T result{};
        [[maybe_unused]] const bool wrapped = __builtin_add_overflow(left, right, &result);
        return result;
    }

    template <WrappingInteger T>
    [[nodiscard, gnu::always_inline]] static constexpr T sub(T left, T right) {
        T result{};
        [[maybe_unused]] const bool wrapped = __builtin_sub_overflow(left, right, &result);
        return result;
    }

    template <WrappingInteger T>
    [[nodiscard, gnu::always_inline]] static constexpr T mul(T left, T right) {
        T result{};
        [[maybe_unused]] const bool wrapped = __builtin_mul_overflow(left, right, &result);
        return result;
    }

    template <unsigned Shift, WrappingInteger T>
        requires(Shift < sizeof(T) * __CHAR_BIT__)
    [[nodiscard, gnu::always_inline]] static constexpr T shift_left(T value) {
        const T factor = T{1} << Shift;
        return mul(value, factor);
    }
};
}  // namespace detail

#endif  // defined(__cpp_concepts) && __cpp_concepts >= 201907L

}  // namespace safecpp
