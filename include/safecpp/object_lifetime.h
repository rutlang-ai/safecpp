#pragma once

#include "safecpp/checked_arithmetic.h"
#include "safecpp/integer_types.h"
#include "safecpp/trap.h"

namespace safecpp {

namespace detail {

template <typename T>
inline constexpr bool is_reference_v = false;
template <typename T>
inline constexpr bool is_reference_v<T&> = true;
template <typename T>
inline constexpr bool is_reference_v<T&&> = true;

template <typename T>
inline constexpr bool is_const_v = false;
template <typename T>
inline constexpr bool is_const_v<const T> = true;

template <typename T>
inline constexpr bool is_volatile_v = false;
template <typename T>
inline constexpr bool is_volatile_v<volatile T> = true;

template <typename T>
inline constexpr bool is_void_v =
    __is_same(T, void) || __is_same(T, const void) || __is_same(T, volatile void) ||
    __is_same(T, const volatile void);

template <typename T>
inline constexpr bool is_array_v = false;
template <typename T, size_t N>
inline constexpr bool is_array_v<T[N]> = true;
template <typename T>
inline constexpr bool is_array_v<T[]> = true;

template <typename T>
inline constexpr bool is_trivially_destructible_v =
#if defined(__has_builtin) && __has_builtin(__is_trivially_destructible)
    __is_trivially_destructible(T);
#elif defined(__clang__)
    __is_trivially_destructible(T);
#else
    __has_trivial_destructor(T);
#endif

// Freestanding fallback for compilers without __builtin_is_implicit_lifetime
// (e.g., GCC 14 / Clang 22). Approximates C++23 [basic.types.general]/9 and
// [class.prop]/14 conservatively without requiring the C++ standard library:
// - scalars (non-void, non-reference, non-array, non-class, non-union, non-function)
// - bounded arrays recursively by element type
// - aggregates with a trivial, non-deleted destructor (conservative when no
//   builtin exists to distinguish deleted vs user-provided destructors)
// - classes/unions with a trivial, non-deleted destructor and at least one
//   accessible trivial constructor
template <typename T>
inline constexpr bool is_scalar_or_enum_v =
    !is_void_v<T> && !is_reference_v<T> && !is_array_v<T> && !__is_class(T) && !__is_union(T) &&
    is_const_v<const T>;

template <typename T>
inline constexpr bool is_implicit_lifetime_fallback_v =
    is_scalar_or_enum_v<T> ||
    ((__is_class(T) || __is_union(T)) && is_trivially_destructible_v<T> &&
     (__is_aggregate(T) || __is_trivially_constructible(T) ||
      __is_trivially_constructible(T, const T&) || __is_trivially_constructible(T, T&) ||
      __is_trivially_constructible(T, T&&)));

template <typename T, size_t N>
inline constexpr bool is_implicit_lifetime_fallback_v<T[N]> = is_implicit_lifetime_fallback_v<T>;

template <typename T>
inline constexpr bool is_implicit_lifetime_v =
#if defined(__has_builtin)
#if __has_builtin(__builtin_is_implicit_lifetime)
    __builtin_is_implicit_lifetime(T);
#elif __has_builtin(__is_implicit_lifetime)
    __is_implicit_lifetime(T);
#else
    is_implicit_lifetime_fallback_v<T>;
#endif
#else
    is_implicit_lifetime_fallback_v<T>;
#endif

}  // namespace detail

// Freestanding type requirements for bytewise serialization and implicit-lifetime
// object reinterpretation. Uses portable C++23 traits and builtins (no C++ stdlib).
template <typename T>
concept TriviallyCopyableObject =
    !detail::is_reference_v<T> && !detail::is_const_v<T> && !detail::is_volatile_v<T> &&
    !detail::is_void_v<T> && __is_trivially_copyable(T) && (sizeof(T) > 0);

template <typename T>
concept ImplicitLifetimeObject = TriviallyCopyableObject<T> && detail::is_implicit_lifetime_v<T>;

template <size_t Align>
[[nodiscard]] inline bool is_aligned_to(const void* ptr) noexcept {
    static_assert(Align > 0 && (Align & (Align - 1)) == 0, "Align must be a power of two");
    if (ptr == nullptr) return false;
    return (reinterpret_cast<uintptr_t>(ptr) & (Align - 1)) == 0;
}

template <typename T>
[[nodiscard]] inline bool is_aligned_for(const void* ptr) noexcept {
    return is_aligned_to<alignof(T)>(ptr);
}

// Strict-aliasing-safe and alignment-independent byte loads and stores.
template <TriviallyCopyableObject T>
[[nodiscard]] inline bool try_load_bytes(const u8* src, size_t len, T* out) noexcept {
    if (src == nullptr || out == nullptr || len < sizeof(T)) return false;
    __builtin_memcpy(out, src, sizeof(T));
    return true;
}

template <TriviallyCopyableObject T, size_t N>
[[nodiscard]] inline bool try_load_bytes(const u8 (&src)[N], T* out) noexcept {
    if constexpr (N < sizeof(T)) {
        (void)src;
        (void)out;
        return false;
    } else {
        return try_load_bytes(src, N, out);
    }
}

template <TriviallyCopyableObject T>
[[nodiscard]] inline T load_exact_bytes(const u8 (&src)[sizeof(T)]) noexcept {
    T out{};
    __builtin_memcpy(__builtin_addressof(out), src, sizeof(T));
    return out;
}

template <TriviallyCopyableObject T>
[[nodiscard]] inline bool try_store_bytes(u8* dst, size_t len, const T& value) noexcept {
    if (dst == nullptr || len < sizeof(T)) return false;
    __builtin_memcpy(dst, __builtin_addressof(value), sizeof(T));
    return true;
}

template <TriviallyCopyableObject T, size_t N>
[[nodiscard]] inline bool try_store_bytes(u8 (&dst)[N], const T& value) noexcept {
    if constexpr (N < sizeof(T)) {
        (void)dst;
        (void)value;
        return false;
    } else {
        return try_store_bytes(dst, N, value);
    }
}

template <TriviallyCopyableObject T>
inline void store_exact_bytes(u8 (&dst)[sizeof(T)], const T& value) noexcept {
    __builtin_memcpy(dst, __builtin_addressof(value), sizeof(T));
}

// Reinterpret raw storage as an implicit-lifetime object only after verifying
// non-nullness, byte capacity, and alignment.
template <ImplicitLifetimeObject T>
[[nodiscard]] inline T* try_start_lifetime_as(void* storage, size_t len) noexcept {
    if (storage == nullptr || len < sizeof(T) || !is_aligned_for<T>(storage)) return nullptr;
    __builtin_memmove(storage, storage, sizeof(T));
    return __builtin_launder(reinterpret_cast<T*>(storage));
}

// Starting an object lifetime in `const` storage is not legally possible without
// compiler/library support (e.g. C++23 std::start_lifetime_as). Callers reading
// from `const` byte buffers should use try_load_bytes<T> / load_exact_bytes<T>.
template <ImplicitLifetimeObject T>
const T* try_start_lifetime_as(const void*, size_t) = delete;

// Inline aligned storage with explicit construction-state tracking.
// Prevents treating unconstructed storage as a live object or overwriting a live
// nontrivial owner without destroying it first.
template <typename T>
class typed_slot {
    struct holder {
        T value;

        template <typename... Args>
        explicit holder(Args&&... args) noexcept(noexcept(T(static_cast<Args&&>(args)...)))
            : value(static_cast<Args&&>(args)...) {}

        static void* operator new(size_t, void* p) noexcept { return p; }
        static void operator delete(void*, void*) noexcept {}
    };

    alignas(holder) u8 storage_[sizeof(holder)];
    bool constructed_ = false;

    holder* raw_holder() noexcept {
        return __builtin_launder(reinterpret_cast<holder*>(storage_));
    }
    const holder* raw_holder() const noexcept {
        return __builtin_launder(reinterpret_cast<const holder*>(storage_));
    }

public:
    constexpr typed_slot() noexcept = default;
    typed_slot(const typed_slot&) = delete;
    typed_slot& operator=(const typed_slot&) = delete;
    typed_slot(typed_slot&&) = delete;
    typed_slot& operator=(typed_slot&&) = delete;

    ~typed_slot() noexcept { (void)try_destroy(); }

    [[nodiscard]] bool is_constructed() const noexcept { return constructed_; }

    template <typename... Args>
    [[nodiscard]] bool try_emplace(Args&&... args) noexcept(
        noexcept(T(static_cast<Args&&>(args)...))) {
        if (constructed_) return false;
        new (static_cast<void*>(storage_)) holder(static_cast<Args&&>(args)...);
        constructed_ = true;
        return true;
    }

    [[nodiscard]] bool try_destroy() noexcept {
        if (!constructed_) return false;
        raw_holder()->~holder();
        constructed_ = false;
        return true;
    }

    [[nodiscard]] T* try_get() noexcept {
        return constructed_ ? __builtin_addressof(raw_holder()->value) : nullptr;
    }

    [[nodiscard]] const T* try_get() const noexcept {
        return constructed_ ? __builtin_addressof(raw_holder()->value) : nullptr;
    }

    [[nodiscard]] T& get_or_trap() noexcept {
        if (!constructed_) SAFECPP_TRAP("typed_slot accessed before construction");
        return raw_holder()->value;
    }

    [[nodiscard]] const T& get_or_trap() const noexcept {
        if (!constructed_) SAFECPP_TRAP("typed_slot accessed before construction");
        return raw_holder()->value;
    }
};

}  // namespace safecpp
