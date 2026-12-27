#pragma once

#include "safecpp/integer_types.h"

// SAFECPP_BOUNDED_RECURSION marks a function that must satisfy a CFG-checked
// bounded recursion proof (it never waives stack-safety recursion checks).
// SAFECPP_MAX_RECURSION_DEPTH(N) additionally validates compile-time
// recursion_budget<M> and ascending depth bounds against positive integer N.
#if defined(__clang__)
#define SAFECPP_MAX_RECURSION_DEPTH(N) \
    [[clang::annotate("safecpp.max_recursion_depth:" #N)]]
#define SAFECPP_BOUNDED_RECURSION [[clang::annotate("safecpp.bounded_recursion")]]
#define SAFECPP_ALLOW_LARGE_STACK_FRAME [[clang::annotate("safecpp.allow_large_stack_frame")]]
#else
#define SAFECPP_MAX_RECURSION_DEPTH(N)
#define SAFECPP_BOUNDED_RECURSION
#define SAFECPP_ALLOW_LARGE_STACK_FRAME
#endif

namespace safecpp {

// Freestanding bounded recursion budget (C++14+):
//   - Stores remaining recursion depth in [0, MaxDepth].
//   - Default-constructs to the exhausted state (remaining == 0, fail-closed).
//   - Cannot convert across distinct MaxDepth values or enlarge an existing budget.
//   - try_descend() returns false when exhausted; otherwise writes a strictly
//     smaller child budget (remaining - 1) into *next.
template <u32 MaxDepth>
class recursion_budget {
    static_assert(MaxDepth > 0 && MaxDepth <= 1024,
                  "safecpp::recursion_budget MaxDepth must be in [1, 1024]");

    u32 remaining_;

    explicit constexpr recursion_budget(u32 remaining) noexcept : remaining_(remaining) {}

public:
    constexpr recursion_budget() noexcept : remaining_(0) {}
    constexpr recursion_budget(const recursion_budget&) noexcept = default;
    constexpr recursion_budget& operator=(const recursion_budget&) noexcept = default;

    // Construct a root budget at compile-time MaxDepth (call at non-recursive entry points).
    SAFECPP_NODISCARD static constexpr recursion_budget root() noexcept {
        return recursion_budget(MaxDepth);
    }

    // Fail-closed construction from a runtime limit in [0, MaxDepth].
    // Returns false and leaves *out exhausted when out is null or limit > MaxDepth.
    SAFECPP_NODISCARD static constexpr bool try_create(u32 limit,
                                                       recursion_budget* out) noexcept {
        if (out == nullptr) return false;
        if (limit > MaxDepth) {
            out->remaining_ = 0;
            return false;
        }
        out->remaining_ = limit;
        return true;
    }

    // Produce a strictly smaller budget (remaining - 1) into *next.
    // Returns false and leaves *next exhausted when next is null or budget is exhausted.
    SAFECPP_NODISCARD constexpr bool try_descend(recursion_budget* next) const noexcept {
        if (next == nullptr) return false;
        if (remaining_ == 0) {
            next->remaining_ = 0;
            return false;
        }
        next->remaining_ = remaining_ - 1;
        return true;
    }

    SAFECPP_NODISCARD constexpr u32 remaining() const noexcept { return remaining_; }
    SAFECPP_NODISCARD constexpr bool exhausted() const noexcept { return remaining_ == 0; }
    SAFECPP_NODISCARD static constexpr u32 max_depth() noexcept { return MaxDepth; }
};

template <u32 MaxDepth>
using depth_budget = recursion_budget<MaxDepth>;

// Explicit RAII depth-counter guard for call sites that track recursion depth
// in a caller-owned counter (for example, a shard-local u32 field).
class recursion_guard {
    u32* counter_;
    bool active_;

    recursion_guard(u32* counter, bool active) noexcept : counter_(counter), active_(active) {}

public:
    recursion_guard() noexcept : counter_(nullptr), active_(false) {}
    recursion_guard(const recursion_guard&) = delete;
    recursion_guard& operator=(const recursion_guard&) = delete;
    recursion_guard(recursion_guard&& other) noexcept
        : counter_(other.counter_), active_(other.active_) {
        other.counter_ = nullptr;
        other.active_ = false;
    }
    recursion_guard& operator=(recursion_guard&&) = delete;

    ~recursion_guard() noexcept {
        if (active_ && counter_ != nullptr && *counter_ > 0) {
            --(*counter_);
        }
    }

    SAFECPP_NODISCARD static recursion_guard try_enter(u32* counter, u32 max_depth) noexcept {
        if (counter == nullptr || *counter >= max_depth) {
            return recursion_guard{};
        }
        ++(*counter);
        return recursion_guard(counter, true);
    }

    SAFECPP_NODISCARD bool entered() const noexcept { return active_; }
    SAFECPP_NODISCARD explicit operator bool() const noexcept { return active_; }
};

}  // namespace safecpp
