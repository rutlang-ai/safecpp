#pragma once

#include "safecpp/integer_types.h"
#include "safecpp/trap.h"

#if defined(__clang__)
#define SAFECPP_CHECKED_DOWNCAST [[clang::annotate("safecpp.checked_downcast")]]
#define SAFECPP_TYPE_TAG [[clang::annotate("safecpp.type_tag")]]
#define SAFECPP_TYPE_GUARD(Derived) [[clang::annotate("safecpp.type_guard." #Derived)]]
#else
#define SAFECPP_CHECKED_DOWNCAST
#define SAFECPP_TYPE_TAG
#define SAFECPP_TYPE_GUARD(Derived)
#endif

namespace safecpp {

namespace tagged_union_detail {

template <typename T>
struct holder {
    T value;

    template <typename... Args>
    explicit holder(Args&&... args) noexcept(noexcept(T(static_cast<Args&&>(args)...)))
        : value(static_cast<Args&&>(args)...) {}

    static void* operator new(size_t, void* p) noexcept { return p; }
    static void operator delete(void*, void*) noexcept {}
};

template <typename A, typename B>
struct is_same {
    static constexpr bool value = false;
};

template <typename A>
struct is_same<A, A> {
    static constexpr bool value = true;
};

template <typename T>
struct is_integral {
    static constexpr bool value = false;
};
template <>
struct is_integral<bool> {
    static constexpr bool value = true;
};
template <>
struct is_integral<char> {
    static constexpr bool value = true;
};
template <>
struct is_integral<signed char> {
    static constexpr bool value = true;
};
template <>
struct is_integral<unsigned char> {
    static constexpr bool value = true;
};
template <>
struct is_integral<short> {
    static constexpr bool value = true;
};
template <>
struct is_integral<unsigned short> {
    static constexpr bool value = true;
};
template <>
struct is_integral<int> {
    static constexpr bool value = true;
};
template <>
struct is_integral<unsigned int> {
    static constexpr bool value = true;
};
template <>
struct is_integral<long> {
    static constexpr bool value = true;
};
template <>
struct is_integral<unsigned long> {
    static constexpr bool value = true;
};
template <>
struct is_integral<long long> {
    static constexpr bool value = true;
};
template <>
struct is_integral<unsigned long long> {
    static constexpr bool value = true;
};

template <typename T>
struct is_ref {
    static constexpr bool value = false;
};
template <typename T>
struct is_ref<T&> {
    static constexpr bool value = true;
};
template <typename T>
struct is_ref<T&&> {
    static constexpr bool value = true;
};

template <typename T>
struct is_void_ty {
    static constexpr bool value = is_same<T, void>::value || is_same<T, const void>::value ||
                                  is_same<T, volatile void>::value ||
                                  is_same<T, const volatile void>::value;
};

template <typename T>
struct remove_cv {
    using type = T;
};
template <typename T>
struct remove_cv<const T> {
    using type = T;
};
template <typename T>
struct remove_cv<volatile T> {
    using type = T;
};
template <typename T>
struct remove_cv<const volatile T> {
    using type = T;
};

template <typename T>
struct is_tag_type {
    static constexpr bool value = __is_enum(T) || is_integral<T>::value;
};

template <typename T, bool IsEnum = __is_enum(T)>
struct tag_underlying {
    using type = typename remove_cv<T>::type;
};
template <typename T>
struct tag_underlying<T, true> {
    using type = typename remove_cv<__underlying_type(typename remove_cv<T>::type)>::type;
};

template <typename T, bool Valid = is_tag_type<T>::value>
struct is_bool_tag {
    static constexpr bool value = false;
};
template <typename T>
struct is_bool_tag<T, true> {
    static constexpr bool value = is_same<typename tag_underlying<T>::type, bool>::value;
};

template <typename T>
T&& declval_impl() noexcept;

template <typename To>
struct conv_probe {
    static char test(To);
    static int test(...);
};

template <typename From, typename To>
struct is_convertible_to {
    static constexpr bool value =
        sizeof(conv_probe<To>::test(declval_impl<From>())) == 1;
};

template <typename T, typename = void>
struct is_list_init_from_underlying {
    static constexpr bool value = false;
};
template <typename T>
struct is_list_init_from_underlying<
    T,
    decltype(void(
        typename remove_cv<T>::type{static_cast<typename tag_underlying<T>::type>(0)}))> {
    static constexpr bool value = true;
};

template <typename T, bool IsEnum = __is_enum(T)>
struct has_valid_enum_range {
    static constexpr bool value = true;
};
template <typename T>
struct has_valid_enum_range<T, true> {
#if __cplusplus >= 201703L
    // Per C++17 [dcl.init.list]/3.8, direct-list-init from underlying type is valid iff
    // the enum has a fixed underlying type, guaranteeing its valid range covers the full
    // underlying integer range (avoiding UBSan enum-range UB on unfixed unscoped enums).
    static constexpr bool value = is_list_init_from_underlying<typename remove_cv<T>::type>::value;
#else
    // In C++14, require a scoped enum (which always has a fixed underlying type).
    static constexpr bool value =
        !is_convertible_to<typename remove_cv<T>::type, typename tag_underlying<T>::type>::value;
#endif
};

template <typename T>
constexpr unsigned long long max_tag_value() noexcept {
    using U = typename tag_underlying<T>::type;
    const bool is_signed = static_cast<U>(-1) < static_cast<U>(0);
    const size_t bits = sizeof(U) * 8u;
    const size_t raw_shift = is_signed ? (bits - 2u) : (bits - 1u);
    const unsigned shift = static_cast<unsigned>(raw_shift > 63u ? 63u : raw_shift);
    return ((1ULL << shift) - 1ULL) * 2ULL + 1ULL;
}

template <typename TagEnum,
          size_t Count,
          bool Valid = is_tag_type<TagEnum>::value && !is_bool_tag<TagEnum>::value &&
                       has_valid_enum_range<TagEnum>::value>
struct tag_can_represent_count {
    static constexpr bool value = false;
};
template <typename TagEnum, size_t Count>
struct tag_can_represent_count<TagEnum, Count, true> {
    static constexpr bool value =
        Count == 0 || static_cast<unsigned long long>(Count - 1) <= max_tag_value<TagEnum>();
};

template <size_t I, typename... Ts>
struct nth_type;

template <typename Head, typename... Tail>
struct nth_type<0, Head, Tail...> {
    using type = Head;
};

template <size_t I, typename Head, typename... Tail>
struct nth_type<I, Head, Tail...> {
    using type = typename nth_type<I - 1, Tail...>::type;
};

constexpr size_t max_val(size_t a, size_t b) noexcept { return a > b ? a : b; }

template <typename T, bool Valid = !is_ref<T>::value && !is_void_ty<T>::value>
struct copy_constructible_one {
    static constexpr bool value = false;
};

template <typename T>
struct copy_constructible_one<T, true> {
    static constexpr bool value = __is_constructible(T, const T&);
};

template <typename T, bool Valid = !is_ref<T>::value && !is_void_ty<T>::value>
struct move_constructible_one {
    static constexpr bool value = false;
};

template <typename T>
struct move_constructible_one<T, true> {
    static constexpr bool value = __is_constructible(T, T&&);
};

template <typename T, bool Valid = !is_ref<T>::value && !is_void_ty<T>::value>
struct holder_size {
    static constexpr size_t value = 1;
};

template <typename T>
struct holder_size<T, true> {
    static constexpr size_t value = sizeof(holder<T>);
};

template <typename T, bool Valid = !is_ref<T>::value && !is_void_ty<T>::value>
struct holder_align {
    static constexpr size_t value = 1;
};

template <typename T>
struct holder_align<T, true> {
    static constexpr size_t value = alignof(holder<T>);
};

template <typename... Ts>
struct max_size_of;

template <typename T>
struct max_size_of<T> {
    static constexpr size_t value = holder_size<T>::value;
};

template <typename Head, typename... Tail>
struct max_size_of<Head, Tail...> {
    static constexpr size_t value = max_val(holder_size<Head>::value, max_size_of<Tail...>::value);
};

template <typename... Ts>
struct max_align_of;

template <typename T>
struct max_align_of<T> {
    static constexpr size_t value = holder_align<T>::value;
};

template <typename Head, typename... Tail>
struct max_align_of<Head, Tail...> {
    static constexpr size_t value = max_val(holder_align<Head>::value, max_align_of<Tail...>::value);
};

template <typename... Ts>
struct all_copy_constructible;

template <>
struct all_copy_constructible<> {
    static constexpr bool value = true;
};

template <typename Head, typename... Tail>
struct all_copy_constructible<Head, Tail...> {
    static constexpr bool value =
        copy_constructible_one<Head>::value && all_copy_constructible<Tail...>::value;
};

template <typename... Ts>
struct all_move_constructible;

template <>
struct all_move_constructible<> {
    static constexpr bool value = true;
};

template <typename Head, typename... Tail>
struct all_move_constructible<Head, Tail...> {
    static constexpr bool value =
        move_constructible_one<Head>::value && all_move_constructible<Tail...>::value;
};

template <typename T>
struct move_or_copy_constructible_one {
    static constexpr bool value =
        move_constructible_one<T>::value || copy_constructible_one<T>::value;
};

template <typename... Ts>
struct all_move_or_copy_constructible;

template <>
struct all_move_or_copy_constructible<> {
    static constexpr bool value = true;
};

template <typename Head, typename... Tail>
struct all_move_or_copy_constructible<Head, Tail...> {
    static constexpr bool value =
        move_or_copy_constructible_one<Head>::value &&
        all_move_or_copy_constructible<Tail...>::value;
};

template <typename... Ts>
struct all_valid_alternatives;

template <>
struct all_valid_alternatives<> {
    static constexpr bool value = true;
};

template <typename Head, typename... Tail>
struct all_valid_alternatives<Head, Tail...> {
    static constexpr bool value =
        !is_ref<Head>::value && !is_void_ty<Head>::value && all_valid_alternatives<Tail...>::value;
};

template <typename T, bool Copyable = copy_constructible_one<T>::value>
struct nothrow_copy_one {
    static constexpr bool value = false;
};

template <typename T>
struct nothrow_copy_one<T, true> {
    static constexpr bool value = noexcept(T(declval_impl<const T&>()));
};

template <typename T, bool Movable = move_constructible_one<T>::value>
struct nothrow_move_one {
    static constexpr bool value = false;
};

template <typename T>
struct nothrow_move_one<T, true> {
    static constexpr bool value = noexcept(T(declval_impl<T&&>()));
};

template <typename T,
          bool HasMove = move_constructible_one<T>::value,
          bool HasCopy = copy_constructible_one<T>::value>
struct nothrow_move_or_copy_one {
    static constexpr bool value = false;
};

template <typename T, bool HasCopy>
struct nothrow_move_or_copy_one<T, true, HasCopy> {
    static constexpr bool value = noexcept(T(declval_impl<T&&>()));
};

template <typename T>
struct nothrow_move_or_copy_one<T, false, true> {
    static constexpr bool value = noexcept(T(declval_impl<const T&>()));
};

template <typename T,
          bool HasMove = move_constructible_one<T>::value,
          bool HasCopy = copy_constructible_one<T>::value>
struct move_or_copy_one_helper {
    static void construct(u8*, u8*) noexcept {
        SAFECPP_TRAP("safecpp::tagged_union::move_construct unreachable");
    }
};

template <typename T, bool HasCopy>
struct move_or_copy_one_helper<T, true, HasCopy> {
    static void construct(u8* dst, u8* src) noexcept(nothrow_move_or_copy_one<T>::value) {
        holder<T>* src_h = __builtin_launder(reinterpret_cast<holder<T>*>(src));
        new (static_cast<void*>(dst)) holder<T>(static_cast<T&&>(src_h->value));
    }
};

template <typename T>
struct move_or_copy_one_helper<T, false, true> {
    static void construct(u8* dst, u8* src) noexcept(nothrow_move_or_copy_one<T>::value) {
        const holder<T>* src_h = __builtin_launder(reinterpret_cast<const holder<T>*>(src));
        new (static_cast<void*>(dst)) holder<T>(src_h->value);
    }
};

template <size_t I, typename... Ts>
struct lifecycle_ops;

template <size_t I>
struct lifecycle_ops<I> {
    static constexpr bool nothrow_copy = true;
    static constexpr bool nothrow_move = true;
    static void destroy(size_t, u8*) noexcept {}
    static void copy_construct(size_t, u8*, const u8*) noexcept {}
    static void move_construct(size_t, u8*, u8*) noexcept {}
};

template <size_t I, typename Head, typename... Tail>
struct lifecycle_ops<I, Head, Tail...> {
    static constexpr bool nothrow_copy =
        nothrow_copy_one<Head>::value && lifecycle_ops<I + 1, Tail...>::nothrow_copy;
    static constexpr bool nothrow_move =
        nothrow_move_or_copy_one<Head>::value && lifecycle_ops<I + 1, Tail...>::nothrow_move;

    static void destroy(size_t idx, u8* storage) noexcept {
        if (idx == I) {
            __builtin_launder(reinterpret_cast<holder<Head>*>(storage))->~holder<Head>();
            return;
        }
        lifecycle_ops<I + 1, Tail...>::destroy(idx, storage);
    }

    static void copy_construct(size_t idx, u8* dst, const u8* src) noexcept(nothrow_copy) {
        if (idx == I) {
            const holder<Head>* src_h =
                __builtin_launder(reinterpret_cast<const holder<Head>*>(src));
            new (static_cast<void*>(dst)) holder<Head>(src_h->value);
            return;
        }
        lifecycle_ops<I + 1, Tail...>::copy_construct(idx, dst, src);
    }

    static void move_construct(size_t idx, u8* dst, u8* src) noexcept(nothrow_move) {
        if (idx == I) {
            move_or_copy_one_helper<Head>::construct(dst, src);
            return;
        }
        lifecycle_ops<I + 1, Tail...>::move_construct(idx, dst, src);
    }
};

template <size_t I, typename... Ts>
struct visit_ops;

template <size_t I>
struct visit_ops<I> {
    template <typename R, typename Fn>
    [[noreturn]] static R call_mut(size_t, u8*, Fn&&) noexcept {
        SAFECPP_TRAP("safecpp::tagged_union::visit invalid active tag");
    }

    template <typename R, typename Fn>
    [[noreturn]] static R call_const(size_t, const u8*, Fn&&) noexcept {
        SAFECPP_TRAP("safecpp::tagged_union::visit invalid active tag");
    }
};

template <size_t I, typename Head, typename... Tail>
struct visit_ops<I, Head, Tail...> {
    template <typename R, typename Fn>
    static R call_mut(size_t idx, u8* storage, Fn&& fn) {
        using alt_result = decltype(static_cast<Fn&&>(fn)(declval_impl<Head&>()));
        static_assert(is_same<R, alt_result>::value,
                      "tagged_union::visit visitor must return the same type for every alternative");
        if (idx == I) {
            return static_cast<Fn&&>(fn)(
                __builtin_launder(reinterpret_cast<holder<Head>*>(storage))->value);
        }
        return visit_ops<I + 1, Tail...>::template call_mut<R>(
            idx, storage, static_cast<Fn&&>(fn));
    }

    template <typename R, typename Fn>
    static R call_const(size_t idx, const u8* storage, Fn&& fn) {
        using alt_result = decltype(static_cast<Fn&&>(fn)(declval_impl<const Head&>()));
        static_assert(is_same<R, alt_result>::value,
                      "tagged_union::visit visitor must return the same type for every alternative");
        if (idx == I) {
            return static_cast<Fn&&>(fn)(
                __builtin_launder(reinterpret_cast<const holder<Head>*>(storage))->value);
        }
        return visit_ops<I + 1, Tail...>::template call_const<R>(
            idx, storage, static_cast<Fn&&>(fn));
    }
};

template <typename TagEnum, typename... Ts>
class tagged_union_storage {
    static_assert(is_tag_type<TagEnum>::value && !is_bool_tag<TagEnum>::value,
                  "tagged_union TagEnum must be an enum or non-bool integral type");
    static_assert(has_valid_enum_range<TagEnum>::value,
                  "tagged_union enum TagEnum must have a fixed underlying type (scoped enum in C++14)");
    static_assert(sizeof...(Ts) > 0, "tagged_union requires at least one alternative");
    static_assert(tag_can_represent_count<TagEnum, sizeof...(Ts)>::value,
                  "tagged_union TagEnum cannot represent every alternative index distinctly");
    static_assert(all_valid_alternatives<Ts...>::value,
                  "tagged_union alternatives cannot be void or reference types");

protected:
    static constexpr size_t count = sizeof...(Ts);
    static constexpr size_t npos = count;
    static constexpr size_t storage_size = max_size_of<Ts...>::value;
    static constexpr size_t storage_align = max_align_of<Ts...>::value;

    alignas(storage_align) u8 storage_[storage_size];
    size_t index_ = npos;

    tagged_union_storage() noexcept : storage_{}, index_(npos) {}
    ~tagged_union_storage() noexcept { reset_impl(); }

    void reset_impl() noexcept {
        if (index_ < count) {
            lifecycle_ops<0, Ts...>::destroy(index_, storage_);
            index_ = npos;
        }
    }

    static constexpr bool nothrow_copy = lifecycle_ops<0, Ts...>::nothrow_copy;
    static constexpr bool nothrow_move = lifecycle_ops<0, Ts...>::nothrow_move;

    void copy_from(const tagged_union_storage& other) noexcept(nothrow_copy) {
        if (other.index_ < count) {
            lifecycle_ops<0, Ts...>::copy_construct(other.index_, storage_, other.storage_);
            index_ = other.index_;
        }
    }

    // Moves the active member into *this and destroys the moved-from member,
    // leaving `other` cleanly empty (has_value() == false).
    void move_from(tagged_union_storage& other) noexcept(nothrow_move) {
        if (other.index_ < count) {
            lifecycle_ops<0, Ts...>::move_construct(other.index_, storage_, other.storage_);
            index_ = other.index_;
            other.reset_impl();
        }
    }

    template <size_t I>
    using alt_t = typename nth_type<I, Ts...>::type;

    template <size_t I>
    holder<alt_t<I>>* holder_ptr() noexcept {
        return __builtin_launder(reinterpret_cast<holder<alt_t<I>>*>(storage_));
    }

    template <size_t I>
    const holder<alt_t<I>>* holder_ptr() const noexcept {
        return __builtin_launder(reinterpret_cast<const holder<alt_t<I>>*>(storage_));
    }
};

template <typename Storage,
          bool AllCopy = false,
          bool AllMove = false>
struct tagged_union_ctrl;

template <typename Storage>
struct tagged_union_ctrl<Storage, true, true> : Storage {
    tagged_union_ctrl() noexcept = default;
    tagged_union_ctrl(const tagged_union_ctrl& other) noexcept(Storage::nothrow_copy)
        : Storage() {
        this->copy_from(other);
    }
    tagged_union_ctrl(tagged_union_ctrl&& other) noexcept(Storage::nothrow_move)
        : Storage() {
        this->move_from(other);
    }
    tagged_union_ctrl& operator=(const tagged_union_ctrl& other) noexcept(Storage::nothrow_copy) {
        if (this != __builtin_addressof(other)) {
            this->reset_impl();
            this->copy_from(other);
        }
        return *this;
    }
    tagged_union_ctrl& operator=(tagged_union_ctrl&& other) noexcept(Storage::nothrow_move) {
        if (this != __builtin_addressof(other)) {
            this->reset_impl();
            this->move_from(other);
        }
        return *this;
    }
};

template <typename Storage>
struct tagged_union_ctrl<Storage, false, true> : Storage {
    tagged_union_ctrl() noexcept = default;
    tagged_union_ctrl(const tagged_union_ctrl&) = delete;
    tagged_union_ctrl& operator=(const tagged_union_ctrl&) = delete;
    tagged_union_ctrl(tagged_union_ctrl&& other) noexcept(Storage::nothrow_move)
        : Storage() {
        this->move_from(other);
    }
    tagged_union_ctrl& operator=(tagged_union_ctrl&& other) noexcept(Storage::nothrow_move) {
        if (this != __builtin_addressof(other)) {
            this->reset_impl();
            this->move_from(other);
        }
        return *this;
    }
};

template <typename Storage>
struct tagged_union_ctrl<Storage, false, false> : Storage {
    tagged_union_ctrl() noexcept = default;
    tagged_union_ctrl(const tagged_union_ctrl&) = delete;
    tagged_union_ctrl& operator=(const tagged_union_ctrl&) = delete;
    tagged_union_ctrl(tagged_union_ctrl&&) = delete;
    tagged_union_ctrl& operator=(tagged_union_ctrl&&) = delete;
};

}  // namespace tagged_union_detail

// Freestanding discriminated union (C++14+):
//   - Zero C++ stdlib dependencies, no exceptions, no RTTI, no heap allocation.
//   - Tracks the active alternative index `I` (0-based in `Ts...`); `TagEnum`
//     identifies alternatives via `static_cast<TagEnum>(I)`.
//   - Default-constructs empty (`has_value() == false`, `index() == npos`).
//   - Move construction/assignment destroys the moved-from alternative and
//     leaves the source cleanly empty.
//   - `emplace<I>`, `is<I>`, `try_get<I>`, `get_or_trap<I>`, and exhaustive
//     `visit(...)` eliminate untagged-union type confusion.
template <typename TagEnum, typename... Ts>
class tagged_union
    : public tagged_union_detail::tagged_union_ctrl<
          tagged_union_detail::tagged_union_storage<TagEnum, Ts...>,
          tagged_union_detail::all_copy_constructible<Ts...>::value,
          tagged_union_detail::all_move_or_copy_constructible<Ts...>::value> {
public:
    using tag_type = TagEnum;
    static constexpr size_t count = sizeof...(Ts);
    static constexpr size_t npos = count;

    template <size_t I>
    using alternative_type = typename tagged_union_detail::nth_type<I, Ts...>::type;

    tagged_union() noexcept = default;
    tagged_union(const tagged_union&) = default;
    tagged_union(tagged_union&&) = default;
    tagged_union& operator=(const tagged_union&) = default;
    tagged_union& operator=(tagged_union&&) = default;
    ~tagged_union() noexcept = default;

    template <size_t I, typename... Args>
    SAFECPP_NODISCARD static tagged_union make(Args&&... args) {
        static_assert(I < count, "tagged_union::make index out of range");
        tagged_union result;
        (void)result.template emplace<I>(static_cast<Args&&>(args)...);
        return result;
    }

    SAFECPP_NODISCARD bool has_value() const noexcept { return this->index_ < count; }
    SAFECPP_NODISCARD size_t index() const noexcept { return this->index_; }

    SAFECPP_NODISCARD bool try_tag(TagEnum* out) const noexcept {
        if (out == nullptr || this->index_ >= count) return false;
        *out = static_cast<TagEnum>(this->index_);
        return true;
    }

    SAFECPP_NODISCARD TagEnum tag_or_trap() const noexcept {
        if (this->index_ >= count) {
            SAFECPP_TRAP("safecpp::tagged_union::tag_or_trap called on empty union");
        }
        return static_cast<TagEnum>(this->index_);
    }

    template <size_t I>
    SAFECPP_NODISCARD bool is() const noexcept {
        static_assert(I < count, "tagged_union::is index out of range");
        return this->index_ == I;
    }

    void reset() noexcept { this->reset_impl(); }

    // Destroys the currently active alternative (if any) before constructing
    // the new `I`-th alternative in place (matching std::variant::emplace).
    template <size_t I, typename... Args>
    alternative_type<I>& emplace(Args&&... args) noexcept(
        noexcept(alternative_type<I>(static_cast<Args&&>(args)...))) {
        static_assert(I < count, "tagged_union::emplace index out of range");
        using T = alternative_type<I>;
        using Holder = tagged_union_detail::holder<T>;
        this->reset_impl();
        new (static_cast<void*>(this->storage_)) Holder(static_cast<Args&&>(args)...);
        this->index_ = I;
        return this->template holder_ptr<I>()->value;
    }

    template <size_t I>
    SAFECPP_NODISCARD alternative_type<I>* try_get() noexcept {
        static_assert(I < count, "tagged_union::try_get index out of range");
        if (this->index_ != I) return nullptr;
        return __builtin_addressof(this->template holder_ptr<I>()->value);
    }

    template <size_t I>
    SAFECPP_NODISCARD const alternative_type<I>* try_get() const noexcept {
        static_assert(I < count, "tagged_union::try_get index out of range");
        if (this->index_ != I) return nullptr;
        return __builtin_addressof(this->template holder_ptr<I>()->value);
    }

    template <size_t I>
    SAFECPP_NODISCARD alternative_type<I>& get_or_trap() noexcept {
        static_assert(I < count, "tagged_union::get_or_trap index out of range");
        if (this->index_ != I) {
            SAFECPP_TRAP("safecpp::tagged_union::get_or_trap called with inactive tag");
        }
        return this->template holder_ptr<I>()->value;
    }

    template <size_t I>
    SAFECPP_NODISCARD const alternative_type<I>& get_or_trap() const noexcept {
        static_assert(I < count, "tagged_union::get_or_trap index out of range");
        if (this->index_ != I) {
            SAFECPP_TRAP("safecpp::tagged_union::get_or_trap called with inactive tag");
        }
        return this->template holder_ptr<I>()->value;
    }

    template <typename Fn>
    decltype(auto) visit(Fn&& fn) {
        if (this->index_ >= count) {
            SAFECPP_TRAP("safecpp::tagged_union::visit called on empty union");
        }
        using first_t = alternative_type<0>;
        using result_t = decltype(static_cast<Fn&&>(fn)(tagged_union_detail::declval_impl<first_t&>()));
        return tagged_union_detail::visit_ops<0, Ts...>::template call_mut<result_t>(
            this->index_, this->storage_, static_cast<Fn&&>(fn));
    }

    template <typename Fn>
    decltype(auto) visit(Fn&& fn) const {
        if (this->index_ >= count) {
            SAFECPP_TRAP("safecpp::tagged_union::visit called on empty union");
        }
        using first_t = alternative_type<0>;
        using result_t =
            decltype(static_cast<Fn&&>(fn)(tagged_union_detail::declval_impl<const first_t&>()));
        return tagged_union_detail::visit_ops<0, Ts...>::template call_const<result_t>(
            this->index_, this->storage_, static_cast<Fn&&>(fn));
    }
};

}  // namespace safecpp
