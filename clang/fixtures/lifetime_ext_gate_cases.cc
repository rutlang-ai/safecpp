#pragma clang diagnostic ignored "-Wreturn-stack-address"
#pragma clang diagnostic ignored "-Wdeprecated-this-capture"
#pragma clang diagnostic ignored "-Wpotentially-evaluated-expression"

#include "safecpp/linear_type.h"

// Minimal self-contained std stubs so this fixture compiles cleanly and fast
// without depending on libstdc++ internals.
namespace std {

class type_info {
public:
    virtual ~type_info() = default;
};

using size_t = decltype(sizeof(0));

template <typename T>
struct remove_reference {
    using type = T;
};
template <typename T>
struct remove_reference<T&> {
    using type = T;
};
template <typename T>
struct remove_reference<T&&> {
    using type = T;
};

template <typename T>
struct decay_impl {
    using type = T;
};
template <typename T>
struct decay_impl<const T> {
    using type = T;
};
template <typename T>
struct decay_impl<T[]> {
    using type = T*;
};
template <typename T, size_t N>
struct decay_impl<T[N]> {
    using type = T*;
};
template <typename T>
struct decay {
    using type = typename decay_impl<typename remove_reference<T>::type>::type;
};

template <typename T>
constexpr typename remove_reference<T>::type&& move(T&& t) noexcept {
    return static_cast<typename remove_reference<T>::type&&>(t);
}

template <typename T>
constexpr T&& forward(typename remove_reference<T>::type& t) noexcept {
    return static_cast<T&&>(t);
}

template <typename T>
constexpr T&& forward(typename remove_reference<T>::type&& t) noexcept {
    return static_cast<T&&>(t);
}

template <bool B, typename T, typename F>
struct conditional {
    using type = T;
};
template <typename T, typename F>
struct conditional<false, T, F> {
    using type = F;
};

template <typename T>
struct is_lvalue_reference {
    static constexpr bool value = false;
};
template <typename T>
struct is_lvalue_reference<T&> {
    static constexpr bool value = true;
};

template <typename T>
struct is_const {
    static constexpr bool value = false;
};
template <typename T>
struct is_const<const T> {
    static constexpr bool value = true;
};

template <typename T>
constexpr typename conditional<
    !__is_nothrow_constructible(T, T&&) && __is_constructible(T, const T&),
    const T&,
    T&&>::type
move_if_noexcept(T& x) noexcept {
    return std::move(x);
}

template <typename T, typename U>
struct forward_like_type {
    using UBase = typename remove_reference<U>::type;
    using MaybeConst = typename conditional<
        is_const<typename remove_reference<T>::type>::value,
        const UBase,
        UBase>::type;
    using type = typename conditional<
        is_lvalue_reference<T&&>::value,
        MaybeConst&,
        MaybeConst&&>::type;
};

template <typename T, typename U>
constexpr typename forward_like_type<T, U>::type forward_like(U&& x) noexcept {
    return static_cast<typename forward_like_type<T, U>::type>(x);
}

template <typename T>
constexpr T* addressof(T& arg) noexcept {
    return __builtin_addressof(arg);
}

template <typename T>
constexpr const T& as_const(T& t) noexcept {
    return t;
}

template <typename T>
constexpr T* launder(T* p) noexcept {
    return p;
}

template <typename T>
constexpr T* to_address(T* p) noexcept {
    return p;
}
template <typename Ptr>
constexpr auto to_address(const Ptr& p) noexcept {
    return p.operator->();
}

template <typename T>
void swap(T& a, T& b) noexcept {
    T tmp = std::move(a);
    a = std::move(b);
    b = std::move(tmp);
}

template <typename ForwardIt1, typename ForwardIt2>
constexpr void iter_swap(ForwardIt1 a, ForwardIt2 b) {
    using std::swap;
    swap(*a, *b);
}

template <typename T, typename U = T>
constexpr T exchange(T& obj, U&& new_value) {
    T old_value = std::move(obj);
    obj = std::forward<U>(new_value);
    return old_value;
}

template <typename CharT>
class [[clang::annotate("safecpp.allow_view_field")]] basic_string_view {
    const CharT* ptr_ = nullptr;
    size_t len_ = 0;

public:
    constexpr basic_string_view() noexcept = default;
    constexpr basic_string_view(const CharT* p) noexcept : ptr_(p), len_(0) {}
    constexpr basic_string_view(const CharT* p, size_t n) noexcept : ptr_(p), len_(n) {}
    constexpr const CharT* data() const noexcept { return ptr_; }
    constexpr const CharT* begin() const noexcept { return ptr_; }
    constexpr const CharT* end() const noexcept { return ptr_ + len_; }
    constexpr size_t size() const noexcept { return len_; }
    constexpr bool empty() const noexcept { return len_ == 0; }
    constexpr CharT operator[](size_t i) const noexcept { return ptr_[i]; }
    constexpr basic_string_view substr(size_t pos) const noexcept {
        return basic_string_view(ptr_ + pos, len_ > pos ? len_ - pos : 0);
    }
    constexpr void swap(basic_string_view& o) noexcept {
        const auto* p = ptr_;
        const auto n = len_;
        ptr_ = o.ptr_;
        len_ = o.len_;
        o.ptr_ = p;
        o.len_ = n;
    }
};

using string_view = basic_string_view<char>;

template <typename T, size_t Extent = static_cast<size_t>(-1)>
class [[clang::annotate("safecpp.allow_view_field")]] span {
    T* ptr_ = nullptr;
    size_t len_ = 0;

public:
    constexpr span() noexcept = default;
    constexpr span(T* p, size_t n) noexcept : ptr_(p), len_(n) {}
    template <typename C>
    constexpr span(C& c) noexcept : ptr_(c.data()), len_(c.size()) {}
    constexpr T* data() const noexcept { return ptr_; }
    constexpr size_t size() const noexcept { return len_; }
    constexpr T& operator[](size_t i) const noexcept { return ptr_[i]; }
    constexpr T* begin() const noexcept { return ptr_; }
    constexpr T* end() const noexcept { return ptr_ + len_; }
    constexpr span subspan(size_t pos) const noexcept {
        return span(ptr_ + pos, len_ > pos ? len_ - pos : 0);
    }
};

template <typename T>
struct [[clang::annotate("safecpp.allow_view_field")]] TestIterator {
    T* p = nullptr;
    T& operator*() const { return *p; }
    T* operator->() const { return p; }
    TestIterator& operator++() {
        ++p;
        return *this;
    }
    TestIterator operator++(int) {
        TestIterator old = *this;
        ++p;
        return old;
    }
    TestIterator& operator--() {
        --p;
        return *this;
    }
    TestIterator operator--(int) {
        TestIterator old = *this;
        --p;
        return old;
    }
    TestIterator operator+(size_t n) const { return TestIterator{p + n}; }
    TestIterator operator-(size_t n) const { return TestIterator{p - n}; }
    TestIterator& operator+=(size_t n) {
        p += n;
        return *this;
    }
    TestIterator& operator-=(size_t n) {
        p -= n;
        return *this;
    }
    bool operator==(const TestIterator& o) const { return p == o.p; }
    bool operator!=(const TestIterator& o) const { return p != o.p; }
};

template <typename T1, typename T2>
struct [[clang::annotate("safecpp.allow_view_field")]] pair {
    T1 first;
    T2 second;
    void swap(pair& o) noexcept {
        std::swap(first, o.first);
        std::swap(second, o.second);
    }
};

template <typename T1, typename T2>
constexpr pair<typename decay<T1>::type, typename decay<T2>::type> make_pair(T1&& a, T2&& b) {
    return pair<typename decay<T1>::type, typename decay<T2>::type>{
        std::forward<T1>(a), std::forward<T2>(b)};
}

template <size_t I, typename T1, typename T2>
constexpr auto& get(pair<T1, T2>& p) noexcept {
    if constexpr (I == 0) {
        return p.first;
    } else {
        return p.second;
    }
}

template <size_t I, typename T1, typename T2>
constexpr const auto& get(const pair<T1, T2>& p) noexcept {
    if constexpr (I == 0) {
        return p.first;
    } else {
        return p.second;
    }
}

template <size_t I, typename T1, typename T2>
constexpr auto&& get(pair<T1, T2>&& p) noexcept {
    if constexpr (I == 0) {
        return std::move(p.first);
    } else {
        return std::move(p.second);
    }
}

template <typename T>
struct tuple_size;

template <size_t I, typename T>
struct tuple_element;

template <typename T1, typename T2>
struct [[clang::annotate("safecpp.allow_view_field")]] tuple_pair {
    T1 first;
    T2 second;
    void swap(tuple_pair& o) noexcept {
        std::swap(first, o.first);
        std::swap(second, o.second);
    }
};

template <typename T1, typename T2>
struct tuple_size<tuple_pair<T1, T2>> {
    static constexpr size_t value = 2;
};

template <typename T1, typename T2>
struct tuple_element<0, tuple_pair<T1, T2>> {
    using type = T1;
};

template <typename T1, typename T2>
struct tuple_element<1, tuple_pair<T1, T2>> {
    using type = T2;
};

template <size_t I, typename T1, typename T2>
constexpr auto& get(tuple_pair<T1, T2>& p) noexcept {
    if constexpr (I == 0) {
        return p.first;
    } else {
        return p.second;
    }
}

template <size_t I, typename T1, typename T2>
constexpr const auto& get(const tuple_pair<T1, T2>& p) noexcept {
    if constexpr (I == 0) {
        return p.first;
    } else {
        return p.second;
    }
}

template <size_t I, typename T1, typename T2>
constexpr auto&& get(tuple_pair<T1, T2>&& p) noexcept {
    if constexpr (I == 0) {
        return std::move(p.first);
    } else {
        return std::move(p.second);
    }
}

struct ignore_t {
    template <typename T>
    constexpr const ignore_t& operator=(const T&) const noexcept {
        return *this;
    }
};
inline constexpr ignore_t ignore{};

template <typename... Ts>
class [[clang::annotate("safecpp.allow_view_field")]] tuple {
public:
    constexpr tuple() = default;
    constexpr void swap(tuple&) noexcept {}
};

template <typename T>
struct is_tuple_specialization {
    static constexpr bool value = false;
};
template <typename... Ts>
struct is_tuple_specialization<tuple<Ts...>> {
    static constexpr bool value = true;
};

template <typename Head, typename... Tail>
class [[clang::annotate("safecpp.allow_view_field")]] tuple<Head, Tail...> {
public:
    Head head_;
    tuple<Tail...> tail_;

    constexpr tuple() = default;
    constexpr tuple(const tuple&) = default;
    constexpr tuple(tuple&&) = default;
    template <typename U, typename... Us>
        requires(sizeof...(Us) == sizeof...(Tail) &&
                 !(sizeof...(Us) == 0 &&
                   is_tuple_specialization<typename remove_reference<U>::type>::value))
    constexpr tuple(U&& h, Us&&... t)
        : head_(std::forward<U>(h)), tail_(std::forward<Us>(t)...) {}
    template <typename UHead, typename... UTail>
        requires(sizeof...(UTail) == sizeof...(Tail))
    constexpr tuple(const tuple<UHead, UTail...>& o)
        : head_(o.head_), tail_(o.tail_) {}
    template <typename UHead, typename... UTail>
        requires(sizeof...(UTail) == sizeof...(Tail))
    constexpr tuple(tuple<UHead, UTail...>&& o)
        : head_(std::forward<UHead>(o.head_)), tail_(std::move(o.tail_)) {}
    template <typename U1, typename U2>
        requires(sizeof...(Tail) == 1)
    constexpr tuple(const pair<U1, U2>& p) : head_(p.first), tail_(p.second) {}

    constexpr tuple& operator=(const tuple& o) {
        head_ = o.head_;
        tail_ = o.tail_;
        return *this;
    }
    template <typename UHead, typename... UTail>
        requires(sizeof...(UTail) == sizeof...(Tail))
    constexpr tuple& operator=(const tuple<UHead, UTail...>& o) {
        head_ = o.head_;
        tail_ = o.tail_;
        return *this;
    }
    template <typename U1, typename U2>
        requires(sizeof...(Tail) == 1)
    constexpr tuple& operator=(const pair<U1, U2>& p) {
        head_ = p.first;
        tail_.head_ = p.second;
        return *this;
    }
    constexpr void swap(tuple& o) noexcept {
        std::swap(head_, o.head_);
        tail_.swap(o.tail_);
    }
};

template <typename... Ts>
struct tuple_size<tuple<Ts...>> {
    static constexpr size_t value = sizeof...(Ts);
};

template <size_t I, typename Head, typename... Tail>
struct tuple_element<I, tuple<Head, Tail...>> {
    using type = typename tuple_element<I - 1, tuple<Tail...>>::type;
};

template <typename Head, typename... Tail>
struct tuple_element<0, tuple<Head, Tail...>> {
    using type = Head;
};

template <size_t I, typename Head, typename... Tail>
constexpr auto& get(tuple<Head, Tail...>& t) noexcept {
    if constexpr (I == 0) {
        return t.head_;
    } else {
        return get<I - 1>(t.tail_);
    }
}

template <size_t I, typename Head, typename... Tail>
constexpr const auto& get(const tuple<Head, Tail...>& t) noexcept {
    if constexpr (I == 0) {
        return t.head_;
    } else {
        return get<I - 1>(t.tail_);
    }
}

template <size_t I, typename Head, typename... Tail>
constexpr auto&& get(tuple<Head, Tail...>&& t) noexcept {
    if constexpr (I == 0) {
        return static_cast<Head&&>(t.head_);
    } else {
        return get<I - 1>(std::move(t.tail_));
    }
}

template <typename... Ts>
constexpr tuple<typename decay<Ts>::type...> make_tuple(Ts&&... args) {
    return tuple<typename decay<Ts>::type...>(std::forward<Ts>(args)...);
}

template <typename... Ts>
constexpr tuple<Ts&...> tie(Ts&... args) noexcept {
    return tuple<Ts&...>(args...);
}

template <typename... Ts>
constexpr tuple<Ts&&...> forward_as_tuple(Ts&&... args) noexcept {
    return tuple<Ts&&...>(std::forward<Ts>(args)...);
}

template <typename T>
class [[clang::annotate("safecpp.allow_view_field")]] vector {
    T* buf_ = nullptr;
    size_t sz_ = 0;

public:
    using iterator = TestIterator<T>;
    using const_iterator = TestIterator<const T>;

    vector() = default;
    explicit vector(size_t n) : sz_(n) {}
    vector(size_t n, const T&) : sz_(n) {}
    ~vector() {}
    vector(const vector&) {}
    vector(vector&& o) noexcept : buf_(o.buf_), sz_(o.sz_) {
        o.buf_ = nullptr;
        o.sz_ = 0;
    }
    vector& operator=(const vector&) { return *this; }
    vector& operator=(vector&& o) noexcept {
        buf_ = o.buf_;
        sz_ = o.sz_;
        o.buf_ = nullptr;
        o.sz_ = 0;
        return *this;
    }

    iterator begin() { return iterator{buf_}; }
    const_iterator begin() const { return const_iterator{buf_}; }
    const_iterator cbegin() const { return const_iterator{buf_}; }
    iterator end() { return iterator{buf_ + sz_}; }
    const_iterator end() const { return const_iterator{buf_ + sz_}; }
    const_iterator cend() const { return const_iterator{buf_ + sz_}; }
    iterator rbegin() { return iterator{buf_}; }
    const_iterator crbegin() const { return const_iterator{buf_}; }
    iterator rend() { return iterator{buf_}; }
    const_iterator crend() const { return const_iterator{buf_}; }

    T* data() { return buf_; }
    const T* data() const { return buf_; }
    T& front() { return buf_[0]; }
    const T& front() const { return buf_[0]; }
    T& back() { return buf_[sz_ - 1]; }
    const T& back() const { return buf_[sz_ - 1]; }
    T& at(size_t i) { return buf_[i]; }
    const T& at(size_t i) const { return buf_[i]; }
    T& operator[](size_t i) { return buf_[i]; }
    const T& operator[](size_t i) const { return buf_[i]; }
    size_t size() const { return sz_; }
    bool empty() const { return sz_ == 0; }

    void push_back(const T&) { ++sz_; }
    void push_back(T&&) { ++sz_; }
    template <typename... Args>
    T& emplace_back(Args&&...) {
        ++sz_;
        return buf_[sz_ - 1];
    }
    void pop_back() {
        if (sz_ > 0) --sz_;
    }
    iterator insert(iterator pos, const T&) {
        ++sz_;
        return pos;
    }
    iterator insert(iterator pos, T&&) {
        ++sz_;
        return pos;
    }
    template <typename... Args>
    iterator emplace(iterator pos, Args&&...) {
        ++sz_;
        return pos;
    }
    iterator erase(iterator pos) {
        if (sz_ > 0) --sz_;
        return pos;
    }
    iterator erase(iterator first, iterator) {
        if (sz_ > 0) --sz_;
        return first;
    }
    void clear() { sz_ = 0; }
    void resize(size_t n) { sz_ = n; }
    void reserve(size_t) {}
    void shrink_to_fit() {}
    void assign(size_t n, const T&) { sz_ = n; }
    template <typename R>
    void append_range(R&&) {
        ++sz_;
    }
    template <typename R>
    iterator insert_range(iterator pos, R&&) {
        ++sz_;
        return pos;
    }
    template <typename R>
    void assign_range(R&&) {
        sz_ = 1;
    }
    void swap(vector& o) noexcept {
        auto* b = buf_;
        buf_ = o.buf_;
        o.buf_ = b;
    }
};

template <>
class [[clang::annotate("safecpp.allow_view_field")]] vector<bool> {
    bool* buf_ = nullptr;
    size_t sz_ = 0;
    size_t cap_ = 0;

public:
    class [[clang::annotate("safecpp.allow_view_field")]] reference {
        bool* ptr_ = nullptr;

    public:
        reference() = default;
        explicit reference(bool* p) : ptr_(p) {}
        reference(const reference&) = default;
        reference& operator=(bool x) noexcept {
            if (ptr_) *ptr_ = x;
            return *this;
        }
        reference& operator=(const reference& x) noexcept { return *this = bool(x); }
        operator bool() const noexcept { return ptr_ ? *ptr_ : false; }
        void flip() noexcept {
            if (ptr_) *ptr_ = !*ptr_;
        }
    };

    class [[clang::annotate("safecpp.allow_view_field")]] iterator {
        bool* ptr_ = nullptr;

    public:
        iterator() = default;
        explicit iterator(bool* p) : ptr_(p) {}
        reference operator*() const { return reference(ptr_); }
        iterator& operator++() {
            ++ptr_;
            return *this;
        }
        iterator operator++(int) {
            iterator old = *this;
            ++ptr_;
            return old;
        }
        bool operator==(const iterator& o) const { return ptr_ == o.ptr_; }
        bool operator!=(const iterator& o) const { return ptr_ == o.ptr_ ? false : true; }
    };

    vector() = default;
    ~vector() {}
    vector(const vector&) {}
    vector(vector&& o) noexcept : buf_(o.buf_), sz_(o.sz_), cap_(o.cap_) {
        o.buf_ = nullptr;
        o.sz_ = 0;
        o.cap_ = 0;
    }
    vector& operator=(const vector&) { return *this; }
    vector& operator=(vector&& o) noexcept {
        buf_ = o.buf_;
        sz_ = o.sz_;
        cap_ = o.cap_;
        o.buf_ = nullptr;
        o.sz_ = 0;
        o.cap_ = 0;
        return *this;
    }

    iterator begin() { return iterator(buf_); }
    iterator end() { return iterator(buf_ + sz_); }
    reference operator[](size_t i) { return reference(buf_ + i); }
    bool operator[](size_t i) const { return buf_[i]; }
    reference front() { return reference(buf_); }
    bool front() const { return buf_[0]; }
    reference back() { return reference(buf_ + sz_ - 1); }
    bool back() const { return buf_[sz_ - 1]; }
    reference at(size_t i) { return reference(buf_ + i); }
    bool at(size_t i) const { return buf_[i]; }
    size_t size() const { return sz_; }
    size_t capacity() const { return cap_; }
    bool empty() const { return sz_ == 0; }
    void push_back(bool) { ++sz_; }
    reference emplace_back(bool) {
        ++sz_;
        return reference(buf_ + sz_ - 1);
    }
    void pop_back() {
        if (sz_ > 0) --sz_;
    }
    void clear() { sz_ = 0; }
    void resize(size_t n) { sz_ = n; }
    void reserve(size_t n) { cap_ = n; }
    void shrink_to_fit() { cap_ = sz_; }
    void flip() noexcept {}
    void swap(vector& o) noexcept {
        auto* b = buf_;
        buf_ = o.buf_;
        o.buf_ = b;
    }
};

template <typename Container>
class [[clang::annotate("safecpp.allow_view_field")]] __bit_reference {
    bool* ptr_ = nullptr;

public:
    __bit_reference() = default;
    explicit __bit_reference(bool* p) : ptr_(p) {}
    __bit_reference(const __bit_reference&) = default;
    __bit_reference& operator=(bool x) noexcept {
        if (ptr_) *ptr_ = x;
        return *this;
    }
    __bit_reference& operator=(const __bit_reference& x) noexcept { return *this = bool(x); }
    operator bool() const noexcept { return ptr_ ? *ptr_ : false; }
    void flip() noexcept {
        if (ptr_) *ptr_ = !*ptr_;
    }
};

template <size_t Words, size_t Bits>
class __bitset {};

template <size_t N>
class bitset {
    bool bits_[N]{};

public:
    using reference = __bit_reference<__bitset<1, N>>;

    bitset() = default;
    explicit bitset(unsigned long long) {}
    reference operator[](size_t i) { return reference(&bits_[i]); }
    bool operator[](size_t i) const { return bits_[i]; }
    bitset& set() noexcept { return *this; }
    bitset& reset() noexcept { return *this; }
    bitset& flip() noexcept { return *this; }
};

template <typename T, size_t N>
struct [[clang::annotate("safecpp.allow_view_field")]] array {
    T elems_[N];

    using value_type = T;
    using iterator = T*;
    using const_iterator = const T*;
    using reverse_iterator = TestIterator<T>;
    using const_reverse_iterator = TestIterator<const T>;

    constexpr T* begin() noexcept { return elems_; }
    constexpr const T* begin() const noexcept { return elems_; }
    constexpr T* end() noexcept { return elems_ + N; }
    constexpr const T* end() const noexcept { return elems_ + N; }
    constexpr reverse_iterator rbegin() noexcept { return reverse_iterator{elems_}; }
    constexpr const_reverse_iterator crbegin() const noexcept {
        return const_reverse_iterator{elems_};
    }
    constexpr reverse_iterator rend() noexcept { return reverse_iterator{elems_}; }
    constexpr const_reverse_iterator crend() const noexcept {
        return const_reverse_iterator{elems_};
    }
    constexpr T* data() noexcept { return elems_; }
    constexpr const T* data() const noexcept { return elems_; }
    constexpr T& operator[](size_t i) noexcept { return elems_[i]; }
    constexpr const T& operator[](size_t i) const noexcept { return elems_[i]; }
    constexpr T& at(size_t i) { return elems_[i]; }
    constexpr const T& at(size_t i) const { return elems_[i]; }
    constexpr T& front() noexcept { return elems_[0]; }
    constexpr const T& front() const noexcept { return elems_[0]; }
    constexpr T& back() noexcept { return elems_[N - 1]; }
    constexpr const T& back() const noexcept { return elems_[N - 1]; }
    constexpr size_t size() const noexcept { return N; }
    constexpr bool empty() const noexcept { return N == 0; }
    constexpr void fill(const T& val) {
        for (size_t i = 0; i < N; ++i) elems_[i] = val;
    }
    constexpr void swap(array& o) noexcept {
        for (size_t i = 0; i < N; ++i) std::swap(elems_[i], o.elems_[i]);
    }
};

template <size_t I, typename T, size_t N>
constexpr T& get(array<T, N>& a) noexcept {
    return a.elems_[I];
}
template <size_t I, typename T, size_t N>
constexpr const T& get(const array<T, N>& a) noexcept {
    return a.elems_[I];
}
template <size_t I, typename T, size_t N>
constexpr T&& get(array<T, N>&& a) noexcept {
    return std::move(a.elems_[I]);
}

template <typename T, size_t N>
struct tuple_size<array<T, N>> {
    static constexpr size_t value = N;
};

template <size_t I, typename T, size_t N>
struct tuple_element<I, array<T, N>> {
    using type = T;
};

class [[clang::annotate("safecpp.allow_view_field")]] string {
    char* buf_ = nullptr;
    size_t sz_ = 0;

public:
    using iterator = TestIterator<char>;

    string() = default;
    string(const char*) : sz_(1) {}
    ~string() {}
    string(const string&) {}
    string(string&& o) noexcept : buf_(o.buf_), sz_(o.sz_) {
        o.buf_ = nullptr;
        o.sz_ = 0;
    }
    string& operator=(const string&) { return *this; }
    string& operator=(string&& o) noexcept {
        buf_ = o.buf_;
        sz_ = o.sz_;
        o.buf_ = nullptr;
        o.sz_ = 0;
        return *this;
    }

    operator string_view() const noexcept { return string_view(buf_, sz_); }
    const char* c_str() const noexcept { return buf_; }
    char* data() noexcept { return buf_; }
    const char* data() const noexcept { return buf_; }
    char& operator[](size_t i) { return buf_[i]; }
    iterator begin() { return iterator{buf_}; }
    iterator end() { return iterator{buf_ + sz_}; }
    size_t size() const noexcept { return sz_; }
    bool empty() const noexcept { return sz_ == 0; }
    size_t find(const char*) const noexcept { return 0; }

    void push_back(char) { ++sz_; }
    void append(const char*) { ++sz_; }
    void assign(const char*) { sz_ = 1; }
    string& insert(size_t, const char*) {
        ++sz_;
        return *this;
    }
    string& erase(size_t, size_t = 0) { return *this; }
    void clear() { sz_ = 0; }
    void reserve(size_t) {}
    void resize(size_t n) { sz_ = n; }
    template <typename Op>
    void resize_and_overwrite(size_t n, Op) {
        sz_ = n;
    }
    string& replace(size_t, size_t, const char*) { return *this; }
    template <typename R>
    string& replace_with_range(iterator, iterator, R&&) {
        return *this;
    }
    template <typename R>
    void append_range(R&&) {
        ++sz_;
    }
    void swap(string& o) noexcept {
        auto* b = buf_;
        buf_ = o.buf_;
        o.buf_ = b;
    }
    string& operator+=(const char*) {
        ++sz_;
        return *this;
    }
};

template <typename T>
class [[clang::annotate("safecpp.allow_view_field")]] deque {
    T* buf_ = nullptr;
    size_t sz_ = 0;

public:
    using iterator = TestIterator<T>;
    iterator begin() { return iterator{buf_}; }
    iterator end() { return iterator{buf_ + sz_}; }
    T& front() { return buf_[0]; }
    const T& front() const { return buf_[0]; }
    T& back() { return buf_[sz_ - 1]; }
    const T& back() const { return buf_[sz_ - 1]; }
    T& operator[](size_t i) { return buf_[i]; }
    void push_front(const T&) { ++sz_; }
    void push_front(T&&) { ++sz_; }
    void push_back(const T&) { ++sz_; }
    void push_back(T&&) { ++sz_; }
    template <typename... Args>
    T& emplace_front(Args&&...) {
        ++sz_;
        return buf_[0];
    }
    template <typename... Args>
    T& emplace_back(Args&&...) {
        ++sz_;
        return buf_[sz_ - 1];
    }
    void pop_front() {
        if (sz_ > 0) --sz_;
    }
    void pop_back() {
        if (sz_ > 0) --sz_;
    }
    iterator insert(iterator pos, const T&) {
        ++sz_;
        return pos;
    }
    iterator insert(iterator pos, T&&) {
        ++sz_;
        return pos;
    }
    void resize(size_t n) { sz_ = n; }
    void shrink_to_fit() {}
    void clear() { sz_ = 0; }
    template <typename R>
    void prepend_range(R&&) {
        ++sz_;
    }
    template <typename R>
    void append_range(R&&) {
        ++sz_;
    }
    void swap(deque& o) noexcept {
        auto* b = buf_;
        buf_ = o.buf_;
        o.buf_ = b;
    }
};

template <typename T, typename Container = deque<T>>
class [[clang::annotate("safecpp.allow_view_field")]] queue {
    Container c_;

public:
    queue() = default;
    T& front() { return c_.front(); }
    const T& front() const { return c_.front(); }
    T& back() { return c_.back(); }
    const T& back() const { return c_.back(); }
    void push(const T& v) { c_.push_back(v); }
    void push(T&& v) { c_.push_back(std::move(v)); }
    template <typename R>
    void push_range(R&& rg) {
        c_.append_range(std::forward<R>(rg));
    }
    template <typename... Args>
    decltype(auto) emplace(Args&&... args) {
        return c_.emplace_back(std::forward<Args>(args)...);
    }
    void pop() { c_.pop_front(); }
    void swap(queue& o) noexcept { c_.swap(o.c_); }
};

template <typename T, typename Container = deque<T>>
class [[clang::annotate("safecpp.allow_view_field")]] stack {
    Container c_;

public:
    stack() = default;
    T& top() { return c_.back(); }
    const T& top() const { return c_.back(); }
    void push(const T& v) { c_.push_back(v); }
    void push(T&& v) { c_.push_back(std::move(v)); }
    template <typename R>
    void push_range(R&& rg) {
        c_.append_range(std::forward<R>(rg));
    }
    template <typename... Args>
    decltype(auto) emplace(Args&&... args) {
        return c_.emplace_back(std::forward<Args>(args)...);
    }
    void pop() { c_.pop_back(); }
    void swap(stack& o) noexcept { c_.swap(o.c_); }
};

template <typename T, typename Container = vector<T>>
class [[clang::annotate("safecpp.allow_view_field")]] priority_queue {
    Container c_;

public:
    priority_queue() = default;
    const T& top() const { return c_.front(); }
    void push(const T& v) { c_.push_back(v); }
    void push(T&& v) { c_.push_back(std::move(v)); }
    template <typename R>
    void push_range(R&& rg) {
        c_.append_range(std::forward<R>(rg));
    }
    template <typename... Args>
    void emplace(Args&&... args) {
        (void)c_.emplace_back(std::forward<Args>(args)...);
    }
    void pop() { c_.pop_back(); }
    void swap(priority_queue& o) noexcept { c_.swap(o.c_); }
};

template <typename T>
class [[clang::annotate("safecpp.allow_view_field")]] list {
    T* buf_ = nullptr;
    size_t sz_ = 0;

public:
    using iterator = TestIterator<T>;
    using const_iterator = TestIterator<const T>;

    list() = default;
    ~list() {}
    list(const list&) {}
    list(list&& o) noexcept : buf_(o.buf_), sz_(o.sz_) {
        o.buf_ = nullptr;
        o.sz_ = 0;
    }
    list& operator=(const list&) { return *this; }
    list& operator=(list&& o) noexcept {
        buf_ = o.buf_;
        sz_ = o.sz_;
        o.buf_ = nullptr;
        o.sz_ = 0;
        return *this;
    }

    iterator begin() { return iterator{buf_}; }
    const_iterator begin() const { return const_iterator{buf_}; }
    const_iterator cbegin() const { return const_iterator{buf_}; }
    iterator end() { return iterator{buf_ + sz_}; }
    const_iterator end() const { return const_iterator{buf_ + sz_}; }
    const_iterator cend() const { return const_iterator{buf_ + sz_}; }
    T& front() { return buf_[0]; }
    const T& front() const { return buf_[0]; }
    T& back() { return buf_[sz_ - 1]; }
    const T& back() const { return buf_[sz_ - 1]; }
    size_t size() const { return sz_; }

    void push_back(const T&) { ++sz_; }
    void push_back(T&&) { ++sz_; }
    void push_front(const T&) { ++sz_; }
    void push_front(T&&) { ++sz_; }
    template <typename... Args>
    T& emplace_back(Args&&...) {
        ++sz_;
        return buf_[sz_ - 1];
    }
    template <typename... Args>
    T& emplace_front(Args&&...) {
        ++sz_;
        return buf_[0];
    }
    iterator insert(iterator pos, const T&) {
        ++sz_;
        return pos;
    }
    iterator insert(iterator pos, T&&) {
        ++sz_;
        return pos;
    }
    template <typename R>
    iterator insert_range(iterator pos, R&&) {
        ++sz_;
        return pos;
    }
    template <typename... Args>
    iterator emplace(iterator pos, Args&&...) {
        ++sz_;
        return pos;
    }
    template <typename R>
    void prepend_range(R&&) {
        ++sz_;
    }
    template <typename R>
    void append_range(R&&) {
        ++sz_;
    }
    void reverse() noexcept {}
    void sort() {}

    void pop_front() {
        if (sz_ > 0) --sz_;
    }
    void pop_back() {
        if (sz_ > 0) --sz_;
    }
    iterator erase(iterator pos) {
        if (sz_ > 0) --sz_;
        return pos;
    }
    size_t remove(const T&) { return 0; }
    template <typename Pred>
    size_t remove_if(Pred) {
        return 0;
    }
    size_t unique() { return 0; }
    template <typename Pred>
    size_t unique(Pred) {
        return 0;
    }
    void clear() noexcept { sz_ = 0; }
    void resize(size_t n) { sz_ = n; }
    void assign(size_t n, const T&) { sz_ = n; }
    template <typename R>
    void assign_range(R&&) {
        sz_ = 1;
    }
    void swap(list& o) noexcept {
        auto* b = buf_;
        buf_ = o.buf_;
        o.buf_ = b;
    }
    void splice(iterator, list&) {}
    void splice(iterator, list&&) {}
    void splice(iterator, list&, iterator) {}
    void splice(iterator, list&, iterator, iterator) {}
    void merge(list&) {}
    template <typename Comp>
    void merge(list&, Comp) {}
};

template <typename T>
class [[clang::annotate("safecpp.allow_view_field")]] forward_list {
    T* buf_ = nullptr;
    size_t sz_ = 0;

public:
    using iterator = TestIterator<T>;
    using const_iterator = TestIterator<const T>;

    forward_list() = default;
    ~forward_list() {}
    forward_list(const forward_list&) {}
    forward_list(forward_list&& o) noexcept : buf_(o.buf_), sz_(o.sz_) {
        o.buf_ = nullptr;
        o.sz_ = 0;
    }
    forward_list& operator=(const forward_list&) { return *this; }
    forward_list& operator=(forward_list&& o) noexcept {
        buf_ = o.buf_;
        sz_ = o.sz_;
        o.buf_ = nullptr;
        o.sz_ = 0;
        return *this;
    }

    iterator before_begin() { return iterator{buf_}; }
    const_iterator cbefore_begin() const { return const_iterator{buf_}; }
    iterator begin() { return iterator{buf_}; }
    iterator end() { return iterator{buf_ + sz_}; }
    T& front() { return buf_[0]; }

    void push_front(const T&) { ++sz_; }
    void push_front(T&&) { ++sz_; }
    template <typename... Args>
    T& emplace_front(Args&&...) {
        ++sz_;
        return buf_[0];
    }
    iterator insert_after(iterator pos, const T&) {
        ++sz_;
        return pos;
    }
    iterator insert_after(iterator pos, T&&) {
        ++sz_;
        return pos;
    }
    template <typename R>
    iterator insert_range_after(iterator pos, R&&) {
        ++sz_;
        return pos;
    }
    template <typename... Args>
    iterator emplace_after(iterator pos, Args&&...) {
        ++sz_;
        return pos;
    }
    template <typename R>
    void prepend_range(R&&) {
        ++sz_;
    }
    void reverse() noexcept {}
    void sort() {}

    void pop_front() {
        if (sz_ > 0) --sz_;
    }
    iterator erase_after(iterator pos) {
        if (sz_ > 0) --sz_;
        return pos;
    }
    size_t remove(const T&) { return 0; }
    template <typename Pred>
    size_t remove_if(Pred) {
        return 0;
    }
    size_t unique() { return 0; }
    template <typename Pred>
    size_t unique(Pred) {
        return 0;
    }
    void clear() noexcept { sz_ = 0; }
    void resize(size_t n) { sz_ = n; }
    void assign(size_t n, const T&) { sz_ = n; }
    template <typename R>
    void assign_range(R&&) {
        sz_ = 1;
    }
    void swap(forward_list& o) noexcept {
        auto* b = buf_;
        buf_ = o.buf_;
        o.buf_ = b;
    }
    void splice_after(iterator, forward_list&) {}
    void splice_after(iterator, forward_list&&) {}
    void splice_after(iterator, forward_list&, iterator) {}
    void splice_after(iterator, forward_list&, iterator, iterator) {}
    void merge(forward_list&) {}
    template <typename Comp>
    void merge(forward_list&, Comp) {}
};

template <typename K, typename V>
class [[clang::annotate("safecpp.allow_view_field")]] unordered_map {
    V* val_ = nullptr;

public:
    using iterator = TestIterator<V>;
    struct node_type {};
    iterator begin() { return iterator{val_}; }
    iterator end() { return iterator{val_}; }
    iterator find(const K&) { return iterator{val_}; }
    pair<iterator, iterator> equal_range(const K&) { return {iterator{val_}, iterator{val_}}; }
    V& operator[](const K&) { return *val_; }
    V& operator[](K&&) { return *val_; }
    V& at(const K&) { return *val_; }
    pair<iterator, bool> insert(const pair<K, V>&) { return {iterator{val_}, true}; }
    pair<iterator, bool> insert(pair<K, V>&&) { return {iterator{val_}, true}; }
    iterator insert(iterator pos, const pair<K, V>&) { return pos; }
    iterator insert(iterator pos, pair<K, V>&&) { return pos; }
    template <typename R>
    void insert_range(R&&) {}
    template <typename... Args>
    pair<iterator, bool> emplace(Args&&...) {
        return {iterator{val_}, true};
    }
    template <typename... Args>
    iterator emplace_hint(iterator pos, Args&&...) {
        return pos;
    }
    template <typename... Args>
    pair<iterator, bool> try_emplace(const K&, Args&&...) {
        return {iterator{val_}, true};
    }
    template <typename... Args>
    iterator try_emplace(iterator pos, const K&, Args&&...) {
        return pos;
    }
    template <typename M>
    pair<iterator, bool> insert_or_assign(const K&, M&&) {
        return {iterator{val_}, true};
    }
    template <typename M>
    iterator insert_or_assign(iterator pos, const K&, M&&) {
        return pos;
    }
    size_t erase(const K&) { return 0; }
    iterator erase(iterator pos) { return pos; }
    node_type extract(const K&) { return {}; }
    void rehash(size_t) {}
    void reserve(size_t) {}
    void merge(unordered_map&) {}
    void swap(unordered_map& o) noexcept {
        V* p = val_;
        val_ = o.val_;
        o.val_ = p;
    }
    void clear() {}
};

template <typename K>
class [[clang::annotate("safecpp.allow_view_field")]] unordered_set {
    K* val_ = nullptr;

public:
    using iterator = TestIterator<K>;
    struct node_type {};
    iterator begin() { return iterator{val_}; }
    iterator end() { return iterator{val_}; }
    iterator find(const K&) { return iterator{val_}; }
    pair<iterator, bool> insert(const K&) { return {iterator{val_}, true}; }
    pair<iterator, bool> insert(K&&) { return {iterator{val_}, true}; }
    template <typename R>
    void insert_range(R&&) {}
    template <typename... Args>
    pair<iterator, bool> emplace(Args&&...) {
        return {iterator{val_}, true};
    }
    template <typename... Args>
    iterator emplace_hint(iterator pos, Args&&...) {
        return pos;
    }
    void rehash(size_t) {}
    void reserve(size_t) {}
    void merge(unordered_set&) {}
    size_t erase(const K&) { return 0; }
    node_type extract(const K&) { return {}; }
    void clear() {}
};

template <typename K, typename V>
class [[clang::annotate("safecpp.allow_view_field")]] map {
    V* val_ = nullptr;

public:
    using iterator = TestIterator<V>;
    struct node_type {};
    iterator begin() { return iterator{val_}; }
    iterator end() { return iterator{val_}; }
    iterator find(const K&) { return iterator{val_}; }
    pair<iterator, iterator> equal_range(const K&) { return {iterator{val_}, iterator{val_}}; }
    V& operator[](const K&) { return *val_; }
    V& operator[](K&&) { return *val_; }
    V& at(const K&) { return *val_; }
    pair<iterator, bool> insert(const pair<K, V>&) { return {iterator{val_}, true}; }
    pair<iterator, bool> insert(pair<K, V>&&) { return {iterator{val_}, true}; }
    template <typename R>
    void insert_range(R&&) {}
    template <typename... Args>
    pair<iterator, bool> emplace(Args&&...) {
        return {iterator{val_}, true};
    }
    template <typename... Args>
    iterator emplace_hint(iterator pos, Args&&...) {
        return pos;
    }
    template <typename... Args>
    pair<iterator, bool> try_emplace(const K&, Args&&...) {
        return {iterator{val_}, true};
    }
    template <typename... Args>
    iterator try_emplace(iterator pos, const K&, Args&&...) {
        return pos;
    }
    template <typename M>
    pair<iterator, bool> insert_or_assign(const K&, M&&) {
        return {iterator{val_}, true};
    }
    template <typename M>
    iterator insert_or_assign(iterator pos, const K&, M&&) {
        return pos;
    }
    void merge(map&) {}
    node_type extract(const K&) { return {}; }
    size_t erase(const K&) { return 0; }
    iterator erase(iterator pos) { return pos; }
    void swap(map& o) noexcept {
        V* p = val_;
        val_ = o.val_;
        o.val_ = p;
    }
    void clear() {}
};

template <typename K>
class [[clang::annotate("safecpp.allow_view_field")]] set {
    K* val_ = nullptr;

public:
    using iterator = TestIterator<K>;
    struct node_type {};
    iterator begin() { return iterator{val_}; }
    iterator end() { return iterator{val_}; }
    iterator find(const K&) { return iterator{val_}; }
    pair<iterator, bool> insert(const K&) { return {iterator{val_}, true}; }
    pair<iterator, bool> insert(K&&) { return {iterator{val_}, true}; }
    template <typename... Args>
    pair<iterator, bool> emplace(Args&&...) {
        return {iterator{val_}, true};
    }
    size_t erase(const K&) { return 0; }
    iterator erase(iterator pos) { return pos; }
    void clear() {}
};

template <typename K, typename V>
class [[clang::annotate("safecpp.allow_view_field")]] flat_map {
    V* val_ = nullptr;

public:
    using iterator = TestIterator<V>;
    iterator begin() { return iterator{val_}; }
    iterator end() { return iterator{val_}; }
    iterator find(const K&) { return iterator{val_}; }
    pair<iterator, iterator> equal_range(const K&) { return {iterator{val_}, iterator{val_}}; }
    V& operator[](const K&) { return *val_; }
    V& operator[](K&&) { return *val_; }
    V& at(const K&) { return *val_; }
    pair<iterator, bool> insert(const pair<K, V>&) { return {iterator{val_}, true}; }
    template <typename R>
    void insert_range(R&&) {}
    template <typename... Args>
    pair<iterator, bool> emplace(Args&&...) {
        return {iterator{val_}, true};
    }
    template <typename... Args>
    iterator emplace_hint(iterator pos, Args&&...) {
        return pos;
    }
    template <typename... Args>
    pair<iterator, bool> try_emplace(const K&, Args&&...) {
        return {iterator{val_}, true};
    }
    template <typename M>
    pair<iterator, bool> insert_or_assign(const K&, M&&) {
        return {iterator{val_}, true};
    }
    void reserve(size_t) {}
    template <typename KC, typename VC>
    void replace(KC&&, VC&&) {}
    int extract() { return 0; }
    size_t erase(const K&) { return 0; }
    void clear() {}
};

template <typename C, typename T>
size_t erase(C&, const T&) {
    return 0;
}

template <typename C, typename Pred>
size_t erase_if(C&, Pred) {
    return 0;
}

template <typename T>
class [[clang::annotate("safecpp.allow_view_field")]] unique_ptr {
    T* ptr_ = nullptr;

public:
    unique_ptr() = default;
    unique_ptr(decltype(nullptr)) noexcept {}
    explicit unique_ptr(T* p) : ptr_(p) {}
    ~unique_ptr() {}
    unique_ptr(const unique_ptr&) = delete;
    unique_ptr& operator=(const unique_ptr&) = delete;
    unique_ptr(unique_ptr&& o) noexcept : ptr_(o.ptr_) { o.ptr_ = nullptr; }
    unique_ptr& operator=(unique_ptr&& o) noexcept {
        ptr_ = o.ptr_;
        o.ptr_ = nullptr;
        return *this;
    }
    unique_ptr& operator=(decltype(nullptr)) noexcept {
        ptr_ = nullptr;
        return *this;
    }
    void reset(T* p = nullptr) noexcept { ptr_ = p; }
    T* release() noexcept {
        T* p = ptr_;
        ptr_ = nullptr;
        return p;
    }
    void swap(unique_ptr& o) noexcept {
        T* p = ptr_;
        ptr_ = o.ptr_;
        o.ptr_ = p;
    }
    T& operator*() const { return *ptr_; }
    T* operator->() const { return ptr_; }
    T* get() const { return ptr_; }
    explicit operator bool() const { return ptr_ != nullptr; }
};

template <typename T>
class [[clang::annotate("safecpp.allow_view_field")]] unique_ptr<T[]> {
    T* ptr_ = nullptr;

public:
    unique_ptr() = default;
    unique_ptr(decltype(nullptr)) noexcept {}
    explicit unique_ptr(T* p) : ptr_(p) {}
    ~unique_ptr() {}
    unique_ptr(const unique_ptr&) = delete;
    unique_ptr& operator=(const unique_ptr&) = delete;
    unique_ptr(unique_ptr&& o) noexcept : ptr_(o.ptr_) { o.ptr_ = nullptr; }
    unique_ptr& operator=(unique_ptr&& o) noexcept {
        ptr_ = o.ptr_;
        o.ptr_ = nullptr;
        return *this;
    }
    unique_ptr& operator=(decltype(nullptr)) noexcept {
        ptr_ = nullptr;
        return *this;
    }
    void reset(T* p = nullptr) noexcept { ptr_ = p; }
    T* release() noexcept {
        T* p = ptr_;
        ptr_ = nullptr;
        return p;
    }
    T& operator[](size_t i) const { return ptr_[i]; }
    T* get() const { return ptr_; }
    explicit operator bool() const { return ptr_ != nullptr; }
};

template <typename T, typename... Args>
unique_ptr<T> make_unique(Args&&...);

template <typename T>
class weak_ptr;

template <typename T>
class [[clang::annotate("safecpp.allow_view_field")]] __shared_ptr {
protected:
    T* ptr_ = nullptr;

public:
    __shared_ptr() = default;
    explicit __shared_ptr(T* p) : ptr_(p) {}
    ~__shared_ptr() {}
    void reset() noexcept { ptr_ = nullptr; }
    template <typename Y>
    void reset(Y* p) {
        ptr_ = p;
    }
    template <typename U = T>
    U& operator*() const noexcept {
        return *ptr_;
    }
    T* operator->() const noexcept { return ptr_; }
    T* get() const noexcept { return ptr_; }
    explicit operator bool() const noexcept { return ptr_ != nullptr; }
};

template <typename T>
class [[clang::annotate("safecpp.allow_view_field")]] shared_ptr : public __shared_ptr<T> {
public:
    shared_ptr() = default;
    shared_ptr(decltype(nullptr)) noexcept {}
    explicit shared_ptr(T* p) : __shared_ptr<T>(p) {}
    shared_ptr(unique_ptr<T>&& o) noexcept : __shared_ptr<T>(o.release()) {}
    template <typename Y>
    explicit shared_ptr(const weak_ptr<Y>&) {}
    template <typename Y>
    shared_ptr(const shared_ptr<Y>&, T* ptr) noexcept : __shared_ptr<T>(ptr) {}
    template <typename Y>
    shared_ptr(shared_ptr<Y>&&, T* ptr) noexcept : __shared_ptr<T>(ptr) {}
    template <typename Y>
    shared_ptr(const shared_ptr<Y>& o) noexcept : __shared_ptr<T>(o.get()) {}
    template <typename Y>
    shared_ptr(shared_ptr<Y>&& o) noexcept : __shared_ptr<T>(o.get()) {}
    shared_ptr(const shared_ptr&) = default;
    shared_ptr(shared_ptr&&) noexcept = default;
    shared_ptr& operator=(const shared_ptr&) = default;
    shared_ptr& operator=(shared_ptr&&) noexcept = default;
    shared_ptr& operator=(decltype(nullptr)) noexcept {
        this->ptr_ = nullptr;
        return *this;
    }
    void swap(shared_ptr& o) noexcept {
        T* p = this->ptr_;
        this->ptr_ = o.ptr_;
        o.ptr_ = p;
    }
};

template <typename T>
class weak_ptr {
public:
    weak_ptr() noexcept = default;
    ~weak_ptr() {}
    weak_ptr(const weak_ptr&) noexcept = default;
    weak_ptr(weak_ptr&&) noexcept = default;
    template <typename Y>
    weak_ptr(const shared_ptr<Y>&) noexcept {}
    template <typename Y>
    weak_ptr(const weak_ptr<Y>&) noexcept {}
    template <typename Y>
    weak_ptr(weak_ptr<Y>&&) noexcept {}
    weak_ptr& operator=(const weak_ptr&) noexcept = default;
    weak_ptr& operator=(weak_ptr&&) noexcept = default;
    template <typename Y>
    weak_ptr& operator=(const shared_ptr<Y>&) noexcept {
        return *this;
    }
    template <typename Y>
    weak_ptr& operator=(const weak_ptr<Y>&) noexcept {
        return *this;
    }
    template <typename Y>
    weak_ptr& operator=(weak_ptr<Y>&&) noexcept {
        return *this;
    }
    void reset() noexcept {}
    void swap(weak_ptr&) noexcept {}
    shared_ptr<T> lock() const noexcept;
};

template <typename T>
class enable_shared_from_this {
protected:
    constexpr enable_shared_from_this() noexcept = default;
    enable_shared_from_this(const enable_shared_from_this&) noexcept = default;
    enable_shared_from_this& operator=(const enable_shared_from_this&) noexcept { return *this; }
    ~enable_shared_from_this() = default;

public:
    shared_ptr<T> shared_from_this();
    shared_ptr<const T> shared_from_this() const;
    weak_ptr<T> weak_from_this() noexcept;
    weak_ptr<const T> weak_from_this() const noexcept;
};

template <typename T, typename... Args>
shared_ptr<T> make_shared(Args&&...);

template <typename T, typename U>
shared_ptr<T> static_pointer_cast(const shared_ptr<U>& r) noexcept;
template <typename T, typename U>
shared_ptr<T> static_pointer_cast(shared_ptr<U>&& r) noexcept;
template <typename T, typename U>
shared_ptr<T> dynamic_pointer_cast(const shared_ptr<U>& r) noexcept;
template <typename T, typename U>
shared_ptr<T> dynamic_pointer_cast(shared_ptr<U>&& r) noexcept;
template <typename T, typename U>
shared_ptr<T> const_pointer_cast(const shared_ptr<U>& r) noexcept;
template <typename T, typename U>
shared_ptr<T> const_pointer_cast(shared_ptr<U>&& r) noexcept;
template <typename T, typename U>
shared_ptr<T> reinterpret_pointer_cast(const shared_ptr<U>& r) noexcept;
template <typename T, typename U>
shared_ptr<T> reinterpret_pointer_cast(shared_ptr<U>&& r) noexcept;

template <typename T>
class [[clang::annotate("safecpp.allow_view_field")]] reference_wrapper {
    T* ptr_;

public:
    reference_wrapper(T& x) noexcept : ptr_(&x) {}
    T& get() const noexcept { return *ptr_; }
    operator T&() const noexcept { return *ptr_; }
    template <typename... Args>
    decltype(auto) operator()(Args&&... args) const {
        return (*ptr_)(std::forward<Args>(args)...);
    }
};

template <typename T>
reference_wrapper<T> ref(T& x) noexcept {
    return reference_wrapper<T>(x);
}

template <typename T>
reference_wrapper<T> ref(reference_wrapper<T> x) noexcept {
    return x;
}

template <typename T>
reference_wrapper<const T> cref(const T& x) noexcept {
    return reference_wrapper<const T>(x);
}

template <typename T>
reference_wrapper<const T> cref(reference_wrapper<T> x) noexcept {
    return reference_wrapper<const T>(x.get());
}

namespace placeholders {
struct _Ph1 {};
inline constexpr _Ph1 _1{};
}  // namespace placeholders

template <typename... Ts>
struct _Bind_front {
    int operator()() const { return 0; }
    int operator()(int) const { return 0; }
    int operator()(int, int) const { return 0; }
};

template <typename... Ts>
struct _Bind_back {
    int operator()() const { return 0; }
    int operator()(int) const { return 0; }
};

template <typename... Ts>
struct _Bind {
    int operator()() const { return 0; }
    int operator()(int) const { return 0; }
};

template <typename F>
struct _Not_fn {
    bool operator()() const { return false; }
    bool operator()(int) const { return false; }
};

template <typename PM>
struct _Mem_fn {
    template <typename Obj, typename... Args>
    int operator()(Obj&&, Args&&...) const {
        return 0;
    }
};

template <typename F, typename... Args>
_Bind_front<F, Args...> bind_front(F&&, Args&&...) {
    return {};
}

template <auto Fn, typename... Args>
_Bind_front<Args...> bind_front(Args&&...) {
    return {};
}

template <typename F, typename... Args>
_Bind_back<F, Args...> bind_back(F&&, Args&&...) {
    return {};
}

template <auto Fn, typename... Args>
_Bind_back<Args...> bind_back(Args&&...) {
    return {};
}

template <typename F, typename... Args>
_Bind<F, Args...> bind(F&&, Args&&...) {
    return {};
}

template <typename R, typename F, typename... Args>
_Bind<R, F, Args...> bind(F&&, Args&&...) {
    return {};
}

template <typename F>
_Not_fn<F> not_fn(F&&) {
    return {};
}

template <auto Fn>
_Not_fn<decltype(Fn)> not_fn() {
    return {};
}

template <typename PM>
_Mem_fn<PM> mem_fn(PM) {
    return {};
}

template <typename F, typename... Args>
decltype(auto) invoke(F&& f, Args&&... args) {
    return std::forward<F>(f)(std::forward<Args>(args)...);
}

template <typename R, typename C, typename Obj, typename... Args>
R invoke(R (C::*pmf)(Args...), Obj&& obj, Args&&... args) {
    return (std::forward<Obj>(obj).*pmf)(std::forward<Args>(args)...);
}

template <typename R, typename C, typename Obj, typename... Args>
R invoke(R (C::*pmf)(Args...) const, Obj&& obj, Args&&... args) {
    return (std::forward<Obj>(obj).*pmf)(std::forward<Args>(args)...);
}

template <typename R, typename C, typename Obj, typename... Args>
R invoke(R (C::*pmf)(Args...), Obj* obj, Args&&... args) {
    return (obj->*pmf)(std::forward<Args>(args)...);
}

template <typename R, typename C, typename Obj, typename... Args>
R invoke(R (C::*pmf)(Args...) const, const Obj* obj, Args&&... args) {
    return (obj->*pmf)(std::forward<Args>(args)...);
}

template <typename Ret, typename F, typename... Args>
Ret invoke_r(F&& f, Args&&... args) {
    if constexpr (__is_same(Ret, void)) {
        (void)std::invoke(std::forward<F>(f), std::forward<Args>(args)...);
    } else {
        return static_cast<Ret>(std::invoke(std::forward<F>(f), std::forward<Args>(args)...));
    }
}

template <typename F, typename Tuple>
void apply(F&&, Tuple&&) {}

struct nullopt_t {
    explicit constexpr nullopt_t(int) {}
};
inline constexpr nullopt_t nullopt{0};

template <typename T>
class [[clang::annotate("safecpp.allow_view_field")]] __optional_destruct_base {
protected:
    T val_{};
    bool engaged_ = false;

public:
    constexpr __optional_destruct_base() = default;
    constexpr void reset() noexcept { engaged_ = false; }
};

template <typename T>
class [[clang::annotate("safecpp.allow_view_field")]] __optional_storage_base
    : public __optional_destruct_base<T> {
public:
    constexpr T& operator*() & noexcept { return this->val_; }
    constexpr const T& operator*() const& noexcept { return this->val_; }
    constexpr T* operator->() noexcept { return &this->val_; }
    constexpr const T* operator->() const noexcept { return &this->val_; }
    constexpr T& value() & { return this->val_; }
    constexpr const T& value() const& { return this->val_; }
    constexpr bool has_value() const noexcept { return this->engaged_; }
};

template <typename T>
class [[clang::annotate("safecpp.allow_view_field")]] optional
    : public __optional_storage_base<T> {
public:
    constexpr optional() = default;
    constexpr optional(nullopt_t) noexcept {}
    constexpr optional(const T& v) {
        this->val_ = v;
        this->engaged_ = true;
    }
    constexpr optional(T&& v) {
        this->val_ = std::move(v);
        this->engaged_ = true;
    }
    optional& operator=(nullopt_t) noexcept {
        this->engaged_ = false;
        return *this;
    }
    optional& operator=(const optional& o) {
        this->engaged_ = o.engaged_;
        return *this;
    }
    optional& operator=(optional&& o) noexcept {
        this->engaged_ = o.engaged_;
        return *this;
    }
    template <typename... Args>
    T& emplace(Args&&... args) {
        this->val_ = T(std::forward<Args>(args)...);
        this->engaged_ = true;
        return this->val_;
    }
    template <typename U>
    T value_or(U&& default_val) const& {
        return this->engaged_ ? this->val_ : static_cast<T>(std::forward<U>(default_val));
    }
    void swap(optional& o) noexcept {
        bool e = this->engaged_;
        this->engaged_ = o.engaged_;
        o.engaged_ = e;
    }
};

class [[clang::annotate("safecpp.allow_view_field")]] any {
public:
    any() = default;
    template <typename T>
    any(T&&) {}
    void reset() noexcept {}
    template <typename T, typename... Args>
    T& emplace(Args&&...);
    void swap(any&) noexcept {}
};

template <typename T>
T any_cast(any&);
template <typename T>
T any_cast(const any&);
template <typename T>
T* any_cast(any*) noexcept;
template <typename T>
const T* any_cast(const any*) noexcept;

template <typename... Ts>
class [[clang::annotate("safecpp.allow_view_field")]] variant {
public:
    variant() = default;
    template <typename T>
    variant(T&&) {}
    template <typename T>
    variant& operator=(T&&) {
        return *this;
    }
    template <typename T, typename... Args>
    T& emplace(Args&&...);
    void swap(variant&) noexcept {}
};

template <size_t I, typename... Ts>
struct variant_alternative;
template <size_t I, typename Head, typename... Tail>
struct variant_alternative<I, Head, Tail...> {
    using type = typename variant_alternative<I - 1, Tail...>::type;
};
template <typename Head, typename... Tail>
struct variant_alternative<0, Head, Tail...> {
    using type = Head;
};

template <size_t I, typename... Ts>
typename variant_alternative<I, Ts...>::type& get(variant<Ts...>&);
template <typename T, typename... Ts>
T& get(variant<Ts...>&);
template <size_t I, typename... Ts>
typename variant_alternative<I, Ts...>::type* get_if(variant<Ts...>*) noexcept;
template <typename T, typename... Ts>
T* get_if(variant<Ts...>*) noexcept;

template <typename E>
struct unexpected {
    E err_;
    explicit unexpected(E e) : err_(std::move(e)) {}
};

template <typename T, typename E>
class [[clang::annotate("safecpp.allow_view_field")]] expected {
    T val_{};
    E err_{};

public:
    expected() = default;
    expected& operator=(const unexpected<E>& u) {
        err_ = u.err_;
        return *this;
    }
    template <typename... Args>
    T& emplace(Args&&... args) noexcept {
        val_ = T(std::forward<Args>(args)...);
        return val_;
    }
    T& operator*() & noexcept { return val_; }
    const T& operator*() const& noexcept { return val_; }
    T* operator->() noexcept { return &val_; }
    const T* operator->() const noexcept { return &val_; }
    T& value() & { return val_; }
    const T& value() const& { return val_; }
    E& error() & noexcept { return err_; }
    void swap(expected&) noexcept {}
};

template <typename Sig>
class function;

template <typename R, typename... Args>
class function<R(Args...)> {
public:
    function() = default;
    function(decltype(nullptr)) noexcept {}
    function(const function&) = default;
    function(function&&) noexcept = default;
    template <typename F>
    function(F&&) {}
    function& operator=(const function&) = default;
    function& operator=(function&&) noexcept = default;
    function& operator=(decltype(nullptr)) noexcept {
        return *this;
    }
    template <typename F>
    function& operator=(F&&) {
        return *this;
    }
    void swap(function&) noexcept {}
    R operator()(Args...) const { return R(); }
};

template <typename Sig>
class move_only_function;

template <typename R, typename... Args>
class move_only_function<R(Args...)> {
public:
    move_only_function() = default;
    move_only_function(decltype(nullptr)) noexcept {}
    move_only_function(const move_only_function&) = delete;
    move_only_function(move_only_function&&) noexcept = default;
    template <typename F>
    move_only_function(F&&) {}
    move_only_function& operator=(const move_only_function&) = delete;
    move_only_function& operator=(move_only_function&&) noexcept = default;
    move_only_function& operator=(decltype(nullptr)) noexcept {
        return *this;
    }
    template <typename F>
    move_only_function& operator=(F&&) {
        return *this;
    }
    void swap(move_only_function&) noexcept {}
    R operator()(Args...) const { return R(); }
};

template <typename Sig>
class copyable_function;

template <typename R, typename... Args>
class copyable_function<R(Args...)> {
public:
    copyable_function() = default;
    copyable_function(decltype(nullptr)) noexcept {}
    copyable_function(const copyable_function&) = default;
    copyable_function(copyable_function&&) noexcept = default;
    template <typename F>
    copyable_function(F&&) {}
    copyable_function& operator=(const copyable_function&) = default;
    copyable_function& operator=(copyable_function&&) noexcept = default;
    copyable_function& operator=(decltype(nullptr)) noexcept {
        return *this;
    }
    template <typename F>
    copyable_function& operator=(F&&) {
        return *this;
    }
    void swap(copyable_function&) noexcept {}
    R operator()(Args...) const { return R(); }
};

template <typename Sig>
class function_ref;

template <typename R, typename... Args>
class function_ref<R(Args...)> {
public:
    function_ref() = default;
    function_ref(const function_ref&) = default;
    template <typename F>
    function_ref(F&&) noexcept {}
    function_ref& operator=(const function_ref&) = default;
    template <typename F>
    function_ref& operator=(F&&) noexcept {
        return *this;
    }
    R operator()(Args...) const { return R(); }
};

struct identity {
    template <typename T>
    constexpr T&& operator()(T&& t) const noexcept {
        return static_cast<T&&>(t);
    }
};

class thread {
public:
    template <typename F, typename... Args>
    explicit thread(F&&, Args&&...) {}
    void join() {}
};

class jthread {
public:
    template <typename F, typename... Args>
    explicit jthread(F&&, Args&&...) {}
};

enum class launch { async = 1 };

template <typename F, typename... Args>
int async(F&&, Args&&...) {
    return 0;
}

template <typename F, typename... Args>
int async(launch, F&&, Args&&...) {
    return 0;
}

template <typename C>
auto begin(C& c) {
    return c.begin();
}
template <typename C>
auto cbegin(const C& c) {
    return c.cbegin();
}
template <typename C>
auto end(C& c) {
    return c.end();
}
template <typename C>
auto cend(const C& c) {
    return c.cend();
}
template <typename C>
auto rbegin(C& c) {
    return c.rbegin();
}
template <typename C>
auto crbegin(const C& c) {
    return c.crbegin();
}
template <typename C>
auto rend(C& c) {
    return c.rend();
}
template <typename C>
auto crend(const C& c) {
    return c.crend();
}
template <typename C>
auto data(C& c) {
    return c.data();
}
template <typename T, size_t N>
constexpr T* data(T (&a)[N]) noexcept {
    return a;
}
template <typename It>
It next(It it, long n = 1) {
    return it + n;
}
template <typename It>
It prev(It it, long n = 1) {
    return it - n;
}

template <typename It>
class [[clang::annotate("safecpp.allow_view_field")]] reverse_iterator {
    It current_{};

public:
    reverse_iterator() = default;
    explicit reverse_iterator(It x) : current_(x) {}
    It base() const { return current_; }
    decltype(auto) operator*() const {
        It tmp = current_;
        --tmp;
        return *tmp;
    }
    auto operator->() const {
        It tmp = current_;
        --tmp;
        return tmp;
    }
    reverse_iterator& operator++() {
        --current_;
        return *this;
    }
    reverse_iterator& operator--() {
        ++current_;
        return *this;
    }
    reverse_iterator operator+(size_t n) const { return reverse_iterator(current_ - n); }
    decltype(auto) operator[](size_t n) const { return *(*this + n); }
};

template <typename It>
reverse_iterator<It> make_reverse_iterator(It i) {
    return reverse_iterator<It>(i);
}

template <typename It>
class [[clang::annotate("safecpp.allow_view_field")]] move_iterator {
    It current_{};

public:
    move_iterator() = default;
    explicit move_iterator(It x) : current_(x) {}
    const It& base() const& noexcept { return current_; }
    It base() && { return std::move(current_); }
    auto operator*() const -> typename remove_reference<decltype(*current_)>::type&& {
        return std::move(*current_);
    }
    It operator->() const { return current_; }
    move_iterator& operator++() {
        ++current_;
        return *this;
    }
    move_iterator& operator--() {
        --current_;
        return *this;
    }
    move_iterator operator+(size_t n) const { return move_iterator(current_ + n); }
};

template <typename It>
move_iterator<It> make_move_iterator(It i) {
    return move_iterator<It>(std::move(i));
}

template <typename It>
class [[clang::annotate("safecpp.allow_view_field")]] basic_const_iterator {
    It current_{};

public:
    basic_const_iterator() = default;
    explicit basic_const_iterator(It x) : current_(x) {}
    const It& base() const& noexcept { return current_; }
    It base() && { return std::move(current_); }
    const typename remove_reference<decltype(*current_)>::type& operator*() const {
        return *current_;
    }
    auto operator->() const { return current_; }
    basic_const_iterator& operator++() {
        ++current_;
        return *this;
    }
};

template <typename It>
basic_const_iterator<It> make_const_iterator(It i) {
    return basic_const_iterator<It>(std::move(i));
}

template <typename It>
class [[clang::annotate("safecpp.allow_view_field")]] counted_iterator {
    It current_{};
    size_t length_ = 0;

public:
    counted_iterator() = default;
    counted_iterator(It x, size_t n) : current_(x), length_(n) {}
    const It& base() const& noexcept { return current_; }
    It base() && { return std::move(current_); }
    decltype(auto) operator*() const { return *current_; }
    auto operator->() const { return current_; }
    counted_iterator& operator++() {
        ++current_;
        --length_;
        return *this;
    }
};

template <typename It>
counted_iterator<It> make_counted_iterator(It i, size_t n) {
    return counted_iterator<It>(std::move(i), n);
}

template <typename Container>
class [[clang::annotate("safecpp.allow_view_field")]] back_insert_iterator {
    Container* container_ = nullptr;

public:
    explicit back_insert_iterator(Container& c) : container_(&c) {}
    template <typename T>
    back_insert_iterator& operator=(const T& v) {
        container_->push_back(v);
        return *this;
    }
    back_insert_iterator& operator*() { return *this; }
    back_insert_iterator& operator++() { return *this; }
    back_insert_iterator& operator++(int) { return *this; }
};

template <typename Container>
back_insert_iterator<Container> back_inserter(Container& c) {
    return back_insert_iterator<Container>(c);
}

template <typename Container>
class [[clang::annotate("safecpp.allow_view_field")]] front_insert_iterator {
    Container* container_ = nullptr;

public:
    explicit front_insert_iterator(Container& c) : container_(&c) {}
    template <typename T>
    front_insert_iterator& operator=(const T& v) {
        container_->push_front(v);
        return *this;
    }
    front_insert_iterator& operator*() { return *this; }
    front_insert_iterator& operator++() { return *this; }
    front_insert_iterator& operator++(int) { return *this; }
};

template <typename Container>
front_insert_iterator<Container> front_inserter(Container& c) {
    return front_insert_iterator<Container>(c);
}

template <typename Container>
class [[clang::annotate("safecpp.allow_view_field")]] insert_iterator {
    Container* container_ = nullptr;
    typename Container::iterator iter_{};

public:
    insert_iterator(Container& c, typename Container::iterator i) : container_(&c), iter_(i) {}
    template <typename T>
    insert_iterator& operator=(const T& v) {
        iter_ = container_->insert(iter_, v);
        ++iter_;
        return *this;
    }
    insert_iterator& operator*() { return *this; }
    insert_iterator& operator++() { return *this; }
    insert_iterator& operator++(int) { return *this; }
};

template <typename Container>
insert_iterator<Container> inserter(Container& c, typename Container::iterator i) {
    return insert_iterator<Container>(c, i);
}

namespace execution {
struct sequenced_policy {};
struct parallel_policy {};
inline constexpr sequenced_policy seq{};
inline constexpr parallel_policy par{};
}  // namespace execution

template <typename It, typename T>
It find(It first, It, const T&) {
    return first;
}
template <typename Policy, typename It, typename T>
It find(Policy&&, It first, It, const T&) {
    return first;
}
template <typename It, typename Pred>
It find_if(It first, It, Pred) {
    return first;
}
template <typename It, typename Pred>
It find_if_not(It first, It, Pred) {
    return first;
}
template <typename It1, typename It2>
It1 find_end(It1 first1, It1, It2, It2) {
    return first1;
}
template <typename It1, typename It2>
It1 find_first_of(It1 first1, It1, It2, It2) {
    return first1;
}
template <typename It>
It adjacent_find(It first, It) {
    return first;
}
template <typename It1, typename It2>
It1 search(It1 first1, It1, It2, It2) {
    return first1;
}
template <typename It, typename Size, typename T>
It search_n(It first, It, Size, const T&) {
    return first;
}
template <typename It, typename T>
It lower_bound(It first, It, const T&) {
    return first;
}
template <typename It, typename T>
It upper_bound(It first, It, const T&) {
    return first;
}
template <typename It>
It min_element(It first, It) {
    return first;
}
template <typename It>
It max_element(It first, It) {
    return first;
}
template <typename It, typename Pred>
It partition_point(It first, It, Pred) {
    return first;
}
template <typename It>
It is_sorted_until(It first, It) {
    return first;
}
template <typename It>
It is_heap_until(It first, It) {
    return first;
}
template <typename It, typename T>
It remove(It first, It, const T&) {
    return first;
}
template <typename It, typename Pred>
It remove_if(It first, It, Pred) {
    return first;
}
template <typename It>
It unique(It first, It) {
    return first;
}
template <typename It, typename Pred>
It partition(It first, It, Pred) {
    return first;
}
template <typename It, typename Pred>
It stable_partition(It first, It, Pred) {
    return first;
}
template <typename It>
It rotate(It first, It, It) {
    return first;
}
template <typename Policy, typename It>
It rotate(Policy&&, It first, It, It) {
    return first;
}
template <typename BiIt>
void reverse(BiIt, BiIt) {}
template <typename Policy, typename BiIt>
void reverse(Policy&&, BiIt, BiIt) {}
template <typename RandIt>
void sort(RandIt, RandIt) {}
template <typename RandIt, typename Comp>
void sort(RandIt, RandIt, Comp) {}
template <typename Policy, typename RandIt>
void sort(Policy&&, RandIt, RandIt) {}
template <typename Policy, typename RandIt, typename Comp>
void sort(Policy&&, RandIt, RandIt, Comp) {}
template <typename RandIt>
void stable_sort(RandIt, RandIt) {}
template <typename RandIt, typename Comp>
void stable_sort(RandIt, RandIt, Comp) {}
template <typename RandIt>
void partial_sort(RandIt, RandIt, RandIt) {}
template <typename RandIt, typename Comp>
void partial_sort(RandIt, RandIt, RandIt, Comp) {}
template <typename RandIt>
void nth_element(RandIt, RandIt, RandIt) {}
template <typename RandIt, typename Comp>
void nth_element(RandIt, RandIt, RandIt, Comp) {}
template <typename BiIt>
void inplace_merge(BiIt, BiIt, BiIt) {}
template <typename BiIt, typename Comp>
void inplace_merge(BiIt, BiIt, BiIt, Comp) {}
template <typename RandIt, typename URBG>
void shuffle(RandIt, RandIt, URBG&&) {}
template <typename RandIt>
void random_shuffle(RandIt, RandIt) {}
template <typename RandIt>
void make_heap(RandIt, RandIt) {}
template <typename RandIt>
void push_heap(RandIt, RandIt) {}
template <typename RandIt>
void pop_heap(RandIt, RandIt) {}
template <typename RandIt>
void sort_heap(RandIt, RandIt) {}
template <typename BiIt>
bool next_permutation(BiIt, BiIt) {
    return true;
}
template <typename BiIt>
bool prev_permutation(BiIt, BiIt) {
    return true;
}
template <typename FwdIt1, typename FwdIt2>
FwdIt2 swap_ranges(FwdIt1, FwdIt1, FwdIt2 first2) {
    return first2;
}
template <typename Policy, typename FwdIt1, typename FwdIt2>
FwdIt2 swap_ranges(Policy&&, FwdIt1, FwdIt1, FwdIt2 first2) {
    return first2;
}
template <typename OutIt, typename T>
void fill(OutIt, OutIt, const T&) {}
template <typename Policy, typename OutIt, typename T>
void fill(Policy&&, OutIt, OutIt, const T&) {}
template <typename OutIt, typename Size, typename T>
OutIt fill_n(OutIt first, Size, const T&) {
    return first;
}
template <typename Policy, typename OutIt, typename Size, typename T>
OutIt fill_n(Policy&&, OutIt first, Size, const T&) {
    return first;
}
template <typename FwdIt, typename Gen>
void generate(FwdIt, FwdIt, Gen) {}
template <typename OutIt, typename Size, typename Gen>
OutIt generate_n(OutIt first, Size, Gen) {
    return first;
}
template <typename FwdIt, typename T>
void iota(FwdIt, FwdIt, T) {}
template <typename FwdIt, typename T>
void replace(FwdIt, FwdIt, const T&, const T&) {}
template <typename FwdIt, typename Pred, typename T>
void replace_if(FwdIt, FwdIt, Pred, const T&) {}
template <typename FwdIt, typename T>
void uninitialized_fill(FwdIt, FwdIt, const T&) {}
template <typename FwdIt, typename Size, typename T>
FwdIt uninitialized_fill_n(FwdIt first, Size, const T&) {
    return first;
}
template <typename InIt, typename FwdIt>
FwdIt uninitialized_copy(InIt, InIt, FwdIt d_first) {
    return d_first;
}
template <typename InIt, typename FwdIt>
FwdIt uninitialized_move(InIt, InIt, FwdIt d_first) {
    return d_first;
}
template <typename FwdIt>
FwdIt shift_left(FwdIt first, FwdIt, long) {
    return first;
}
template <typename FwdIt>
FwdIt shift_right(FwdIt first, FwdIt, long) {
    return first;
}
template <typename FwdIt>
void destroy(FwdIt, FwdIt) {}
template <typename FwdIt, typename Size>
FwdIt destroy_n(FwdIt first, Size) {
    return first;
}
template <typename FwdIt, typename Size>
FwdIt uninitialized_default_construct_n(FwdIt first, Size) {
    return first;
}
template <typename FwdIt, typename Size>
FwdIt uninitialized_value_construct_n(FwdIt first, Size) {
    return first;
}
template <typename InIt, typename Size, typename FwdIt>
FwdIt uninitialized_copy_n(InIt, Size, FwdIt d_first) {
    return d_first;
}
template <typename T>
void destroy_at(T*) {}
template <typename InIt, typename OutIt1, typename OutIt2, typename Pred>
pair<OutIt1, OutIt2> partition_copy(InIt, InIt, OutIt1 out1, OutIt2 out2, Pred) {
    return {out1, out2};
}
template <typename InIt, typename OutIt>
OutIt copy(InIt, InIt, OutIt d_first) {
    return d_first;
}
template <typename Policy, typename InIt, typename OutIt>
OutIt copy(Policy&&, InIt, InIt, OutIt d_first) {
    return d_first;
}
template <typename InIt, typename OutIt, typename Pred>
OutIt copy_if(InIt, InIt, OutIt d_first, Pred) {
    return d_first;
}
template <typename InIt, typename Size, typename OutIt>
OutIt copy_n(InIt, Size, OutIt result) {
    return result;
}
template <typename BiIt1, typename BiIt2>
BiIt2 copy_backward(BiIt1, BiIt1, BiIt2 d_last) {
    return d_last;
}
template <typename InIt, typename OutIt>
OutIt move(InIt, InIt, OutIt d_first) {
    return d_first;
}
template <typename BiIt1, typename BiIt2>
BiIt2 move_backward(BiIt1, BiIt1, BiIt2 d_last) {
    return d_last;
}
template <typename InIt, typename OutIt, typename UnaryOp>
OutIt transform(InIt, InIt, OutIt d_first, UnaryOp) {
    return d_first;
}
template <typename InIt1, typename InIt2, typename OutIt, typename BinaryOp>
OutIt transform(InIt1, InIt1, InIt2, OutIt d_first, BinaryOp) {
    return d_first;
}
template <typename Policy, typename InIt1, typename InIt2, typename OutIt, typename BinaryOp>
OutIt transform(Policy&&, InIt1, InIt1, InIt2, OutIt d_first, BinaryOp) {
    return d_first;
}
template <typename InIt, typename OutIt, typename T>
OutIt replace_copy(InIt, InIt, OutIt d_first, const T&, const T&) {
    return d_first;
}
template <typename InIt, typename OutIt, typename Pred, typename T>
OutIt replace_copy_if(InIt, InIt, OutIt d_first, Pred, const T&) {
    return d_first;
}
template <typename InIt, typename OutIt, typename T>
OutIt remove_copy(InIt, InIt, OutIt d_first, const T&) {
    return d_first;
}
template <typename InIt, typename OutIt, typename Pred>
OutIt remove_copy_if(InIt, InIt, OutIt d_first, Pred) {
    return d_first;
}
template <typename InIt, typename OutIt>
OutIt unique_copy(InIt, InIt, OutIt d_first) {
    return d_first;
}
template <typename BiIt, typename OutIt>
OutIt reverse_copy(BiIt, BiIt, OutIt d_first) {
    return d_first;
}
template <typename FwdIt, typename OutIt>
OutIt rotate_copy(FwdIt, FwdIt, FwdIt, OutIt d_first) {
    return d_first;
}
template <typename InIt, typename UnaryFunc>
UnaryFunc for_each(InIt, InIt, UnaryFunc f) {
    return std::move(f);
}
template <typename Policy, typename FwdIt, typename UnaryFunc>
void for_each(Policy&&, FwdIt, FwdIt, UnaryFunc) {}
template <typename InIt, typename Size, typename UnaryFunc>
InIt for_each_n(InIt first, Size, UnaryFunc) {
    return first;
}
template <typename InIt, typename Pred>
int count_if(InIt, InIt, Pred) {
    return 0;
}
template <typename InIt, typename Pred>
bool all_of(InIt, InIt, Pred) {
    return true;
}
template <typename InIt, typename Pred>
bool any_of(InIt, InIt, Pred) {
    return false;
}
template <typename InIt, typename Pred>
bool none_of(InIt, InIt, Pred) {
    return true;
}
template <typename InIt, typename T, typename BinaryOp>
T accumulate(InIt, InIt, T init, BinaryOp) {
    return init;
}
template <typename InIt1, typename InIt2, typename OutIt>
OutIt set_union(InIt1, InIt1, InIt2, InIt2, OutIt d_first) {
    return d_first;
}
template <typename InIt1, typename InIt2, typename OutIt>
OutIt set_intersection(InIt1, InIt1, InIt2, InIt2, OutIt d_first) {
    return d_first;
}
template <typename InIt1, typename InIt2, typename OutIt>
OutIt set_difference(InIt1, InIt1, InIt2, InIt2, OutIt d_first) {
    return d_first;
}
template <typename InIt1, typename InIt2, typename OutIt>
OutIt set_symmetric_difference(InIt1, InIt1, InIt2, InIt2, OutIt d_first) {
    return d_first;
}
template <typename InIt1, typename InIt2, typename OutIt>
OutIt merge(InIt1, InIt1, InIt2, InIt2, OutIt d_first) {
    return d_first;
}
template <typename Policy, typename InIt1, typename InIt2, typename OutIt>
OutIt merge(Policy&&, InIt1, InIt1, InIt2, InIt2, OutIt d_first) {
    return d_first;
}
template <typename It, typename T>
pair<It, It> equal_range(It first, It last, const T&) {
    return {first, last};
}
template <typename It>
pair<It, It> minmax_element(It first, It last) {
    return {first, last};
}
template <typename Policy, typename It>
pair<It, It> minmax_element(Policy&&, It first, It last) {
    return {first, last};
}
template <typename It1, typename It2>
pair<It1, It2> mismatch(It1 first1, It1, It2 first2) {
    return {first1, first2};
}
template <typename Policy, typename It1, typename It2>
pair<It1, It2> mismatch(Policy&&, It1 first1, It1, It2 first2) {
    return {first1, first2};
}
template <typename InIt, typename Size, typename FwdIt>
pair<InIt, FwdIt> uninitialized_move_n(InIt first, Size, FwdIt d_first) {
    return {first, d_first};
}
template <typename Policy, typename FwdIt1, typename Size, typename FwdIt2>
pair<FwdIt1, FwdIt2> uninitialized_move_n(Policy&&, FwdIt1 first, Size, FwdIt2 d_first) {
    return {first, d_first};
}

namespace ranges {

template <typename I, typename S = I>
class [[clang::annotate("safecpp.allow_view_field")]] subrange {
    I first_{};
    S last_{};

public:
    subrange() = default;
    subrange(I f, S l) : first_(f), last_(l) {}
    I begin() const { return first_; }
    S end() const { return last_; }
};

template <size_t N, typename I, typename S>
auto get(const subrange<I, S>& sr) {
    if constexpr (N == 0) {
        return sr.begin();
    } else {
        return sr.end();
    }
}

template <typename I, typename F>
struct [[clang::annotate("safecpp.allow_view_field")]] in_fun_result {
    I in;
    F fun;

    template <typename I2, typename F2>
    operator in_fun_result<I2, F2>() const& {
        return {in, fun};
    }
    template <typename I2, typename F2>
    operator in_fun_result<I2, F2>() && {
        return {std::move(in), std::move(fun)};
    }
};

template <typename I1, typename I2>
struct [[clang::annotate("safecpp.allow_view_field")]] in_in_result {
    I1 in1;
    I2 in2;
};

template <typename I, typename O>
struct [[clang::annotate("safecpp.allow_view_field")]] in_out_result {
    I in;
    O out;
};

template <typename I1, typename I2, typename O>
struct [[clang::annotate("safecpp.allow_view_field")]] in_in_out_result {
    I1 in1;
    I2 in2;
    O out;
};

template <typename I, typename O1, typename O2>
struct [[clang::annotate("safecpp.allow_view_field")]] in_out_out_result {
    I in;
    O1 out1;
    O2 out2;
};

template <typename I>
struct [[clang::annotate("safecpp.allow_view_field")]] in_found_result {
    I in;
    bool found;
};

template <typename T>
struct [[clang::annotate("safecpp.allow_view_field")]] min_max_result {
    T min;
    T max;
};

struct __find_fn {
    template <typename I, typename S, typename T>
    I operator()(I first, S, const T&) const {
        return first;
    }
    template <typename R, typename T>
    auto operator()(R&& r, const T&) const {
        return r.begin();
    }
};
inline constexpr __find_fn find{};

struct __lower_bound_fn {
    template <typename I, typename S, typename T>
    I operator()(I first, S, const T&) const {
        return first;
    }
    template <typename R, typename T>
    auto operator()(R&& r, const T&) const {
        return r.begin();
    }
};
inline constexpr __lower_bound_fn lower_bound{};

struct __search_fn {
    template <typename R1, typename R2>
    auto operator()(R1&& r1, R2&&) const {
        return subrange<decltype(r1.begin())>{r1.begin(), r1.end()};
    }
};
inline constexpr __search_fn search{};

struct __equal_range_fn {
    template <typename R, typename T>
    auto operator()(R&& r, const T&) const {
        return subrange<decltype(r.begin())>{r.begin(), r.end()};
    }
};
inline constexpr __equal_range_fn equal_range{};

struct __copy_fn {
    template <typename I, typename S, typename O>
    in_out_result<I, O> operator()(I first, S, O result) const {
        return {first, result};
    }
    template <typename R, typename O>
    auto operator()(R&& r, O result) const {
        return in_out_result<decltype(r.begin()), O>{r.begin(), result};
    }
};
inline constexpr __copy_fn copy{};

struct __transform_fn {
    template <typename R, typename O, typename Op, typename Proj = int>
    requires (!requires(O& r2) { r2.begin(); })
    auto operator()(R&& r, O result, Op, Proj = {}) const {
        return in_out_result<decltype(r.begin()), O>{r.begin(), result};
    }
    template <typename R1, typename R2, typename O, typename Op, typename Proj1 = int,
              typename Proj2 = int>
    requires requires(R2& r2) { r2.begin(); }
    auto operator()(R1&& r1, R2&& r2, O result, Op, Proj1 = {}, Proj2 = {}) const {
        return in_in_out_result<decltype(r1.begin()), decltype(r2.begin()), O>{
            r1.begin(), r2.begin(), result};
    }
};
inline constexpr __transform_fn transform{};

struct __merge_fn {
    template <typename R1, typename R2, typename O>
    auto operator()(R1&& r1, R2&& r2, O result) const {
        return in_in_out_result<decltype(r1.begin()), decltype(r2.begin()), O>{
            r1.begin(), r2.begin(), result};
    }
};
inline constexpr __merge_fn merge{};

struct __set_difference_fn {
    template <typename I1, typename S1, typename I2, typename S2, typename O>
    in_out_result<I1, O> operator()(I1 first1, S1, I2, S2, O result) const {
        return {first1, result};
    }
    template <typename R1, typename R2, typename O>
    auto operator()(R1&& r1, R2&&, O result) const {
        return in_out_result<decltype(r1.begin()), O>{r1.begin(), result};
    }
};
inline constexpr __set_difference_fn set_difference{};

struct __set_union_fn {
    template <typename I1, typename S1, typename I2, typename S2, typename O>
    in_in_out_result<I1, I2, O> operator()(I1 first1, S1, I2 first2, S2, O result) const {
        return {first1, first2, result};
    }
    template <typename R1, typename R2, typename O>
    auto operator()(R1&& r1, R2&& r2, O result) const {
        return in_in_out_result<decltype(r1.begin()), decltype(r2.begin()), O>{
            r1.begin(), r2.begin(), result};
    }
};
inline constexpr __set_union_fn set_union{};

struct __set_intersection_fn {
    template <typename R1, typename R2, typename O>
    auto operator()(R1&& r1, R2&& r2, O result) const {
        return in_in_out_result<decltype(r1.begin()), decltype(r2.begin()), O>{
            r1.begin(), r2.begin(), result};
    }
};
inline constexpr __set_intersection_fn set_intersection{};

struct __set_symmetric_difference_fn {
    template <typename R1, typename R2, typename O>
    auto operator()(R1&& r1, R2&& r2, O result) const {
        return in_in_out_result<decltype(r1.begin()), decltype(r2.begin()), O>{
            r1.begin(), r2.begin(), result};
    }
};
inline constexpr __set_symmetric_difference_fn set_symmetric_difference{};

struct __partition_copy_fn {
    template <typename I, typename S, typename O1, typename O2, typename Pred>
    in_out_out_result<I, O1, O2> operator()(I first, S, O1 out1, O2 out2, Pred) const {
        return {first, out1, out2};
    }
    template <typename R, typename O1, typename O2, typename Pred>
    auto operator()(R&& r, O1 out1, O2 out2, Pred) const {
        return in_out_out_result<decltype(r.begin()), O1, O2>{r.begin(), out1, out2};
    }
};
inline constexpr __partition_copy_fn partition_copy{};

struct __swap_fn {
    template <typename T>
    constexpr void operator()(T& a, T& b) const noexcept {
        std::swap(a, b);
    }
};

struct __iter_swap_fn {
    template <typename I1, typename I2>
    constexpr void operator()(I1&&, I2&&) const noexcept {}
};

struct __iter_move_fn {
    template <typename I>
    constexpr decltype(auto) operator()(I&& it) const noexcept {
        return std::move(*std::forward<I>(it));
    }
};

inline namespace _Cpo {
inline constexpr __swap_fn swap{};
inline constexpr __iter_swap_fn iter_swap{};
inline constexpr __iter_move_fn iter_move{};
}  // namespace _Cpo

struct __swap_ranges_fn {
    template <typename I1, typename S1, typename I2, typename S2>
    in_in_result<I1, I2> operator()(I1 first1, S1, I2 first2, S2) const {
        return {first1, first2};
    }
    template <typename R1, typename R2>
    auto operator()(R1&& r1, R2&& r2) const {
        return in_in_result<decltype(r1.begin()), decltype(r2.begin())>{r1.begin(), r2.begin()};
    }
};
inline constexpr __swap_ranges_fn swap_ranges{};

struct __next_permutation_fn {
    template <typename I, typename S>
    in_found_result<I> operator()(I first, S) const {
        return {first, true};
    }
    template <typename R>
    auto operator()(R&& r) const {
        return in_found_result<decltype(r.begin())>{r.begin(), true};
    }
};
inline constexpr __next_permutation_fn next_permutation{};

struct __prev_permutation_fn {
    template <typename R>
    auto operator()(R&& r) const {
        return in_found_result<decltype(r.begin())>{r.begin(), true};
    }
};
inline constexpr __prev_permutation_fn prev_permutation{};

struct __reverse_fn {
    template <typename I, typename S>
    I operator()(I first, S) const {
        return first;
    }
    template <typename R>
    auto operator()(R&& r) const {
        return r.begin();
    }
};
inline constexpr __reverse_fn reverse{};

struct __sort_fn {
    template <typename I, typename S, typename Comp = int, typename Proj = int>
    requires (!requires(I& rr) { rr.begin(); })
    I operator()(I first, S, Comp = {}, Proj = {}) const {
        return first;
    }
    template <typename R, typename Comp = int, typename Proj = int>
    requires requires(R& rr) { rr.begin(); }
    auto operator()(R&& r, Comp = {}, Proj = {}) const {
        return r.begin();
    }
};
inline constexpr __sort_fn sort{};

struct __stable_sort_fn {
    template <typename R>
    auto operator()(R&& r) const {
        return r.begin();
    }
};
inline constexpr __stable_sort_fn stable_sort{};

struct __rotate_fn {
    template <typename I, typename S>
    subrange<I> operator()(I first, I, S) const {
        return {first, first};
    }
    template <typename R, typename I>
    auto operator()(R&& r, I) const {
        return subrange<decltype(r.begin())>{r.begin(), r.end()};
    }
};
inline constexpr __rotate_fn rotate{};

struct __partial_sort_fn {
    template <typename R, typename I>
    auto operator()(R&& r, I) const {
        return r.begin();
    }
};
inline constexpr __partial_sort_fn partial_sort{};

struct __nth_element_fn {
    template <typename R, typename I>
    auto operator()(R&& r, I) const {
        return r.begin();
    }
};
inline constexpr __nth_element_fn nth_element{};

struct __inplace_merge_fn {
    template <typename R, typename I>
    auto operator()(R&& r, I) const {
        return r.begin();
    }
};
inline constexpr __inplace_merge_fn inplace_merge{};

struct __partition_fn {
    template <typename R, typename Pred>
    auto operator()(R&& r, Pred) const {
        return subrange<decltype(r.begin())>{r.begin(), r.end()};
    }
};
inline constexpr __partition_fn partition{};

struct __make_heap_fn {
    template <typename R>
    auto operator()(R&& r) const {
        return r.begin();
    }
};
inline constexpr __make_heap_fn make_heap{};

struct __pop_heap_fn {
    template <typename R>
    auto operator()(R&& r) const {
        return r.begin();
    }
};
inline constexpr __pop_heap_fn pop_heap{};

struct __shuffle_fn {
    template <typename R, typename Gen>
    auto operator()(R&& r, Gen&&) const {
        return r.begin();
    }
};
inline constexpr __shuffle_fn shuffle{};

struct __copy_n_fn {
    template <typename I, typename O>
    in_out_result<I, O> operator()(I first, long, O result) const {
        return {first, result};
    }
};
inline constexpr __copy_n_fn copy_n{};

struct __rotate_copy_fn {
    template <typename R, typename I, typename O>
    auto operator()(R&& r, I, O result) const {
        return in_out_result<decltype(r.begin()), O>{r.begin(), result};
    }
};
inline constexpr __rotate_copy_fn rotate_copy{};

struct __partial_sort_copy_fn {
    template <typename I1, typename S1, typename I2, typename S2>
    in_out_result<I1, I2> operator()(I1 first1, S1, I2 first2, S2) const {
        return {first1, first2};
    }
    template <typename R1, typename R2>
    auto operator()(R1&& r1, R2&& r2) const {
        return in_out_result<decltype(r1.begin()), decltype(r2.begin())>{r1.begin(), r2.begin()};
    }
};
inline constexpr __partial_sort_copy_fn partial_sort_copy{};

struct __fill_fn {
    template <typename I, typename S, typename T>
    I operator()(I first, S, const T&) const {
        return first;
    }
    template <typename R, typename T>
    auto operator()(R&& r, const T&) const {
        return r.begin();
    }
};
inline constexpr __fill_fn fill{};

struct __fill_n_fn {
    template <typename O, typename T>
    O operator()(O first, long, const T&) const {
        return first;
    }
};
inline constexpr __fill_n_fn fill_n{};

struct __generate_fn {
    template <typename I, typename S, typename Gen>
    I operator()(I first, S, Gen) const {
        return first;
    }
    template <typename R, typename Gen>
    auto operator()(R&& r, Gen) const {
        return r.begin();
    }
};
inline constexpr __generate_fn generate{};

struct __generate_n_fn {
    template <typename O, typename Gen>
    O operator()(O first, long, Gen) const {
        return first;
    }
};
inline constexpr __generate_n_fn generate_n{};

struct __replace_fn {
    template <typename R, typename T>
    auto operator()(R&& r, const T&, const T&) const {
        return r.begin();
    }
};
inline constexpr __replace_fn replace{};

struct __replace_if_fn {
    template <typename R, typename Pred, typename T>
    auto operator()(R&& r, Pred, const T&) const {
        return r.begin();
    }
};
inline constexpr __replace_if_fn replace_if{};

struct __move_fn {
    template <typename I, typename S, typename O>
    in_out_result<I, O> operator()(I first, S, O result) const {
        return {first, result};
    }
    template <typename R, typename O>
    auto operator()(R&& r, O result) const {
        return in_out_result<decltype(r.begin()), O>{r.begin(), result};
    }
};
inline constexpr __move_fn move{};

struct __move_backward_fn {
    template <typename I1, typename S1, typename I2>
    in_out_result<I1, I2> operator()(I1 first, S1, I2 result) const {
        return {first, result};
    }
    template <typename R, typename I2>
    auto operator()(R&& r, I2 result) const {
        return in_out_result<decltype(r.begin()), I2>{r.begin(), result};
    }
};
inline constexpr __move_backward_fn move_backward{};

struct __uninitialized_move_fn {
    template <typename I, typename S, typename O, typename OS>
    in_out_result<I, O> operator()(I first, S, O out_first, OS) const {
        return {first, out_first};
    }
    template <typename R1, typename R2>
    auto operator()(R1&& r1, R2&& r2) const {
        return in_out_result<decltype(r1.begin()), decltype(r2.begin())>{r1.begin(), r2.begin()};
    }
};
inline constexpr __uninitialized_move_fn uninitialized_move{};

struct __uninitialized_move_n_fn {
    template <typename I, typename O, typename OS>
    in_out_result<I, O> operator()(I first, long, O out_first, OS) const {
        return {first, out_first};
    }
};
inline constexpr __uninitialized_move_n_fn uninitialized_move_n{};

struct __uninitialized_copy_n_fn {
    template <typename I, typename O, typename OS>
    in_out_result<I, O> operator()(I first, long, O out_first, OS) const {
        return {first, out_first};
    }
};
inline constexpr __uninitialized_copy_n_fn uninitialized_copy_n{};

struct __uninitialized_fill_n_fn {
    template <typename O, typename T>
    O operator()(O first, long, const T&) const {
        return first;
    }
};
inline constexpr __uninitialized_fill_n_fn uninitialized_fill_n{};

struct __destroy_n_fn {
    template <typename O>
    O operator()(O first, long) const {
        return first;
    }
};
inline constexpr __destroy_n_fn destroy_n{};

struct __uninitialized_default_construct_n_fn {
    template <typename O>
    O operator()(O first, long) const {
        return first;
    }
};
inline constexpr __uninitialized_default_construct_n_fn uninitialized_default_construct_n{};

struct __uninitialized_value_construct_n_fn {
    template <typename O>
    O operator()(O first, long) const {
        return first;
    }
};
inline constexpr __uninitialized_value_construct_n_fn uninitialized_value_construct_n{};

struct __shift_left_fn {
    template <typename R>
    auto operator()(R&& r, long) const {
        return r.begin();
    }
    template <typename I, typename S>
    I operator()(I first, S, long) const {
        return first;
    }
};
inline constexpr __shift_left_fn shift_left{};

struct __shift_right_fn {
    template <typename R>
    auto operator()(R&& r, long) const {
        return r.begin();
    }
    template <typename I, typename S>
    I operator()(I first, S, long) const {
        return first;
    }
};
inline constexpr __shift_right_fn shift_right{};

struct __identity_fn {
    template <typename T>
    constexpr T&& operator()(T&& t) const noexcept {
        return static_cast<T&&>(t);
    }
};

struct __for_each_fn {
    template <typename R, typename F, typename Proj = __identity_fn>
    requires requires(R& rr) { rr.begin(); }
    auto operator()(R&& r, F f, Proj = {}) const {
        return in_fun_result<decltype(r.begin()), F>{r.begin(), std::move(f)};
    }
    template <typename I, typename S, typename F, typename Proj = __identity_fn>
    requires (!requires(I& rr) { rr.begin(); })
    auto operator()(I first, S, F f, Proj = {}) const {
        return in_fun_result<I, F>{first, std::move(f)};
    }
};
inline constexpr __for_each_fn for_each{};

struct __for_each_n_fn {
    template <typename I, typename Size, typename F, typename Proj = __identity_fn>
    auto operator()(I first, Size, F f, Proj = {}) const {
        return in_fun_result<I, F>{first, std::move(f)};
    }
};
inline constexpr __for_each_n_fn for_each_n{};

struct __count_if_fn {
    template <typename R, typename Pred, typename Proj = __identity_fn>
    requires requires(R& rr) { rr.begin(); }
    int operator()(R&&, Pred, Proj = {}) const {
        return 0;
    }
    template <typename I, typename S, typename Pred, typename Proj = __identity_fn>
    requires (!requires(I& rr) { rr.begin(); })
    int operator()(I, S, Pred, Proj = {}) const {
        return 0;
    }
};
inline constexpr __count_if_fn count_if{};

struct __any_of_fn {
    template <typename R, typename Pred, typename Proj = __identity_fn>
    requires requires(R& rr) { rr.begin(); }
    bool operator()(R&&, Pred, Proj = {}) const {
        return false;
    }
    template <typename I, typename S, typename Pred, typename Proj = __identity_fn>
    requires (!requires(I& rr) { rr.begin(); })
    bool operator()(I, S, Pred, Proj = {}) const {
        return false;
    }
};
inline constexpr __any_of_fn any_of{};

struct __minmax_element_fn {
    template <typename R>
    auto operator()(R&& r) const {
        return min_max_result<decltype(r.begin())>{r.begin(), r.end()};
    }
};
inline constexpr __minmax_element_fn minmax_element{};

struct __mismatch_fn {
    template <typename R1, typename R2>
    auto operator()(R1&& r1, R2&& r2) const {
        return in_in_result<decltype(r1.begin()), decltype(r2.begin())>{r1.begin(), r2.begin()};
    }
};
inline constexpr __mismatch_fn mismatch{};

template <typename R, typename Pred, typename Proj = __identity_fn>
auto find_if(R&& r, Pred, Proj = {}) {
    return r.begin();
}

template <typename R>
auto max_element(R&& r) {
    return r.begin();
}

template <typename R, typename T>
auto remove(R&& r, const T&) {
    return subrange<decltype(r.begin())>{r.begin(), r.end()};
}

struct __cbegin_fn {
    template <typename R>
    auto operator()(const R& r) const {
        return r.cbegin();
    }
};
inline constexpr __cbegin_fn cbegin{};

struct __rbegin_fn {
    template <typename R>
    auto operator()(R&& r) const {
        return r.rbegin();
    }
};
inline constexpr __rbegin_fn rbegin{};

struct __crbegin_fn {
    template <typename R>
    auto operator()(const R& r) const {
        return r.crbegin();
    }
};
inline constexpr __crbegin_fn crbegin{};

struct __cdata_fn {
    template <typename R>
    auto operator()(const R& r) const {
        return r.data();
    }
};
inline constexpr __cdata_fn cdata{};

}  // namespace ranges

template <typename I, typename S>
struct tuple_size<ranges::subrange<I, S>> {
    static constexpr size_t value = 2;
};
template <typename I, typename S>
struct tuple_element<0, ranges::subrange<I, S>> {
    using type = I;
};
template <typename I, typename S>
struct tuple_element<1, ranges::subrange<I, S>> {
    using type = S;
};

// Minimal C++20 coroutine support stubs.
template <typename R, typename... Args>
struct coroutine_traits {
    using promise_type = typename R::promise_type;
};

template <typename Promise = void>
struct coroutine_handle;

template <>
struct [[clang::annotate("safecpp.allow_view_field")]] coroutine_handle<void> {
    void* ptr = nullptr;
    static coroutine_handle from_address(void* p) noexcept { return {p}; }
    void* address() const noexcept { return ptr; }
};

template <typename Promise>
struct [[clang::annotate("safecpp.allow_view_field")]] coroutine_handle {
    void* ptr = nullptr;
    static coroutine_handle from_address(void* p) noexcept { return {p}; }
    void* address() const noexcept { return ptr; }
    operator coroutine_handle<void>() const noexcept { return coroutine_handle<void>{ptr}; }
};

struct suspend_never {
    bool await_ready() const noexcept { return true; }
    void await_suspend(coroutine_handle<>) const noexcept {}
    void await_resume() const noexcept {}
};

struct suspend_always {
    bool await_ready() const noexcept { return false; }
    void await_suspend(coroutine_handle<>) const noexcept {}
    void await_resume() const noexcept {}
};

}  // namespace std

namespace lifetime_ext_tests {

[[noreturn]] void die_now();

// ============================================================================
// Check (a): Persistent non-owning pointer/reference/view fields
// ============================================================================

struct BadPersistentFields {
    int* raw_ptr;                // expected-warning {{persistent struct field stores raw pointer, reference, or non-owning view}}
    const char* cstr;            // expected-warning {{persistent struct field stores raw pointer, reference, or non-owning view}}
    int& lref;                   // expected-warning {{persistent struct field stores raw pointer, reference, or non-owning view}}
    const int& cref;             // expected-warning {{persistent struct field stores raw pointer, reference, or non-owning view}}
    int&& rref;                  // expected-warning {{persistent struct field stores raw pointer, reference, or non-owning view}}
    std::string_view sv;         // expected-warning {{persistent struct field stores raw pointer, reference, or non-owning view}}
    std::span<int> sp;           // expected-warning {{persistent struct field stores raw pointer, reference, or non-owning view}}
    int* ptr_array[2];           // expected-warning {{persistent struct field stores raw pointer, reference, or non-owning view}}

    // Safe fields:
    int value = 0;
    void (*fn_ptr)(int) = nullptr;
    std::string owned_str;
    std::unique_ptr<int> owned_ptr;
    static inline int* static_ptr = nullptr;
};

// Class annotated safecpp.allow_view_field is exempt.
struct [[clang::annotate("safecpp.allow_view_field")]] AllowedViewStruct {
    int* raw_ptr = nullptr;
    std::string_view sv;
    std::span<int> sp;
};

// Class annotated SAFECPP_BORROW_GUARD (safecpp.borrow_guard) is exempt.
struct SAFECPP_BORROW_GUARD ScopedBorrowGuard {
    int* raw_ptr = nullptr;
    std::string_view sv;
};

// Field-level safecpp.allow_view_field exemption.
struct FieldExemptStruct {
    [[clang::annotate("safecpp.allow_view_field")]] std::string_view ok_view;
    int owned = 0;
};

// Template struct instantiated with owning vs non-owning field type.
template <typename T>
struct Box {
    T item; // expected-warning {{persistent struct field stores raw pointer, reference, or non-owning view}}
};

Box<int> ok_int_box{1};
Box<std::string> ok_str_box{};
Box<std::string_view> bad_sv_box{};
Box<int*> bad_ptr_box{nullptr};

// Local struct inside a function is exempt from Check (a).
void local_struct_is_exempt(int& x, std::string_view sv) {
    struct LocalBundle {
        int* p;
        int& r;
        std::string_view view;
        std::span<int> s;
    };
    LocalBundle b{&x, x, sv, {}};
    (void)b.p;
}

// ============================================================================
// Check (b): Container iterator / pointer / view invalidation
// ============================================================================

void use_int(int);
void use_cstr(const char*);
void use_sv(std::string_view);

void bad_iter_push_back(std::vector<int>& v) {
    auto it = v.begin();
    v.push_back(1);
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_iter_emplace_back(std::vector<int>& v) {
    auto it = v.cbegin();
    v.emplace_back(2);
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_ptr_data_reserve(std::vector<int>& v) {
    int* p = v.data();
    v.reserve(64);
    use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_addr_of_subscript_resize(std::vector<int>& v) {
    int* p = &v[0];
    v.resize(100);
    use_int(p[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_ref_front_pop_back(std::vector<int>& v) {
    int& r = v.front();
    v.pop_back();
    r = 42; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_ref_at_clear(std::vector<int>& v) {
    int& r = v.at(0);
    v.clear();
    use_int(r); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_ref_back_shrink(std::vector<int>& v) {
    int& r = v.back();
    v.shrink_to_fit();
    use_int(r); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_string_view_append(std::string& s) {
    std::string_view sv = s;
    s.append("more");
    use_sv(sv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_string_cstr_plus_eq(std::string& s) {
    const char* p = s.c_str();
    s += "tail";
    use_cstr(p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_span_insert(std::vector<int>& v) {
    std::span<int> sp(v);
    v.insert(v.begin(), 7);
    use_int(sp[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_map_rehash(std::unordered_map<int, int>& m) {
    auto it = m.begin();
    m.rehash(128);
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_assign_invalidates(std::vector<int>& v, const std::vector<int>& other) {
    auto it = v.begin();
    v = other;
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_branch_join_invalidation(std::vector<int>& v, bool cond) {
    auto it = v.begin();
    if (cond) {
        v.push_back(9);
    }
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_loop_mutation(std::vector<int>& v) {
    for (auto it = v.begin(); it != v.end(); ++it) { // expected-warning 2 {{use of iterator, pointer, or view invalidated by container mutation}}
        if (*it == 0) { // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
            v.push_back(1);
        }
    }
}

void bad_range_for_mutation(std::vector<int>& v) {
    for (auto& x : v) { // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
        v.push_back(x);
    }
}

void ok_range_for_mutate_then_break(std::vector<int>& v) {
    for (auto& x : v) {
        if (x == 0) {
            v.push_back(1);
            break;
        }
    }
}

void bad_rbegin_assign_method(std::vector<int>& v) {
    auto it = v.rbegin();
    v.assign(5, 0);
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_std_data_emplace(std::vector<int>& v) {
    int* p = std::data(v);
    (void)v.emplace(v.begin(), 3);
    use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

struct ContainerOwner {
    std::vector<int> items;
    void bad_member_container() {
        auto it = items.begin();
        items.push_back(1);
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    void bad_move_member_container() {
        auto it = items.begin();
        auto moved = std::move(items);
        moved.clear();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
};

void bad_erase_ignored(std::vector<int>& v) {
    auto it = v.begin();
    v.erase(it);
    ++it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_derived_subspan(std::vector<int>& v) {
    std::span<int> sp(v);
    auto sub = sp.subspan(1);
    v.emplace_back(5);
    use_int(sub[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_member_swap_arg_then_clear(std::vector<int>& a, std::vector<int>& b) {
    auto it = b.begin();
    a.swap(b);
    a.clear();
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_member_swap_arg_view(std::string& a, std::string& b) {
    std::string_view sv = b;
    a.swap(b);
    use_sv(sv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_member_swap_receiver(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    a.swap(b);
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_member_self_swap(std::vector<int>& a) {
    auto it = a.begin();
    a.swap(a);
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_std_swap_arg_then_clear(std::vector<int>& a, std::vector<int>& b) {
    auto it = b.begin();
    std::swap(a, b);
    a.clear();
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void consume_vec_val(std::vector<int> v);
void consume_vec_rref(std::vector<int>&& v);
void borrow_vec_const(const std::vector<int>& v);

void bad_map_find_iter_rehash(std::unordered_map<int, int>& m) {
    auto it = m.find(1);
    m.rehash(64);
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_map_erase_iter_clear(std::unordered_map<int, int>& m) {
    auto it = m.erase(m.begin());
    m.clear();
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_map_erase_key_invalidates_existing_iter(std::unordered_map<int, int>& m) {
    auto it = m.begin();
    auto erased = m.erase(1);
    (void)erased;
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_move_ctor_then_clear(std::vector<int>& a) {
    auto it = a.begin();
    auto b = std::move(a);
    b.clear();
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_move_assign_then_clear(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    b = std::move(a);
    b.clear();
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_move_consume_by_val(std::vector<int>& a) {
    auto it = a.begin();
    consume_vec_val(std::move(a));
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_move_consume_by_rref(std::vector<int>& a) {
    auto it = a.begin();
    consume_vec_rref(std::move(a));
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_move_local_string_view() {
    std::string s("hello");
    std::string_view sv = s;
    auto t = std::move(s);
    (void)t;
    use_sv(sv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_iter_invalidation_throw_caught(std::vector<int>& v) {
    auto it = v.begin();
    try {
        v.push_back(1);
        throw 1;
    } catch (...) {
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
}

int bad_ptr_begin_then_vec_clear(std::vector<int>& v) {
    auto* p = &v;
    auto it = p->begin();
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_vec_begin_then_ptr_clear(std::vector<int>& v) {
    auto it = v.begin();
    auto* p = &v;
    p->clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_deref_ptr_begin_and_clear(std::vector<int>& v) {
    auto* p = &v;
    auto it = (*p).begin();
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_vec_begin_then_deref_ptr_clear(std::vector<int>& v) {
    auto it = v.begin();
    auto* p = &v;
    (*p).clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_addressof_ptr_begin_then_clear(std::vector<int>& v) {
    auto* p = std::addressof(v);
    auto it = p->begin();
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_vec_begin_then_addressof_ptr_clear(std::vector<int>& v) {
    auto it = v.begin();
    auto* p = std::addressof(v);
    p->clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_chained_ptr_alias_invalidation(std::vector<int>& v) {
    auto* p = &v;
    auto* q = p;
    auto it = q->begin();
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_ptr_deref_span_invalidation(std::vector<int>& v) {
    auto* p = &v;
    std::span<int> sp(*p);
    v.push_back(1);
    use_int(sp[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_ptr_deref_range_for_invalidation(std::vector<int>& v) {
    auto* p = &v;
    for (auto& x : *p) { // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
        v.push_back(x);
    }
}

int bad_ptr_cfg_join_same_container(std::vector<int>& v, bool cond) {
    std::vector<int>* p = nullptr;
    if (cond) {
        p = &v;
    } else {
        p = std::addressof(v);
    }
    auto it = p->begin();
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

struct PtrContainerOwner {
    std::vector<int> items;
    int bad_member_ptr_alias() {
        auto* p = &items;
        auto it = p->begin();
        items.clear();
        return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
};

int bad_ptr_cfg_join_all_clear(std::vector<int>& a, std::vector<int>& b, bool cond) {
    auto* p = &a;
    if (cond) p = &b;
    auto it = p->begin();
    a.clear();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_ptr_cfg_join_partial_clear_first(std::vector<int>& a, std::vector<int>& b, bool cond) {
    auto* p = &a;
    if (cond) p = &b;
    auto it = p->begin();
    a.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_ptr_cfg_join_partial_clear_second(std::vector<int>& a, std::vector<int>& b, bool cond) {
    auto* p = &a;
    if (cond) p = &b;
    auto it = p->begin();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_ptr_cfg_join_if_else_clear(std::vector<int>& a, std::vector<int>& b, bool cond) {
    std::vector<int>* p = nullptr;
    if (cond) {
        p = &a;
    } else {
        p = &b;
    }
    auto it = p->begin();
    a.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_ptr_cfg_join_clear_via_ptr(std::vector<int>& a, std::vector<int>& b, bool cond) {
    auto it = a.begin();
    auto* p = &a;
    if (cond) p = &b;
    p->clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_ptr_cfg_join_chained_ptr(std::vector<int>& a, std::vector<int>& b, bool cond) {
    auto* p = &a;
    if (cond) p = &b;
    auto* q = p;
    auto it = q->begin();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_ptr_cfg_join_deref_ref(std::vector<int>& a, std::vector<int>& b, bool cond) {
    auto* p = &a;
    if (cond) p = &b;
    auto& r = *p;
    auto it = r.begin();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_ptr_cfg_join_range_for(std::vector<int>& a, std::vector<int>& b, bool cond) {
    auto* p = &a;
    if (cond) p = &b;
    for (auto& x : *p) { // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
        b.push_back(x);
    }
}

int bad_ptr_cfg_join_ternary(std::vector<int>& a, std::vector<int>& b, bool cond) {
    auto* p = cond ? &a : &b;
    auto it = p->begin();
    a.clear();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_ptr_cfg_join_parm_ptr_rebound(std::vector<int>* p, std::vector<int>& b, bool cond) {
    auto it = p->begin();
    if (cond) p = &b;
    p->clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_ptr_cfg_join_member_holder(PtrContainerOwner& h1, PtrContainerOwner& h2, bool cond) {
    auto* hp = &h1;
    if (cond) hp = &h2;
    auto it = hp->items.begin();
    h1.items.clear();
    h2.items.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_ptr_cfg_join_loop_rebind(std::vector<int>& a, std::vector<int>& b) {
    auto* p = &a;
    for (int i = 0; i < 2; ++i) {
        auto it = p->begin();
        b.clear();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
        p = &b;
    }
}

void bad_invalidated_string_elem_ref_assign(std::vector<std::string>& v) {
    std::string& elem = v.front();
    v.clear();
    elem = std::string("x"); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

// Negative tests for Check (b):
void ok_value_copy_not_alias(std::vector<int>& v) {
    int x = v.front();
    int y = v[0];
    v.push_back(1);
    use_int(x + y);
}

void ok_different_containers(std::vector<int>& v1, std::vector<int>& v2) {
    auto it = v1.begin();
    v2.push_back(1);
    use_int(*it);
}

void ok_const_methods_dont_invalidate(std::vector<int>& v) {
    auto it = v.begin();
    auto n = v.size();
    bool e = v.empty();
    (void)n;
    (void)e;
    use_int(*it);
}

void ok_rebind_iterator_after_mutation(std::vector<int>& v) {
    auto it = v.begin();
    v.push_back(1);
    it = v.begin();
    use_int(*it);
}

void ok_erase_return_value_idiom(std::vector<int>& v) {
    for (auto it = v.begin(); it != v.end();) {
        if (*it == 0) {
            it = v.erase(it);
        } else {
            ++it;
        }
    }
}

void ok_loop_mutate_then_break(std::vector<int>& v) {
    for (auto it = v.begin(); it != v.end(); ++it) {
        if (*it == 0) {
            v.push_back(1);
            break;
        }
    }
}

void ok_branch_mutate_then_return(std::vector<int>& v, bool cond) {
    auto it = v.begin();
    if (cond) {
        v.push_back(1);
        return;
    }
    use_int(*it);
}

void ok_branch_mutate_then_noreturn(std::vector<int>& v, bool cond) {
    auto it = v.begin();
    if (cond) {
        v.push_back(1);
        die_now();
    }
    use_int(*it);
}

void ok_unused_invalidated_iter(std::vector<int>& v) {
    auto it = v.begin();
    v.push_back(1);
    (void)it;
}

void ok_string_view_literal(std::string& s) {
    std::string_view sv = "static_literal";
    s.append("abc");
    use_sv(sv);
}

void ok_member_swap_unrelated_container(std::vector<int>& a, std::vector<int>& b,
                                        std::vector<int>& c) {
    auto it = c.begin();
    a.swap(b);
    use_int(*it);
}

void ok_member_swap_rebind_after(std::vector<int>& a, std::vector<int>& b) {
    auto it = b.begin();
    a.swap(b);
    it = b.begin();
    use_int(*it);
}

std::size_t ok_string_find_pos_after_clear(std::string& s) {
    auto pos = s.find("x");
    s.clear();
    return pos;
}

std::size_t ok_map_erase_key_count_after_clear(std::unordered_map<int, int>& m) {
    auto erased = m.erase(1);
    m.clear();
    return erased;
}

void ok_ptr_offset_by_string_find(std::vector<int>& v, std::string& s) {
    int* p = v.data() + s.find("x");
    s.clear();
    use_int(*p);
}

void ok_string_insert_copy_after_clear(std::string& s) {
    std::string copy = s.insert(0, "a");
    s.clear();
    use_int(static_cast<int>(copy.size()));
}

void ok_move_const_ref_keeps_iter(std::vector<int>& a) {
    auto it = a.begin();
    borrow_vec_const(std::move(a));
    use_int(*it);
}

void ok_move_rebind_iter_to_dest(std::vector<int>& a) {
    auto it = a.begin();
    auto b = std::move(a);
    it = b.begin();
    use_int(*it);
}

void ok_move_iterator_itself(std::vector<int>& a) {
    auto it = a.begin();
    auto it2 = std::move(it);
    use_int(*it2);
}

void ok_move_span_subspan(int* raw, std::size_t n) {
    std::span<int> sp(raw, n);
    auto sub = sp.subspan(1);
    auto sp2 = std::move(sp);
    (void)sp2;
    use_int(sub[0]);
}

void ok_iter_branch_uncaught_throw(std::vector<int>& v, bool cond) {
    auto it = v.begin();
    if (cond) {
        v.push_back(1);
        throw 1;
    }
    use_int(*it);
}

int ok_ptr_rebound_before_begin_then_clear_old(std::vector<int>& v, std::vector<int>& v2) {
    auto* p = &v;
    p = &v2;
    auto it = p->begin();
    v.clear();
    return *it;
}

int ok_ptr_rebound_before_ptr_clear(std::vector<int>& v, std::vector<int>& v2) {
    auto it = v.begin();
    auto* p = &v;
    p = &v2;
    p->clear();
    return *it;
}

int ok_ptr_rebound_after_begin_then_ptr_clear(std::vector<int>& v, std::vector<int>& v2) {
    auto* p = &v;
    auto it = p->begin();
    p = &v2;
    p->clear();
    return *it;
}

int ok_container_ptr_itself_survives_clear(std::vector<int>& v) {
    auto* p = &v;
    v.clear();
    return static_cast<int>(p->size());
}

int ok_ptr_null_then_rebound_to_other(std::vector<int>& v, std::vector<int>& v2) {
    auto* p = &v;
    p = nullptr;
    p = &v2;
    auto it = p->begin();
    v.clear();
    return *it;
}

int ok_ptr_cfg_join_clear_unrelated(std::vector<int>& a, std::vector<int>& b, std::vector<int>& c,
                                    bool cond) {
    auto* p = &a;
    if (cond) p = &b;
    auto it = p->begin();
    c.clear();
    return *it;
}

int ok_ptr_cfg_join_both_branches_rebound_clear_old(std::vector<int>& a, std::vector<int>& b,
                                                    std::vector<int>& c, bool cond) {
    auto* p = &a;
    if (cond) {
        p = &b;
    } else {
        p = &c;
    }
    auto it = p->begin();
    a.clear();
    return *it;
}

int ok_ptr_cfg_join_strong_rebind_after_join(std::vector<int>& a, std::vector<int>& b,
                                             std::vector<int>& c, bool cond) {
    auto* p = &a;
    if (cond) p = &b;
    p = &c;
    auto it = p->begin();
    a.clear();
    b.clear();
    return *it;
}

int ok_ptr_cfg_join_rebind_iter_after_clear(std::vector<int>& a, std::vector<int>& b, bool cond) {
    auto* p = &a;
    if (cond) p = &b;
    auto it = p->begin();
    a.clear();
    it = p->begin();
    return *it;
}

int ok_ptr_cfg_join_branch_returns(std::vector<int>& a, std::vector<int>& b, bool cond) {
    auto* p = &a;
    if (cond) {
        p = &b;
        return 0;
    }
    auto it = p->begin();
    b.clear();
    return *it;
}

int ok_ptr_cfg_join_ptr_itself_survives(std::vector<int>& a, std::vector<int>& b, bool cond) {
    auto* p = &a;
    if (cond) p = &b;
    a.clear();
    b.clear();
    return static_cast<int>(p->size());
}

// ============================================================================
// Check (c): Escaping lambda reference/this capture
// ============================================================================

std::function<void()> g_callback;

template <typename F>
void schedule_async(SAFECPP_ASYNC_RETAINED F&& cb) {
    (void)cb;
}

template <typename F>
void run_sync(F&& cb) {
    cb();
}

struct AsyncOperatorSink {
    template <typename F>
    void operator()(SAFECPP_ASYNC_RETAINED F&& cb) const {
        (void)cb;
    }
    template <typename SyncF, typename AsyncF>
    void operator()(SyncF&& sync_cb, SAFECPP_ASYNC_RETAINED AsyncF&& async_cb) const {
        sync_cb();
        (void)async_cb;
    }
    template <typename F>
    AsyncOperatorSink& operator+=(SAFECPP_ASYNC_RETAINED F&& cb) {
        (void)cb;
        return *this;
    }
    template <typename F>
    AsyncOperatorSink& operator=(SAFECPP_ASYNC_RETAINED F&& cb) {
        (void)cb;
        return *this;
    }
};

template <typename F>
AsyncOperatorSink& operator<<(AsyncOperatorSink& sink, SAFECPP_ASYNC_RETAINED F&& cb) {
    (void)cb;
    return sink;
}

struct SyncOperatorSink {
    template <typename F>
    void operator()(F&& cb) const {
        cb();
    }
};

auto bad_return_default_ref() {
    int x = 10;
    return [&]() { return x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_return_explicit_ref() {
    int x = 10;
    return [&x]() { return x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_return_init_capture_ref() {
    int x = 10;
    return [&r = x]() { return r; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_return_local_var_lambda() {
    int x = 10;
    auto cb = [&x]() { return x; };
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_return_captured_ref_closure_by_val() {
    int x = 42;
    auto cb = [&x]() { return x; };
    return [cb]() { return cb(); }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_return_captured_ref_closure_default_copy() {
    int x = 42;
    auto cb = [&x]() { return x; };
    return [=]() { return cb(); }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_return_init_capture_ref_closure() {
    int x = 42;
    auto cb = [&x]() { return x; };
    return [c = cb]() { return c(); }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_return_init_capture_move_ref_closure() {
    int x = 42;
    auto cb = [&x]() { return x; };
    return [c = std::move(cb)]() { return c(); }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_return_inline_nested_ref_closure() {
    int x = 42;
    return [c = [&x]() { return x; }]() { return c(); }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_return_two_level_wrapped_closure_var() {
    int x = 42;
    auto cb = [&x]() { return x; };
    auto outer = [cb]() { return cb(); };
    return outer; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_async_captured_ref_closure() {
    int x = 42;
    auto cb = [&x]() { return x; };
    schedule_async([cb]() { return cb(); }); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_assign_global() {
    int x = 1;
    g_callback = [&]() { (void)x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_assign_static_local() {
    int x = 1;
    static std::function<void()> s_cb;
    s_cb = [&x]() { (void)x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_assign_out_param(std::function<void()>& out) {
    int x = 1;
    out = [&]() { (void)x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_std_thread() {
    int x = 1;
    std::thread t([&x]() { ++x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
    t.join();
}

void bad_std_jthread_via_var() {
    int x = 1;
    auto work = [&]() { ++x; };
    std::jthread t(work); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_std_async() {
    int x = 1;
    (void)std::async(std::launch::async, [&]() { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_async_retained_sink() {
    int x = 1;
    schedule_async([&x]() { ++x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_async_retained_member_call_op() {
    int x = 1;
    AsyncOperatorSink sink;
    sink([&x]() { ++x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_async_retained_member_plus_eq_op() {
    int x = 1;
    AsyncOperatorSink sink;
    auto cb = [&]() { ++x; };
    sink += cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_async_retained_free_shift_op() {
    int x = 1;
    AsyncOperatorSink sink;
    sink << [&x]() { ++x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_async_retained_member_assign_op() {
    int x = 1;
    AsyncOperatorSink sink;
    sink = [&x]() { ++x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_async_retained_member_second_param_only() {
    int x = 1;
    AsyncOperatorSink sink;
    sink(
        [&x]() { ++x; },
        [&x]() { ++x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_std_function_ctor() {
    int x = 1;
    std::function<void()> f([&x]() { ++x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
    (void)f;
}

struct Widget {
    int val = 7;
    std::function<void()> saved_cb;

    auto bad_capture_this() {
        return [this]() { return val; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
    }

    auto bad_implicit_this() {
        return [=]() { return val; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
    }

    auto bad_default_ref_this() {
        return [&]() { return this->val; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
    }

    void bad_store_member_ref() {
        int local = 3;
        saved_cb = [&local]() { (void)local; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
    }

    auto ok_capture_star_this() {
        return [*this]() { return val; };
    }

    auto bad_wrap_this_closure_by_val() {
        auto cb = [this]() { return val; };
        return [cb]() { return cb(); }; // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
};

// Negative tests for Check (c):
auto ok_return_by_value() {
    int x = 10;
    return [x]() { return x; };
}

auto ok_return_default_value() {
    int x = 10;
    return [=]() { return x; };
}

auto ok_return_no_capture() {
    return []() { return 42; };
}

auto ok_return_default_ref_explicit_value(int x) {
    return [&, x]() { return x; };
}

auto ok_return_default_ref_no_capture() {
    return [&]() { return 42; };
}

auto ok_return_init_capture_value(int x) {
    return [r = x]() { return r; };
}

auto ok_return_captured_value_closure_by_val() {
    int x = 42;
    auto cb = [x]() { return x; };
    return [cb]() { return cb(); };
}

auto ok_return_init_capture_move_value_closure() {
    int x = 42;
    auto cb = [x]() { return x; };
    auto outer = [c = std::move(cb)]() { return c(); };
    return outer;
}

auto ok_return_sync_invoked_ref_closure_in_init_capture() {
    int x = 42;
    auto cb = [&x]() { return x; };
    return [y = cb()]() { return y; };
}

void ok_sync_wrapped_ref_closure() {
    int x = 42;
    auto cb = [&x]() { return x; };
    auto outer = [cb]() { return cb(); };
    use_int(outer());
}

void ok_retained_default_ref_no_ref_capture(int x) {
    schedule_async([&, x]() { use_int(x); });
    schedule_async([&]() { use_int(42); });
}

void ok_sync_ref_lambda() {
    int x = 0;
    run_sync([&]() { ++x; });
    auto local_cb = [&x]() { ++x; };
    local_cb();
}

void ok_thread_by_value() {
    int x = 1;
    std::thread t([x]() { use_int(x); });
    t.join();
}

void ok_async_retained_by_value() {
    int x = 1;
    schedule_async([x]() { use_int(x); });
}

void ok_async_retained_operators_by_value() {
    int x = 1;
    AsyncOperatorSink sink;
    sink([x]() { use_int(x); });
    sink([&x]() { ++x; }, [x]() { use_int(x); });
    sink += [x]() { use_int(x); };
    sink << [x]() { use_int(x); };
    sink = [x]() { use_int(x); };
}

void ok_sync_operator_ref_lambda() {
    int x = 1;
    SyncOperatorSink sync_sink;
    sync_sink([&x]() { ++x; });
}

void ok_generic_lambda_escaping_inner() {
    auto outer = [](auto v) {
        int local = 1;
        return [&]() { return local + v; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
    };
    (void)outer(1);
    (void)outer(2.0);
}

// ============================================================================
// Check (d): Coroutine dangling reference/view parameter
// ============================================================================

struct Task {
    struct promise_type {
        Task get_return_object() { return {}; }
        std::suspend_never initial_suspend() noexcept { return {}; }
        std::suspend_never final_suspend() noexcept { return {}; }
        void return_void() {}
        void unhandled_exception() {}
    };
};

Task bad_coro_lref(int& r) { // expected-warning {{coroutine parameter passed by reference or non-owning view may dangle across suspension}}
    co_await std::suspend_always{};
    use_int(r);
}

Task bad_coro_const_ref(const std::string& s) { // expected-warning {{coroutine parameter passed by reference or non-owning view may dangle across suspension}}
    co_await std::suspend_always{};
    use_int(static_cast<int>(s.size()));
}

Task bad_coro_rref(std::string&& s) { // expected-warning {{coroutine parameter passed by reference or non-owning view may dangle across suspension}}
    co_await std::suspend_always{};
    use_int(static_cast<int>(s.size()));
}

Task bad_coro_string_view(std::string_view sv) { // expected-warning {{coroutine parameter passed by reference or non-owning view may dangle across suspension}}
    co_await std::suspend_always{};
    use_sv(sv);
}

Task bad_coro_span(std::span<int> sp) { // expected-warning {{coroutine parameter passed by reference or non-owning view may dangle across suspension}}
    co_await std::suspend_always{};
    use_int(static_cast<int>(sp.size()));
}

void bad_coro_lambda() {
    auto coro = [](const std::string& s) -> Task { // expected-warning {{coroutine parameter passed by reference or non-owning view may dangle across suspension}}
        co_await std::suspend_always{};
        use_int(static_cast<int>(s.size()));
    };
    (void)coro;
}

// Negative tests for Check (d):
Task ok_coro_by_value(int x, std::string s, std::unique_ptr<int> p) {
    co_await std::suspend_always{};
    use_int(x + static_cast<int>(s.size()));
    (void)p;
}

void ok_non_coro_refs_and_views(int& r, const std::string& s, std::string_view sv,
                                std::span<int> sp) {
    use_int(r + static_cast<int>(s.size()) + static_cast<int>(sp.size()));
    use_sv(sv);
}

// ============================================================================
// Check (e): Generic CFG Use-After-Move
// ============================================================================

struct Pod {
    int a;
    int b;
};

void consume_str_val(std::string s);
void consume_str_rref(std::string&& s);
void borrow_str_const(const std::string& s);
std::string transform_str(std::string s);

void bad_uam_move_ctor() {
    std::string s("hello");
    std::string t(std::move(s));
    use_int(static_cast<int>(s.size())); // expected-warning {{use of object after std::move}}
    (void)t;
}

void bad_uam_move_assign() {
    std::string s("hello");
    std::string t;
    t = std::move(s);
    use_int(static_cast<int>(s.empty())); // expected-warning {{use of object after std::move}}
    (void)t;
}

void bad_uam_rref_call() {
    std::string s("hello");
    consume_str_rref(std::move(s));
    borrow_str_const(s); // expected-warning {{use of object after std::move}}
}

void bad_uam_by_val_call() {
    std::string s("hello");
    consume_str_val(std::move(s));
    use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_value_param(std::string s) {
    consume_str_val(std::move(s));
    use_int(static_cast<int>(s.size())); // expected-warning {{use of object after std::move}}
}

void bad_uam_double_move() {
    std::string s("hello");
    consume_str_val(std::move(s));
    consume_str_val(std::move(s)); // expected-warning {{use of object after std::move}}
}

void bad_uam_branch_join(bool cond) {
    std::string s("hello");
    if (cond) {
        consume_str_val(std::move(s));
    }
    use_int(static_cast<int>(s.size())); // expected-warning {{use of object after std::move}}
}

void bad_uam_unique_ptr(int* raw) {
    std::unique_ptr<int> p(raw);
    auto q = std::move(p);
    use_int(*p); // expected-warning {{use of object after std::move}}
    (void)q;
}

void bad_uam_loop() {
    std::string s("hello");
    for (int i = 0; i < 3; ++i) {
        consume_str_val(std::move(s)); // expected-warning {{use of object after std::move}}
    }
}

void bad_uam_lambda_init_capture() {
    std::string s("hello");
    auto fn = [captured = std::move(s)]() { return captured.size(); };
    use_int(static_cast<int>(s.size())); // expected-warning {{use of object after std::move}}
    (void)fn;
}

void bad_uam_self_assign_after_move() {
    std::string s("hello");
    consume_str_val(std::move(s));
    s = s; // expected-warning {{use of object after std::move}}
}

void bad_uam_throw_caught() {
    std::string s("hello");
    try {
        consume_str_val(std::move(s));
        throw 1;
    } catch (...) {
        use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
    }
}

void bad_uam_try_if_throw_caught(bool cond) {
    std::string s("hello");
    try {
        if (cond) {
            consume_str_val(std::move(s));
            throw 1;
        }
        use_cstr(s.c_str());
    } catch (...) {
        use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
    }
}

void bad_uam_nested_try_rethrow() {
    std::string s("hello");
    try {
        try {
            consume_str_val(std::move(s));
            throw 1;
        } catch (int) {
            throw;
        }
    } catch (...) {
        use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
    }
}

// Negative tests for Check (e):
void ok_uam_reassigned() {
    std::string s("hello");
    consume_str_val(std::move(s));
    s = std::string("world");
    use_int(static_cast<int>(s.size()));
}

void ok_uam_clear() {
    std::string s("hello");
    consume_str_val(std::move(s));
    s.clear();
    use_int(static_cast<int>(s.size()));
}

void ok_uam_assign() {
    std::string s("hello");
    consume_str_val(std::move(s));
    s.assign("reset");
    use_int(static_cast<int>(s.size()));
}

void ok_uam_reset_unique_ptr(int* raw1, int* raw2) {
    std::unique_ptr<int> p(raw1);
    auto q = std::move(p);
    p.reset(raw2);
    use_int(*p);
    (void)q;
}

void ok_uam_swap() {
    std::string s("hello");
    std::string other("fresh");
    consume_str_val(std::move(s));
    s.swap(other);
    use_int(static_cast<int>(s.size()));
}

void ok_uam_self_transform() {
    std::string s("hello");
    s = transform_str(std::move(s));
    use_int(static_cast<int>(s.size()));
}

void ok_uam_branch_return(bool cond) {
    std::string s("hello");
    if (cond) {
        consume_str_val(std::move(s));
        return;
    }
    use_int(static_cast<int>(s.size()));
}

void ok_uam_branch_noreturn(bool cond) {
    std::string s("hello");
    if (cond) {
        consume_str_val(std::move(s));
        die_now();
    }
    use_int(static_cast<int>(s.size()));
}

void ok_uam_branch_uncaught_throw(bool cond) {
    std::string s("hello");
    if (cond) {
        consume_str_val(std::move(s));
        throw 1;
    }
    use_cstr(s.c_str());
}

void ok_uam_throw_caught_then_reset() {
    std::string s("hello");
    try {
        consume_str_val(std::move(s));
        throw 1;
    } catch (...) {
        s.clear();
        use_cstr(s.c_str());
    }
}

void ok_uam_const_ref_not_consumed() {
    std::string s("hello");
    borrow_str_const(std::move(s));
    use_int(static_cast<int>(s.size()));
}

void ok_uam_scalar_and_pod() {
    int x = 1;
    int y = std::move(x);
    Pod p{1, 2};
    Pod q = std::move(p);
    use_int(x + y + p.a + q.b);
}

void ok_uam_loop_local_decl() {
    for (int i = 0; i < 3; ++i) {
        std::string s("iter");
        consume_str_val(std::move(s));
    }
}

void ok_uam_unevaluated_sizeof() {
    std::string s("hello");
    consume_str_val(std::move(s));
    (void)sizeof(s);
}

struct ResettableBox {
    int val = 0;
    ResettableBox() = default;
    ~ResettableBox() {}
    ResettableBox(ResettableBox&& o) noexcept : val(o.val) { o.val = 0; }
    ResettableBox& operator=(ResettableBox&& o) noexcept {
        val = o.val;
        o.val = 0;
        return *this;
    }
    void emplace(int v) { val = v; }
    int get() const { return val; }
};

void ok_uam_emplace() {
    ResettableBox b;
    ResettableBox c(std::move(b));
    b.emplace(42);
    use_int(b.get() + c.get());
}

template <typename T>
void bad_uam_template(T val) {
    T moved_to(std::move(val));
    use_int(static_cast<int>(val.size())); // expected-warning {{use of object after std::move}}
    (void)moved_to;
}

void trigger_uam_template() {
    bad_uam_template(std::string("a"));
    bad_uam_template(std::vector<int>{});
}

void bad_nested_generic_lambda_uam() {
    auto outer = [](auto v) {
        auto inner = [](auto w) {
            std::string s("hi");
            std::string t = std::move(s);
            (void)t;
            (void)w;
            return s.size(); // expected-warning {{use of object after std::move}}
        };
        return inner(v);
    };
    (void)outer(1);
    (void)outer(2.0);
}

void fill_str_out([[clang::annotate("safecpp.out_param")]] std::string& out);

void bad_uam_move_via_ref_use_orig() {
    std::string s("hello");
    auto& r = s;
    consume_str_val(std::move(r));
    use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_move_orig_use_ref() {
    std::string s("hello");
    auto& r = s;
    consume_str_val(std::move(s));
    use_cstr(r.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_move_via_ref_use_ref() {
    std::string s("hello");
    auto& r = s;
    consume_str_val(std::move(r));
    use_cstr(r.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_move_orig_use_const_ref() {
    std::string s("hello");
    const auto& cr = s;
    consume_str_val(std::move(s));
    use_cstr(cr.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_chained_ref_move() {
    std::string s("hello");
    auto& r1 = s;
    auto& r2 = r1;
    consume_str_val(std::move(r2));
    use_cstr(r1.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_move_via_rvalue_ref_alias() {
    std::string s("hello");
    auto&& rr = std::move(s);
    consume_str_val(std::move(rr));
    use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_move_ctor_and_assign_via_ref() {
    std::string s1("hello");
    auto& r1 = s1;
    std::string t1(std::move(r1));
    use_cstr(s1.c_str()); // expected-warning {{use of object after std::move}}
    (void)t1;

    std::string s2("world");
    auto& r2 = s2;
    std::string t2;
    t2 = std::move(r2);
    use_cstr(s2.c_str()); // expected-warning {{use of object after std::move}}
    (void)t2;
}

void bad_uam_move_via_ref_branch_join(bool cond) {
    std::string s("hello");
    if (cond) {
        auto& r = s;
        consume_str_val(std::move(r));
    }
    use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_move_via_ref_double_move() {
    std::string s("hello");
    auto& r = s;
    consume_str_val(std::move(r));
    consume_str_val(std::move(s)); // expected-warning {{use of object after std::move}}
}

void bad_uam_self_assign_via_ref_after_move() {
    std::string s("hello");
    auto& r = s;
    consume_str_val(std::move(r));
    s = r; // expected-warning {{use of object after std::move}}
}

void bad_uam_move_via_deref_ptr_ref() {
    std::string s("hello");
    auto* p = &s;
    auto& r = *p;
    consume_str_val(std::move(r));
    use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_move_via_ternary_ref(bool cond) {
    std::string s1("a");
    std::string s2("b");
    auto& r = cond ? s1 : s2;
    consume_str_val(std::move(r));
    use_cstr(s1.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_move_via_ternary_ref_partial_reset(bool cond) {
    std::string s1("a");
    std::string s2("b");
    auto& r = cond ? s1 : s2;
    consume_str_val(std::move(s1));
    r = std::string("fresh");
    use_cstr(s1.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_mixed_ternary_ref_partial_reset(std::string& param, bool cond) {
    std::string s("hello");
    auto& r = cond ? s : param;
    consume_str_val(std::move(s));
    r = std::string("fresh");
    use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_move_unique_ptr_via_ref(int* raw) {
    std::unique_ptr<int> p(raw);
    auto& rp = p;
    auto q = std::move(rp);
    use_int(*p); // expected-warning {{use of object after std::move}}
    (void)q;
}

void bad_uam_value_param_via_ref(std::string s) {
    auto& r = s;
    consume_str_val(std::move(r));
    use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
}

void ok_uam_move_orig_reassign_via_ref() {
    std::string s("hello");
    auto& r = s;
    consume_str_val(std::move(s));
    r = std::string("world");
    use_cstr(s.c_str());
    use_cstr(r.c_str());
}

void ok_uam_move_via_ref_reassign_via_ref() {
    std::string s("hello");
    auto& r = s;
    consume_str_val(std::move(r));
    r = std::string("world");
    use_cstr(s.c_str());
    use_cstr(r.c_str());
}

void ok_uam_move_via_ref_reassign_orig() {
    std::string s("hello");
    auto& r = s;
    consume_str_val(std::move(r));
    s = std::string("world");
    use_cstr(r.c_str());
}

void ok_uam_move_via_ref_clear_via_ref() {
    std::string s("hello");
    auto& r = s;
    consume_str_val(std::move(r));
    r.clear();
    use_cstr(s.c_str());
    use_cstr(r.c_str());
}

void ok_uam_move_unique_ptr_reset_via_ref(int* raw1, int* raw2) {
    std::unique_ptr<int> p(raw1);
    auto& rp = p;
    auto q = std::move(rp);
    rp.reset(raw2);
    use_int(*p);
    (void)q;
}

void ok_uam_const_ref_std_move_copies() {
    std::string s("hello");
    const auto& cr = s;
    consume_str_val(std::move(cr));
    use_cstr(s.c_str());
    use_cstr(cr.c_str());
}

void ok_uam_rvalue_ref_alias_not_consumed() {
    std::string s("hello");
    auto&& rr = std::move(s);
    use_cstr(rr.c_str());
    use_cstr(s.c_str());
}

void ok_uam_self_transform_via_ref() {
    std::string s("hello");
    auto& r = s;
    r = transform_str(std::move(r));
    use_cstr(s.c_str());
    use_cstr(r.c_str());
}

void ok_uam_out_param_via_ref() {
    std::string s("hello");
    auto& r = s;
    consume_str_val(std::move(s));
    fill_str_out(r);
    use_cstr(s.c_str());
    use_cstr(r.c_str());
}

void ok_uam_loop_reassign_via_ref() {
    std::string s("hello");
    for (int i = 0; i < 3; ++i) {
        auto& r = s;
        consume_str_val(std::move(r));
        r = std::string("next");
    }
    use_cstr(s.c_str());
}

void fill_str_ptr_out([[clang::annotate("safecpp.out_param")]] std::string* out);
std::string* get_external_string_ptr();
void observe_raw_ptr(const void* p);
void observe_str_ptr(const std::string* p);

int bad_uam_ptr_unique_ptr_arrow_get() {
    auto p = std::make_unique<int>(1);
    auto* alias = &p;
    auto q = std::move(p);
    (void)q;
    return *alias->get(); // expected-warning {{use of object after std::move}}
}

int bad_uam_ptr_unique_ptr_double_deref() {
    auto p = std::make_unique<int>(1);
    auto* alias = &p;
    auto q = std::move(p);
    (void)q;
    return **alias; // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_arrow_cstr_and_size() {
    std::string s("hello");
    auto* alias = &s;
    consume_str_val(std::move(s));
    use_cstr(alias->c_str()); // expected-warning {{use of object after std::move}}
    use_int(static_cast<int>(alias->size())); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_const_ptr_arrow() {
    std::string s("hello");
    const auto* alias = &s;
    consume_str_val(std::move(s));
    use_cstr(alias->c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_addressof_arrow() {
    std::string s("hello");
    auto* alias = std::addressof(s);
    consume_str_val(std::move(s));
    use_cstr(alias->c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_arrow_field_access() {
    ResettableBox b;
    auto* alias = &b;
    ResettableBox c(std::move(b));
    use_int(alias->val); // expected-warning {{use of object after std::move}}
    (void)c;
}

void bad_uam_ptr_deref_member_and_arg() {
    std::string s("hello");
    auto* alias = &s;
    consume_str_val(std::move(s));
    use_cstr((*alias).c_str()); // expected-warning {{use of object after std::move}}
    borrow_str_const(*alias); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_subscript_access() {
    std::string s("hello");
    auto* alias = &s;
    consume_str_val(std::move(s));
    use_cstr(alias[0].c_str()); // expected-warning {{use of object after std::move}}
    borrow_str_const(alias[0]); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_chained_alias() {
    std::string s("hello");
    auto* p1 = &s;
    auto* p2 = p1;
    consume_str_val(std::move(s));
    use_cstr(p2->c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_copied_after_move_then_deref() {
    std::string s("hello");
    auto* p1 = &s;
    consume_str_val(std::move(s));
    auto* p2 = p1;
    use_cstr(p2->c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_move_via_deref_use_orig_and_ptr() {
    std::string s("hello");
    auto* alias = &s;
    consume_str_val(std::move(*alias));
    use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
    use_cstr(alias->c_str()); // expected-warning {{use of object after std::move}}
}

int bad_uam_ptr_move_via_deref_unique_ptr() {
    auto p = std::make_unique<int>(1);
    auto* alias = &p;
    auto q = std::move(*alias);
    (void)q;
    return *p; // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_move_via_subscript_use_orig() {
    std::string s("hello");
    auto* alias = &s;
    consume_str_val(std::move(alias[0]));
    use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_double_move_via_deref() {
    std::string s("hello");
    auto* alias = &s;
    consume_str_val(std::move(*alias));
    consume_str_val(std::move(*alias)); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_self_assign_via_deref() {
    std::string s("hello");
    auto* alias = &s;
    consume_str_val(std::move(s));
    *alias = *alias; // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_self_assign_via_arrow_operator_eq() {
    std::string s("hello");
    auto* alias = &s;
    consume_str_val(std::move(s));
    alias->operator=(*alias); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_reset_arg_uses_moved() {
    std::string s("hello");
    auto* alias = &s;
    consume_str_val(std::move(s));
    alias->assign(alias->c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_smart_ptr_arrow_clear(std::string* raw) {
    std::unique_ptr<std::string> up(raw);
    auto q = std::move(up);
    (void)q;
    up->clear(); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_to_smart_ptr_deref_arrow_clear(std::string* raw) {
    std::unique_ptr<std::string> up(raw);
    auto* alias = &up;
    auto q = std::move(up);
    (void)q;
    (*alias)->clear(); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_branch_join_move_via_deref(bool cond) {
    std::string s("hello");
    auto* alias = &s;
    if (cond) {
        consume_str_val(std::move(*alias));
    }
    use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_may_alias_cfg_join_read(bool cond) {
    std::string s1("a");
    std::string s2("b");
    auto* alias = &s1;
    if (cond) {
        alias = &s2;
    }
    consume_str_val(std::move(s1));
    use_cstr(alias->c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_may_alias_cfg_join_move_weak_update(bool cond) {
    std::string s1("a");
    std::string s2("b");
    auto* alias = &s1;
    if (cond) {
        alias = &s2;
    }
    consume_str_val(std::move(*alias));
    use_cstr(s1.c_str()); // expected-warning {{use of object after std::move}}
    use_cstr(s2.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_may_alias_partial_reset_assign(bool cond) {
    std::string s1("a");
    std::string s2("b");
    auto* alias = &s1;
    if (cond) {
        alias = &s2;
    }
    consume_str_val(std::move(s1));
    *alias = std::string("fresh");
    use_cstr(s1.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_may_alias_partial_reset_clear(bool cond) {
    std::string s1("a");
    std::string s2("b");
    auto* alias = &s1;
    if (cond) {
        alias = &s2;
    }
    consume_str_val(std::move(s1));
    alias->clear();
    use_cstr(s1.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_may_alias_partial_reset_out_param(bool cond) {
    std::string s1("a");
    std::string s2("b");
    auto* alias = &s1;
    if (cond) {
        alias = &s2;
    }
    consume_str_val(std::move(s1));
    fill_str_ptr_out(alias);
    fill_str_out(*alias);
    use_cstr(s1.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_maybe_unknown_partial_reset(bool cond) {
    std::string s("hello");
    std::string* alias = get_external_string_ptr();
    if (cond) {
        alias = &s;
    }
    consume_str_val(std::move(s));
    *alias = std::string("fresh");
    alias->clear();
    use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_ternary_mixed_partial_reset(std::string& param, bool cond) {
    std::string s("hello");
    auto* alias = cond ? &s : &param;
    consume_str_val(std::move(s));
    alias->clear();
    use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_throw_caught() {
    std::string s("hello");
    auto* alias = &s;
    try {
        consume_str_val(std::move(*alias));
        throw 1;
    } catch (...) {
        use_cstr(alias->c_str()); // expected-warning {{use of object after std::move}}
    }
}

void bad_uam_ptr_value_param(std::string s) {
    auto* alias = &s;
    consume_str_val(std::move(*alias));
    use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_uam_ptr_elem_alias_still_invalidated_on_clear(std::vector<std::string>& v) {
    auto* p = &v[0];
    v.push_back(std::string("grow"));
    p->clear(); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

std::string* ok_uam_ptr_inspect_compare_copy_rebind_return() {
    std::string s1("hello");
    std::string s2("world");
    auto* alias = &s1;
    auto* other = &s2;
    consume_str_val(std::move(s1));
    if (alias != nullptr) {
        observe_raw_ptr(alias);
    }
    if (alias && alias != other) {
        auto* copy = alias;
        observe_str_ptr(copy);
    }
    alias = &s2;
    use_cstr(alias->c_str());
    return alias;
}

std::string* ok_uam_ptr_return_moved_pointee_addr() {
    std::string s("hello");
    auto* alias = &s;
    consume_str_val(std::move(s));
    return alias;
}

void ok_uam_ptr_reassign_via_deref() {
    std::string s("hello");
    auto* alias = &s;
    consume_str_val(std::move(s));
    *alias = std::string("world");
    use_cstr(s.c_str());
    use_cstr(alias->c_str());
}

void ok_uam_ptr_reassign_via_subscript() {
    std::string s("hello");
    auto* alias = &s;
    consume_str_val(std::move(s));
    alias[0] = std::string("world");
    use_cstr(s.c_str());
    use_cstr(alias[0].c_str());
}

void ok_uam_ptr_reassign_via_arrow_operator_eq() {
    std::string s("hello");
    auto* alias = &s;
    consume_str_val(std::move(s));
    alias->operator=(std::string("world"));
    use_cstr(s.c_str());
    use_cstr(alias->c_str());
}

void ok_uam_ptr_clear_assign_swap() {
    std::string s("hello");
    std::string other("fresh");
    auto* alias = &s;
    consume_str_val(std::move(s));
    alias->clear();
    use_cstr(s.c_str());
    use_cstr(alias->c_str());

    consume_str_val(std::move(*alias));
    (*alias).clear();
    use_cstr(s.c_str());

    consume_str_val(std::move(s));
    alias[0].clear();
    use_cstr(alias->c_str());

    consume_str_val(std::move(s));
    alias->assign("reset");
    use_cstr(s.c_str());

    consume_str_val(std::move(s));
    alias->swap(other);
    use_cstr(s.c_str());
    use_cstr(alias->c_str());
}

void ok_uam_ptr_reset_unique_ptr(int* raw2) {
    auto p = std::make_unique<int>(1);
    auto* alias = &p;
    auto q = std::move(p);
    alias->reset(raw2);
    use_int(*p);
    use_int(*alias->get());

    auto q2 = std::move(*alias);
    (*alias).reset(raw2);
    use_int(*p);
    use_int(**alias);
    (void)q;
    (void)q2;
}

void ok_uam_ptr_emplace_box() {
    ResettableBox b;
    auto* alias = &b;
    ResettableBox c(std::move(b));
    alias->emplace(42);
    use_int(b.get() + alias->val + c.get());
}

void ok_uam_ptr_out_param_ptr_and_deref() {
    std::string s("hello");
    auto* alias = &s;
    consume_str_val(std::move(s));
    fill_str_ptr_out(alias);
    use_cstr(s.c_str());
    use_cstr(alias->c_str());

    consume_str_val(std::move(s));
    fill_str_ptr_out(&s);
    use_cstr(alias->c_str());

    consume_str_val(std::move(*alias));
    fill_str_out(*alias);
    use_cstr(s.c_str());
    use_cstr(alias->c_str());

    consume_str_val(std::move(s));
    fill_str_out(alias[0]);
    use_cstr(s.c_str());
}

void ok_uam_ptr_self_transform() {
    std::string s("hello");
    auto* alias = &s;
    *alias = transform_str(std::move(*alias));
    use_cstr(s.c_str());
    use_cstr(alias->c_str());
}

void ok_uam_ptr_const_ptr_std_move_copies() {
    std::string s("hello");
    const auto* cp = &s;
    consume_str_val(std::move(*cp));
    use_cstr(s.c_str());
    use_cstr(cp->c_str());
}

void ok_uam_ptr_cfg_join_same_target_reset(bool cond) {
    std::string s("hello");
    std::string* alias = nullptr;
    if (cond) {
        alias = &s;
    } else {
        alias = std::addressof(s);
    }
    consume_str_val(std::move(s));
    alias->clear();
    use_cstr(s.c_str());
    use_cstr(alias->c_str());
}

void ok_uam_ptr_loop_move_and_reset() {
    std::string s("hello");
    auto* alias = &s;
    for (int i = 0; i < 3; ++i) {
        consume_str_val(std::move(*alias));
        *alias = std::string("next");
    }
    use_cstr(s.c_str());
    use_cstr(alias->c_str());
}

void ok_uam_ptr_branch_return(bool cond) {
    std::string s("hello");
    auto* alias = &s;
    if (cond) {
        consume_str_val(std::move(*alias));
        return;
    }
    use_cstr(s.c_str());
    use_cstr(alias->c_str());
}

void ok_uam_ptr_unevaluated_sizeof() {
    std::string s("hello");
    auto* alias = &s;
    consume_str_val(std::move(s));
    (void)sizeof(*alias);
    (void)sizeof(alias->size());
}

// ============================================================================
// Round-7 regressions:
//   (1) Exception edges from potentially throwing calls inside `try`
//   (2) Nested container field storage keys & enclosing-subobject invalidation
//   (3) Unevaluated vs potentially-evaluated `typeid` and unevaluated contexts
// ============================================================================

void may_throw();
void no_throw() noexcept;
int* make_int_ptr_may_throw();
void use_type_info(const std::type_info&);

struct NoexceptHelper {
    void ping() const noexcept {}
};

// --- (1) Exception edges from potentially throwing calls ---

void bad_eh_move_then_may_throw() {
    auto p = std::make_unique<int>(1);
    try {
        auto q = std::move(p);
        (void)q;
        may_throw();
    } catch (...) {
        use_int(*p); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_move_then_may_throw_before_reset(int* raw) {
    auto p = std::make_unique<int>(1);
    try {
        auto q = std::move(p);
        (void)q;
        may_throw();
        p.reset(raw);
    } catch (...) {
        use_int(*p); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_move_then_throwing_arg_to_reset() {
    auto p = std::make_unique<int>(1);
    try {
        auto q = std::move(p);
        (void)q;
        p.reset(make_int_ptr_may_throw());
    } catch (...) {
        use_int(*p); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_self_transform_may_throw() {
    std::string s("hello");
    try {
        s = transform_str(std::move(s));
    } catch (...) {
        use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_consume_may_throw() {
    std::string s("hello");
    try {
        consume_str_val(std::move(s));
    } catch (...) {
        use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_nested_try_may_throw() {
    auto p = std::make_unique<int>(1);
    try {
        try {
            auto q = std::move(p);
            (void)q;
            may_throw();
        } catch (int) {
            return;
        }
    } catch (...) {
        use_int(*p); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_iter_invalidation_may_throw(std::vector<int>& v) {
    auto it = v.begin();
    try {
        v.push_back(1);
        may_throw();
    } catch (...) {
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
}

void ok_eh_throw_before_move() {
    auto p = std::make_unique<int>(1);
    try {
        may_throw();
        auto q = std::move(p);
        (void)q;
    } catch (...) {
        use_int(*p);
    }
}

void ok_eh_move_restored_before_may_throw(int* raw) {
    auto p = std::make_unique<int>(1);
    try {
        auto q = std::move(p);
        (void)q;
        p.reset(raw);
        may_throw();
    } catch (...) {
        use_int(*p);
    }
}

void ok_eh_move_noexcept_calls_before_reset(int* raw) {
    auto p = std::make_unique<int>(1);
    NoexceptHelper h;
    try {
        auto q = std::move(p);
        (void)q;
        no_throw();
        h.ping();
        p.reset(raw);
        may_throw();
    } catch (...) {
        use_int(*p);
    }
}

void ok_eh_only_noexcept_calls_in_try() {
    auto p = std::make_unique<int>(1);
    NoexceptHelper h;
    try {
        auto q = std::move(p);
        (void)q;
        no_throw();
        h.ping();
    } catch (...) {
        use_int(*p);
    }
}

void ok_eh_move_caught_then_reset(int* raw) {
    auto p = std::make_unique<int>(1);
    try {
        auto q = std::move(p);
        (void)q;
        may_throw();
    } catch (...) {
        p.reset(raw);
        use_int(*p);
    }
}

void ok_eh_iter_throw_before_noexcept_swap(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    try {
        may_throw();
        a.swap(b);
    } catch (...) {
        use_int(*it);
    }
}

// --- (2) Nested container field storage keys ---

struct NestedLeaf {
    std::vector<int> items;
    std::vector<int> other_items;
    std::string name;
};

struct NestedMiddle {
    NestedLeaf inner;
    NestedLeaf other_inner;
};

struct NestedRoot {
    NestedMiddle mid;

    int bad_this_nested_clear() {
        auto it = this->mid.inner.items.begin();
        mid.inner.items.clear();
        return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    int bad_this_nested_assign_enclosing(const NestedLeaf& other) {
        auto it = mid.inner.items.begin();
        this->mid.inner = other;
        return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    int bad_this_assign_whole_object(const NestedRoot& other) {
        auto it = mid.inner.items.begin();
        *this = other;
        return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    int ok_this_nested_sibling_clear() {
        auto it = mid.inner.items.begin();
        mid.inner.other_items.clear();
        mid.other_inner.items.clear();
        return *it;
    }
};

struct [[clang::annotate("safecpp.allow_view_field")]] NestedPtrHolder {
    NestedLeaf* leaf_ptr;
};

int bad_nested_two_level_clear(NestedMiddle& obj) {
    auto it = obj.inner.items.begin();
    obj.inner.items.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_three_level_push_back(NestedRoot& a) {
    auto it = a.mid.inner.items.begin();
    a.mid.inner.items.push_back(1);
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_ptr_param_clear(NestedMiddle* p) {
    auto it = p->inner.items.begin();
    p->inner.items.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_ptr_alias_clear(NestedMiddle& obj) {
    auto* p = &obj;
    auto it = p->inner.items.begin();
    obj.inner.items.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_subobject_ptr_clear(NestedMiddle& obj) {
    auto* ip = &obj.inner;
    auto it = ip->items.begin();
    obj.inner.items.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_subobject_ref_clear(NestedMiddle& obj) {
    auto& ir = obj.inner;
    auto it = ir.items.begin();
    obj.inner.items.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_enclosing_field_assign(NestedMiddle& obj, const NestedLeaf& other) {
    auto it = obj.inner.items.begin();
    obj.inner = other;
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_enclosing_root_assign(NestedRoot& a, const NestedRoot& other) {
    auto it = a.mid.inner.items.begin();
    a = other;
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_enclosing_move(NestedMiddle& obj) {
    auto it = obj.inner.items.begin();
    auto moved = std::move(obj.inner);
    (void)moved;
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_enclosing_swap(NestedMiddle& a, NestedMiddle& b) {
    auto it = a.inner.items.begin();
    std::swap(a.inner, b.inner);
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_nested_string_view_append(NestedMiddle& obj) {
    std::string_view sv = obj.inner.name;
    obj.inner.name.append("tail");
    use_sv(sv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_ptr_field_clear(NestedPtrHolder& h) {
    auto it = h.leaf_ptr->items.begin();
    h.leaf_ptr->items.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_ptr_field_deref_assign(NestedPtrHolder& h, const NestedLeaf& other) {
    auto it = h.leaf_ptr->items.begin();
    *h.leaf_ptr = other;
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_nested_sibling_field_clear(NestedMiddle& obj) {
    auto it = obj.inner.items.begin();
    obj.inner.other_items.clear();
    return *it;
}

int ok_nested_sibling_enclosing_assign(NestedMiddle& obj, const NestedLeaf& other) {
    auto it = obj.inner.items.begin();
    obj.other_inner = other;
    obj.other_inner.items.clear();
    return *it;
}

int ok_nested_different_root(NestedRoot& a, NestedRoot& b) {
    auto it = a.mid.inner.items.begin();
    b.mid.inner.items.clear();
    b = a;
    return *it;
}

int ok_nested_rebind_after_enclosing_assign(NestedMiddle& obj, const NestedLeaf& other) {
    auto it = obj.inner.items.begin();
    obj.inner = other;
    it = obj.inner.items.begin();
    return *it;
}

int ok_nested_ptr_field_outer_assign_does_not_clear_pointee(NestedPtrHolder& h,
                                                            const NestedPtrHolder& other) {
    auto it = h.leaf_ptr->items.begin();
    h = other;
    return *it;
}

// --- (3) Unevaluated vs potentially-evaluated typeid and unevaluated contexts ---

struct PolyBase {
    int id = 0;
    PolyBase() = default;
    PolyBase(const PolyBase&) = default;
    PolyBase(PolyBase&& o) noexcept : id(o.id) { o.id = 0; }
    PolyBase& operator=(const PolyBase&) = default;
    PolyBase& operator=(PolyBase&& o) noexcept {
        id = o.id;
        o.id = 0;
        return *this;
    }
    virtual ~PolyBase() = default;
};

void ok_unevaluated_typeid_nonpoly_unique_ptr() {
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    (void)q;
    use_type_info(typeid(p));
    use_type_info(typeid(*p));
}

void ok_unevaluated_typeid_poly_unique_ptr_itself() {
    auto p = std::make_unique<PolyBase>();
    auto q = std::move(p);
    (void)q;
    // `p` has non-polymorphic type `unique_ptr<PolyBase>`, so `typeid(p)` is unevaluated.
    use_type_info(typeid(p));
    use_type_info(typeid(decltype(*p)));
}

void ok_unevaluated_typeid_invalidated_nonpoly_iter(std::vector<int>& v) {
    auto it = v.begin();
    v.clear();
    use_type_info(typeid(it));
    use_type_info(typeid(*it));
}

void ok_unevaluated_noexcept_decltype_sizeof_alignof_requires() {
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    (void)q;
    std::string s("hello");
    consume_str_val(std::move(s));

    (void)noexcept(*p);
    (void)noexcept(s.size());
    (void)sizeof(p);
    (void)sizeof(*p);
    (void)alignof(decltype(p));
    using SType = decltype(s);
    decltype(s.size()) n = 0;
    SType fresh("world");
    use_int(static_cast<int>(n + fresh.size()));
    (void)requires {
        *p;
        s.size();
    };
}

void bad_evaluated_typeid_poly_unique_ptr_deref() {
    auto p = std::make_unique<PolyBase>();
    auto q = std::move(p);
    (void)q;
    // `*p` is a polymorphic glvalue, so `typeid(*p)` IS evaluated at runtime.
    use_type_info(typeid(*p)); // expected-warning {{use of object after std::move}}
}

void bad_evaluated_typeid_poly_local_var() {
    PolyBase b;
    PolyBase b2(std::move(b));
    (void)b2;
    use_type_info(typeid(b)); // expected-warning {{use of object after std::move}}
}

void bad_evaluated_typeid_invalidated_poly_iter(std::vector<PolyBase>& v) {
    auto it = v.begin();
    v.clear();
    use_type_info(typeid(*it)); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

// ============================================================================
// Round-8 regressions:
//   (1) Propagate alias rebinding through local references & pointers
//   (2) Transfer move states between both operands of swap (and std::exchange)
// ============================================================================

// --- (1) Alias rebinding through local references & pointers ---

int bad_alias_ref_rebind_iter_then_clear_use_orig(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    auto& r = it;
    r = b.begin();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_alias_ref_rebind_iter_then_clear_use_ref(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    auto& r = it;
    r = b.begin();
    b.clear();
    return *r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_alias_ref_rebind_orig_then_clear_use_ref(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    auto& r = it;
    it = b.begin();
    b.clear();
    return *r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_alias_const_ref_rebind_orig_then_clear_use_cref(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    const auto& cr = it;
    it = b.begin();
    b.clear();
    return *cr; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_alias_chained_ref_rebind_use_orig_and_refs(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    auto& r1 = it;
    auto& r2 = r1;
    r2 = b.begin();
    b.clear();
    int x = *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    int y = *r1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    int z = *r2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return x + y + z;
}

int bad_alias_default_init_iter_ref_rebind(std::vector<int>& b) {
    std::vector<int>::iterator it;
    auto& r = it;
    r = b.begin();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_alias_ref_rebind_string_view(std::string& s1, std::string& s2) {
    std::string_view sv = s1;
    auto& rsv = sv;
    rsv = s2;
    s2.clear();
    use_sv(sv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_alias_ref_rebind_span(std::vector<int>& a, std::vector<int>& b) {
    std::span<int> sp(a);
    auto& rsp = sp;
    rsp = b;
    b.clear();
    use_int(sp[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(rsp[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_alias_ref_rebind_elem_ptr(std::vector<int>& a, std::vector<int>& b) {
    int* p = a.data();
    auto& rp = p;
    rp = b.data();
    b.clear();
    int x = *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    int y = *rp; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return x + y;
}

int bad_alias_ptr_rebind_iter_use_orig_and_ptr(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    auto* pit = &it;
    *pit = b.begin();
    b.clear();
    int x = *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    int y = **pit; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return x + y;
}

int bad_alias_ptr_rebind_arrow_op_eq(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    auto* pit = &it;
    pit->operator=(b.begin());
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_alias_ptr_rebind_string_view_arrow_use(std::string& s1, std::string& s2) {
    std::string_view sv = s1;
    auto* psv = &sv;
    *psv = s2;
    s2.clear();
    use_int(static_cast<int>(psv->size())); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_alias_ptr_deref_ref_rebind(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    auto* pit = &it;
    auto& r = *pit;
    r = b.begin();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_alias_may_alias_ref_rebind_weak_update(std::vector<int>& a, std::vector<int>& b,
                                               std::vector<int>& c, bool cond) {
    auto it1 = a.begin();
    auto it2 = c.begin();
    auto& r = cond ? it1 : it2;
    r = b.begin();
    b.clear();
    int x = *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    int y = *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return x + y;
}

int bad_alias_may_alias_ref_keeps_old_origin(std::vector<int>& a, std::vector<int>& b,
                                             std::vector<int>& c, bool cond) {
    auto it1 = a.begin();
    auto it2 = c.begin();
    auto& r = cond ? it1 : it2;
    r = b.begin();
    a.clear();
    return *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_alias_may_alias_ref_partial_clear_rebind(std::vector<int>& a, std::vector<int>& b,
                                                 std::vector<int>& c, bool cond) {
    auto it1 = a.begin();
    auto it2 = c.begin();
    auto& r = cond ? it1 : it2;
    a.clear();
    r = b.begin();
    return *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_alias_may_alias_ptr_cfg_join_rebind(std::vector<int>& a, std::vector<int>& b,
                                            std::vector<int>& c, bool cond) {
    auto it1 = a.begin();
    auto it2 = c.begin();
    auto* pit = &it1;
    if (cond) pit = &it2;
    *pit = b.begin();
    b.clear();
    int x = *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    int y = *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return x + y;
}

void bad_alias_elem_ref_assign_still_warns(std::vector<int>& a) {
    int& elem = a[0];
    int& r = elem;
    a.clear();
    r = 5; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_alias_swap_iters_and_views(std::vector<int>& a, std::vector<int>& b,
                                   std::string& s1, std::string& s2) {
    auto it1 = a.begin();
    auto it2 = b.begin();
    std::swap(it1, it2);
    b.clear();
    std::string_view sv1 = s1;
    std::string_view sv2 = s2;
    sv1.swap(sv2);
    s2.clear();
    use_sv(sv1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_alias_ref_strong_rebind_clears_old_origin(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    auto& r = it;
    r = b.begin();
    a.clear();
    return *it + *r;
}

int ok_alias_ref_strong_rebind_after_invalidation(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    auto& r = it;
    a.clear();
    r = b.begin();
    return *it + *r;
}

int ok_alias_const_ref_orig_rebind_after_invalidation(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    const auto& cr = it;
    a.clear();
    it = b.begin();
    return *cr;
}

int ok_alias_ptr_strong_rebind_after_invalidation(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    auto* pit = &it;
    a.clear();
    *pit = b.begin();
    return *it + **pit;
}

int ok_alias_bind_ref_and_ptr_after_invalidation_then_rebind(std::vector<int>& a,
                                                             std::vector<int>& b) {
    auto it = a.begin();
    a.clear();
    auto& r = it;
    auto* pit = &r;
    *pit = b.begin();
    return *it;
}

void ok_alias_ref_string_view_rebind_to_literal(std::string& s1) {
    std::string_view sv = s1;
    auto& rsv = sv;
    rsv = "static";
    s1.clear();
    use_sv(sv);
    use_sv(rsv);
}

int ok_alias_ptr_inspect_without_deref_after_invalidation(std::vector<int>& a,
                                                          std::vector<int>& b) {
    auto it = a.begin();
    auto* pit = &it;
    a.clear();
    if (pit != nullptr) {
        observe_raw_ptr(pit);
    }
    *pit = b.begin();
    return *it;
}

int ok_alias_value_copy_not_affected_by_rebind(std::vector<int>& a, std::vector<int>& b) {
    auto it1 = a.begin();
    auto it2 = it1;
    it2 = b.begin();
    b.clear();
    return *it1;
}

int bad_alias_ref_branch_rebind_then_clear(std::vector<int>& a, std::vector<int>& b, bool cond) {
    auto it = a.begin();
    auto& r = it;
    if (cond) {
        r = b.begin();
    }
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_alias_ref_both_branches_rebind_after_clear(std::vector<int>& a, std::vector<int>& b,
                                                  std::vector<int>& c, bool cond) {
    auto it = a.begin();
    auto& r = it;
    a.clear();
    if (cond) {
        r = b.begin();
    } else {
        r = c.begin();
    }
    return *it + *r;
}

int ok_alias_ptr_reassigned_after_invalidation_then_rebind(std::vector<int>& a,
                                                           std::vector<int>& b) {
    auto it = a.begin();
    std::vector<int>::iterator* pit = nullptr;
    a.clear();
    pit = &it;
    *pit = b.begin();
    return *it;
}

// --- (2) Transfer move states between both operands of swap & std::exchange ---

struct AdlMovable {
    int val = 0;
    AdlMovable() = default;
    explicit AdlMovable(int v) : val(v) {}
    ~AdlMovable() {}
    AdlMovable(AdlMovable&& o) noexcept : val(o.val) { o.val = 0; }
    AdlMovable& operator=(AdlMovable&& o) noexcept {
        val = o.val;
        o.val = 0;
        return *this;
    }
    friend void swap(AdlMovable& a, AdlMovable& b) noexcept {
        int tmp = a.val;
        a.val = b.val;
        b.val = tmp;
    }
};

int bad_swap_member_unique_ptr_transfers_moved() {
    auto p = std::make_unique<int>(1);
    auto saved = std::move(p);
    auto q = std::make_unique<int>(2);
    p.swap(q);
    (void)saved;
    return *q; // expected-warning {{use of object after std::move}}
}

int bad_swap_member_reversed_unique_ptr_transfers_moved() {
    auto p = std::make_unique<int>(1);
    auto saved = std::move(p);
    auto q = std::make_unique<int>(2);
    q.swap(p);
    (void)saved;
    return *q; // expected-warning {{use of object after std::move}}
}

int bad_swap_member_via_ref_and_ptr() {
    auto p = std::make_unique<int>(1);
    auto saved = std::move(p);
    auto q = std::make_unique<int>(2);
    auto& rp = p;
    auto* pq = &q;
    rp.swap(*pq);
    (void)saved;
    return *q; // expected-warning {{use of object after std::move}}
}

int bad_swap_member_via_arrow_ptr() {
    auto p = std::make_unique<int>(1);
    auto saved = std::move(p);
    auto q = std::make_unique<int>(2);
    auto* pp = &p;
    pp->swap(q);
    (void)saved;
    return *q; // expected-warning {{use of object after std::move}}
}

int bad_swap_std_swap_transfers_moved() {
    auto p = std::make_unique<int>(1);
    auto saved = std::move(p);
    auto q = std::make_unique<int>(2);
    std::swap(p, q);
    (void)saved;
    return *q; // expected-warning {{use of object after std::move}}
}

int bad_swap_std_swap_reversed_transfers_moved() {
    auto p = std::make_unique<int>(1);
    auto saved = std::move(p);
    auto q = std::make_unique<int>(2);
    std::swap(q, p);
    (void)saved;
    return *q; // expected-warning {{use of object after std::move}}
}

void bad_swap_adl_swap_transfers_moved() {
    AdlMovable a(1);
    AdlMovable saved(std::move(a));
    AdlMovable b(2);
    swap(a, b);
    (void)saved;
    use_int(b.val); // expected-warning {{use of object after std::move}}
}

int bad_swap_self_swap_keeps_moved() {
    auto p = std::make_unique<int>(1);
    auto saved = std::move(p);
    p.swap(p);
    std::swap(p, p);
    auto& rp = p;
    rp.swap(p);
    (void)saved;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_swap_both_moved_stays_moved() {
    auto p = std::make_unique<int>(1);
    auto q = std::make_unique<int>(2);
    auto s1 = std::move(p);
    auto s2 = std::move(q);
    p.swap(q);
    (void)s1;
    (void)s2;
    int x = *p; // expected-warning {{use of object after std::move}}
    int y = *q; // expected-warning {{use of object after std::move}}
    return x + y;
}

int bad_swap_may_alias_source_transfers_and_keeps_moved(bool cond) {
    auto p = std::make_unique<int>(1);
    auto q = std::make_unique<int>(2);
    auto m = std::make_unique<int>(3);
    auto& r = cond ? p : q;
    auto saved = std::move(p);
    m.swap(r);
    (void)saved;
    int x = *m; // expected-warning {{use of object after std::move}}
    int y = *p; // expected-warning {{use of object after std::move}}
    return x + y;
}

int bad_swap_may_alias_target_receives_moved(bool cond) {
    auto p = std::make_unique<int>(1);
    auto q = std::make_unique<int>(2);
    auto m = std::make_unique<int>(3);
    auto& r = cond ? p : q;
    auto saved = std::move(m);
    m.swap(r);
    (void)saved;
    int x = *p; // expected-warning {{use of object after std::move}}
    int y = *q; // expected-warning {{use of object after std::move}}
    return x + y;
}

int bad_swap_may_alias_with_param_partial_restore(std::unique_ptr<int>& param,
                                                  std::unique_ptr<int>& other,
                                                  bool cond) {
    auto p = std::make_unique<int>(1);
    auto& r = cond ? p : param;
    auto saved = std::move(p);
    r.swap(other);
    (void)saved;
    return *p; // expected-warning {{use of object after std::move}}
}

void bad_swap_smart_ptr_arrow_still_warns(std::string* raw, std::string& other) {
    std::unique_ptr<std::string> up(raw);
    auto saved = std::move(up);
    (void)saved;
    up->swap(other); // expected-warning {{use of object after std::move}}
}

int bad_exchange_with_moved_val() {
    auto p = std::make_unique<int>(1);
    auto q = std::make_unique<int>(2);
    auto saved = std::move(q);
    (void)saved;
    auto old = std::exchange(p, std::move(q)); // expected-warning {{use of object after std::move}}
    (void)old;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_exchange_on_moved_target() {
    auto p = std::make_unique<int>(1);
    auto saved = std::move(p);
    (void)saved;
    auto old = std::exchange(p, std::make_unique<int>(2)); // expected-warning {{use of object after std::move}}
    return *old;
}

int ok_swap_member_unique_ptr_use_restored() {
    auto p = std::make_unique<int>(1);
    auto saved = std::move(p);
    auto q = std::make_unique<int>(2);
    p.swap(q);
    (void)saved;
    return *p;
}

int ok_swap_member_reversed_use_restored() {
    auto p = std::make_unique<int>(1);
    auto saved = std::move(p);
    auto q = std::make_unique<int>(2);
    q.swap(p);
    (void)saved;
    return *p;
}

int ok_swap_std_swap_use_restored() {
    auto p = std::make_unique<int>(1);
    auto saved = std::move(p);
    auto q = std::make_unique<int>(2);
    std::swap(p, q);
    int x = *p;
    auto q2 = std::make_unique<int>(3);
    std::swap(q2, q);
    (void)saved;
    return x + *q;
}

void ok_swap_adl_swap_use_restored() {
    AdlMovable a(1);
    AdlMovable saved(std::move(a));
    AdlMovable b(2);
    swap(a, b);
    (void)saved;
    use_int(a.val);
}

int ok_swap_with_untracked_param_restores(std::unique_ptr<int>& param) {
    auto p = std::make_unique<int>(1);
    auto s1 = std::move(p);
    p.swap(param);
    int x = *p;

    auto s2 = std::move(p);
    param.swap(p);
    int y = *p;

    auto s3 = std::move(p);
    std::swap(p, param);
    int z = *p;

    auto s4 = std::move(p);
    std::swap(param, p);
    int w = *p;

    (void)s1;
    (void)s2;
    (void)s3;
    (void)s4;
    return x + y + z + w;
}

int ok_swap_via_ref_and_ptr_use_restored() {
    auto p = std::make_unique<int>(1);
    auto saved = std::move(p);
    auto q = std::make_unique<int>(2);
    auto& rp = p;
    auto* pp = &p;
    rp.swap(q);
    int x = *p;
    auto s2 = std::move(p);
    auto q2 = std::make_unique<int>(3);
    pp->swap(q2);
    (void)saved;
    (void)s2;
    return x + *p;
}

int ok_swap_both_valid_both_usable() {
    auto p = std::make_unique<int>(1);
    auto q = std::make_unique<int>(2);
    p.swap(q);
    std::swap(p, q);
    return *p + *q;
}

int ok_swap_may_alias_both_valid_restores_moved(bool cond) {
    auto p = std::make_unique<int>(1);
    auto q = std::make_unique<int>(2);
    auto m = std::make_unique<int>(3);
    auto saved = std::move(m);
    auto& r = cond ? p : q;
    m.swap(r);
    (void)saved;
    return *m;
}

int ok_swap_then_re_reset_other() {
    auto p = std::make_unique<int>(1);
    auto saved = std::move(p);
    auto q = std::make_unique<int>(2);
    p.swap(q);
    q = std::make_unique<int>(3);
    (void)saved;
    return *p + *q;
}

int ok_exchange_valid_with_new_val() {
    auto p = std::make_unique<int>(1);
    auto old = std::exchange(p, std::make_unique<int>(2));
    return *p + *old;
}

int ok_exchange_valid_with_moved_from_valid() {
    auto p = std::make_unique<int>(1);
    auto q = std::make_unique<int>(2);
    auto old = std::exchange(p, std::move(q));
    return *p + *old;
}

int bad_swap_loop_alternating_moved(int n) {
    auto p = std::make_unique<int>(1);
    auto saved = std::move(p);
    auto q = std::make_unique<int>(2);
    for (int i = 0; i < n; ++i) {
        p.swap(q);
    }
    (void)saved;
    int x = *p; // expected-warning {{use of object after std::move}}
    int y = *q; // expected-warning {{use of object after std::move}}
    return x + y;
}

int ok_swap_double_swap_restores_q_moves_p() {
    auto p = std::make_unique<int>(1);
    auto saved = std::move(p);
    auto q = std::make_unique<int>(2);
    p.swap(q);
    p.swap(q);
    (void)saved;
    return *q;
}

int bad_swap_local_containers_transfers_move_and_invalidates_iter() {
    std::vector<int> a;
    std::vector<int> b;
    auto it = b.begin();
    auto saved = std::move(a);
    std::swap(a, b);
    (void)saved;
    int x = static_cast<int>(a.size());
    int y = static_cast<int>(b.size()); // expected-warning {{use of object after std::move}}
    int z = *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return x + y + z;
}

// ============================================================================
// Round-9 regressions:
//   (1) Resolve container storage reached through overloaded subscripts / element accessors
//   (2) Invalidate unordered-container iterators on subscript insertion
// ============================================================================

// --- (1) Nested container storage through subscripts / at / front / back ---

struct VecItemHolder {
    std::vector<int> items;
};

int bad_nested_vec_subscript_clear(std::vector<std::vector<int>>& v) {
    auto it = v[0].begin();
    v[0].clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_vec_subscript_push_back(std::vector<std::vector<int>>& v) {
    auto it = v[0].begin();
    v[0].push_back(42);
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_vec_outer_clear_invalidates_inner_iter(std::vector<std::vector<int>>& v) {
    auto it = v[0].begin();
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_vec_outer_push_back_invalidates_inner_iter(std::vector<std::vector<int>>& v) {
    auto it = v[0].begin();
    v.push_back(std::vector<int>{});
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_vec_dynamic_index_clear(std::vector<std::vector<int>>& v, std::size_t i) {
    auto it1 = v[i].begin();
    auto it2 = v[0].begin();
    v[i].clear();
    int a = *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    int b = *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return a + b;
}

int bad_nested_vec_dynamic_iter_const_clear(std::vector<std::vector<int>>& v, std::size_t i) {
    auto it = v[i].begin();
    v[0].clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_vec_at_front_back_clear(std::vector<std::vector<int>>& v) {
    auto it_at = v.at(0).begin();
    v.at(0).clear();
    int a = *it_at; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it_front = v.front().begin();
    v.front().clear();
    int b = *it_front; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it_sub = v[0].begin();
    v.front().clear();
    int c = *it_sub; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it_back = v.back().begin();
    v.back().clear();
    int d = *it_back; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it_sub2 = v[0].begin();
    v.back().clear();
    int e = *it_sub2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return a + b + c + d + e;
}

int bad_nested_vec_chained_3d_subscript(std::vector<std::vector<std::vector<int>>>& v) {
    auto it1 = v[0][1].begin();
    v[0][1].clear();
    int a = *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = v[0][1].begin();
    v[0].clear();
    int b = *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it3 = v[0][1].begin();
    v.clear();
    int c = *it3; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return a + b + c;
}

int bad_nested_vec_subscript_member_items(std::vector<VecItemHolder>& v,
                                          const VecItemHolder& other) {
    auto it1 = v[0].items.begin();
    v[0].items.clear();
    int a = *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = v[0].items.begin();
    v[0] = other;
    int b = *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it3 = v[0].items.begin();
    v.push_back(other);
    int c = *it3; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return a + b + c;
}

int bad_nested_vec_deref_ptr_subscript(std::vector<std::vector<int>>* vp) {
    auto it1 = (*vp)[0].begin();
    (*vp)[0].clear();
    int a = *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = (*vp)[0].begin();
    vp->clear();
    int b = *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return a + b;
}

int bad_nested_vec_elem_ref_row_clear(std::vector<std::vector<int>>& v) {
    auto& row = v[0];
    auto it1 = row.begin();
    auto it2 = v[0].begin();
    row.clear();
    int a = *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    int b = *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    v.push_back(std::vector<int>{});
    int c = static_cast<int>(row.size()); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return a + b + c;
}

int bad_nested_vec_elem_ptr_clear(std::vector<std::vector<int>>& v) {
    auto* p = &v[0];
    auto it1 = p->begin();
    auto it2 = v[0].begin();
    p->clear();
    int a = *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    int b = *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    v.push_back(std::vector<int>{});
    int c = static_cast<int>(p->size()); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return a + b + c;
}

int bad_nested_vec_inner_elem_ref(std::vector<std::vector<int>>& v) {
    int& x = v[0][1];
    v[0].clear();
    return x; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_nested_vec_span_and_string_view(std::vector<std::vector<int>>& v,
                                         std::vector<std::string>& vs) {
    std::span<int> sp(v[0]);
    v[0].clear();
    use_int(sp[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::string_view sv1 = vs[0];
    vs[0].clear();
    use_sv(sv1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::string_view sv2 = vs[0];
    vs.push_back(std::string("x"));
    use_sv(sv2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_nested_vec_range_for_inner_mutate(std::vector<std::vector<int>>& v) {
    for (auto& x : v[0]) { // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
        v[0].push_back(x);
    }
}

int bad_nested_vec_iter_arrow_clear(std::vector<std::vector<int>>& v) {
    auto it = v.begin();
    auto inner = it->begin();
    it->clear();
    return *inner; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_vec_assign_and_move_inner(std::vector<std::vector<int>>& v,
                                         const std::vector<int>& other) {
    auto it1 = v[0].begin();
    v[0] = other;
    int a = *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = v[0].begin();
    auto moved = std::move(v[0]);
    moved.clear();
    int b = *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return a + b;
}

int bad_nested_vec_std_begin_clear(std::vector<std::vector<int>>& v) {
    auto it = std::begin(v[0]);
    v[0].clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_map_of_vec_clear(std::unordered_map<int, std::vector<int>>& m) {
    auto it1 = m[0].begin();
    m[0].clear();
    int a = *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = m[0].begin();
    m.clear();
    int b = *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return a + b;
}

int bad_c_array_of_vec_clear() {
    std::vector<int> arr[2];
    auto it = arr[0].begin();
    arr[0].clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_vec_of_raw_ptrs_pointee_clear(std::vector<std::vector<int>*>& v) {
    auto it = v[0]->begin();
    v[0]->clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_nested_vec_data_ptr_clear(std::vector<std::vector<int>>& v) {
    auto* p = v.data();
    auto it1 = p->begin();
    v[0].clear();
    int a = *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = p->begin();
    v.clear();
    int b = *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return a + b;
}

int bad_nested_span_of_vec_clear(std::vector<std::vector<int>>& v) {
    std::span<std::vector<int>> sp(v);
    auto it = sp[0].begin();
    v[0].clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_nested_vec_distinct_const_indices(std::vector<std::vector<int>>& v) {
    auto it = v[0].begin();
    v[1].clear();
    v.at(2).push_back(5);
    return *it;
}

int ok_nested_vec_distinct_front_and_at(std::vector<std::vector<int>>& v) {
    auto it = v.front().begin();
    v.at(1).clear();
    return *it;
}

int ok_nested_vec_distinct_3d(std::vector<std::vector<std::vector<int>>>& v) {
    auto it = v[0][1].begin();
    v[0][2].clear();
    v[1][1].clear();
    return *it;
}

int ok_nested_vec_distinct_member_items(std::vector<VecItemHolder>& v,
                                        const VecItemHolder& other) {
    auto it = v[0].items.begin();
    v[1].items.clear();
    v[1] = other;
    return *it;
}

int ok_nested_vec_row_ref_and_ptr_survive_inner_clear(std::vector<std::vector<int>>& v) {
    auto& row = v[0];
    row.clear();
    int a = static_cast<int>(row.size());

    auto* p = &v[1];
    p->clear();
    int b = static_cast<int>(p->size());
    return a + b;
}

void ok_nested_vec_range_for_clear_each_row(std::vector<std::vector<int>>& v) {
    for (auto& row : v) {
        row.clear();
    }
}

void ok_nested_vec_range_for_mutate_other_row(std::vector<std::vector<int>>& v) {
    for (auto& x : v[0]) {
        v[1].push_back(x);
    }
}

int ok_nested_vec_of_raw_ptrs_outer_clear_keeps_pointee_iter(std::vector<std::vector<int>*>& v) {
    auto it = v[0]->begin();
    v.clear();
    return *it;
}

int ok_nested_vec_rebind_after_clear(std::vector<std::vector<int>>& v) {
    auto it = v[0].begin();
    v[0].clear();
    it = v[0].begin();
    return *it;
}

int ok_c_array_of_vec_distinct_indices() {
    std::vector<int> arr[2];
    auto it = arr[0].begin();
    arr[1].clear();
    return *it;
}

int ok_nested_map_of_vec_distinct_key_and_read(std::unordered_map<int, std::vector<int>>& m) {
    auto it = m[0].begin();
    m[1].push_back(7);
    int n = static_cast<int>(m[0].size());
    return n + *it;
}

// --- (2) Unordered-container subscript insertion iterator invalidation ---

void bad_unordered_map_subscript_assign_invalidates_begin(std::unordered_map<int, int>& m) {
    auto it = m.begin();
    m[2] = 42;
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_unordered_map_subscript_read_invalidates_begin(std::unordered_map<int, int>& m) {
    auto it = m.begin();
    int x = m[2];
    use_int(x);
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_unordered_map_subscript_invalidates_find_iter(std::unordered_map<int, int>& m) {
    auto it = m.find(1);
    m[2] = 42;
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_unordered_map_explicit_op_subscript_invalidates(std::unordered_map<int, int>& m) {
    auto it = m.begin();
    m.operator[](2) = 42;
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_unordered_map_range_for_subscript_invalidates(std::unordered_map<int, int>& m) {
    for (auto& val : m) { // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
        m[2] = val;
    }
}

void bad_unordered_map_subscript_via_ptr_and_ref(std::unordered_map<int, int>& m) {
    auto* pm = &m;
    auto& rm = m;
    auto it1 = m.begin();
    (*pm)[2] = 1;
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = m.begin();
    rm[3] = 2;
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_unordered_map_nested_in_vec_subscript(std::vector<std::unordered_map<int, int>>& vm) {
    auto it = vm[0].begin();
    vm[0][1] = 2;
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_flat_map_subscript_invalidates_iter_and_ref(std::flat_map<int, int>& fm) {
    auto it = fm.begin();
    int& r = fm[1];
    fm[2] = 3;
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_unordered_map_subscript_assign_from_iter_then_reuse(std::unordered_map<int, int>& m) {
    auto it = m.begin();
    m[2] = *it;
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void ok_unordered_map_subscript_preserves_elem_ref_and_ptr(std::unordered_map<int, int>& m) {
    int& r = m[1];
    int* p = &m[1];
    m[2] = 3;
    use_int(r);
    use_int(*p);
}

void ok_unordered_map_subscript_assign_from_iter_no_later_use(std::unordered_map<int, int>& m) {
    auto it = m.begin();
    m[2] = *it;
}

void ok_unordered_map_subscript_rebind_iter_after(std::unordered_map<int, int>& m) {
    auto it = m.begin();
    m[2] = 3;
    it = m.begin();
    use_int(*it);
}

void ok_unordered_map_subscript_different_map(std::unordered_map<int, int>& m1,
                                              std::unordered_map<int, int>& m2) {
    auto it = m1.begin();
    m2[2] = 3;
    use_int(*it);
}

void ok_unordered_map_at_does_not_invalidate_iter(std::unordered_map<int, int>& m) {
    auto it = m.begin();
    m.at(1) = 42;
    int x = m.at(2);
    use_int(x + *it);
}

void ok_unordered_map_nested_in_vec_different_index(std::vector<std::unordered_map<int, int>>& vm) {
    auto it = vm[0].begin();
    vm[1][1] = 2;
    use_int(*it);
}

void ok_ordered_map_subscript_does_not_invalidate_iter(std::map<int, int>& om) {
    auto it = om.begin();
    om[2] = 3;
    use_int(*it);
}

void ok_vector_subscript_does_not_invalidate_iter(std::vector<int>& v) {
    auto it = v.begin();
    v[0] = 3;
    int x = v[0];
    use_int(x + *it);
}

void ok_string_subscript_does_not_invalidate_iter_or_view(std::string& s) {
    auto it = s.begin();
    std::string_view sv = s;
    s[0] = 'H';
    use_sv(sv);
    use_int(*it);
}

// ============================================================================
// Round 10 regressions (PRRT_kwDOWaTJHM7KJqOC):
//   Complete C++17/20/23 container invalidation method classification across
//   unordered node-based, ordered node-based, flat associative, and sequence
//   containers.
// ============================================================================

namespace custom_assoc {

template <typename K, typename V>
class [[clang::annotate("safecpp.allow_view_field")]] node_hash_map {
    V* val_ = nullptr;

public:
    using iterator = std::TestIterator<V>;
    iterator begin() { return iterator{val_}; }
    iterator end() { return iterator{val_}; }
    V& operator[](const K&) { return *val_; }
    template <typename... Args>
    std::pair<iterator, bool> try_emplace(const K&, Args&&...) {
        return {iterator{val_}, true};
    }
    template <typename M>
    std::pair<iterator, bool> insert_or_assign(const K&, M&&) {
        return {iterator{val_}, true};
    }
    void reserve(std::size_t) {}
    void rehash(std::size_t) {}
    void clear() {}
};

template <typename K, typename V>
class [[clang::annotate("safecpp.allow_view_field")]] flat_hash_map {
    V* val_ = nullptr;

public:
    using iterator = std::TestIterator<V>;
    iterator begin() { return iterator{val_}; }
    iterator end() { return iterator{val_}; }
    V& operator[](const K&) { return *val_; }
    template <typename... Args>
    std::pair<iterator, bool> try_emplace(const K&, Args&&...) {
        return {iterator{val_}, true};
    }
    template <typename M>
    std::pair<iterator, bool> insert_or_assign(const K&, M&&) {
        return {iterator{val_}, true};
    }
    void reserve(std::size_t) {}
    void rehash(std::size_t) {}
    void merge(flat_hash_map&) {}
    void clear() {}
};

}  // namespace custom_assoc

void bad_unordered_map_try_emplace_invalidates_iter(std::unordered_map<int, int>& m) {
    auto it = m.begin();
    m.try_emplace(2, 42);
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_unordered_map_insert_or_assign_invalidates_iter(std::unordered_map<int, int>& m) {
    auto it = m.begin();
    m.insert_or_assign(2, 42);
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_unordered_map_emplace_hint_invalidates_iter(std::unordered_map<int, int>& m) {
    auto it = m.begin();
    (void)m.emplace_hint(m.end(), 2, 42);
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_unordered_map_insert_range_invalidates_iter(std::unordered_map<int, int>& m,
                                                     const std::vector<std::pair<int, int>>& rg) {
    auto it = m.begin();
    m.insert_range(rg);
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_unordered_map_insert_emplace_reserve_rehash_invalidate_iter(
    std::unordered_map<int, int>& m) {
    auto it1 = m.begin();
    m.insert(std::pair<int, int>{2, 42});
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = m.begin();
    m.emplace(3, 43);
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it3 = m.begin();
    m.reserve(64);
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it4 = m.begin();
    m.rehash(128);
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_unordered_map_merge_invalidates_receiver_and_source_iter(
    std::unordered_map<int, int>& dst, std::unordered_map<int, int>& src) {
    auto it_dst = dst.begin();
    auto it_src = src.begin();
    dst.merge(src);
    use_int(*it_dst); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_src); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_unordered_map_extract_invalidates_iter_and_ref(std::unordered_map<int, int>& m) {
    auto it = m.begin();
    int& r = m[1];
    (void)m.extract(1);
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_unordered_map_returned_iter_from_try_emplace_and_hint(std::unordered_map<int, int>& m) {
    auto it1 = m.try_emplace(1, 10).first;
    m.try_emplace(2, 20);
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = m.try_emplace(m.begin(), 3, 30);
    m.insert_or_assign(4, 40);
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it3 = m.insert_or_assign(m.begin(), 5, 50);
    m.rehash(64);
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it4 = m.emplace_hint(m.begin(), 6, 60);
    m.reserve(128);
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_unordered_set_inserting_methods_invalidate_iter(std::unordered_set<int>& s,
                                                         std::unordered_set<int>& other,
                                                         const std::vector<int>& rg) {
    auto it1 = s.begin();
    s.insert(1);
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = s.begin();
    s.insert_range(rg);
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it3 = s.begin();
    (void)s.emplace_hint(s.end(), 2);
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it4 = s.begin();
    s.reserve(32);
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it5 = s.begin();
    s.merge(other);
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_node_hash_map_try_emplace_invalidates_iter(
    custom_assoc::node_hash_map<int, int>& m) {
    auto it1 = m.begin();
    m.try_emplace(1, 2);
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = m.begin();
    m.insert_or_assign(2, 3);
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_flat_map_inserting_methods_invalidate_iter_and_ref(
    std::flat_map<int, int>& fm, const std::vector<std::pair<int, int>>& rg,
    std::vector<int>& keys, std::vector<int>& vals) {
    auto it1 = fm.begin();
    int& r1 = fm[1];
    fm.try_emplace(2, 42);
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = fm.begin();
    int& r2 = fm[1];
    fm.insert_or_assign(3, 43);
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it3 = fm.begin();
    int& r3 = fm[1];
    (void)fm.emplace_hint(fm.end(), 4, 44);
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it4 = fm.begin();
    int& r4 = fm[1];
    fm.insert_range(rg);
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it5 = fm.begin();
    int& r5 = fm[1];
    fm.replace(std::move(keys), std::move(vals));
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it6 = fm.begin();
    int& r6 = fm[1];
    (void)fm.extract();
    use_int(*it6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_flat_hash_map_inserting_methods_invalidate_iter_and_ref(
    custom_assoc::flat_hash_map<int, int>& m, custom_assoc::flat_hash_map<int, int>& other) {
    auto it1 = m.begin();
    int& r1 = m[1];
    m.try_emplace(2, 42);
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = m.begin();
    int& r2 = m[1];
    m.insert_or_assign(3, 43);
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it_src = other.begin();
    int& r_src = other[1];
    m.merge(other);
    use_int(*it_src); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r_src); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_ordered_map_destructive_methods_invalidate(std::map<int, int>& om,
                                                    std::map<int, int>& other) {
    auto it1 = om.begin();
    int& r1 = om[1];
    om.clear();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = om.begin();
    om.erase(1);
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it3 = om.begin();
    (void)om.extract(1);
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it4 = om.begin();
    om = other;
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it_src = other.begin();
    om.merge(other);
    use_int(*it_src); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_sequence_cpp23_mutators_invalidate(std::vector<int>& v, std::deque<int>& d,
                                            std::string& s, const std::vector<int>& rg) {
    auto it1 = v.begin();
    v.append_range(rg);
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = v.begin();
    (void)v.insert_range(v.end(), rg);
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it3 = v.begin();
    v.assign_range(rg);
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it4 = d.begin();
    d.prepend_range(rg);
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::string_view sv1 = s;
    s.replace(0, 1, "abc");
    use_sv(sv1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::string_view sv2 = s;
    s.replace_with_range(s.begin(), s.end(), rg);
    use_sv(sv2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::string_view sv3 = s;
    s.resize_and_overwrite(10, [](char*, std::size_t n) { return n; });
    use_sv(sv3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_std_erase_and_erase_if_invalidate(std::vector<int>& v,
                                           std::unordered_map<int, int>& m) {
    auto it1 = v.begin();
    std::erase(v, 42);
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = m.begin();
    std::erase_if(m, [](const int&) { return true; });
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void ok_unordered_map_inserting_methods_preserve_elem_ref_and_ptr(
    std::unordered_map<int, int>& m, std::unordered_map<int, int>& other,
    const std::vector<std::pair<int, int>>& rg) {
    int& r = m[1];
    int* p = &m[1];
    int& r_other = other[1];
    m.try_emplace(2, 42);
    m.insert_or_assign(3, 43);
    (void)m.emplace_hint(m.end(), 4, 44);
    m.insert_range(rg);
    m.insert(std::pair<int, int>{5, 45});
    m.emplace(6, 46);
    m.rehash(64);
    m.reserve(128);
    m.merge(other);
    use_int(r);
    use_int(*p);
    use_int(r_other);
}

void ok_unordered_map_try_emplace_pair_bool_not_invalidated(std::unordered_map<int, int>& m) {
    auto res1 = m.try_emplace(1, 10);
    auto res2 = m.insert_or_assign(2, 20);
    m.try_emplace(3, 30);
    m.rehash(64);
    use_int(res1.second ? 1 : 0);
    use_int(res2.second ? 1 : 0);
}

void ok_unordered_map_rebind_iter_from_inserting_methods(std::unordered_map<int, int>& m) {
    auto it = m.begin();
    it = m.emplace_hint(it, 2, 42);
    use_int(*it);
    it = m.try_emplace(it, 3, 43);
    use_int(*it);
    it = m.insert_or_assign(it, 4, 44);
    use_int(*it);
}

void ok_unordered_map_nested_vec_iter_survives_try_emplace(
    std::unordered_map<int, std::vector<int>>& m) {
    auto inner_it = m[0].begin();
    m.try_emplace(1, std::vector<int>{});
    m.insert_or_assign(2, std::vector<int>{});
    m.rehash(64);
    m.reserve(128);
    use_int(*inner_it);
}

void ok_node_hash_map_try_emplace_preserves_elem_ref_and_ptr(
    custom_assoc::node_hash_map<int, int>& m) {
    int& r = m[1];
    int* p = &m[1];
    m.try_emplace(2, 42);
    m.insert_or_assign(3, 43);
    m.reserve(64);
    m.rehash(128);
    use_int(r);
    use_int(*p);
}

void ok_ordered_map_inserting_methods_preserve_iter_and_ref(
    std::map<int, int>& om, std::map<int, int>& other,
    const std::vector<std::pair<int, int>>& rg) {
    auto it = om.begin();
    int& r = om[1];
    int* p = &om[1];
    om.insert(std::pair<int, int>{2, 42});
    om.insert_range(rg);
    om.emplace(3, 43);
    (void)om.emplace_hint(om.end(), 4, 44);
    om.try_emplace(5, 45);
    om.insert_or_assign(6, 46);
    om[7] = 47;
    om.merge(other);
    use_int(*it);
    use_int(r);
    use_int(*p);
}

void ok_uam_assign_range_restores_moved_vector(const std::vector<int>& rg) {
    std::vector<int> v;
    auto moved = std::move(v);
    (void)moved;
    v.assign_range(rg);
    use_int(static_cast<int>(v.size()));
}

// ============================================================================
// Round 11: std::list / std::forward_list node-erasing & transfer methods,
//           and C++17 structured bindings alias origin tracking.
// ============================================================================

namespace custom_list {

template <typename T>
class [[clang::annotate("safecpp.allow_view_field")]] MyList {
    T* buf_ = nullptr;

public:
    using iterator = std::TestIterator<T>;
    iterator begin() { return iterator{buf_}; }
    iterator end() { return iterator{buf_}; }
    T& front() { return *buf_; }
    void remove(const T&) {}
    template <typename Pred>
    void remove_if(Pred) {}
    void unique() {}
    iterator erase_after(iterator pos) { return pos; }
};

template <typename K, typename V>
class [[clang::annotate("safecpp.allow_view_field")]] TupleProtocolMap {
    std::tuple_pair<K, V>* entry_ = nullptr;

public:
    using value_type = std::tuple_pair<K, V>;
    using iterator = std::TestIterator<value_type>;

    iterator begin() { return iterator{entry_}; }
    iterator end() { return iterator{entry_}; }
    template <typename... Args>
    std::tuple_pair<iterator, bool> try_emplace(const K&, Args&&...) {
        return {iterator{entry_}, true};
    }
    std::tuple_pair<iterator, iterator> equal_range(const K&) {
        return {iterator{entry_}, iterator{entry_}};
    }
    void clear() {}
};

template <typename K, typename V>
class [[clang::annotate("safecpp.allow_view_field")]] unordered_node_map {
    std::pair<const K, V>* entry_ = nullptr;

public:
    using value_type = std::pair<const K, V>;
    using iterator = std::TestIterator<value_type>;

    iterator begin() { return iterator{entry_}; }
    iterator end() { return iterator{entry_}; }
    std::pair<iterator, bool> insert(const std::pair<K, V>&) { return {iterator{entry_}, true}; }
    template <typename... Args>
    std::pair<iterator, bool> emplace(Args&&...) {
        return {iterator{entry_}, true};
    }
    template <typename... Args>
    std::pair<iterator, bool> try_emplace(const K&, Args&&...) {
        return {iterator{entry_}, true};
    }
    template <typename M>
    std::pair<iterator, bool> insert_or_assign(const K&, M&&) {
        return {iterator{entry_}, true};
    }
    std::pair<iterator, iterator> equal_range(const K&) {
        return {iterator{entry_}, iterator{entry_}};
    }
    iterator erase(iterator pos) { return pos; }
    void reserve(std::size_t) {}
    void rehash(std::size_t) {}
    void clear() {}
};

}  // namespace custom_list

void bad_list_remove_remove_if_unique_invalidate(std::list<int>& l) {
    auto it1 = l.begin();
    int& r1 = l.front();
    int* p1 = &l.front();
    l.remove(1);
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*p1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = l.begin();
    int& r2 = l.front();
    l.remove_if([](int x) { return x > 0; });
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it3 = l.begin();
    int& r3 = l.front();
    l.unique();
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it4 = l.begin();
    l.unique([](int a, int b) { return a == b; });
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_list_destructive_methods_invalidate(std::list<int>& l, std::list<int>& other,
                                             const std::vector<int>& rg) {
    auto it1 = l.begin();
    l.erase(l.begin());
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = l.begin();
    l.pop_front();
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it3 = l.begin();
    l.pop_back();
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it4 = l.begin();
    l.clear();
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it5 = l.begin();
    l.resize(1);
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it6 = l.begin();
    l.assign(2, 0);
    use_int(*it6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it7 = l.begin();
    l.assign_range(rg);
    use_int(*it7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it8 = l.begin();
    l = other;
    use_int(*it8); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it9 = l.begin();
    auto it_other = other.begin();
    l.swap(other);
    use_int(*it9); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_other); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_list_splice_and_merge_invalidate_source(std::list<int>& dst, std::list<int>& src) {
    auto it_src1 = src.begin();
    dst.splice(dst.end(), src);
    use_int(*it_src1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it_src2 = src.begin();
    dst.splice(dst.end(), src, src.begin());
    use_int(*it_src2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it_src3 = src.begin();
    dst.merge(src);
    use_int(*it_src3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it_src4 = src.begin();
    dst.merge(src, [](int a, int b) { return a < b; });
    use_int(*it_src4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it_src5 = src.begin();
    int& r_src5 = src.front();
    dst.splice(dst.end(), std::move(src));
    use_int(*it_src5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r_src5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_forward_list_destructive_and_splice_after_invalidate(std::forward_list<int>& fl,
                                                              std::forward_list<int>& src,
                                                              const std::vector<int>& rg) {
    auto it1 = fl.begin();
    int& r1 = fl.front();
    fl.remove(1);
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = fl.begin();
    fl.remove_if([](int x) { return x < 0; });
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it3 = fl.begin();
    fl.unique();
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it4 = fl.begin();
    int& r4 = fl.front();
    (void)fl.erase_after(fl.before_begin());
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it5 = fl.begin();
    fl.pop_front();
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it6 = fl.begin();
    fl.resize(1);
    use_int(*it6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it7 = fl.begin();
    fl.assign_range(rg);
    use_int(*it7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it_src1 = src.begin();
    fl.splice_after(fl.before_begin(), src);
    use_int(*it_src1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it_src2 = src.begin();
    fl.merge(src);
    use_int(*it_src2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_custom_list_remove_unique_erase_after_invalidate(custom_list::MyList<int>& ml) {
    auto it1 = ml.begin();
    ml.remove(1);
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it2 = ml.begin();
    ml.remove_if([](int x) { return x == 0; });
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it3 = ml.begin();
    ml.unique();
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it4 = ml.begin();
    (void)ml.erase_after(ml.begin());
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void ok_list_non_invalidating_mutators_and_self_splice(std::list<int>& l, std::list<int>& src,
                                                       const std::vector<int>& rg) {
    auto it = l.begin();
    int& r = l.front();
    int* p = &l.front();
    int& r_src = src.front();
    l.push_back(1);
    l.push_front(2);
    l.emplace_back(3);
    l.emplace_front(4);
    (void)l.insert(l.end(), 5);
    (void)l.insert_range(l.end(), rg);
    (void)l.emplace(l.end(), 6);
    l.prepend_range(rg);
    l.append_range(rg);
    l.reverse();
    l.sort();
    l.splice(l.begin(), l, it);
    l.merge(l);
    l.splice(l.end(), src);
    l.merge(src);
    use_int(*it);
    use_int(r);
    use_int(*p);
    use_int(r_src);
}

void ok_forward_list_non_invalidating_mutators_and_self_splice(std::forward_list<int>& fl,
                                                               std::forward_list<int>& src,
                                                               const std::vector<int>& rg) {
    auto it = fl.begin();
    int& r = fl.front();
    int* p = &fl.front();
    fl.push_front(1);
    fl.emplace_front(2);
    (void)fl.insert_after(fl.before_begin(), 3);
    (void)fl.insert_range_after(fl.before_begin(), rg);
    (void)fl.emplace_after(fl.before_begin(), 4);
    fl.prepend_range(rg);
    fl.reverse();
    fl.sort();
    fl.splice_after(fl.before_begin(), fl, it);
    fl.splice_after(fl.before_begin(), src);
    use_int(*it);
    use_int(r);
    use_int(*p);
}

int bad_structured_binding_try_emplace_clear(custom_list::unordered_node_map<int, int>& m) {
    auto [it, inserted] = m.try_emplace(1, 2);
    (void)inserted;
    m.clear();
    return it->second; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_structured_binding_try_emplace_rehash(custom_list::unordered_node_map<int, int>& m) {
    auto [it, inserted] = m.try_emplace(1, 2);
    (void)inserted;
    m.rehash(64);
    return it->second; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_structured_binding_insert_emplace_insert_or_assign(
    custom_list::unordered_node_map<int, int>& m) {
    auto [it1, ok1] = m.insert(std::pair<int, int>{1, 2});
    (void)ok1;
    m.try_emplace(2, 3);
    use_int(it1->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto [it2, ok2] = m.emplace(3, 4);
    (void)ok2;
    m.rehash(64);
    use_int(it2->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto [it3, ok3] = m.insert_or_assign(5, 6);
    (void)ok3;
    m.clear();
    use_int(it3->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    if (auto [it4, ok4] = m.try_emplace(7, 8); ok4) {
        m.clear();
        use_int(it4->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
}

void bad_structured_binding_equal_range(custom_list::unordered_node_map<int, int>& m) {
    auto [first, last] = m.equal_range(1);
    m.clear();
    use_int(first->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(last->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto [lo, hi] = m.equal_range(2);
    m.rehash(64);
    use_int(lo->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(hi->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_structured_binding_elem_ref_and_write(custom_list::unordered_node_map<int, int>& m,
                                              std::vector<std::pair<int, int>>& vec) {
    auto& [k1, v1] = *m.begin();
    m.clear();
    int a = k1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    int b = v1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    const auto& [k2, v2] = vec.front();
    vec.push_back(std::pair<int, int>{1, 2});
    int c = k2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    int d = v2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto& [k3, v3] = vec[0];
    auto* pv3 = &v3;
    vec.clear();
    v3 = 42; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*pv3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    (void)k3;
    return a + b + c + d;
}

void bad_structured_binding_range_for(custom_list::unordered_node_map<int, int>& m,
                                      std::vector<std::pair<int, int>>& vec) {
    for (auto& [k, v] : m) {
        (void)k;
        m.clear();
        use_int(v); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
        break;
    }

    for (auto& [k, v] : vec) {
        (void)k;
        vec.push_back(std::pair<int, int>{1, 2});
        use_int(v); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
        break;
    }
}

void bad_structured_binding_moved_pair_and_refs(std::unordered_map<int, int>& m) {
    auto p1 = m.try_emplace(1, 2);
    auto [it1, ok1] = std::move(p1);
    (void)ok1;
    m.clear();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p2 = m.try_emplace(3, 4);
    m.clear();
    auto [it2, ok2] = std::move(p2);
    (void)ok2;
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto [it3, ok3] = m.try_emplace(5, 6);
    (void)ok3;
    auto& rit3 = it3;
    auto* pit3 = &it3;
    m.rehash(64);
    use_int(*rit3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(**pit3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    const auto& [it4, ok4] = m.try_emplace(7, 8);
    (void)ok4;
    m.clear();
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto&& [it5, ok5] = m.try_emplace(9, 10);
    (void)ok5;
    m.clear();
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_structured_binding_tuple_protocol(custom_list::TupleProtocolMap<int, int>& tm,
                                           std::vector<std::tuple_pair<int, int>>& tv) {
    auto [it, ok] = tm.try_emplace(1, 2);
    (void)ok;
    tm.clear();
    use_int(it->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto [lo, hi] = tm.equal_range(1);
    tm.clear();
    use_int(lo->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(hi->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto& [k, v] = *tv.begin();
    (void)k;
    tv.clear();
    use_int(v); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    for (auto& [rk, rv] : tv) {
        (void)rk;
        tv.push_back(std::tuple_pair<int, int>{1, 2});
        use_int(rv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
        break;
    }
}

void bad_structured_binding_nested_container_ref(
    std::vector<std::pair<int, std::vector<int>>>& nested) {
    auto& [k1, inner1] = nested[0];
    (void)k1;
    auto it1 = inner1.begin();
    nested.clear();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto& [k2, inner2] = nested[0];
    (void)k2;
    auto it2 = inner2.begin();
    inner2.push_back(1);
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void ok_structured_binding_bool_inserted_not_invalidated(
    custom_list::unordered_node_map<int, int>& m, std::unordered_map<int, int>& um,
    custom_list::TupleProtocolMap<int, int>& tm) {
    auto [it1, inserted1] = m.try_emplace(1, 2);
    (void)it1;
    m.clear();
    use_int(inserted1 ? 1 : 0);

    const auto& [it2, inserted2] = m.insert_or_assign(2, 3);
    (void)it2;
    m.clear();
    use_int(inserted2 ? 1 : 0);

    auto&& [it3, inserted3] = m.insert(std::pair<int, int>{3, 4});
    (void)it3;
    m.clear();
    use_int(inserted3 ? 1 : 0);

    auto p = um.try_emplace(4, 5);
    um.clear();
    auto [it4, inserted4] = std::move(p);
    (void)it4;
    use_int(inserted4 ? 1 : 0);

    auto [it5, inserted5] = tm.try_emplace(5, 6);
    (void)it5;
    tm.clear();
    use_int(inserted5 ? 1 : 0);
}

void ok_structured_binding_by_value_scalar_copies(custom_list::unordered_node_map<int, int>& m,
                                                  std::vector<std::pair<int, int>>& vec,
                                                  std::vector<std::tuple_pair<int, int>>& tv) {
    auto [k1, v1] = *m.begin();
    m.clear();
    use_int(k1 + v1);

    auto [k2, v2] = vec.front();
    vec.clear();
    use_int(k2 + v2);

    for (auto [k3, v3] : vec) {
        vec.clear();
        use_int(k3 + v3);
        break;
    }

    auto [k4, v4] = *tv.begin();
    tv.clear();
    use_int(k4 + v4);
}

void ok_structured_binding_rebind_and_node_stability(
    custom_list::unordered_node_map<int, int>& m, std::map<int, int>& om,
    std::vector<std::pair<int, std::vector<int>>>& nested) {
    auto [it1, ok1] = m.try_emplace(1, 2);
    (void)ok1;
    m.clear();
    it1 = m.begin();
    use_int(it1->second);

    auto&& [it2, ok2] = m.try_emplace(2, 3);
    (void)ok2;
    m.clear();
    it2 = m.begin();
    use_int(it2->second);

    auto& [k, v] = *m.begin();
    m.try_emplace(3, 4);
    m.rehash(64);
    use_int(k + v);

    for (auto& [rk, rv] : m) {
        (void)rk;
        m.try_emplace(4, 5);
        use_int(rv);
        break;
    }

    auto [oit, ook] = om.try_emplace(1, 2);
    (void)ook;
    om.try_emplace(2, 3);
    use_int(*oit);

    auto& [nk, inner] = nested[0];
    (void)nk;
    inner.clear();
    use_int(static_cast<int>(inner.size()));
}

// ============================================================================
// Round 12: Node-transfer origin preservation (splice / splice_after / merge)
//           and SAFECPP_OUT_PARAM on member methods, operators, and constructors.
// ============================================================================

void bad_list_splice_and_merge_transfer_ref_and_ptr_to_dst(std::list<int>& dst,
                                                           std::list<int>& src,
                                                           std::list<int>& dst2) {
    int& r1 = src.front();
    int* p1 = &src.front();
    dst.splice(dst.end(), src);
    dst.clear();
    use_int(r1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*p1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& r2 = src.front();
    int* p2 = &src.front();
    dst.splice(dst.end(), src, src.begin());
    dst.clear();
    use_int(r2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*p2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& r3 = src.front();
    dst.splice(dst.end(), src, src.begin());
    src.clear();
    use_int(r3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& r4 = src.front();
    dst.splice(dst.end(), src, src.begin(), src.end());
    dst.clear();
    use_int(r4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& r5 = src.front();
    dst.splice(dst.end(), src, src.begin(), src.end());
    src.clear();
    use_int(r5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& r6 = src.front();
    int* p6 = &src.front();
    dst.merge(src);
    dst.clear();
    use_int(r6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*p6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& r7 = src.front();
    dst.merge(src, [](int a, int b) { return a < b; });
    dst.clear();
    use_int(r7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& r8 = src.front();
    dst.splice(dst.end(), src);
    dst2.splice(dst2.end(), dst);
    dst2.clear();
    use_int(r8); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_forward_list_splice_after_and_merge_transfer_ref_and_ptr(std::forward_list<int>& dst,
                                                                  std::forward_list<int>& src) {
    int& r1 = src.front();
    int* p1 = &src.front();
    dst.splice_after(dst.before_begin(), src);
    dst.clear();
    use_int(r1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*p1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& r2 = src.front();
    dst.splice_after(dst.before_begin(), src, src.before_begin());
    dst.clear();
    use_int(r2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& r3 = src.front();
    dst.splice_after(dst.before_begin(), src, src.before_begin(), src.end());
    src.clear();
    use_int(r3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& r4 = src.front();
    int* p4 = &src.front();
    dst.merge(src);
    dst.clear();
    use_int(r4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*p4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_list_splice_transfers_view_and_nested_container_aliases(
    std::list<std::string>& sdst, std::list<std::string>& ssrc,
    std::list<std::vector<int>>& vdst, std::list<std::vector<int>>& vsrc) {
    std::string_view sv = ssrc.front();
    sdst.splice(sdst.end(), ssrc);
    sdst.clear();
    use_sv(sv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto& inner = vsrc.front();
    auto it_before = inner.begin();
    auto* pinner = &vsrc.front();
    vdst.splice(vdst.end(), vsrc);
    auto it_after = inner.begin();
    auto it_ptr = pinner->begin();
    vdst.clear();
    use_int(*it_before); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_after); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_ptr); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(static_cast<int>(inner.size())); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_assoc_merge_transfers_ref_ptr_and_view_origins(
    std::map<int, int>& mdst, std::map<int, int>& msrc,
    std::unordered_map<int, int>& udst, std::unordered_map<int, int>& usrc,
    std::map<int, std::string>& smdst, std::map<int, std::string>& smsrc) {
    int& mr1 = msrc[1];
    int* mp1 = &msrc[1];
    mdst.merge(msrc);
    mdst.clear();
    use_int(mr1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*mp1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& mr2 = msrc[1];
    mdst.merge(msrc);
    msrc.clear();
    use_int(mr2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& ur1 = usrc[1];
    int* up1 = &usrc[1];
    udst.merge(usrc);
    udst.clear();
    use_int(ur1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*up1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& ur2 = usrc[1];
    udst.merge(usrc);
    usrc.clear();
    use_int(ur2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::string_view sv1 = smsrc[1];
    smdst.merge(smsrc);
    smdst.clear();
    use_sv(sv1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::string_view sv2 = smsrc[1];
    smdst.merge(smsrc);
    smdst[1].push_back('x');
    use_sv(sv2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void ok_node_transfer_whole_src_clear_and_non_destructive_dst(
    std::list<int>& ldst, std::list<int>& lsrc,
    std::forward_list<int>& fdst, std::forward_list<int>& fsrc,
    std::unordered_map<int, int>& udst, std::unordered_map<int, int>& usrc,
    std::map<int, std::string>& smdst, std::map<int, std::string>& smsrc) {
    int& lr1 = lsrc.front();
    int* lp1 = &lsrc.front();
    auto& sref = lsrc;
    ldst.splice(ldst.end(), lsrc);
    lsrc.clear();
    use_int(lr1);
    use_int(*lp1);

    // `sref` refers to `lsrc` itself, NOT to a moved element; `ldst.clear()` must not invalidate
    // iterators derived from `sref` after the splice.
    auto sref_it = sref.begin();
    ldst.clear();
    use_int(*sref_it);

    int& lr2 = lsrc.front();
    ldst.merge(lsrc);
    lsrc.clear();
    use_int(lr2);

    int& fr1 = fsrc.front();
    int* fp1 = &fsrc.front();
    fdst.splice_after(fdst.before_begin(), fsrc);
    fsrc.clear();
    use_int(fr1);
    use_int(*fp1);

    int& fr2 = fsrc.front();
    fdst.merge(fsrc);
    fsrc.clear();
    use_int(fr2);

    int& ur = usrc[1];
    udst.merge(usrc);
    udst.rehash(64);
    use_int(ur);

    std::string_view sv = smsrc[1];
    smdst.merge(smsrc);
    smdst[2].push_back('x');
    use_sv(sv);
}

struct OutParamWriter {
    std::string tag;

    OutParamWriter() : tag("w") {}
    OutParamWriter(OutParamWriter&& o) noexcept : tag(std::move(o.tag)) {}
    virtual ~OutParamWriter() = default;

    void fill([[clang::annotate("safecpp.out_param")]] std::string& out) const {
        out = std::string("filled");
    }
    void fill_ptr([[clang::annotate("safecpp.out_param")]] std::string* out) const {
        if (out) *out = std::string("filled");
    }
    void fill_unique([[clang::annotate("safecpp.out_param")]] std::unique_ptr<int>& out) const {
        out = std::make_unique<int>(7);
    }
    void fill_unique_ptr([[clang::annotate("safecpp.out_param")]] std::unique_ptr<int>* out) const {
        if (out) *out = std::make_unique<int>(8);
    }
    template <typename T>
    void fill_tmpl([[clang::annotate("safecpp.out_param")]] T& out) const {
        out = T{};
    }
    virtual void fill_virt([[clang::annotate("safecpp.out_param")]] std::string& out) const {
        out = std::string("base");
    }
    void read(std::string& in) const { use_cstr(in.c_str()); }
    void read_ptr(std::string* in) const {
        if (in) use_cstr(in->c_str());
    }
};

struct DerivedOutParamWriter : OutParamWriter {
    void fill_virt(std::string& out) const override { out = std::string("derived"); }
};

struct OutParamFunctor {
    std::string tag;

    OutParamFunctor() : tag("f") {}
    OutParamFunctor(OutParamFunctor&& o) noexcept : tag(std::move(o.tag)) {}

    void operator()([[clang::annotate("safecpp.out_param")]] std::string& out) const {
        out = std::string("called");
    }
    void operator()([[clang::annotate("safecpp.out_param")]] std::string* out) const {
        if (out) *out = std::string("called_ptr");
    }
    void operator()([[clang::annotate("safecpp.out_param")]] std::unique_ptr<int>& out) const {
        out = std::make_unique<int>(9);
    }
};

struct PlainFunctor {
    void operator()(std::string& in) const { use_cstr(in.c_str()); }
};

const OutParamWriter& operator>>(const OutParamWriter& w,
                                 [[clang::annotate("safecpp.out_param")]] std::string& out) {
    out = std::string("streamed");
    return w;
}

struct OutParamCtorFiller {
    explicit OutParamCtorFiller([[clang::annotate("safecpp.out_param")]] std::string& out) {
        out = std::string("ctor_ref");
    }
    explicit OutParamCtorFiller([[clang::annotate("safecpp.out_param")]] std::string* out) {
        if (out) *out = std::string("ctor_ptr");
    }
    explicit OutParamCtorFiller(
        [[clang::annotate("safecpp.out_param")]] std::unique_ptr<int>& out) {
        out = std::make_unique<int>(10);
    }
};

struct PlainCtorConsumer {
    explicit PlainCtorConsumer(std::string& in) { use_cstr(in.c_str()); }
};

void ok_out_param_member_operator_and_ctor() {
    OutParamWriter writer;
    DerivedOutParamWriter derived;
    OutParamFunctor functor;

    std::string s("hello");
    auto& r = s;
    auto* alias = &s;

    consume_str_val(std::move(s));
    writer.fill(s);
    use_cstr(s.c_str());

    consume_str_val(std::move(s));
    writer.fill(r);
    use_cstr(s.c_str());

    consume_str_val(std::move(s));
    writer.fill_ptr(&s);
    use_cstr(s.c_str());

    consume_str_val(std::move(s));
    writer.fill_ptr(alias);
    use_cstr(alias->c_str());

    consume_str_val(std::move(s));
    writer.fill_tmpl(s);
    use_cstr(s.c_str());

    consume_str_val(std::move(s));
    derived.fill_virt(s);
    use_cstr(s.c_str());

    consume_str_val(std::move(s));
    functor(s);
    use_cstr(s.c_str());

    consume_str_val(std::move(s));
    functor(&s);
    use_cstr(s.c_str());

    consume_str_val(std::move(s));
    writer >> s;
    use_cstr(s.c_str());

    consume_str_val(std::move(s));
    OutParamCtorFiller f1(s);
    (void)f1;
    use_cstr(s.c_str());

    consume_str_val(std::move(s));
    OutParamCtorFiller f2(&s);
    (void)f2;
    use_cstr(s.c_str());

    auto p = std::make_unique<int>(1);
    auto q1 = std::move(p);
    (void)q1;
    writer.fill_unique(p);
    use_int(*p);

    auto q2 = std::move(p);
    (void)q2;
    writer.fill_unique_ptr(&p);
    use_int(*p);

    auto q3 = std::move(p);
    (void)q3;
    functor(p);
    use_int(*p);

    auto q4 = std::move(p);
    (void)q4;
    OutParamCtorFiller f3(p);
    (void)f3;
    use_int(*p);
}

void bad_non_out_param_member_operator_and_ctor_still_diagnose_uam() {
    OutParamWriter writer;
    PlainFunctor pf;

    std::string s1("a");
    consume_str_val(std::move(s1));
    writer.read(s1); // expected-warning {{use of object after std::move}}
    use_cstr(s1.c_str()); // expected-warning {{use of object after std::move}}

    std::string s2("b");
    auto* p2 = &s2;
    consume_str_val(std::move(s2));
    writer.read_ptr(p2);
    use_cstr(s2.c_str()); // expected-warning {{use of object after std::move}}

    std::string s3("c");
    consume_str_val(std::move(s3));
    pf(s3); // expected-warning {{use of object after std::move}}
    use_cstr(s3.c_str()); // expected-warning {{use of object after std::move}}

    std::string s4("d");
    consume_str_val(std::move(s4));
    PlainCtorConsumer c(s4); // expected-warning {{use of object after std::move}}
    (void)c;
    use_cstr(s4.c_str()); // expected-warning {{use of object after std::move}}
}

void bad_out_param_moved_receiver_and_may_alias_and_view_invalidation(bool cond) {
    OutParamWriter writer;
    OutParamWriter moved_writer(std::move(writer));
    (void)moved_writer;
    std::string s("a");
    writer.fill(s); // expected-warning {{use of object after std::move}}

    OutParamFunctor functor;
    OutParamFunctor moved_functor(std::move(functor));
    (void)moved_functor;
    functor(s); // expected-warning {{use of object after std::move}}

    OutParamWriter ok_writer;
    std::string s1("x");
    std::string s2("y");
    auto* alias = &s1;
    if (cond) alias = &s2;
    consume_str_val(std::move(s1));
    ok_writer.fill_ptr(alias);
    use_cstr(s1.c_str()); // expected-warning {{use of object after std::move}}

    std::string t1("hello");
    std::string_view sv1 = t1;
    ok_writer.fill(t1);
    use_sv(sv1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::string t2("hello");
    std::string_view sv2 = t2;
    ok_writer.fill_ptr(&t2);
    use_sv(sv2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::string t3("hello");
    std::string_view sv3 = t3;
    OutParamFunctor ok_functor;
    ok_functor(t3);
    use_sv(sv3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::string t4("hello");
    std::string_view sv4 = t4;
    OutParamCtorFiller filler(t4);
    (void)filler;
    use_sv(sv4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

// ============================================================================
// Round 13:
//   (1) PRRT_kwDOWaTJHM7KK4IQ: Check invalidated iterator fields in tracked
//       insertion/range pair/tuple results (`.first`/`.second`/`std::get<I>`,
//       including via local refs/ptrs, and rebinding `.first` or whole pair).
//   (2) PRRT_kwDOWaTJHM7KK4IV: Propagate container origins into value-subobject
//       element-field references/pointers/views without crossing indirect
//       pointer/reference/view fields, preserving `is_iterator = false`.
// ============================================================================

void bad_pair_result_try_emplace_and_insert_field_use(
    custom_list::unordered_node_map<int, int>& m) {
    auto res1 = m.try_emplace(1, 2);
    m.clear();
    use_int(res1.first->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto res2 = m.try_emplace(2, 3);
    m.rehash(64);
    use_int(res2.first->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto res3 = m.insert(std::pair<int, int>{3, 4});
    m.try_emplace(4, 5);
    use_int(res3.first->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto res4 = m.emplace(5, 6);
    m.clear();
    use_int(res4.first->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto res5 = m.insert_or_assign(6, 7);
    m.clear();
    use_int(res5.first->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_pair_result_equal_range_and_std_get(
    custom_list::unordered_node_map<int, int>& m,
    custom_list::TupleProtocolMap<int, int>& tm) {
    auto range1 = m.equal_range(1);
    m.clear();
    use_int(range1.first->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(range1.second->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto range2 = m.equal_range(2);
    m.rehash(64);
    use_int(std::get<0>(range2)->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(std::get<1>(range2)->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto res_p = m.try_emplace(3, 4);
    m.clear();
    use_int(std::get<0>(res_p)->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto res_tp = tm.try_emplace(5, 6);
    tm.clear();
    use_int(res_tp.first->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(std::get<0>(res_tp)->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_pair_result_via_ref_ptr_copy_and_partial_rebind(
    custom_list::unordered_node_map<int, int>& m, bool cond) {
    auto res = m.try_emplace(1, 2);
    auto& r = res;
    auto* p = &res;
    auto res_copy = res;
    auto& it_ref = res.first;
    m.rehash(64);
    use_int(r.first->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(p->first->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int((*p).first->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(std::get<0>(r)->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(std::get<0>(*p)->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(res_copy.first->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(it_ref->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Rebinding element 0 leaves element 1 invalidated.
    auto range = m.equal_range(1);
    m.clear();
    range.first = m.begin();
    use_int(range.first->second);
    use_int(range.second->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto range2 = m.equal_range(1);
    m.clear();
    std::get<0>(range2) = m.begin();
    use_int(std::get<0>(range2)->second);
    use_int(std::get<1>(range2)->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Reassigning whole result then mutating again invalidates the new iterator.
    auto res2 = m.try_emplace(1, 2);
    m.clear();
    res2 = m.try_emplace(2, 3);
    m.clear();
    use_int(res2.first->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Default-constructed pair populated via `.first = m.begin()`.
    std::pair<custom_list::unordered_node_map<int, int>::iterator, bool> manual{};
    manual.first = m.begin();
    m.clear();
    use_int(manual.first->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // May-alias conditional rebind must not clear invalidation.
    auto a = m.try_emplace(1, 2);
    auto b = m.try_emplace(2, 3);
    m.clear();
    (cond ? a : b).first = m.begin();
    use_int(a.first->second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void ok_pair_result_bool_field_and_rebind(
    custom_list::unordered_node_map<int, int>& m,
    custom_list::TupleProtocolMap<int, int>& tm,
    std::map<int, int>& om) {
    auto res = m.try_emplace(1, 2);
    auto& r = res;
    auto* p = &res;
    m.clear();
    use_int(res.second ? 1 : 0);
    use_int(r.second ? 1 : 0);
    use_int(p->second ? 1 : 0);
    use_int(std::get<1>(res) ? 1 : 0);
    use_int(std::get<1>(r) ? 1 : 0);
    use_int(std::get<1>(*p) ? 1 : 0);

    auto tp = tm.try_emplace(1, 2);
    tm.clear();
    use_int(tp.second ? 1 : 0);
    use_int(std::get<1>(tp) ? 1 : 0);

    // Rebinding `.first` (directly, via ref, via ptr, or via std::get<0>) clears invalidation.
    res.first = m.begin();
    use_int(res.first->second);

    m.clear();
    r.first = m.begin();
    use_int(r.first->second);

    m.clear();
    p->first = m.begin();
    use_int(p->first->second);

    m.clear();
    std::get<0>(res) = m.begin();
    use_int(std::get<0>(res)->second);

    // Reassigning whole pair (directly, via ref, or via ptr) clears invalidation.
    m.clear();
    res = m.try_emplace(2, 3);
    use_int(res.first->second);

    m.clear();
    r = m.try_emplace(3, 4);
    use_int(res.first->second);

    m.clear();
    *p = m.try_emplace(4, 5);
    use_int(res.first->second);

    // Ordered map insertion preserves pair iterator.
    auto ores = om.try_emplace(1, 2);
    om.try_emplace(2, 3);
    use_int(*ores.first);
}

struct FieldNested {
    int value = 0;
};

struct [[clang::annotate("safecpp.allow_view_field")]] FieldItem {
    int value = 0;
    FieldNested nested;
    std::string name;
    int arr[4] = {};
    int* external_ptr = nullptr;
    int& external_ref;
    FieldNested* nested_ptr = nullptr;
    FieldNested& nested_ref;
    std::string* name_ptr = nullptr;
    std::string& name_ref;
    std::string_view external_sv;

    FieldItem(int& er, FieldNested& nr, std::string& sr)
        : external_ref(er), nested_ref(nr), name_ref(sr) {}
};

void bad_element_field_refs_ptrs_and_views(
    custom_list::unordered_node_map<int, int>& m,
    custom_list::unordered_node_map<int, FieldItem>& um_items,
    std::vector<FieldItem>& items,
    const FieldItem& sample) {
    int& r1 = m.begin()->second;
    int* p1 = &m.begin()->second;
    int* p1_addr = std::addressof(m.begin()->second);
    m.clear();
    use_int(r1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*p1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*p1_addr); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto res = m.try_emplace(1, 2);
    int& r5 = res.first->second;
    auto it = m.begin();
    int& r2 = it->second;
    int* p2 = &it->second;
    int& r3 = (*m.begin()).second;
    int& r4 = std::get<1>(*m.begin());
    m.erase(it);
    use_int(r2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*p2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& x1 = items[0].value;
    int* px1 = &items[0].value;
    int& x2 = items.front().nested.value;
    int* px2 = &items.front().nested.value;
    int* p_arr = items[0].arr;
    int& r_arr = items[0].arr[1];
    FieldItem* ep = items.data();
    int& x3 = ep->value;
    auto& elem = items[0];
    int& x4 = elem.value;
    int*& ptr_slot_ref = items[0].external_ptr;
    int** ptr_slot_ptr = &items[0].external_ptr;
    items.push_back(sample);
    use_int(x1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*px1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(x2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*px2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*p_arr); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r_arr); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(x3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(x4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*ptr_slot_ref); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(**ptr_slot_ptr); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::string_view sv1 = items.begin()->name;
    items.clear();
    use_sv(sv1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::string_view sv2 = items[0].name;
    items.push_back(sample);
    use_sv(sv2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::string_view sv3 = items[0].name;
    items[0].name.clear();
    use_sv(sv3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::string_view sv4 = um_items.begin()->second.name;
    um_items.clear();
    use_sv(sv4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void ok_element_field_node_stability_and_indirect_fields(
    custom_list::unordered_node_map<int, int>& m,
    custom_list::unordered_node_map<int, FieldItem>& um_items,
    std::vector<FieldItem>& items,
    std::vector<FieldItem*>& ptrs,
    std::vector<std::unique_ptr<FieldItem>>& ups,
    const FieldItem& sample) {
    // Element-field references/pointers/views are NOT iterators: rehash/insert preserve them.
    int& r1 = m.begin()->second;
    int* p1 = &m.begin()->second;
    auto it = m.begin();
    int& r2 = it->second;
    int& r3 = std::get<1>(*m.begin());
    m.rehash(100);
    m.try_emplace(2, 3);
    m.reserve(128);
    use_int(r1);
    use_int(*p1);
    use_int(r2);
    use_int(r3);

    std::string_view sv_map = um_items.begin()->second.name;
    um_items.rehash(100);
    um_items.try_emplace(2, sample);
    use_sv(sv_map);

    // Distinct element's string mutation does not invalidate items[0].name view.
    std::string_view sv_distinct = items[0].name;
    items[1].name.clear();
    use_sv(sv_distinct);

    // Indirect pointer/reference/view fields point to external storage, not inside `items`.
    int* ext_p = items[0].external_ptr;
    int& ext_deref = *items[0].external_ptr;
    int& ext_idx = items[0].external_ptr[0];
    int& ext_r = items[0].external_ref;
    int* ext_r_addr = &items[0].external_ref;
    int& nested_p_val = items[0].nested_ptr->value;
    int& nested_r_val = items[0].nested_ref.value;
    std::string_view ext_sv = items[0].external_sv;
    std::string_view name_p_sv = *items[0].name_ptr;
    std::string_view name_r_sv = items[0].name_ref;
    items.push_back(sample);
    items.clear();
    use_int(*ext_p);
    use_int(ext_deref);
    use_int(ext_idx);
    use_int(ext_r);
    use_int(*ext_r_addr);
    use_int(nested_p_val);
    use_int(nested_r_val);
    use_sv(ext_sv);
    use_sv(name_p_sv);
    use_sv(name_r_sv);

    // Vector of raw pointers or unique_ptrs: fields of heap pointees are not inside buffer.
    int& ptr_elem_val1 = ptrs[0]->value;
    int& ptr_elem_val2 = ptrs.front()->value;
    int& ptr_elem_val3 = (*ptrs.begin())->value;
    ptrs.push_back(nullptr);
    ptrs.clear();
    use_int(ptr_elem_val1);
    use_int(ptr_elem_val2);
    use_int(ptr_elem_val3);

    int& up_val = ups[0]->value;
    std::string_view up_sv = ups[0]->name;
    ups.push_back(std::unique_ptr<FieldItem>(nullptr));
    use_int(up_val);
    use_sv(up_sv);
}

// ============================================================================
// Round 14:
//   (1) PRRT_kwDOWaTJHM7KLW5u: Preserve iterator origins through standard
//       `std::` and `std::ranges::` algorithms (search/partition/min_element/
//       remove/unique/rotate/fill_n, output-iterator algorithms like copy/
//       transform/merge/set_*, ExecutionPolicy overloads, pair/subrange/
//       result-struct algorithms).
//   (2) PRRT_kwDOWaTJHM7KLW51: Track references returned by C++17+
//       `emplace_back` / `emplace_front` (after invalidating pre-existing
//       aliases, with deque IteratorsOnly semantics for push/emplace at ends).
// ============================================================================

void bad_std_search_and_in_place_algorithms(std::vector<int>& v, const std::vector<int>& pat) {
    auto is_pos = [](int x) { return x > 0; };

    auto it_find = std::find(v.begin(), v.end(), 1);
    auto it_par = std::find(std::execution::par, v.begin(), v.end(), 1);
    auto it_find_if = std::find_if(v.begin(), v.end(), is_pos);
    auto it_find_if_not = std::find_if_not(v.begin(), v.end(), is_pos);
    auto it_find_end = std::find_end(v.begin(), v.end(), pat.begin(), pat.end());
    auto it_find_first_of = std::find_first_of(v.begin(), v.end(), pat.begin(), pat.end());
    auto it_adj = std::adjacent_find(v.begin(), v.end());
    auto it_search = std::search(v.begin(), v.end(), pat.begin(), pat.end());
    auto it_search_n = std::search_n(v.begin(), v.end(), 2, 1);
    auto it_lb = std::lower_bound(v.begin(), v.end(), 1);
    auto it_ub = std::upper_bound(v.begin(), v.end(), 1);
    auto it_min = std::min_element(v.begin(), v.end());
    auto it_max = std::max_element(v.begin(), v.end());
    auto it_pp = std::partition_point(v.begin(), v.end(), is_pos);
    auto it_sorted = std::is_sorted_until(v.begin(), v.end());
    auto it_heap = std::is_heap_until(v.begin(), v.end());
    auto it_rem = std::remove(v.begin(), v.end(), 1);
    auto it_rem_if = std::remove_if(v.begin(), v.end(), is_pos);
    auto it_uniq = std::unique(v.begin(), v.end());
    auto it_part = std::partition(v.begin(), v.end(), is_pos);
    auto it_spart = std::stable_partition(v.begin(), v.end(), is_pos);
    auto it_rot = std::rotate(v.begin(), v.begin(), v.end());
    auto it_fill = std::fill_n(v.begin(), 2, 0);

    v.clear();

    use_int(*it_find); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_par); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_find_if); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_find_if_not); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_find_end); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_find_first_of); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_adj); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_search); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_search_n); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_lb); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_ub); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_min); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_max); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_pp); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_sorted); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_heap); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_rem); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_rem_if); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_uniq); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_part); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_spart); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_rot); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_fill); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_std_output_and_pair_algorithms(std::vector<int>& src1,
                                        std::vector<int>& src2,
                                        std::vector<int>& dst) {
    auto is_pos = [](int x) { return x > 0; };
    auto unary = [](int x) { return x + 1; };
    auto binary = [](int a, int b) { return a + b; };

    auto o_copy = std::copy(src1.begin(), src1.end(), dst.begin());
    auto o_copy_par = std::copy(std::execution::par, src1.begin(), src1.end(), dst.begin());
    auto o_copy_if = std::copy_if(src1.begin(), src1.end(), dst.begin(), is_pos);
    auto o_copy_n = std::copy_n(src1.begin(), 1, dst.begin());
    auto o_copy_bwd = std::copy_backward(src1.begin(), src1.end(), dst.end());
    auto o_move = std::move(src1.begin(), src1.end(), dst.begin());
    auto o_move_bwd = std::move_backward(src1.begin(), src1.end(), dst.end());
    auto o_tx1 = std::transform(src1.begin(), src1.end(), dst.begin(), unary);
    auto o_tx2 = std::transform(src1.begin(), src1.end(), src2.begin(), dst.begin(), binary);
    auto o_tx2_par = std::transform(std::execution::par, src1.begin(), src1.end(), src2.begin(),
                                    dst.begin(), binary);
    auto o_rep = std::replace_copy(src1.begin(), src1.end(), dst.begin(), 1, 2);
    auto o_rep_if = std::replace_copy_if(src1.begin(), src1.end(), dst.begin(), is_pos, 2);
    auto o_rem = std::remove_copy(src1.begin(), src1.end(), dst.begin(), 1);
    auto o_rem_if = std::remove_copy_if(src1.begin(), src1.end(), dst.begin(), is_pos);
    auto o_uniq = std::unique_copy(src1.begin(), src1.end(), dst.begin());
    auto o_rev = std::reverse_copy(src1.begin(), src1.end(), dst.begin());
    auto o_rot = std::rotate_copy(src1.begin(), src1.begin(), src1.end(), dst.begin());
    auto o_sunion = std::set_union(src1.begin(), src1.end(), src2.begin(), src2.end(), dst.begin());
    auto o_sinter =
        std::set_intersection(src1.begin(), src1.end(), src2.begin(), src2.end(), dst.begin());
    auto o_sdiff =
        std::set_difference(src1.begin(), src1.end(), src2.begin(), src2.end(), dst.begin());
    auto o_ssym = std::set_symmetric_difference(src1.begin(), src1.end(), src2.begin(), src2.end(),
                                                dst.begin());
    auto o_merge = std::merge(src1.begin(), src1.end(), src2.begin(), src2.end(), dst.begin());
    auto o_merge_par = std::merge(std::execution::par, src1.begin(), src1.end(), src2.begin(),
                                  src2.end(), dst.begin());

    dst.clear();

    use_int(*o_copy); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_copy_par); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_copy_if); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_copy_n); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_copy_bwd); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_move); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_move_bwd); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_tx1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_tx2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_tx2_par); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_rep); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_rep_if); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_rem); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_rem_if); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_uniq); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_rev); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_rot); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_sunion); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_sinter); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_sdiff); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_ssym); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_merge); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*o_merge_par); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto er = std::equal_range(src1.begin(), src1.end(), 1);
    auto [lo, hi] = std::equal_range(src1.begin(), src1.end(), 1);
    auto mm = std::minmax_element(std::execution::par, src1.begin(), src1.end());
    auto mis = std::mismatch(std::execution::par, src1.begin(), src1.end(), src2.begin());
    src1.clear();
    use_int(*er.first); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*er.second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*lo); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*hi); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*mm.first); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*mm.second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*mis.first); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*mis.second);
}

void bad_std_ranges_algorithms(std::vector<int>& v,
                               std::vector<int>& v2,
                               std::vector<int>& dst,
                               std::deque<int>& d) {
    auto is_pos = [](int x) { return x > 0; };
    auto unary = [](int x) { return x + 1; };
    auto binary = [](int a, int b) { return a + b; };
    auto noop = [](int) {};

    auto r_find = std::ranges::find(v, 1);
    auto r_find_it = std::ranges::find(v.begin(), v.end(), 1);
    auto r_lb = std::ranges::lower_bound(v, 1);
    auto r_find_if = std::ranges::find_if(v, is_pos);
    auto r_max = std::ranges::max_element(v);
    auto sr_search = std::ranges::search(v, v2);
    auto it_sr_begin = std::ranges::search(v, v2).begin();
    auto [er_b, er_e] = std::ranges::equal_range(v, 1);
    auto it_rem = std::ranges::remove(v, 1).begin();
    auto rf = std::ranges::for_each(v, noop);
    auto rmm = std::ranges::minmax_element(v);
    auto rmis = std::ranges::mismatch(v, v2);
    auto rcopy = std::ranges::copy(v, dst.begin());
    auto rtx1 = std::ranges::transform(v, dst.begin(), unary);
    auto rtx2 = std::ranges::transform(v, v2, dst.begin(), binary);
    auto rmerge = std::ranges::merge(v, v2, dst.begin());

    v.clear();

    use_int(*r_find); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*r_find_it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*r_lb); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*r_find_if); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*r_max); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*sr_search.begin()); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_sr_begin); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*er_b); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*er_e); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_rem); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rf.in); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rmm.min); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rmm.max); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rmis.in1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rmis.in2);
    use_int(*rcopy.in); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rcopy.out);
    use_int(*rtx1.out);
    use_int(*rtx2.out);
    use_int(*rmerge.out);

    dst.clear();
    use_int(*rcopy.out); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rtx1.out); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rtx2.out); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rmerge.out); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // `std::ranges::find` on deque returns an iterator (`is_iterator = true`): push_back invalidates it.
    auto d_it = std::ranges::find(d, 1);
    d.push_back(2);
    use_int(*d_it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void ok_std_algorithms_clean_uses(std::vector<int>& src,
                                  std::vector<int>& dst,
                                  std::list<int>& l) {
    // Clean search and erase-remove idiom.
    auto it = std::find(src.begin(), src.end(), 1);
    use_int(*it);

    auto rem = std::remove(src.begin(), src.end(), 1);
    src.erase(rem, src.end());

    // Output-iterator algorithms track `dst`, NOT `src`.
    auto out_copy = std::copy(src.begin(), src.end(), dst.begin());
    auto out_tx = std::transform(src.begin(), src.end(), dst.begin(), [](int x) { return x; });
    auto out_merge = std::merge(src.begin(), src.end(), src.begin(), src.end(), dst.begin());
    src.clear();
    use_int(*out_copy);
    use_int(*out_tx);
    use_int(*out_merge);

    // Node-based std::list preserves iterators across push_back / emplace_back.
    auto lit = std::find(l.begin(), l.end(), 1);
    auto rlit = std::ranges::find(l, 1);
    l.push_back(2);
    (void)l.emplace_back(3);
    use_int(*lit);
    use_int(*rlit);
}

void bad_emplace_back_and_emplace_front_references(std::vector<int>& v,
                                                   std::vector<std::string>& vs,
                                                   std::deque<int>& d,
                                                   std::list<int>& l,
                                                   std::forward_list<int>& fl) {
    // Pre-existing reference into vector is invalidated by emplace_back, while new ref is valid.
    int& old_r = v[0];
    int& fresh_r = v.emplace_back(1);
    use_int(old_r); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(fresh_r);

    // Subsequent clear / push_back / emplace_back invalidates the reference returned by emplace_back.
    int& r1 = v.emplace_back(2);
    v.clear();
    use_int(r1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& r2 = v.emplace_back(3);
    v.push_back(4);
    use_int(r2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& r3 = v.emplace_back(5);
    (void)v.emplace_back(6);
    use_int(r3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int* p1 = &v.emplace_back(7);
    v.clear();
    use_int(*p1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::string_view sv = vs.emplace_back("hello");
    vs.clear();
    use_sv(sv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Deque: emplace_front invalidates pre-existing iterators, preserves element refs;
    // subsequent clear / pop_front / insert invalidates returned reference.
    auto d_it = d.begin();
    int& d_old = d.front();
    int& d_ref = d.emplace_front(1);
    use_int(*d_it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(d_old);
    use_int(d_ref);

    d.clear();
    use_int(d_ref); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& d_back = d.emplace_back(2);
    d.pop_back();
    use_int(d_back); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& d_ins = d.emplace_front(3);
    (void)d.insert(d.begin(), 0);
    use_int(d_ins); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // List / forward_list: destructive mutation invalidates emplace_back / emplace_front refs.
    int& l_ref = l.emplace_back(1);
    l.clear();
    use_int(l_ref); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& l_fref = l.emplace_front(2);
    l.pop_front();
    use_int(l_fref); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int& fl_ref = fl.emplace_front(1);
    fl.clear();
    use_int(fl_ref); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void ok_emplace_back_emplace_front_and_map_mutations(std::vector<int>& v,
                                                     std::vector<int*>& ptrs,
                                                     int* ext_ptr,
                                                     std::deque<int>& d,
                                                     std::list<int>& l,
                                                     std::forward_list<int>& fl,
                                                     std::map<int, int>& om,
                                                     std::unordered_map<int, int>& um,
                                                     std::flat_map<int, int>& fm) {
    // Immediate use of emplace_back ref without subsequent mutation is clean.
    int& vr = v.emplace_back(1);
    use_int(vr);

    // Copying raw pointer value out of vector<int*>::emplace_back does not alias vector buffer.
    int* ext_copy = ptrs.emplace_back(ext_ptr);
    ptrs.clear();
    use_int(*ext_copy);

    // Deque end-insertions preserve element references.
    int& df = d.emplace_front(1);
    d.push_back(2);
    (void)d.emplace_back(3);
    d.push_front(0);
    use_int(df);

    // List & forward_list end-insertions preserve existing iterators and references.
    auto lit = l.begin();
    int& lold = l.front();
    int& lb = l.emplace_back(1);
    int& lf = l.emplace_front(2);
    l.push_back(3);
    use_int(*lit);
    use_int(lold);
    use_int(lb);
    use_int(lf);

    auto flit = fl.begin();
    int& flold = fl.front();
    int& flf = fl.emplace_front(1);
    fl.push_front(2);
    use_int(*flit);
    use_int(flold);
    use_int(flf);

    // Associative map operator[] and emplace/try_emplace/insert_or_assign do not self-invalidate.
    int& om_r = om[1];
    use_int(om_r);
    int& um_r = um[1];
    um.rehash(64);
    use_int(um_r);
    int& fm_r = fm[1];
    use_int(fm_r);
}

// ============================================================================
// Round 15:
//   (1) PRRT_kwDOWaTJHM7KL1b0: Track reference/local-capturing callbacks
//       assigned to std::function / std::move_only_function /
//       std::copyable_function (including reassignment clearing, conditional
//       paths, pointer/view captures, copy/move chains, and immediate checks
//       for non-local / out-param / member targets).
//   (2) PRRT_kwDOWaTJHM7KL1b4: Map std::ranges::set_difference's `in_out_result`
//       fields ({in, out}) accurately (and audit other std::ranges::* results).
// ============================================================================

std::function<int()> g_int_cb;
std::move_only_function<int()> g_mo_cb;
std::copyable_function<int()> g_cp_cb;

void store_global_int_cb(std::function<int()> cb) {
    (void)cb;
}

void store_global_int_cb_ref(SAFECPP_ASYNC_RETAINED const std::function<int()>& cb) {
    (void)cb;
}

void run_sync_int_cb(const std::function<int()>& cb) {
    use_int(cb());
}

std::function<int()> bad_std_function_assign_return() {
    int x = 1;
    std::function<int()> cb;
    cb = [&x]() { return x; };
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_std_function_assign_ptr_init_capture() {
    int x = 1;
    std::function<int()> cb;
    cb = [p = &x]() { return *p; };
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_std_function_assign_local_ptr_var() {
    int x = 1;
    int* p = &x;
    std::function<int()> cb;
    cb = [p]() { return *p; };
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_std_function_assign_local_view_capture() {
    std::string s;
    std::function<int()> cb;
    cb = [sv = std::string_view(s)]() { return static_cast<int>(sv.size()); };
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_std_function_assign_escape_sinks(std::function<int()>& out_cb) {
    int x = 1;
    std::function<int()> cb;
    cb = [&x]() { return x; };
    store_global_int_cb(cb); // expected-warning {{escaping lambda captures local variable or this by reference}}
    store_global_int_cb_ref(cb); // expected-warning {{escaping lambda captures local variable or this by reference}}
    g_int_cb = cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
    out_cb = cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_std_function_copy_and_move_assign() {
    int x = 1;
    std::function<int()> cb;
    cb = [&x]() { return x; };
    std::function<int()> cb2;
    cb2 = cb;
    std::function<int()> cb3;
    cb3 = std::move(cb2);
    return cb3; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_std_function_conditional_assign(bool cond) {
    int x = 1;
    std::function<int()> cb;
    if (cond) {
        cb = [&x]() { return x; };
    }
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::move_only_function<int()> bad_move_only_function_assign_return() {
    int x = 1;
    std::move_only_function<int()> cb;
    cb = [&x]() { return x; };
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::copyable_function<int()> bad_copyable_function_assign_return() {
    int x = 1;
    std::copyable_function<int()> cb;
    cb = [&x]() { return x; };
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

struct CallbackHolder {
    std::function<int()> member_cb;
    std::move_only_function<int()> member_mo;
    std::copyable_function<int()> member_cp;

    void bad_direct_member_assign() {
        int x = 1;
        this->member_cb = [&x]() { return x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
        member_mo = [&x]() { return x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
        member_cp = [&x]() { return x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
};

void bad_direct_nonlocal_function_assign(std::function<int()>& out_cb,
                                         std::move_only_function<int()>& out_mo,
                                         std::copyable_function<int()>& out_cp) {
    int x = 1;
    g_int_cb = [&x]() { return x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
    g_mo_cb = [&x]() { return x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
    g_cp_cb = [&x]() { return x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
    out_cb = [&x]() { return x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
    out_mo = [&x]() { return x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
    out_cp = [&x]() { return x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> ok_std_function_reassigned_by_value() {
    int x = 1;
    std::function<int()> cb;
    cb = [&x]() { return x; };
    cb = [x]() { return x; };
    return cb;
}

std::function<int()> ok_std_function_cleared_nullptr() {
    int x = 1;
    std::function<int()> cb;
    cb = [&x]() { return x; };
    cb = nullptr;
    return cb;
}

std::move_only_function<int()> ok_move_only_function_cleared_and_reassigned() {
    int x = 1;
    std::move_only_function<int()> cb;
    cb = [&x]() { return x; };
    cb = nullptr;
    cb = [x]() { return x; };
    return cb;
}

std::copyable_function<int()> ok_copyable_function_cleared_nullptr() {
    int x = 1;
    std::copyable_function<int()> cb;
    cb = [&x]() { return x; };
    cb = nullptr;
    return cb;
}

std::function<int()> ok_std_function_nonlocal_ptr_and_ref_param(int* ext_ptr,
                                                                const std::string& param_s) {
    int x = 1;
    int* p = &x;
    p = ext_ptr;
    std::function<int()> cb;
    cb = [&x]() { return x; };
    run_sync_int_cb(cb);
    cb = [p, sv = std::string_view(param_s)]() { return *p + static_cast<int>(sv.size()); };
    return cb;
}

auto ok_scalar_conversions_from_local_ptr_do_not_borrow() {
    int x = 1;
    int* p = &x;
    bool has_p = p;
    unsigned long addr = reinterpret_cast<unsigned long>(p);
    std::function<int()> cb;
    cb = [has_p, addr, has_x = static_cast<bool>(&x)]() {
        return static_cast<int>(has_p) + static_cast<int>(has_x) + static_cast<int>(addr);
    };
    return cb;
}

auto ok_return_scalar_bool_and_int_from_local_ptr() {
    int x = 1;
    int* p = &x;
    bool has_p = p;
    unsigned long addr = reinterpret_cast<unsigned long>(p);
    return [has_p, addr, has_x = static_cast<bool>(&x)]() {
        return static_cast<int>(has_p) + static_cast<int>(has_x) + static_cast<int>(addr);
    };
}

void test_ranges_set_difference_range_overload(std::vector<int>& a,
                                               std::vector<int>& b,
                                               std::vector<int>& out) {
    auto res = std::ranges::set_difference(a, b, out.begin());

    // Clearing second input `b` must NOT falsely invalidate `res.in` or `res.out`.
    b.clear();
    use_int(*res.in);
    use_int(*res.out);

    // Clearing first input `a` invalidates `res.in`, NOT `res.out`.
    a.clear();
    use_int(*res.in); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*res.out);

    // Clearing `out` invalidates `res.out`.
    out.clear();
    use_int(*res.out); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void test_ranges_set_difference_iter_overload(std::vector<int>& a,
                                              std::vector<int>& b,
                                              std::vector<int>& out) {
    auto res = std::ranges::set_difference(a.begin(), a.end(), b.begin(), b.end(), out.begin());

    // Clearing `b` must NOT falsely invalidate `res.in` or `res.out`.
    b.clear();
    use_int(*res.in);
    use_int(*res.out);

    // Clearing `a` invalidates `res.in`, NOT `res.out`.
    a.clear();
    use_int(*res.in); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*res.out);

    // Clearing `out` invalidates `res.out`.
    out.clear();
    use_int(*res.out); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void test_ranges_audited_result_structs(std::vector<int>& a,
                                        std::vector<int>& b,
                                        std::vector<int>& out1,
                                        std::vector<int>& out2) {
    auto is_pos = [](int x) { return x > 0; };

    auto ru = std::ranges::set_union(a, b, out1.begin());
    auto ri = std::ranges::set_intersection(a, b, out1.begin());
    auto rs = std::ranges::set_symmetric_difference(a, b, out1.begin());
    auto rp = std::ranges::partition_copy(a, out1.begin(), out2.begin(), is_pos);
    auto rpi = std::ranges::partition_copy(a.begin(), a.end(), out1.begin(), out2.begin(), is_pos);
    auto rsw = std::ranges::swap_ranges(a, b);
    auto rnp = std::ranges::next_permutation(a);
    auto rcn = std::ranges::copy_n(a.begin(), 1, out1.begin());
    auto rrc = std::ranges::rotate_copy(a, a.begin(), out1.begin());
    auto rps = std::ranges::partial_sort_copy(a, out1);

    a.clear();
    use_int(*ru.in1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*ru.in2);
    use_int(*ru.out);
    use_int(*ri.in1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rs.in1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rp.in); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rp.out1);
    use_int(*rp.out2);
    use_int(*rpi.in); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rpi.out1);
    use_int(*rpi.out2);
    use_int(*rsw.in1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rsw.in2);
    use_int(*rnp.in); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rcn.in); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rcn.out);
    use_int(*rrc.in); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rrc.out);
    use_int(*rps.in); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rps.out);

    b.clear();
    use_int(*ru.in2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*ri.in2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rs.in2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rsw.in2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*ru.out);

    out1.clear();
    use_int(*ru.out); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*ri.out); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rs.out); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rp.out1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rpi.out1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rp.out2);
    use_int(*rpi.out2);
    use_int(*rcn.out); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rrc.out); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rps.out); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    out2.clear();
    use_int(*rp.out2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*rpi.out2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

// ============================================================================
// Round 16:
//   (1) PRRT_kwDOWaTJHM7KMTsH: Resolve callback swap/assignment/exchange
//       operands through local reference and pointer aliases (including
//       may-alias weak joins and escaping non-local / out-param targets).
//   (2) PRRT_kwDOWaTJHM7KMTsW: Preserve pre-exchange capture/borrow state on
//       the result of `std::exchange(cb, replacement)`.
// ============================================================================

std::function<int()> bad_callback_member_swap_ref_alias() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x]() { return x; };
    auto& rb = b;
    a.swap(rb);
    return b; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> ok_callback_member_swap_ref_alias_clears_src() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x]() { return x; };
    auto& rb = b;
    a.swap(rb);
    return a;
}

std::function<int()> ok_callback_member_swap_clears_src_ref_alias() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x]() { return x; };
    auto& ra = a;
    a.swap(b);
    return ra;
}

std::function<int()> bad_callback_std_swap_ref_aliases() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x]() { return x; };
    auto& ra = a;
    auto& rb = b;
    std::swap(ra, rb);
    return b; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_callback_member_swap_ptr_deref() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x]() { return x; };
    auto* pb = &b;
    a.swap(*pb);
    return b; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> ok_callback_member_swap_ptr_deref_clears_src() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x]() { return x; };
    auto* pb = &b;
    a.swap(*pb);
    return a;
}

std::function<int()> bad_callback_arrow_swap_ptr_alias() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x]() { return x; };
    auto* pb = &b;
    pb->swap(a);
    return b; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> ok_callback_arrow_swap_ptr_alias_clears_arg() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x]() { return x; };
    auto* pb = &b;
    pb->swap(a);
    return a;
}

std::function<int()> bad_callback_swap_conditional_ptr_alias_target_b(bool cond) {
    int x = 1;
    std::function<int()> a, b, c2;
    a = [&x]() { return x; };
    auto* p = cond ? &b : &c2;
    a.swap(*p);
    return b; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_callback_swap_conditional_ptr_alias_target_c2(bool cond) {
    int x = 1;
    std::function<int()> a, b, c2;
    a = [&x]() { return x; };
    auto* p = cond ? &b : &c2;
    a.swap(*p);
    return c2; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> ok_callback_swap_conditional_ptr_alias_clears_src(bool cond) {
    int x = 1;
    std::function<int()> a, b, c2;
    a = [&x]() { return x; };
    auto* p = cond ? &b : &c2;
    a.swap(*p);
    return a;
}

std::function<int()> bad_callback_self_swap_via_ref() {
    int x = 1;
    std::function<int()> a;
    a = [&x]() { return x; };
    auto& ra = a;
    a.swap(ra);
    return a; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_callback_swap_escaping_targets(std::function<int()>& out_cb,
                                        std::function<int()>* out_ptr,
                                        bool cond) {
    int x = 1;
    {
        std::function<int()> a;
        a = [&x]() { return x; };
        a.swap(g_int_cb); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
    {
        std::function<int()> a;
        a = [&x]() { return x; };
        g_int_cb.swap(a); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
    {
        std::function<int()> a;
        a = [&x]() { return x; };
        a.swap(out_cb); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
    {
        std::function<int()> a;
        a = [&x]() { return x; };
        auto* pa = &a;
        pa->swap(g_int_cb); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
    {
        std::function<int()> a;
        a = [&x]() { return x; };
        auto& rg = g_int_cb;
        a.swap(rg); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
    {
        std::function<int()> a;
        a = [&x]() { return x; };
        a.swap(*out_ptr); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
    {
        std::function<int()> a, b;
        a = [&x]() { return x; };
        auto* p = cond ? &b : &g_int_cb;
        a.swap(*p); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
}

std::function<int()> bad_callback_assign_via_local_ref_and_ptr() {
    int x = 1;
    std::function<int()> b;
    auto& rb = b;
    rb = [&x]() { return x; };
    return b; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> ok_callback_assign_and_clear_via_local_ref() {
    int x = 1;
    std::function<int()> b;
    auto& rb = b;
    rb = [&x]() { return x; };
    rb = nullptr;
    return b;
}

std::function<int()> bad_callback_assign_via_local_ptr_deref() {
    int x = 1;
    std::function<int()> b;
    auto* pb = &b;
    *pb = [&x]() { return x; };
    return b; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> ok_callback_assign_and_clear_via_local_ptr_deref() {
    int x = 1;
    std::function<int()> b;
    auto* pb = &b;
    *pb = [&x]() { return x; };
    *pb = nullptr;
    return b;
}

std::function<int()> bad_callback_may_alias_ptr_clear_does_not_kill(bool cond) {
    int x = 1;
    std::function<int()> b, c2;
    b = [&x]() { return x; };
    auto* p = cond ? &b : &c2;
    *p = nullptr;
    return b; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_std_exchange_extract_to_old() {
    int x = 1;
    std::function<int()> cb;
    cb = [&x]() { return x; };
    auto old = std::exchange(cb, nullptr);
    return old; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> ok_std_exchange_clears_cb() {
    int x = 1;
    std::function<int()> cb;
    cb = [&x]() { return x; };
    auto old = std::exchange(cb, nullptr);
    (void)old;
    return cb;
}

std::function<int()> bad_std_exchange_direct_return() {
    int x = 1;
    std::function<int()> cb;
    cb = [&x]() { return x; };
    return std::exchange(cb, nullptr); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_std_exchange_assign_to_other() {
    int x = 1;
    std::function<int()> cb, cb2;
    cb = [&x]() { return x; };
    cb2 = std::exchange(cb, [x]() { return x; });
    return cb2; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> ok_std_exchange_assign_clears_source() {
    int x = 1;
    std::function<int()> cb, cb2;
    cb = [&x]() { return x; };
    cb2 = std::exchange(cb, [x]() { return x; });
    (void)cb2;
    return cb;
}

std::function<int()> ok_std_exchange_empty_with_ref_lambda_returns_old() {
    int x = 1;
    std::function<int()> empty_cb;
    auto old = std::exchange(empty_cb, [&x]() { return x; });
    return old;
}

std::function<int()> bad_std_exchange_empty_with_ref_lambda_returns_cb() {
    int x = 1;
    std::function<int()> empty_cb;
    auto old = std::exchange(empty_cb, [&x]() { return x; });
    (void)old;
    return empty_cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_std_exchange_via_local_ref_alias() {
    int x = 1;
    std::function<int()> cb;
    cb = [&x]() { return x; };
    auto& rb = cb;
    auto old = std::exchange(rb, nullptr);
    return old; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> ok_std_exchange_via_local_ref_alias_clears_cb() {
    int x = 1;
    std::function<int()> cb;
    cb = [&x]() { return x; };
    auto& rb = cb;
    auto old = std::exchange(rb, nullptr);
    (void)old;
    return cb;
}

std::function<int()> bad_std_exchange_via_local_ptr_deref() {
    int x = 1;
    std::function<int()> cb;
    cb = [&x]() { return x; };
    auto* pb = &cb;
    auto old = std::exchange(*pb, nullptr);
    return old; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_std_exchange_ternary_cfg_split(bool cond) {
    int x = 1;
    std::function<int()> cb;
    cb = [&x]() { return x; };
    auto old = cond ? std::exchange(cb, nullptr) : std::function<int()>{};
    return old; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_std_exchange_escape_sinks(std::function<int()>& out_cb) {
    int x = 1;
    {
        std::function<int()> cb;
        cb = [&x]() { return x; };
        store_global_int_cb(std::exchange(cb, nullptr)); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
    {
        std::function<int()> cb;
        cb = [&x]() { return x; };
        store_global_int_cb_ref(std::exchange(cb, nullptr)); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
    {
        std::function<int()> cb;
        cb = [&x]() { return x; };
        g_int_cb = std::exchange(cb, nullptr); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
    {
        auto old = std::exchange(g_int_cb, [&x]() { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
        (void)old;
    }
    {
        auto old = std::exchange(out_cb, [&x]() { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
        (void)old;
    }
}

std::move_only_function<int()> bad_std_exchange_move_only_function() {
    int x = 1;
    std::move_only_function<int()> cb;
    cb = [&x]() { return x; };
    auto old = std::exchange(cb, nullptr);
    return old; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::move_only_function<int()> ok_std_exchange_move_only_function_clears() {
    int x = 1;
    std::move_only_function<int()> cb;
    cb = [&x]() { return x; };
    auto old = std::exchange(cb, nullptr);
    (void)old;
    return cb;
}

std::function<int()> bad_std_exchange_local_ptr_borrow(int* ext_ptr) {
    int x = 1;
    int* p = &x;
    auto old_p = std::exchange(p, ext_ptr);
    std::function<int()> cb;
    cb = [old_p]() { return *old_p; };
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> ok_std_exchange_local_ptr_borrow_cleared(int* ext_ptr) {
    int x = 1;
    int* p = &x;
    auto old_p = std::exchange(p, ext_ptr);
    (void)old_p;
    std::function<int()> cb;
    cb = [p]() { return *p; };
    return cb;
}

// ============================================================================
// Round-17 regressions:
//   (1) Preserve alias origins & tuple-element aliases for std::exchange result
//   (2) Exchange tracked tuple-element aliases when swapping pairs/tuples or
//       individual tuple elements
// ============================================================================

// --- (1) std::exchange alias origins & tuple-element aliases ---

int bad_exchange_ptr_old_invalidated_by_a(std::vector<int>& a, std::vector<int>& b) {
    int* p = a.data();
    auto old = std::exchange(p, b.data());
    a.clear();
    return *old; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_exchange_ptr_old_survives_b_clear(std::vector<int>& a, std::vector<int>& b) {
    int* p = a.data();
    auto old = std::exchange(p, b.data());
    b.clear();
    return *old;
}

int bad_exchange_ptr_new_invalidated_by_b(std::vector<int>& a, std::vector<int>& b) {
    int* p = a.data();
    auto old = std::exchange(p, b.data());
    (void)old;
    b.clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_exchange_ptr_new_survives_a_clear(std::vector<int>& a, std::vector<int>& b) {
    int* p = a.data();
    auto old = std::exchange(p, b.data());
    (void)old;
    a.clear();
    return *p;
}

int bad_exchange_iter_old_invalidated_by_a(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    auto old = std::exchange(it, b.begin());
    a.clear();
    return *old; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_exchange_iter_old_survives_b_clear(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    auto old = std::exchange(it, b.begin());
    b.clear();
    return *old;
}

int bad_exchange_iter_new_invalidated_by_b(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    auto old = std::exchange(it, b.begin());
    (void)old;
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_exchange_iter_new_survives_a_clear(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    auto old = std::exchange(it, b.begin());
    (void)old;
    a.clear();
    return *it;
}

int bad_exchange_map_iter_preserves_is_iterator_on_rehash(std::unordered_map<int, int>& a,
                                                          std::unordered_map<int, int>& b) {
    auto it = a.begin();
    auto old = std::exchange(it, b.begin());
    a.rehash(128);
    return *old; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_exchange_map_elem_ptr_survives_rehash(std::unordered_map<int, int>& a,
                                             std::unordered_map<int, int>& b) {
    int* p = &*a.begin();
    auto old = std::exchange(p, &*b.begin());
    a.rehash(128);
    return *old;
}

void bad_exchange_string_view_old_invalidated_by_s1(std::string& s1, std::string& s2) {
    std::string_view sv = s1;
    auto old = std::exchange(sv, s2);
    s1.clear();
    use_sv(old); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void ok_exchange_string_view_old_survives_s2_clear(std::string& s1, std::string& s2) {
    std::string_view sv = s1;
    auto old = std::exchange(sv, s2);
    s2.clear();
    use_sv(old);
}

void bad_exchange_string_view_new_invalidated_by_s2(std::string& s1, std::string& s2) {
    std::string_view sv = s1;
    auto old = std::exchange(sv, s2);
    (void)old;
    s2.clear();
    use_sv(sv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void ok_exchange_string_view_new_survives_s1_clear(std::string& s1, std::string& s2) {
    std::string_view sv = s1;
    auto old = std::exchange(sv, s2);
    (void)old;
    s1.clear();
    use_sv(sv);
}

int bad_exchange_pair_old_invalidated_by_a(std::unordered_map<int, int>& a,
                                           std::unordered_map<int, int>& b) {
    auto pr = a.try_emplace(1, 2);
    auto old = std::exchange(pr, b.try_emplace(1, 2));
    a.clear();
    return *old.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_exchange_pair_old_survives_b_clear(std::unordered_map<int, int>& a,
                                          std::unordered_map<int, int>& b) {
    auto pr = a.try_emplace(1, 2);
    auto old = std::exchange(pr, b.try_emplace(1, 2));
    b.clear();
    return *old.first;
}

int bad_exchange_pair_new_invalidated_by_b(std::unordered_map<int, int>& a,
                                           std::unordered_map<int, int>& b) {
    auto pr = a.try_emplace(1, 2);
    auto old = std::exchange(pr, b.try_emplace(1, 2));
    (void)old;
    b.clear();
    return *pr.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_exchange_pair_new_survives_a_clear(std::unordered_map<int, int>& a,
                                          std::unordered_map<int, int>& b) {
    auto pr = a.try_emplace(1, 2);
    auto old = std::exchange(pr, b.try_emplace(1, 2));
    (void)old;
    a.clear();
    return *pr.first;
}

int bad_exchange_pair_structured_binding(std::unordered_map<int, int>& a,
                                         std::unordered_map<int, int>& b) {
    auto pr = a.try_emplace(1, 2);
    auto [old_it, inserted] = std::exchange(pr, b.try_emplace(1, 2));
    (void)inserted;
    a.clear();
    return *old_it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_via_local_ref_alias_old(std::vector<int>& a, std::vector<int>& b) {
    int* p = a.data();
    auto& rp = p;
    auto old = std::exchange(rp, b.data());
    a.clear();
    return *old; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_exchange_via_local_ref_alias_new_survives_a_clear(std::vector<int>& a, std::vector<int>& b) {
    int* p = a.data();
    auto& rp = p;
    auto old = std::exchange(rp, b.data());
    (void)old;
    a.clear();
    return *p + *rp;
}

int bad_exchange_via_local_ref_alias_new(std::vector<int>& a, std::vector<int>& b) {
    int* p = a.data();
    auto& rp = p;
    auto old = std::exchange(rp, b.data());
    (void)old;
    b.clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_exchange_via_local_ref_alias_old_survives_b_clear(std::vector<int>& a, std::vector<int>& b) {
    int* p = a.data();
    auto& rp = p;
    auto old = std::exchange(rp, b.data());
    b.clear();
    return *old;
}

int bad_exchange_via_local_ptr_alias(std::vector<int>& a, std::vector<int>& b) {
    int* p = a.data();
    auto* pp = &p;
    auto old = std::exchange(*pp, b.data());
    a.clear();
    return *old; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_exchange_via_local_ptr_alias_new_survives_a_clear(std::vector<int>& a, std::vector<int>& b) {
    int* p = a.data();
    auto* pp = &p;
    auto old = std::exchange(*pp, b.data());
    (void)old;
    a.clear();
    return *p;
}

int bad_exchange_pair_via_ref_and_ptr(std::unordered_map<int, int>& a,
                                      std::unordered_map<int, int>& b) {
    auto pr = a.try_emplace(1, 2);
    auto& rpr = pr;
    auto old = std::exchange(rpr, b.try_emplace(1, 2));
    a.clear();
    return *old.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_pair_elem_field(std::unordered_map<int, int>& a,
                                 std::unordered_map<int, int>& b) {
    auto pr = a.try_emplace(1, 2);
    auto old_it = std::exchange(pr.first, b.begin());
    a.clear();
    return *old_it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_exchange_pair_elem_field_refreshed(std::unordered_map<int, int>& a,
                                          std::unordered_map<int, int>& b) {
    auto pr = a.try_emplace(1, 2);
    auto old_it = std::exchange(pr.first, b.begin());
    (void)old_it;
    a.clear();
    return *pr.first;
}

int bad_exchange_already_invalidated_iter_saved_and_used(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    a.clear();
    auto old = std::exchange(it, b.begin()); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return *old; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_already_invalidated_iter_direct_deref(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    a.clear();
    return *std::exchange(it, b.begin()); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_invalidated_in_arg1_direct_deref(std::vector<int>& a, std::vector<int>& b) {
    auto it = a.begin();
    return *std::exchange(it, (a.clear(), b.begin())); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_already_invalidated_pair_saved(std::unordered_map<int, int>& a,
                                                std::unordered_map<int, int>& b) {
    auto pr = a.try_emplace(1, 2);
    a.clear();
    auto old = std::exchange(pr, b.try_emplace(1, 2));
    return *old.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_exchange_already_invalidated_pair_refreshes_obj(std::unordered_map<int, int>& a,
                                                       std::unordered_map<int, int>& b) {
    auto pr = a.try_emplace(1, 2);
    a.clear();
    auto old = std::exchange(pr, b.try_emplace(1, 2));
    (void)old;
    return *pr.first;
}

int bad_exchange_already_invalidated_pair_direct_member(std::unordered_map<int, int>& a,
                                                        std::unordered_map<int, int>& b) {
    auto pr = a.try_emplace(1, 2);
    a.clear();
    return *std::exchange(pr, b.try_emplace(1, 2)).first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_already_invalidated_pair_direct_get(std::unordered_map<int, int>& a,
                                                     std::unordered_map<int, int>& b) {
    auto pr = a.try_emplace(1, 2);
    a.clear();
    return *std::get<0>(std::exchange(pr, b.try_emplace(1, 2))); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_ptr_ternary_cfg_join(std::vector<int>& a, std::vector<int>& b, bool cond) {
    int* p = a.data();
    int* old = cond ? std::exchange(p, b.data()) : nullptr;
    a.clear();
    return *old; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

// --- (2) Swapping pairs/tuples and tuple elements ---

int bad_std_swap_pair_x_invalidated_by_b(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    std::swap(x, y);
    b.clear();
    return *x.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_std_swap_pair_x_survives_a_clear(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    std::swap(x, y);
    a.clear();
    return *x.first;
}

int bad_std_swap_pair_y_invalidated_by_a(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    std::swap(x, y);
    a.clear();
    return *y.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_std_swap_pair_y_survives_b_clear(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    std::swap(x, y);
    b.clear();
    return *y.first;
}

int bad_member_swap_pair_x_invalidated_by_b(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    x.swap(y);
    b.clear();
    return *x.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_member_swap_pair_x_survives_a_clear(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    x.swap(y);
    a.clear();
    return *x.first;
}

int bad_member_swap_pair_y_invalidated_by_a(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    x.swap(y);
    a.clear();
    return *y.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_member_swap_pair_y_survives_b_clear(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    x.swap(y);
    b.clear();
    return *y.first;
}

int bad_swap_tuple_pair_get(std::vector<int>& a, std::vector<int>& b) {
    std::tuple_pair<std::vector<int>::iterator, bool> x{a.begin(), true};
    std::tuple_pair<std::vector<int>::iterator, bool> y{b.begin(), true};
    x.swap(y);
    b.clear();
    return *std::get<0>(x); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_swap_tuple_pair_get_survives_old_origin(std::vector<int>& a, std::vector<int>& b) {
    std::tuple_pair<std::vector<int>::iterator, bool> x{a.begin(), true};
    std::tuple_pair<std::vector<int>::iterator, bool> y{b.begin(), true};
    std::swap(x, y);
    a.clear();
    return *std::get<0>(x);
}

int bad_swap_pair_via_local_ref_alias(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    auto& rx = x;
    std::swap(rx, y);
    b.clear();
    return *x.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_swap_pair_via_local_ref_alias_old_origin_cleared(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    auto& rx = x;
    std::swap(rx, y);
    a.clear();
    return *x.first;
}

int bad_swap_pair_via_arrow_ptr_aliases(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    auto* px = &x;
    auto* py = &y;
    px->swap(*py);
    b.clear();
    return *x.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_swap_pair_via_arrow_ptr_aliases_old_origin_cleared(std::vector<int>& a,
                                                          std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    auto* px = &x;
    auto* py = &y;
    px->swap(*py);
    a.clear();
    return *x.first;
}

int bad_swap_pair_conditional_may_alias_weak_join(std::vector<int>& a,
                                                  std::vector<int>& b,
                                                  std::vector<int>& c,
                                                  bool cond) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    auto z = std::make_pair(c.begin(), true);
    auto* p = cond ? &x : &y;
    std::swap(*p, z);
    c.clear();
    return *x.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_swap_pair_conditional_may_alias_must_rhs_cleared(std::vector<int>& a,
                                                        std::vector<int>& b,
                                                        std::vector<int>& c,
                                                        bool cond) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    auto z = std::make_pair(c.begin(), true);
    auto* p = cond ? &x : &y;
    std::swap(*p, z);
    c.clear();
    return *z.first;
}

int ok_swap_pair_with_empty_clears_origin(std::vector<int>& a) {
    auto x = std::make_pair(a.begin(), true);
    std::pair<std::vector<int>::iterator, bool> empty{};
    std::swap(x, empty);
    a.clear();
    return *x.first;
}

int bad_swap_pair_with_empty_transfers_origin(std::vector<int>& a) {
    auto x = std::make_pair(a.begin(), true);
    std::pair<std::vector<int>::iterator, bool> empty{};
    std::swap(x, empty);
    a.clear();
    return *empty.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_swap_pair_transfers_already_invalidated(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    a.clear();
    std::swap(x, y);
    return *y.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_swap_pair_replaces_already_invalidated(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    a.clear();
    std::swap(x, y);
    return *x.first;
}

int bad_swap_pair_self_swap_keeps_origin(std::vector<int>& a) {
    auto x = std::make_pair(a.begin(), true);
    auto& rx = x;
    std::swap(x, x);
    x.swap(rx);
    a.clear();
    return *x.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_std_swap_pair_elements_x_first(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    std::swap(x.first, y.first);
    b.clear();
    return *x.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_std_swap_pair_elements_x_first_survives_a_clear(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    std::swap(x.first, y.first);
    a.clear();
    return *x.first;
}

int bad_std_swap_pair_elements_y_first(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    std::swap(x.first, y.first);
    a.clear();
    return *y.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_std_swap_pair_elements_y_first_survives_b_clear(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    std::swap(x.first, y.first);
    b.clear();
    return *y.first;
}

int bad_std_swap_same_pair_first_and_second(std::vector<int>& a, std::vector<int>& b) {
    auto p = std::make_pair(a.begin(), b.begin());
    std::swap(p.first, p.second);
    b.clear();
    return *p.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_std_swap_same_pair_first_and_second_old_origin(std::vector<int>& a, std::vector<int>& b) {
    auto p = std::make_pair(a.begin(), b.begin());
    std::swap(p.first, p.second);
    a.clear();
    return *p.first;
}

int bad_std_swap_pair_elem_with_plain_iter(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto it = b.begin();
    std::swap(x.first, it);
    a.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_member_swap_pair_string_view_elems(std::string& s1, std::string& s2) {
    auto x = std::make_pair(std::string_view(s1), 1);
    auto y = std::make_pair(std::string_view(s2), 2);
    x.first.swap(y.first);
    s2.clear();
    use_sv(x.first); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void ok_member_swap_pair_string_view_elems_old_origin(std::string& s1, std::string& s2) {
    auto x = std::make_pair(std::string_view(s1), 1);
    auto y = std::make_pair(std::string_view(s2), 2);
    x.first.swap(y.first);
    s1.clear();
    use_sv(x.first);
}

// =========================================================================
// Round-18 regressions:
//   (1) Preserve pre-reset move state on exceptional call edges
//   (2) Retain tuple-element identity when binding alias references/pointers
// =========================================================================

// --- (1) Exceptional edges preserving pre-restoration move state ---

void fill_unique_throwing([[clang::annotate("safecpp.out_param")]] std::unique_ptr<int>& out);
void fill_unique_ptr_throwing([[clang::annotate("safecpp.out_param")]] std::unique_ptr<int>* out);
bool fill_unique_throwing_bool([[clang::annotate("safecpp.out_param")]] std::unique_ptr<int>& out);
void fill_unique_from_moved([[clang::annotate("safecpp.out_param")]] std::unique_ptr<int>& out,
                            std::unique_ptr<int>&& src);
void fill_unique_noexcept([[clang::annotate("safecpp.out_param")]] std::unique_ptr<int>& out) noexcept;
std::unique_ptr<int> make_unique_throwing();

struct ThrowingOutFiller {
    void fill([[clang::annotate("safecpp.out_param")]] std::unique_ptr<int>& out) const;
    void fill_noexcept([[clang::annotate("safecpp.out_param")]] std::unique_ptr<int>& out) const noexcept;
    void operator()([[clang::annotate("safecpp.out_param")]] std::unique_ptr<int>& out) const;
};

struct ThrowingResettable {
    int val = 0;
    ThrowingResettable() = default;
    ThrowingResettable(const ThrowingResettable&) = default;
    ThrowingResettable(ThrowingResettable&& o) noexcept : val(o.val) { o.val = 0; }
    ThrowingResettable& operator=(const ThrowingResettable&) { return *this; }
    ThrowingResettable& operator=(ThrowingResettable&& o) {
        val = o.val;
        o.val = 0;
        return *this;
    }
    void reset(int v) { val = v; }
    int get() const { return val; }
};

struct NoexceptResettable {
    int val = 0;
    NoexceptResettable() = default;
    NoexceptResettable(const NoexceptResettable&) = default;
    NoexceptResettable(NoexceptResettable&& o) noexcept : val(o.val) { o.val = 0; }
    void reset(int v) noexcept { val = v; }
    int get() const { return val; }
};

void swap(ThrowingResettable& a, ThrowingResettable& b);

void bad_eh_out_param_throwing_restores_moved() {
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    (void)q;
    try {
        fill_unique_throwing(p);
    } catch (...) {
        use_int(*p); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_out_param_ptr_throwing_restores_moved() {
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    (void)q;
    try {
        fill_unique_ptr_throwing(&p);
    } catch (...) {
        use_int(*p); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_member_out_param_throwing_restores_moved(const ThrowingOutFiller& f) {
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    (void)q;
    try {
        f.fill(p);
    } catch (...) {
        use_int(*p); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_operator_out_param_throwing_restores_moved(const ThrowingOutFiller& f) {
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    (void)q;
    try {
        f(p);
    } catch (...) {
        use_int(*p); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_out_param_throwing_in_if_cond() {
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    (void)q;
    try {
        if (fill_unique_throwing_bool(p)) {
            use_int(*p);
        }
    } catch (...) {
        use_int(*p); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_move_then_out_param_throwing_in_same_try() {
    auto p = std::make_unique<int>(1);
    try {
        auto q = std::move(p);
        (void)q;
        fill_unique_throwing(p);
    } catch (...) {
        use_int(*p); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_out_param_throwing_and_consumes_move_arg() {
    auto p = std::make_unique<int>(1);
    auto q = std::make_unique<int>(2);
    auto tmp = std::move(p);
    (void)tmp;
    try {
        fill_unique_from_moved(p, std::move(q));
    } catch (...) {
        use_int(*p); // expected-warning {{use of object after std::move}}
        use_int(*q); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_container_invalidation_before_throwing_out_param(std::vector<int>& v) {
    auto it = v.begin();
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    (void)q;
    try {
        v.clear();
        fill_unique_throwing(p);
    } catch (...) {
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
        use_int(*p); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_assign_from_throwing_factory() {
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    (void)q;
    try {
        p = make_unique_throwing();
    } catch (...) {
        use_int(*p); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_throwing_copy_assign_restores_moved(const std::string& other) {
    std::string s("hello");
    auto q = std::move(s);
    (void)q;
    try {
        s = other;
    } catch (...) {
        use_cstr(s.c_str()); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_throwing_assign_method_restores_moved() {
    std::vector<int> v;
    v.push_back(1);
    auto q = std::move(v);
    (void)q;
    try {
        v.assign(4, 1);
    } catch (...) {
        use_int(v[0]); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_throwing_reset_method_restores_moved() {
    ThrowingResettable r;
    auto q = std::move(r);
    (void)q;
    try {
        r.reset(42);
    } catch (...) {
        use_int(r.get()); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_throwing_swap_preserves_pre_and_post_move() {
    ThrowingResettable a;
    ThrowingResettable b;
    auto q = std::move(a);
    (void)q;
    try {
        swap(a, b);
    } catch (...) {
        use_int(a.get()); // expected-warning {{use of object after std::move}}
        use_int(b.get()); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_throwing_exchange_restores_moved() {
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    (void)q;
    try {
        auto old = std::exchange(p, std::make_unique<int>(2)); // expected-warning {{use of object after std::move}}
        (void)old;
    } catch (...) {
        use_int(*p); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_nested_try_out_param_throwing() {
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    (void)q;
    try {
        try {
            fill_unique_throwing(p);
        } catch (int) {
            return;
        }
    } catch (...) {
        use_int(*p); // expected-warning {{use of object after std::move}}
    }
}

void ok_eh_normal_path_after_throwing_out_param() {
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    (void)q;
    try {
        fill_unique_throwing(p);
    } catch (...) {
        return;
    }
    use_int(*p);
}

void ok_eh_normal_path_after_throwing_assign(const std::string& other) {
    std::string s("hello");
    auto q = std::move(s);
    (void)q;
    try {
        s = other;
    } catch (...) {
        return;
    }
    use_cstr(s.c_str());
}

void ok_eh_noexcept_out_param_then_may_throw() {
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    (void)q;
    try {
        fill_unique_noexcept(p);
        may_throw();
    } catch (...) {
        use_int(*p);
    }
}

void ok_eh_noexcept_out_param_then_throw() {
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    (void)q;
    try {
        fill_unique_noexcept(p);
        throw 1;
    } catch (...) {
        use_int(*p);
    }
}

void ok_eh_noexcept_member_out_param_then_may_throw(const ThrowingOutFiller& f) {
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    (void)q;
    try {
        f.fill_noexcept(p);
        may_throw();
    } catch (...) {
        use_int(*p);
    }
}

void ok_eh_noexcept_reset_then_may_throw() {
    NoexceptResettable r;
    auto q = std::move(r);
    (void)q;
    try {
        r.reset(42);
        may_throw();
    } catch (...) {
        use_int(r.get());
    }
}

void ok_eh_noexcept_out_param_p_before_throwing_out_param_q() {
    auto p = std::make_unique<int>(1);
    auto q = std::make_unique<int>(2);
    auto tp = std::move(p);
    auto tq = std::move(q);
    (void)tp;
    (void)tq;
    try {
        fill_unique_noexcept(p);
        fill_unique_throwing(q);
    } catch (...) {
        use_int(*p);
        use_int(*q); // expected-warning {{use of object after std::move}}
    }
}

// --- (2) Tuple-element reference and pointer identity ---

int bad_tuple_elem_ref_rebind_invalidated(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& it = result.first;
    it = b.begin();
    b.clear();
    return *result.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_tuple_elem_ref_rebind_survives_old_origin(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& it = result.first;
    it = b.begin();
    a.clear();
    return *result.first;
}

int bad_tuple_elem_ref_reverse_mutate_invalidated(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& it = result.first;
    result.first = b.begin();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_tuple_elem_ref_reverse_mutate_survives_old_origin(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& it = result.first;
    result.first = b.begin();
    a.clear();
    return *it;
}

int bad_tuple_elem_ref_original_origin_invalidated(std::vector<int>& a) {
    auto result = std::make_pair(a.begin(), true);
    auto& it = result.first;
    a.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_tuple_elem_ref_overwrite_after_clear(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    a.clear();
    auto& it = result.first;
    it = b.begin();
    return *result.first;
}

int bad_tuple_elem_ref_bind_after_clear_and_read(std::vector<int>& a) {
    auto result = std::make_pair(a.begin(), true);
    a.clear();
    auto& it = result.first;
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tuple_elem_ref_whole_pair_reassign(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& it = result.first;
    result = std::make_pair(b.begin(), false);
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_tuple_elem_ref_whole_pair_reassign_old_origin(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& it = result.first;
    result = std::make_pair(b.begin(), false);
    a.clear();
    return *it;
}

int bad_tuple_elem_ref_whole_pair_swap(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    auto& it = x.first;
    std::swap(x, y);
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_tuple_elem_ref_whole_pair_swap_old_origin(std::vector<int>& a, std::vector<int>& b) {
    auto x = std::make_pair(a.begin(), true);
    auto y = std::make_pair(b.begin(), true);
    auto& it = x.first;
    std::swap(x, y);
    a.clear();
    return *it;
}

int bad_tuple_elem_ref_default_pair(std::vector<int>& b) {
    std::pair<std::vector<int>::iterator, bool> result{};
    auto& it = result.first;
    it = b.begin();
    b.clear();
    return *result.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tuple_elem_ref_std_get_rebind(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& it = std::get<0>(result);
    it = b.begin();
    b.clear();
    return *result.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_tuple_elem_ref_std_get_rebind_old_origin(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& it = std::get<0>(result);
    it = b.begin();
    a.clear();
    return *result.first;
}

int ok_tuple_elem_ref_std_get_overwrite_after_clear(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    a.clear();
    auto& it = std::get<0>(result);
    it = b.begin();
    return *std::get<0>(result);
}

int bad_tuple_pair_ref_std_get_rebind(std::vector<int>& a, std::vector<int>& b) {
    std::tuple_pair<std::vector<int>::iterator, bool> result{a.begin(), true};
    auto& it = std::get<0>(result);
    it = b.begin();
    b.clear();
    return *std::get<0>(result); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tuple_elem_ptr_rebind_invalidated(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto* pit = &result.first;
    *pit = b.begin();
    b.clear();
    return *result.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_tuple_elem_ptr_rebind_survives_old_origin(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto* pit = &result.first;
    *pit = b.begin();
    a.clear();
    return *result.first;
}

int bad_tuple_elem_ptr_reverse_mutate_invalidated(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto* pit = &result.first;
    result.first = b.begin();
    b.clear();
    return **pit; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_tuple_elem_ptr_reverse_mutate_survives_old_origin(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto* pit = &result.first;
    result.first = b.begin();
    a.clear();
    return **pit;
}

int bad_tuple_elem_ptr_std_get_rebind(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto* pit = &std::get<0>(result);
    *pit = b.begin();
    b.clear();
    return *result.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_tuple_elem_ptr_overwrite_after_clear(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    a.clear();
    auto* pit = &std::get<0>(result);
    *pit = b.begin();
    return *result.first;
}

void bad_tuple_elem_ptr_string_view_arrow(std::string& s1, std::string& s2) {
    auto p = std::make_pair(std::string_view(s1), 1);
    auto* psv = &p.first;
    p.first = std::string_view(s2);
    s2.clear();
    use_int(static_cast<int>(psv->size())); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tuple_elem_ref_swap_updates_pair(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& it = result.first;
    auto other = b.begin();
    std::swap(it, other);
    b.clear();
    return *result.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_tuple_elem_ref_swap_survives_old_origin(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& it = result.first;
    auto other = b.begin();
    std::swap(it, other);
    a.clear();
    return *result.first;
}

int bad_tuple_elem_ref_swap_transfers_to_other(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& it = result.first;
    auto other = b.begin();
    std::swap(it, other);
    a.clear();
    return *other; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tuple_elem_ptr_swap_updates_pair(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto* pit = &result.first;
    auto other = b.begin();
    std::swap(*pit, other);
    b.clear();
    return *result.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tuple_elem_ref_exchange_updates_pair(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& it = result.first;
    auto old = std::exchange(it, b.begin());
    (void)old;
    b.clear();
    return *result.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_tuple_elem_ref_exchange_survives_old_origin(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& it = result.first;
    auto old = std::exchange(it, b.begin());
    (void)old;
    a.clear();
    return *result.first;
}

int bad_tuple_elem_ref_exchange_old_invalidated(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& it = result.first;
    auto old = std::exchange(it, b.begin());
    a.clear();
    return *old; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tuple_elem_cond_ref_may_alias(std::vector<int>& a,
                                      std::vector<int>& b,
                                      std::vector<int>& c,
                                      bool cond) {
    auto r1 = std::make_pair(a.begin(), true);
    auto r2 = std::make_pair(b.begin(), true);
    auto& it = cond ? r1.first : r2.first;
    it = c.begin();
    c.clear();
    return *r1.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tuple_elem_cond_ref_keeps_old_origin(std::vector<int>& a,
                                             std::vector<int>& b,
                                             std::vector<int>& c,
                                             bool cond) {
    auto r1 = std::make_pair(a.begin(), true);
    auto r2 = std::make_pair(b.begin(), true);
    auto& it = cond ? r1.first : r2.first;
    it = c.begin();
    a.clear();
    return *r1.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_structured_binding_ref_rebind_invalidated(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& [it, ok] = result;
    (void)ok;
    it = b.begin();
    b.clear();
    return *result.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_structured_binding_ref_rebind_survives_old_origin(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& [it, ok] = result;
    (void)ok;
    it = b.begin();
    a.clear();
    return *result.first;
}

int bad_structured_binding_ref_reverse_mutate(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& [it, ok] = result;
    (void)ok;
    result.first = b.begin();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_structured_binding_ref_reverse_mutate_old_origin(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& [it, ok] = result;
    (void)ok;
    result.first = b.begin();
    a.clear();
    return *it;
}

int bad_structured_binding_ref_ptr_and_swap(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& [it, ok] = result;
    (void)ok;
    auto* pit = &it;
    *pit = b.begin();
    b.clear();
    return *result.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_structured_binding_by_value_stays_independent(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto [it, ok] = result;
    (void)ok;
    it = b.begin();
    b.clear();
    return *result.first;
}

int ok_tuple_elem_by_value_copy_stays_independent(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto it = result.first;
    it = b.begin();
    b.clear();
    return *result.first;
}

struct ThrowingOutCtor {
    explicit ThrowingOutCtor([[clang::annotate("safecpp.out_param")]] std::unique_ptr<int>& out);
};

void bad_eh_throwing_move_assign_preserves_both_states() {
    ThrowingResettable a;
    ThrowingResettable b;
    auto tmp = std::move(a);
    (void)tmp;
    try {
        a = std::move(b);
    } catch (...) {
        use_int(a.get()); // expected-warning {{use of object after std::move}}
        use_int(b.get()); // expected-warning {{use of object after std::move}}
    }
}

void bad_eh_throwing_out_ctor_before_may_throw() {
    auto p = std::make_unique<int>(1);
    auto q = std::move(p);
    (void)q;
    try {
        ThrowingOutCtor c(p);
        (void)c;
        may_throw();
    } catch (...) {
        use_int(*p); // expected-warning {{use of object after std::move}}
    }
}

int bad_tuple_elem_ref_branch_rebind(std::vector<int>& a, std::vector<int>& b, bool cond) {
    auto result = std::make_pair(a.begin(), true);
    auto& it = result.first;
    if (cond) {
        it = b.begin();
    }
    b.clear();
    return *result.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tuple_elem_ptr_branch_retarget(std::vector<int>& a,
                                       std::vector<int>& b,
                                       std::vector<int>& c,
                                       bool cond) {
    auto r1 = std::make_pair(a.begin(), true);
    auto r2 = std::make_pair(b.begin(), true);
    auto* pit = &r1.first;
    if (cond) {
        pit = &r2.first;
    }
    *pit = c.begin();
    c.clear();
    return *r1.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_copy_from_tuple_elem_ref_keeps_old_origin(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.begin(), true);
    auto& it = result.first;
    auto copy = it;
    it = b.begin();
    a.clear();
    return *copy; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tuple_elem_data_ptr_ref_rebind(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.data(), true);
    auto& ptr = result.first;
    ptr = b.data();
    b.clear();
    return *result.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_tuple_elem_data_ptr_ref_rebind_old_origin(std::vector<int>& a, std::vector<int>& b) {
    auto result = std::make_pair(a.data(), true);
    auto& ptr = result.first;
    ptr = b.data();
    a.clear();
    return *result.first;
}

// ============================================================================
// Round-19 regressions (PRRT_kwDOWaTJHM7KNpb5):
//   Distinguish pointer/reference-parameter pointees (caller-owned storage)
//   from function-local storage (local variables, by-value parameters, address
//   of the pointer parameter itself, or pointer parameters rebound to locals).
// ============================================================================

struct Item {
    int value;
};

struct OuterItem {
    Item inner;
};

struct [[clang::annotate("safecpp.borrow_guard")]] VecPtrHolder {
    std::vector<int>* vec_ptr;
};

std::vector<int>* get_external_vec_ptr();

// --- Negative (caller-owned / external storage: must NOT warn) ---

auto ok_capture_ptr_param_by_value(Item* p) {
    return [p] { return p->value; };
}

auto ok_capture_const_ptr_param_by_value(const Item* p) {
    return [p] { return p->value; };
}

auto ok_capture_vec_ptr_param_by_value(std::vector<int>* v) {
    return [v] { return v->size(); };
}

auto ok_capture_member_ptr_from_ptr_param(Item* p) {
    int* q = &p->value;
    return [q] { return *q; };
}

auto ok_capture_subobject_record_ptr_from_ptr_param(OuterItem* p) {
    Item* q = &p->inner;
    return [q] { return q->value; };
}

auto ok_capture_iter_from_vec_ptr_param(std::vector<int>* v) {
    auto it = v->begin();
    return [it] { return *it; };
}

auto ok_capture_iter_from_vec_ref_param(std::vector<int>& v) {
    auto it = v.begin();
    return [it] { return *it; };
}

auto ok_capture_elem_ptr_from_vec_ptr_param(std::vector<int>* v) {
    int* q = &(*v)[0];
    return [q] { return *q; };
}

auto ok_capture_sv_from_string_ptr_param(std::string* s) {
    std::string_view sv = *s;
    return [sv] { return sv; };
}

auto ok_capture_sv_from_string_ref_param(std::string& s) {
    std::string_view sv = s;
    return [sv] { return sv; };
}

auto ok_capture_copied_ptr_param(Item* p) {
    Item* q = p;
    return [q] { return q->value; };
}

auto ok_capture_ptr_param_rebound_back_to_external(Item* p, Item* ext) {
    Item local{1};
    p = &local;
    p = ext;
    return [p] { return p->value; };
}

auto ok_capture_iter_from_vec_ptr_param_before_rebind(std::vector<int>* v) {
    auto it = v->begin();
    std::vector<int> local_v;
    v = &local_v;
    return [it] { return *it; };
}

auto ok_capture_iter_from_local_external_vec_ptr() {
    std::vector<int>* v = get_external_vec_ptr();
    auto it = v->begin();
    return [it] { return *it; };
}

auto ok_capture_iter_through_ptr_field_of_by_value_holder(VecPtrHolder h) {
    auto it = h.vec_ptr->begin();
    return [it] { return *it; };
}

auto ok_capture_ptr_to_ref_param(Item& r) {
    Item* p = &r;
    return [p] { return p->value; };
}

auto ok_capture_member_ptr_from_ref_param(Item& r) {
    int* q = &r.value;
    return [q] { return *q; };
}

auto ok_capture_ref_param_local_ref_alias_before_ptr_rebind(Item* p) {
    Item local{1};
    Item& r = *p;
    p = &local;
    int* q = &r.value;
    return [q] { return *q; };
}

auto ok_capture_by_val_vec_ref_bound_to_ptr_param_before_rebind(std::vector<int>* v) {
    std::vector<int> local_v;
    std::vector<int>& r = *v;
    v = &local_v;
    return [r] { return r.size(); };
}

// --- Positive (borrows function-local storage: MUST warn) ---

auto bad_capture_member_ptr_from_by_value_param(Item x) {
    int* q = &x.value;
    return [q] { return *q; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_capture_ptr_to_by_value_param(Item x) {
    Item* q = &x;
    return [q] { return q->value; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_capture_ptr_param_reassigned_to_local(Item* p) {
    Item local{1};
    p = &local;
    return [p] { return p->value; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_capture_ptr_param_branch_reassigned_to_local(Item* p, bool cond) {
    Item local{1};
    if (cond) {
        p = &local;
    }
    return [p] { return p->value; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_capture_member_ptr_after_ptr_param_reassigned_to_local(Item* p) {
    Item local{1};
    p = &local;
    int* q = &p->value;
    return [q] { return *q; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_capture_addr_of_ptr_param_itself(Item* p) {
    Item** pp = &p;
    return [pp] { return (*pp)->value; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_capture_iter_from_by_value_vec_param(std::vector<int> v) {
    auto it = v.begin();
    return [it] { return *it; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_capture_elem_ptr_init_capture_from_by_value_vec_param(std::vector<int> v) {
    return [q = &v[0]] { return *q; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_capture_sv_from_by_value_string_param(std::string s) {
    std::string_view sv = s;
    return [sv] { return sv; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_capture_iter_after_vec_ptr_param_reassigned_to_local(std::vector<int>* v) {
    std::vector<int> local_v;
    v = &local_v;
    auto it = v->begin();
    return [it] { return *it; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// ============================================================================
// Round-20 regressions (PRRT_kwDOWaTJHM7KN_KL):
//   Preserve iterator origins, `is_iterator`, and invalidated state through
//   standard iterator adapter factories (`make_reverse_iterator`,
//   `make_move_iterator`, `make_const_iterator`, `make_counted_iterator`,
//   `inserter`), `.base()`, and `std::ranges::cdata`.
// ============================================================================

// --- Positive (must warn) ---

int bad_make_reverse_iterator_clear(std::vector<int>& v) {
    auto it = std::make_reverse_iterator(v.end());
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_move_iterator_clear(std::vector<int>& v) {
    auto it = std::make_move_iterator(v.begin());
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_reverse_iterator_base_clear(std::vector<int>& v) {
    auto it = std::make_reverse_iterator(v.end());
    auto b = it.base();
    v.clear();
    return *b; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_reverse_iterator_inline_base_clear(std::vector<int>& v) {
    auto b = std::make_reverse_iterator(v.end()).base();
    v.clear();
    return *b; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_move_iterator_base_ref_clear(std::vector<int>& v) {
    auto it = std::make_move_iterator(v.begin());
    auto b = it.base();
    v.clear();
    return *b; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_reverse_iterator_raw_ptr_base_clear(std::vector<int>& v) {
    auto it = std::make_reverse_iterator(v.data() + v.size());
    auto b = it.base();
    v.clear();
    return *b; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_const_iterator_clear(std::vector<int>& v) {
    auto it = std::make_const_iterator(v.begin());
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_const_iterator_base_clear(std::vector<int>& v) {
    auto it = std::make_const_iterator(v.begin());
    auto b = it.base();
    v.clear();
    return *b; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_counted_iterator_clear(std::vector<int>& v) {
    auto it = std::make_counted_iterator(v.begin(), 2);
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_counted_iterator_base_clear(std::vector<int>& v) {
    auto it = std::make_counted_iterator(v.begin(), 2);
    auto b = it.base();
    v.clear();
    return *b; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_move_iterator_unordered_map_rehash_arrow(
    std::unordered_map<int, std::pair<int, int>>& m) {
    auto it = std::make_move_iterator(m.begin());
    m.rehash(100);
    return it->second; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_move_iterator_unordered_map_rehash_deref(std::unordered_map<int, int>& m) {
    auto it = std::make_move_iterator(m.begin());
    m.rehash(100);
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_const_iterator_unordered_map_rehash(std::unordered_map<int, int>& m) {
    auto it = std::make_const_iterator(m.begin());
    m.rehash(100);
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_move_iterator_direct_deref_ref(std::vector<int>& v) {
    auto&& r = *std::make_move_iterator(v.begin());
    v.clear();
    return r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_reverse_iterator_direct_deref_ref(std::vector<int>& v) {
    int& r = *std::make_reverse_iterator(v.end());
    v.clear();
    return r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_move_iterator_arrow_field_ptr_clear(std::unordered_map<int, std::pair<int, int>>& m) {
    int* p = &std::make_move_iterator(m.begin())->second;
    m.clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_inserter_clear(std::vector<int>& v) {
    auto ins = std::inserter(v, v.end());
    v.clear();
    *ins = 1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_copy_inserter_clear(std::vector<int>& src, std::vector<int>& dst) {
    auto out = std::copy(src.begin(), src.end(), std::inserter(dst, dst.end()));
    dst.clear();
    *out = 1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_reverse_iterator_preserves_already_invalidated(std::vector<int>& v) {
    auto orig = v.end();
    v.clear();
    auto it = std::make_reverse_iterator(orig); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_reverse_iterator_base_preserves_already_invalidated(std::vector<int>& v) {
    auto it = std::make_reverse_iterator(v.end());
    v.clear();
    auto b = it.base(); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return *b; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_reverse_iterator_exchange_invalidated_in_arg1_direct_deref(std::vector<int>& a,
                                                                        std::vector<int>& b) {
    auto orig = a.end();
    return *std::make_reverse_iterator(std::exchange(orig, (a.clear(), b.end()))); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_reverse_iterator_exchange_base_direct_deref(std::vector<int>& a, std::vector<int>& b) {
    auto it = std::make_reverse_iterator(a.end());
    return *std::exchange(it, (a.clear(), std::make_reverse_iterator(b.end()))).base(); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_ranges_cdata_clear(std::vector<int>& v) {
    const int* p = std::ranges::cdata(v);
    v.clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_ranges_rbegin_and_crbegin_clear(std::vector<int>& v) {
    auto it1 = std::ranges::rbegin(v);
    auto it2 = std::ranges::crbegin(v);
    v.clear();
    return *it1 + *it2; // expected-warning 2 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_std_rbegin_and_cbegin_clear(std::vector<int>& v) {
    auto it1 = std::rbegin(v);
    auto it2 = std::cbegin(v);
    v.clear();
    return *it1 + *it2; // expected-warning 2 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_make_pair_adapted_iterators_clear(std::vector<int>& v) {
    auto pr = std::make_pair(std::make_reverse_iterator(v.end()),
                             std::make_move_iterator(v.begin()));
    v.clear();
    return *pr.first + *pr.second; // expected-warning 2 {{use of iterator, pointer, or view invalidated by container mutation}}
}

auto bad_escape_lambda_make_reverse_iterator_local() {
    std::vector<int> local;
    auto it = std::make_reverse_iterator(local.end());
    return [it] { return *it; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_escape_lambda_back_inserter_local() {
    std::vector<int> local;
    auto bi = std::back_inserter(local);
    return [bi]() mutable { *bi = 1; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// --- Negative (must NOT warn) ---

int ok_make_reverse_iterator_no_mutation(std::vector<int>& v) {
    auto it = std::make_reverse_iterator(v.end());
    return *it;
}

int ok_make_move_iterator_no_mutation(std::vector<int>& v) {
    auto it = std::make_move_iterator(v.begin());
    return *it;
}

int ok_make_reverse_iterator_base_no_mutation(std::vector<int>& v) {
    auto it = std::make_reverse_iterator(v.end());
    auto b = it.base();
    return *b;
}

int ok_make_const_iterator_no_mutation(std::vector<int>& v) {
    auto it = std::make_const_iterator(v.begin());
    return *it;
}

int ok_make_counted_iterator_no_mutation(std::vector<int>& v) {
    auto it = std::make_counted_iterator(v.begin(), 1);
    return *it;
}

int ok_make_move_iterator_arrow_field_ptr_survives_rehash(
    std::unordered_map<int, std::pair<int, int>>& m) {
    int* p = &std::make_move_iterator(m.begin())->second;
    m.rehash(100);
    return *p;
}

void ok_copy_back_inserter_not_invalidated_by_push_back(std::vector<int>& src,
                                                        std::vector<int>& dst) {
    auto out = std::copy(src.begin(), src.end(), std::back_inserter(dst));
    dst.push_back(1);
    *out = 2;
}

void ok_copy_front_inserter_not_invalidated_by_push_front(std::vector<int>& src,
                                                          std::deque<int>& dst) {
    auto out = std::copy(src.begin(), src.end(), std::front_inserter(dst));
    dst.push_front(1);
    *out = 2;
}

void ok_inserter_writes_without_external_mutation(std::vector<int>& v) {
    auto ins = std::inserter(v, v.end());
    *ins = 1;
    *ins = 2;
}

int ok_make_move_iterator_pointer_element_copied(std::vector<int*>& vp) {
    int* p = *std::make_move_iterator(vp.begin());
    vp.clear();
    return *p;
}

auto ok_escape_lambda_make_reverse_iterator_ref_param(std::vector<int>& v) {
    auto it = std::make_reverse_iterator(v.end());
    return [it] { return *it; };
}

auto ok_escape_lambda_back_inserter_ref_param(std::vector<int>& v) {
    auto bi = std::back_inserter(v);
    return [bi]() mutable { *bi = 1; };
}

// =========================================================================
// Round-21 tests: std::ranges::swap CPO state transfer
// =========================================================================

// --- Positive (MUST warn) ---

std::function<int()> bad_ranges_swap_fn_escapes() {
    int local = 42;
    std::function<int()> a, b;
    a = [&local] { return local; };
    b = [] { return 1; };
    std::ranges::swap(a, b);
    return b; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_ranges_swap_fn_to_out_param(std::function<int()>& out) {
    int local = 42;
    std::function<int()> a;
    a = [&local] { return local; };
    std::ranges::swap(a, out); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

int bad_ranges_swap_unique_ptr_transfers_moved() {
    std::unique_ptr<int> p1(new int(1));
    std::unique_ptr<int> p2(new int(2));
    auto taken = std::move(p1);
    (void)taken;
    std::ranges::swap(p1, p2);
    return *p2; // expected-warning {{use of object after std::move}}
}

int bad_ranges_swap_unique_ptr_reversed_transfers_moved() {
    std::unique_ptr<int> p1(new int(1));
    std::unique_ptr<int> p2(new int(2));
    auto taken = std::move(p1);
    (void)taken;
    std::ranges::swap(p2, p1);
    return *p2; // expected-warning {{use of object after std::move}}
}

int bad_ranges_swap_iterators_invalidated(std::vector<int>& a, std::vector<int>& b) {
    auto it1 = a.begin();
    auto it2 = b.begin();
    std::ranges::swap(it1, it2);
    b.clear();
    return *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_ranges_swap_using_decl_iterators_invalidated(std::vector<int>& a, std::vector<int>& b) {
    auto it1 = a.begin();
    auto it2 = b.begin();
    using std::ranges::swap;
    swap(it1, it2);
    b.clear();
    return *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_ranges_swap_pointers_invalidated(std::vector<int>& a, std::vector<int>& b) {
    int* p1 = &a[0];
    int* p2 = &b[0];
    std::ranges::swap(p1, p2);
    b.clear();
    return *p1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_ranges_swap_views_invalidated(std::string& a, std::string& b) {
    std::string_view sv1 = a;
    std::string_view sv2 = b;
    std::ranges::swap(sv1, sv2);
    b.push_back('!');
    use_sv(sv1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_ranges_swap_pair_iterators_invalidated(std::vector<int>& a, std::vector<int>& b) {
    std::pair<std::vector<int>::iterator, std::vector<int>::iterator> pair1{a.begin(), a.end()};
    std::pair<std::vector<int>::iterator, std::vector<int>::iterator> pair2{b.begin(), b.end()};
    std::ranges::swap(pair1, pair2);
    b.clear();
    return *pair1.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_ranges_swap_containers_invalidates_arg_then_clear(std::vector<int>& v1,
                                                           std::vector<int>& v2) {
    auto it = v2.begin();
    std::ranges::swap(v1, v2);
    v1.clear();
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_ranges_swap_containers_invalidates_first(std::vector<int>& v1, std::vector<int>& v2) {
    auto it = v1.begin();
    std::ranges::swap(v1, v2);
    use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_ranges_iter_swap_does_not_swap_iterator_origins(std::vector<int>& a, std::vector<int>& b) {
    auto it1 = a.begin();
    auto it2 = b.begin();
    std::ranges::iter_swap(it1, it2);
    a.clear();
    return *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

// --- Negative (must NOT warn) ---

std::function<int()> ok_ranges_swap_fn_safe() {
    int local = 42;
    std::function<int()> a, b;
    a = [&local] { return local; };
    b = [] { return 1; };
    std::ranges::swap(a, b);
    return a;
}

int ok_ranges_swap_unique_ptr_use_restored() {
    std::unique_ptr<int> p1(new int(1));
    std::unique_ptr<int> p2(new int(2));
    auto taken = std::move(p1);
    (void)taken;
    std::ranges::swap(p1, p2);
    return *p1;
}

int ok_ranges_swap_unique_ptr_reversed_use_restored() {
    std::unique_ptr<int> p1(new int(1));
    std::unique_ptr<int> p2(new int(2));
    auto taken = std::move(p1);
    (void)taken;
    std::ranges::swap(p2, p1);
    return *p1;
}

int ok_ranges_swap_iterators_safe(std::vector<int>& a, std::vector<int>& b) {
    auto it1 = a.begin();
    auto it2 = b.begin();
    std::ranges::swap(it1, it2);
    a.clear();
    return *it1;
}

int ok_ranges_swap_pointers_safe(std::vector<int>& a, std::vector<int>& b) {
    int* p1 = &a[0];
    int* p2 = &b[0];
    std::ranges::swap(p1, p2);
    a.clear();
    return *p1;
}

void ok_ranges_swap_views_safe(std::string& a, std::string& b) {
    std::string_view sv1 = a;
    std::string_view sv2 = b;
    std::ranges::swap(sv1, sv2);
    a.push_back('!');
    use_sv(sv1);
}

int ok_ranges_swap_pair_iterators_safe(std::vector<int>& a, std::vector<int>& b) {
    std::pair<std::vector<int>::iterator, std::vector<int>::iterator> pair1{a.begin(), a.end()};
    std::pair<std::vector<int>::iterator, std::vector<int>::iterator> pair2{b.begin(), b.end()};
    std::ranges::swap(pair1, pair2);
    a.clear();
    return *pair1.first;
}

void ok_ranges_swap_unrelated_container(std::vector<int>& v1,
                                        std::vector<int>& v2,
                                        std::vector<int>& v3) {
    auto it = v3.begin();
    std::ranges::swap(v1, v2);
    use_int(*it);
}

int ok_ranges_iter_swap_other_container_clear_safe(std::vector<int>& a, std::vector<int>& b) {
    auto it1 = a.begin();
    auto it2 = b.begin();
    std::ranges::iter_swap(it1, it2);
    b.clear();
    return *it1;
}

// =========================================================================
// Round-22 tests: preserve pointer-to-container/alias bindings across swap
// =========================================================================

// --- Positive (MUST warn) ---

int bad_swap_container_ptrs_vector_invalidated() {
    std::vector<int> a, b;
    auto* p = &a;
    auto* q = &b;
    std::swap(p, q);
    auto it = p->begin();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_ranges_swap_container_ptrs_vector_invalidated() {
    std::vector<int> a, b;
    auto* p = &a;
    auto* q = &b;
    std::ranges::swap(p, q);
    auto it = p->begin();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_swap_container_ptrs_string_invalidated() {
    std::string a = "hello";
    std::string b = "world";
    auto* p = &a;
    auto* q = &b;
    std::swap(p, q);
    std::string_view sv = *p;
    b.push_back('!');
    use_sv(sv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_swap_container_ptrs_map_invalidated() {
    std::map<int, int> a, b;
    auto* p = &a;
    auto* q = &b;
    std::swap(p, q);
    auto it = p->begin();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_swap_container_ptr_with_null_transfers_to_other() {
    std::vector<int> a;
    std::vector<int>* p = &a;
    std::vector<int>* q = nullptr;
    std::swap(p, q);
    auto it = q->begin();
    a.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_self_swap_container_ptr_preserved() {
    std::vector<int> a;
    auto* p = &a;
    std::swap(p, p);
    auto it = p->begin();
    a.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_swap_nested_container_ptr_preserves_inner() {
    std::vector<std::vector<int>> vv;
    std::vector<int> b;
    auto* p = &vv[0];
    auto* q = &b;
    std::swap(p, q);
    auto it = q->begin();
    vv[0].clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_swap_nested_container_ptr_preserves_outer_alias() {
    std::vector<std::vector<int>> vv;
    std::vector<int> b;
    auto* p = &vv[0];
    auto* q = &b;
    std::swap(p, q);
    vv.clear();
    return (*q)[0]; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_swap_iterator_ptrs_invalidated(std::vector<int>& a, std::vector<int>& b) {
    auto it1 = a.begin();
    auto it2 = b.begin();
    auto* pit1 = &it1;
    auto* pit2 = &it2;
    std::swap(pit1, pit2);
    b.clear();
    return **pit1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_ranges_swap_iterator_ptrs_invalidated(std::vector<int>& a, std::vector<int>& b) {
    auto it1 = a.begin();
    auto it2 = b.begin();
    auto* pit1 = &it1;
    auto* pit2 = &it2;
    std::ranges::swap(pit1, pit2);
    b.clear();
    return **pit1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_swap_conditional_container_ptrs_invalidated(bool cond) {
    std::vector<int> a, b, c;
    auto* p = &a;
    auto* q = &b;
    auto* r = &c;
    std::swap(cond ? p : q, r);
    auto it = p->begin();
    c.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

// --- Negative (must NOT warn) ---

int ok_swap_container_ptrs_other_cleared_safe() {
    std::vector<int> a, b;
    auto* p = &a;
    auto* q = &b;
    std::swap(p, q);
    auto it = p->begin();
    a.clear();
    return *it;
}

int ok_ranges_swap_container_ptrs_other_cleared_safe() {
    std::vector<int> a, b;
    auto* p = &a;
    auto* q = &b;
    std::ranges::swap(p, q);
    auto it = p->begin();
    a.clear();
    return *it;
}

int ok_swap_container_ptrs_does_not_invalidate_containers() {
    std::vector<int> a, b;
    auto it_a = a.begin();
    auto it_b = b.begin();
    auto* p = &a;
    auto* q = &b;
    std::swap(p, q);
    std::ranges::swap(p, q);
    return *it_a + *it_b;
}

int ok_swap_container_ptr_with_untracked_erases_old_binding(std::vector<int>*& ext) {
    std::vector<int> a;
    auto* p = &a;
    std::swap(p, ext);
    auto it = p->begin();
    a.clear();
    return *it;
}

int ok_swap_container_ptr_with_null_erases_old_binding() {
    std::vector<int> a;
    std::vector<int>* p = &a;
    std::vector<int>* q = nullptr;
    std::swap(p, q);
    auto it = p->begin();
    a.clear();
    return *it;
}

int ok_swap_iterator_ptrs_other_cleared_safe(std::vector<int>& a, std::vector<int>& b) {
    auto it1 = a.begin();
    auto it2 = b.begin();
    auto* pit1 = &it1;
    auto* pit2 = &it2;
    std::swap(pit1, pit2);
    a.clear();
    return **pit1;
}

int ok_swap_nested_container_ptr_other_cleared_safe() {
    std::vector<std::vector<int>> vv;
    std::vector<int> b;
    auto* p = &vv[0];
    auto* q = &b;
    std::swap(p, q);
    auto it = p->begin();
    vv.clear();
    return *it;
}

// ===========================================================================
// Built-in comma operator (`BO_Comma`) propagation vs overloaded `operator,`
// ===========================================================================

void comma_log_event();
void comma_consume_int(int);

struct CommaFieldElem {
    int x = 0;
};

struct CommaOverloadTag {
    int safe_val = 42;
    std::vector<int> other_vec;

    int* operator,(int*) { return &safe_val; }
    std::vector<int>* operator,(std::vector<int>*) { return &other_vec; }
};

struct FreeCommaTag {
    int safe_val = 7;
};

inline int* operator,(FreeCommaTag& tag, int*) { return &tag.safe_val; }

// --- Positive (must warn) ---

int bad_comma_vector_data_dangling() {
    std::vector<int> v;
    v.push_back(1);
    int* p = (comma_log_event(), v.data());
    v.clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_comma_nested_vector_data_dangling() {
    std::vector<int> v;
    v.push_back(1);
    int* p = (comma_log_event(), comma_log_event(), v.data());
    v.clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_comma_right_nested_vector_data_dangling() {
    std::vector<int> v;
    v.push_back(1);
    int* p = (comma_log_event(), (comma_log_event(), v.data()));
    v.clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_comma_element_ref_dangling() {
    std::vector<int> v;
    v.push_back(1);
    int& r = (comma_log_event(), v[0]);
    v.clear();
    return r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_comma_addr_of_element_dangling() {
    std::vector<int> v;
    v.push_back(1);
    int* p = &(comma_log_event(), v[0]);
    v.clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_comma_addr_of_subobject_dangling() {
    std::vector<CommaFieldElem> v;
    int* p = &(comma_log_event(), v[0].x);
    v.clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_comma_base_member_addr_of_dangling() {
    std::vector<CommaFieldElem> v;
    int* p = &((comma_log_event(), v[0]).x);
    v.clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_comma_iterator_dangling() {
    std::vector<int> v;
    v.push_back(1);
    auto it = (comma_log_event(), v.begin());
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_comma_string_view_dangling() {
    std::string s;
    std::string_view sv = (comma_log_event(), s);
    s.push_back('!');
    use_sv(sv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_comma_container_ptr_rhs_dangling() {
    std::vector<int> v;
    auto* vp = (comma_log_event(), &v);
    int* p = vp->data();
    v.clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_comma_container_ptr_mutate_dangling() {
    std::vector<int> v;
    auto* vp = (comma_log_event(), &v);
    int* p = v.data();
    vp->clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_comma_addr_of_container_dangling() {
    std::vector<int> v;
    auto* vp = &(comma_log_event(), v);
    int* p = vp->data();
    v.clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_comma_container_ref_dangling() {
    std::vector<int> v;
    auto& vr = (comma_log_event(), v);
    int* p = vr.data();
    v.clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_comma_tuple_binding_dangling() {
    std::map<int, int> m;
    auto [it, ok] = (comma_log_event(), m.try_emplace(1, 2));
    (void)ok;
    m.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

auto bad_comma_local_borrow_in_lambda() {
    int x = 1;
    int* p = (comma_log_event(), &x);
    return [p]() { return *p; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_comma_escaping_lambda_return() {
    int x = 1;
    return (comma_log_event(), [&x]() { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

int bad_comma_lhs_invalidated_alias_still_diagnosed() {
    std::vector<int> v;
    int* p = v.data();
    v.clear();
    auto& vr = (comma_consume_int(*p), v); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return static_cast<int>(vr.size());
}

int bad_comma_invalidated_elem_ref_rebound() {
    std::vector<int> v;
    int& r = v[0];
    v.clear();
    int& r2 = (comma_log_event(), r); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return r2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

std::size_t bad_comma_move_consumed() {
    std::vector<int> v;
    std::vector<int> v2 = (comma_log_event(), std::move(v));
    (void)v2;
    return v.size(); // expected-warning {{use of object after std::move}}
}

// --- Negative (must NOT warn) ---

int ok_comma_vector_data_not_invalidated() {
    std::vector<int> v;
    v.push_back(1);
    int* p = (comma_log_event(), v.data());
    return *p;
}

int ok_comma_lhs_mutates_before_rhs_acquires() {
    std::vector<int> v;
    int* p = (v.push_back(1), v.data());
    return *p;
}

int ok_comma_pointer_element_value_read_not_invalidated() {
    std::vector<int*> vp;
    int* p = (comma_log_event(), vp[0]);
    vp.clear();
    return *p;
}

int ok_comma_overloaded_member_operator_not_unwrapped() {
    std::vector<int> v;
    v.push_back(1);
    CommaOverloadTag tag;
    int* p = (tag, v.data());
    v.clear();
    return *p;
}

int ok_comma_overloaded_free_operator_not_unwrapped() {
    std::vector<int> v;
    v.push_back(1);
    FreeCommaTag tag;
    int* p = (tag, v.data());
    v.clear();
    return *p;
}

int ok_comma_overloaded_container_ptr_not_unwrapped() {
    std::vector<int> v;
    CommaOverloadTag tag;
    auto* vp = (tag, &v);
    int* p = vp->data();
    v.clear();
    return *p;
}

int ok_comma_rebind_alias_ptr_before_deref() {
    std::vector<int> v;
    auto it = v.begin();
    v.clear();
    auto* pit = (comma_log_event(), &it);
    *pit = v.begin();
    return **pit;
}

int ok_comma_addr_of_comma_alias_ptr_before_deref() {
    std::vector<int> v;
    auto it = v.begin();
    v.clear();
    auto* pit = &(comma_log_event(), it);
    *pit = v.begin();
    return **pit;
}

int ok_comma_rebind_alias_via_comma_lhs() {
    std::vector<int> v;
    auto it = v.begin();
    v.clear();
    (comma_log_event(), it) = v.begin();
    return *it;
}

int ok_comma_reset_moved_vector_via_comma_receiver() {
    std::vector<int> v;
    std::vector<int> v2 = std::move(v);
    (void)v2;
    (comma_log_event(), v).clear();
    return static_cast<int>(v.size());
}

// ===========================================================================
// Round-24 regressions:
//   1. PRRT_kwDOWaTJHM7KSLMc: Track moves selected by conditional expressions
//      (including weak UAM updates, constant-condition pruning, nested
//      conditional/comma branches, BinaryConditionalOperator, and container
//      invalidation).
//   2. PRRT_kwDOWaTJHM7KSLMn: Preserve alias origins, container pointers, and
//      local-borrow taint through assignment-expression results (built-in
//      BO_Assign, compound pointer arithmetic assignments, and overloaded
//      lvalue-returning operator=/operator+=/operator-=).
// ===========================================================================

void consume_uptr_rvalue(std::unique_ptr<int>&&);
int* g_assign_expr_ptr = nullptr;

// --- PRRT_kwDOWaTJHM7KSLMc: Positive (must warn) ---

int bad_cond_move_ctor_both_deref(bool flag) {
    auto p = std::make_unique<int>(1);
    auto r = std::make_unique<int>(2);
    auto q = flag ? std::move(p) : std::move(r);
    (void)q;
    return *p + *r; // expected-warning 2 {{use of object after std::move}}
}

int bad_cond_move_ctor_single_use(bool flag) {
    auto p = std::make_unique<int>(1);
    auto r = std::make_unique<int>(2);
    auto q = flag ? std::move(p) : std::move(r);
    (void)q;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_cond_move_assign_both_deref(bool flag) {
    auto p = std::make_unique<int>(1);
    auto r = std::make_unique<int>(2);
    std::unique_ptr<int> q;
    q = flag ? std::move(p) : std::move(r);
    (void)q;
    return *p + *r; // expected-warning 2 {{use of object after std::move}}
}

int bad_cond_move_rvalue_fn_arg(bool flag) {
    auto p = std::make_unique<int>(1);
    auto r = std::make_unique<int>(2);
    consume_uptr_rvalue(flag ? std::move(p) : std::move(r));
    return *p + *r; // expected-warning 2 {{use of object after std::move}}
}

int bad_cond_move_same_var_both_branches(bool flag) {
    auto p = std::make_unique<int>(1);
    auto q = flag ? std::move(p) : std::move(p);
    (void)q;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_cond_move_one_branch_temp(bool flag) {
    auto p = std::make_unique<int>(1);
    auto q = flag ? std::move(p) : std::unique_ptr<int>{};
    (void)q;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_cond_move_one_branch_rvalue_ref(bool flag, std::unique_ptr<int>&& ext) {
    auto p = std::make_unique<int>(1);
    auto q = flag ? std::move(p) : std::move(ext);
    (void)q;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_cond_move_nested_and_comma(bool f1, bool f2) {
    auto p = std::make_unique<int>(1);
    auto r = std::make_unique<int>(2);
    auto s = std::make_unique<int>(3);
    auto q = f1 ? (comma_log_event(), std::move(p))
                : (f2 ? std::move(r) : (comma_log_event(), std::move(s)));
    (void)q;
    return *p + *r + *s; // expected-warning 3 {{use of object after std::move}}
}

int bad_cond_move_const_true_moved_branch() {
    auto p = std::make_unique<int>(1);
    auto r = std::make_unique<int>(2);
    auto q = true ? std::move(p) : std::move(r);
    (void)q;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_cond_move_const_false_moved_branch() {
    auto p = std::make_unique<int>(1);
    auto r = std::make_unique<int>(2);
    auto q = false ? std::move(p) : std::move(r);
    (void)q;
    return *r; // expected-warning {{use of object after std::move}}
}

int bad_cond_move_container_invalidates_both(bool flag) {
    std::vector<int> v1, v2;
    auto it1 = v1.begin();
    auto it2 = v2.begin();
    auto v3 = flag ? std::move(v1) : std::move(v2);
    (void)v3;
    return *it1 + *it2; // expected-warning 2 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_cond_move_container_uam_both(bool flag) {
    std::vector<int> v1, v2;
    auto v3 = flag ? std::move(v1) : std::move(v2);
    (void)v3;
    return static_cast<int>(v1.size() + v2.size()); // expected-warning 2 {{use of object after std::move}}
}

int bad_cond_move_container_const_true_invalidates_live() {
    std::vector<int> v1, v2;
    auto it1 = v1.begin();
    auto v3 = true ? std::move(v1) : std::move(v2);
    (void)v3;
    return *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_binary_cond_move_both_deref() {
    auto p = std::make_unique<int>(1);
    auto r = std::make_unique<int>(2);
    auto q = std::move(p) ?: std::move(r);
    (void)q;
    return *p + *r; // expected-warning 2 {{use of object after std::move}}
}

// --- PRRT_kwDOWaTJHM7KSLMc: Negative (must NOT warn) ---

int ok_cond_move_reset_before_use(bool flag) {
    auto p = std::make_unique<int>(1);
    auto r = std::make_unique<int>(2);
    auto q = flag ? std::move(p) : std::move(r);
    (void)q;
    p.reset(new int(3));
    return *p;
}

int ok_cond_move_reassign_before_use(bool flag) {
    auto p = std::make_unique<int>(1);
    auto r = std::make_unique<int>(2);
    auto q = flag ? std::move(p) : std::move(r);
    (void)q;
    r = std::make_unique<int>(4);
    return *r;
}

int ok_cond_move_const_true_dead_branch_valid() {
    auto p = std::make_unique<int>(1);
    auto r = std::make_unique<int>(2);
    auto q = true ? std::move(p) : std::move(r);
    (void)q;
    return *r;
}

int ok_cond_move_const_false_dead_branch_valid() {
    auto p = std::make_unique<int>(1);
    auto r = std::make_unique<int>(2);
    auto q = false ? std::move(p) : std::move(r);
    (void)q;
    return *p;
}

int ok_cond_move_container_const_true_dead_branch_iter_valid() {
    std::vector<int> v1, v2;
    auto it2 = v2.begin();
    auto v3 = true ? std::move(v1) : std::move(v2);
    (void)v3;
    return *it2;
}

int ok_cond_move_const_false_dead_vec_not_moved() {
    std::vector<int> v1, v2;
    auto v3 = false ? std::move(v1) : std::move(v2);
    (void)v3;
    return static_cast<int>(v1.size());
}

// --- PRRT_kwDOWaTJHM7KSLMn: Positive (must warn) ---

int bad_assign_expr_vector_data_dangling() {
    std::vector<int> v;
    v.push_back(1);
    int* p = nullptr;
    int* q = (p = v.data());
    v.clear();
    return *q; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_assign_expr_chained_dangling() {
    std::vector<int> v;
    v.push_back(1);
    int* p = nullptr;
    int* q = nullptr;
    int* r = (q = p = v.data());
    v.clear();
    return *r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_assign_expr_iterator_dangling() {
    std::vector<int> v;
    v.push_back(1);
    std::vector<int>::iterator it1;
    auto it2 = (it1 = v.begin());
    v.clear();
    return *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_assign_expr_chained_iterator_dangling() {
    std::vector<int> v;
    v.push_back(1);
    std::vector<int>::iterator it1, it2;
    auto it3 = (it2 = it1 = v.begin());
    v.clear();
    return *it3; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_assign_expr_string_view_dangling() {
    std::string s;
    std::string_view sv1;
    std::string_view sv2 = (sv1 = s);
    s.push_back('!');
    use_sv(sv2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_assign_expr_container_ptr_dangling() {
    std::vector<int> v;
    std::vector<int>* vp1 = nullptr;
    auto* vp2 = (vp1 = &v);
    int* p = vp2->data();
    v.clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_assign_expr_container_ptr_mutate_dangling() {
    std::vector<int> v;
    std::vector<int>* vp1 = nullptr;
    auto* vp2 = (vp1 = &v);
    int* p = v.data();
    vp2->clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_assign_expr_comma_deref_ref_dangling() {
    std::vector<int> v;
    v.push_back(1);
    int* p = nullptr;
    int& r = (p = v.data(), *p);
    v.clear();
    return r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_assign_expr_direct_deref_ref_dangling() {
    std::vector<int> v;
    v.push_back(1);
    int* p = nullptr;
    int& r = *(p = v.data());
    v.clear();
    return r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_assign_expr_compound_ptr_add_dangling() {
    std::vector<int> v;
    v.push_back(1);
    int* p = v.data();
    int* q = (p += 1);
    v.clear();
    return *q; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_assign_expr_compound_iter_add_dangling() {
    std::vector<int> v;
    v.push_back(1);
    auto it1 = v.begin();
    auto it2 = (it1 += 1);
    v.clear();
    return *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_assign_expr_elem_ref_dangling() {
    std::vector<int> v;
    v.push_back(1);
    int& r = (v[0] = 42);
    v.clear();
    return r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_assign_expr_ptr_ref_dangling() {
    std::vector<int> v;
    v.push_back(1);
    int* p = nullptr;
    int*& rp = (p = v.data());
    v.clear();
    return *rp; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_assign_expr_global_lhs_dangling() {
    std::vector<int> v;
    v.push_back(1);
    int* q = (g_assign_expr_ptr = v.data());
    v.clear();
    return *q; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_assign_expr_container_view_lhs_cleared() {
    std::string s1, s2;
    std::string_view sv = (s1 = s2);
    s1.clear();
    use_sv(sv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

auto bad_assign_expr_local_borrow_in_lambda() {
    int x = 1;
    int* p = nullptr;
    int* q = (p = &x);
    return [q]() { return *q; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// --- PRRT_kwDOWaTJHM7KSLMn: Negative (must NOT warn) ---

int ok_assign_expr_vector_data_not_invalidated() {
    std::vector<int> v;
    v.push_back(1);
    int* p = nullptr;
    int* q = (p = v.data());
    return *q;
}

int ok_assign_expr_overwritten_with_safe_target() {
    std::vector<int> v;
    v.push_back(1);
    int safe = 42;
    int* p = v.data();
    int* q = (p = &safe);
    v.clear();
    return *q;
}

int ok_assign_expr_overwritten_with_other_container() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    int* p = a.data();
    int* q = (p = b.data());
    a.clear();
    return *q;
}

int ok_assign_expr_iterator_not_invalidated() {
    std::vector<int> v;
    v.push_back(1);
    std::vector<int>::iterator it1;
    auto it2 = (it1 = v.begin());
    return *it2;
}

int ok_assign_expr_compound_iter_add_not_invalidated() {
    std::vector<int> v;
    v.push_back(1);
    auto it1 = v.begin();
    auto it2 = (it1 += 1);
    return *it2;
}

void ok_assign_expr_container_view_rhs_cleared() {
    std::string s1, s2;
    std::string_view sv = (s1 = s2);
    s2.clear();
    use_sv(sv);
}

int ok_assign_expr_may_alias_lhs_other_cleared(bool cond) {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    int* p1 = a.data();
    int* p2 = b.data();
    int* q = ((cond ? p1 : p2) = b.data());
    a.clear();
    return *q;
}

int ok_assign_expr_ptr_ref_rebound() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    int* p = nullptr;
    int*& rp = (p = a.data());
    p = b.data();
    a.clear();
    return *rp;
}

auto ok_assign_expr_local_borrow_overwritten_with_param(int* ext) {
    int x = 1;
    int* p = &x;
    int* q = (p = ext);
    return [q]() { return *q; };
}

int ok_assign_expr_refreshes_invalidated_ptr() {
    std::vector<int> v;
    v.push_back(1);
    int* p = v.data();
    v.clear();
    v.push_back(2);
    int* q = (p = v.data());
    return *q;
}

int ok_assign_expr_refreshes_invalidated_iter() {
    std::vector<int> v;
    v.push_back(1);
    auto it1 = v.begin();
    v.clear();
    v.push_back(2);
    auto it2 = (it1 = v.begin());
    return *it2;
}

int ok_assign_expr_param_container_ptr_cleared_to_null(std::vector<int>* vp1) {
    auto* vp2 = (vp1 = nullptr);
    int* p = vp2->data();
    vp1->clear();
    return *p;
}

int bad_assign_expr_ptr_arithmetic_dangling() {
    std::vector<int> v;
    v.push_back(1);
    int* p = nullptr;
    int* q = (p = v.data()) + 1;
    v.clear();
    return *q; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_assign_expr_alias_ptr_dangling() {
    std::vector<int> v;
    v.push_back(1);
    auto it = v.begin();
    decltype(&it) pit1 = nullptr;
    auto* pit2 = (pit1 = &it);
    v.clear();
    return **pit2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_assign_expr_propagates_already_invalidated_ptr() {
    std::vector<int> v;
    v.push_back(1);
    int* p = v.data();
    v.clear();
    int* q = nullptr;
    int* r = (q = p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return *r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

// ============================================================================
// Round 25:
//   (1) PRRT_kwDOWaTJHM7KTC_u: Invalidate element aliases when container
//       adapters (std::queue, std::stack, std::priority_queue) pop / mutate,
//       and track top()/emplace() aliases accurately per underlying container.
//   (2) PRRT_kwDOWaTJHM7KTC_w: Preserve referent identity for reference-valued
//       tuple/pair elements (std::tie, std::forward_as_tuple, std::tuple<T&>,
//       std::pair<T&, ...>, structured bindings, whole-tuple assign, swaps).
// ============================================================================

template <typename T>
class [[clang::annotate("safecpp.allow_view_field")]] CustomRingBuf {
    T* buf_ = nullptr;
    std::size_t sz_ = 0;

public:
    T& front() { return buf_[0]; }
    const T& front() const { return buf_[0]; }
    T& back() { return buf_[sz_ - 1]; }
    const T& back() const { return buf_[sz_ - 1]; }
    void push_back(const T&) { ++sz_; }
    template <typename... Args>
    T& emplace_back(Args&&...) {
        ++sz_;
        return buf_[sz_ - 1];
    }
    template <typename R>
    void append_range(R&&) {
        ++sz_;
    }
    void pop_front() {
        if (sz_ > 0) --sz_;
    }
    void swap(CustomRingBuf& o) noexcept {
        auto* b = buf_;
        buf_ = o.buf_;
        o.buf_ = b;
    }
};

// --- PRRT_kwDOWaTJHM7KTC_u: Positive (must warn) ---

int bad_queue_front_pop_dangling() {
    std::queue<int> q;
    q.push(1);
    int& r = q.front();
    q.pop();
    return r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_queue_back_pop_dangling() {
    std::queue<int> q;
    q.push(1);
    int& r = q.back();
    q.pop();
    return r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_queue_emplace_pop_dangling() {
    std::queue<int> q;
    int& r = q.emplace(1);
    q.pop();
    return r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_queue_swap_dangling() {
    std::queue<int> q1, q2;
    q1.push(1);
    int& r = q1.front();
    q1.swap(q2);
    return r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_queue_nested_container_pop_dangling() {
    std::queue<std::vector<int>> q;
    std::vector<int> v;
    v.push_back(1);
    q.push(v);
    auto it = q.front().begin();
    q.pop();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_queue_custom_buf_push_emplace_push_range_dangling(const std::vector<int>& src) {
    std::queue<int, CustomRingBuf<int>> q;
    q.push(1);
    int& r1 = q.front();
    q.push(2);
    int& r2 = q.front();
    (void)q.emplace(3);
    int& r3 = q.front();
    q.push_range(src);
    return r1 + r2 + r3; // expected-warning 3 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_stack_top_pop_dangling() {
    std::stack<int> s;
    s.push(1);
    int& r = s.top();
    s.pop();
    return r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_stack_emplace_pop_dangling() {
    std::stack<int> s;
    int& r = s.emplace(1);
    s.pop();
    return r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_stack_swap_dangling() {
    std::stack<int> s1, s2;
    s1.push(1);
    int& r = s1.top();
    s1.swap(s2);
    return r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_stack_nested_container_pop_dangling() {
    std::stack<std::vector<int>> s;
    std::vector<int> v;
    v.push_back(1);
    s.push(v);
    auto it = s.top().begin();
    s.pop();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_stack_vector_backed_push_emplace_push_range_dangling(const std::vector<int>& src) {
    std::stack<int, std::vector<int>> s;
    s.push(1);
    int& r1 = s.top();
    s.push(2);
    int& r2 = s.top();
    (void)s.emplace(3);
    int& r3 = s.top();
    s.push_range(src);
    return r1 + r2 + r3; // expected-warning 3 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_priority_queue_top_pop_dangling() {
    std::priority_queue<int> pq;
    pq.push(1);
    const int& r = pq.top();
    pq.pop();
    return r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_priority_queue_top_push_emplace_push_range_swap_dangling(const std::vector<int>& src) {
    std::priority_queue<int> pq, pq2;
    pq.push(1);
    const int& r1 = pq.top();
    pq.push(2);
    const int& r2 = pq.top();
    pq.emplace(3);
    const int& r3 = pq.top();
    pq.push_range(src);
    const int& r4 = pq.top();
    pq.swap(pq2);
    return r1 + r2 + r3 + r4; // expected-warning 4 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_priority_queue_deque_backed_pop_and_push_dangling() {
    std::priority_queue<int, std::deque<int>> pq;
    pq.push(1);
    const int& r1 = pq.top();
    pq.push(2);
    const int& r2 = pq.top();
    pq.pop();
    return r1 + r2; // expected-warning 2 {{use of iterator, pointer, or view invalidated by container mutation}}
}

// --- PRRT_kwDOWaTJHM7KTC_u: Negative (must NOT warn) ---

int ok_queue_read_before_pop() {
    std::queue<int> q;
    q.push(1);
    int val = q.front();
    q.pop();
    return val;
}

int ok_queue_front_bound_after_pop() {
    std::queue<int> q;
    q.push(1);
    q.push(2);
    q.pop();
    int& r = q.front();
    return r;
}

int ok_queue_deque_and_list_push_preserve_ref(const std::vector<int>& src) {
    std::queue<int> q;
    q.push(1);
    int& r = q.front();
    q.push(2);
    (void)q.emplace(3);
    q.push_range(src);

    std::queue<int, std::list<int>> ql;
    ql.push(1);
    int& rl = ql.front();
    ql.push(2);
    (void)ql.emplace(3);
    return r + rl;
}

int ok_stack_deque_and_list_push_and_read_before_pop(const std::vector<int>& src) {
    std::stack<int> s;
    s.push(1);
    int& r = s.top();
    s.push(2);
    (void)s.emplace(3);
    s.push_range(src);
    int val = r;
    s.pop();
    int& r2 = s.top();

    std::stack<int, std::list<int>> sl;
    sl.push(1);
    int& rl = sl.top();
    sl.push(2);
    return val + r2 + rl;
}

int ok_priority_queue_read_before_pop_and_rebind_after() {
    std::priority_queue<int> pq;
    pq.push(1);
    pq.push(2);
    int val = pq.top();
    pq.pop();
    const int& r = pq.top();
    return val + r;
}

int ok_queue_raw_ptr_value_copy_before_pop(int* ext) {
    std::queue<int*> q;
    q.push(ext);
    int* p = q.front();
    q.pop();
    return *p;
}

// --- PRRT_kwDOWaTJHM7KTC_w: Positive (must warn) ---

int bad_tie_rebind_clears_new_target() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto refs = std::tie(it);
    std::get<0>(refs) = b.begin();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_forward_as_tuple_rebind_clears_new_target() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto refs = std::forward_as_tuple(it);
    std::get<0>(refs) = b.begin();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_direct_tuple_ref_ctor_rebind() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    std::tuple<decltype(it)&> refs(it);
    std::get<0>(refs) = b.begin();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_pair_ref_first_rebind() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    int n = 0;
    std::pair<decltype(it)&, int&> refs{it, n};
    refs.first = b.begin();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tie_direct_rebind_then_read_via_get() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto refs = std::tie(it);
    it = b.begin();
    b.clear();
    return *std::get<0>(refs); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tie_whole_tuple_assign_rebinds_referent() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto refs = std::tie(it);
    refs = std::make_tuple(b.begin());
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_temp_tie_assign_pair_rebinds_referents() {
    std::vector<int> a, b, c;
    a.push_back(1);
    b.push_back(2);
    c.push_back(3);
    auto it1 = a.begin();
    auto it2 = a.begin();
    std::tie(it1, it2) = std::make_pair(b.begin(), c.begin());
    b.clear();
    c.clear();
    return *it1 + *it2; // expected-warning 2 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_temp_tie_assign_map_emplace(std::map<int, int>& m) {
    auto it = m.end();
    bool ok = false;
    std::tie(it, ok) = m.emplace(1, 2);
    m.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_temp_tie_self_swap_assign() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it1 = a.begin();
    auto it2 = b.begin();
    std::tie(it1, it2) = std::tie(it2, it1);
    b.clear();
    return *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tie_swap_via_get() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it1 = a.begin();
    auto it2 = b.begin();
    auto refs = std::tie(it1);
    std::swap(std::get<0>(refs), it2);
    b.clear();
    return *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tie_tuple_member_swap() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it1 = a.begin();
    auto it2 = b.begin();
    auto r1 = std::tie(it1);
    auto r2 = std::tie(it2);
    r1.swap(r2);
    b.clear();
    return *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tie_structured_binding_rebinds_original() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it1 = a.begin();
    auto it2 = a.begin();
    auto [r0, r1] = std::tie(it1, it2);
    (void)r1;
    r0 = b.begin();
    b.clear();
    return *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tie_structured_binding_observes_direct_rebind() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto [r0] = std::tie(it);
    it = b.begin();
    b.clear();
    return *r0; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tie_container_ptr_rebind_and_deref() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    std::vector<int>* vp = &a;
    auto refs = std::tie(vp);
    std::get<0>(refs) = &b;
    auto it = vp->begin();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tie_container_ptr_direct_rebind_then_get_mutate() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    std::vector<int>* vp = &a;
    auto refs = std::tie(vp);
    vp = &b;
    auto it = b.begin();
    std::get<0>(refs)->clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tie_container_ref_mutate_via_get() {
    std::vector<int> a;
    a.push_back(1);
    auto it = a.begin();
    auto refs = std::tie(a);
    std::get<0>(refs).clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tie_container_ref_structured_binding() {
    std::vector<int> a;
    a.push_back(1);
    auto [ra] = std::tie(a);
    auto it = ra.begin();
    a.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tie_conditional_may_alias_weak_rebind(bool cond) {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it1 = a.begin();
    auto it2 = a.begin();
    auto refs = cond ? std::tie(it1) : std::tie(it2);
    std::get<0>(refs) = b.begin();
    b.clear();
    return *it1 + *it2; // expected-warning 2 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tie_conditional_weak_rebind_preserves_old_origin(bool cond) {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it1 = a.begin();
    auto it2 = a.begin();
    auto refs = cond ? std::tie(it1) : std::tie(it2);
    std::get<0>(refs) = b.begin();
    a.clear();
    return *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_tie_elem_ref_write_after_clear() {
    std::vector<int> v;
    v.push_back(1);
    auto refs = std::tie(v[0]);
    v.clear();
    std::get<0>(refs) = 42; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tie_unordered_map_rehash_preserves_is_iterator(std::unordered_map<int, int>& um) {
    auto it = um.begin();
    auto refs = std::tie(it);
    auto it2 = std::get<0>(refs);
    um.rehash(64);
    return *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tie_copied_ref_tuple_updates_origin() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto refs1 = std::tie(it);
    auto refs2 = refs1;
    std::get<0>(refs2) = b.begin();
    b.clear();
    return *std::get<0>(refs1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_tie_exchange_via_get_returns_old_and_rebinds() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto refs = std::tie(it);
    auto old = std::exchange(std::get<0>(refs), b.begin());
    a.clear();
    b.clear();
    return *old + *it; // expected-warning 2 {{use of iterator, pointer, or view invalidated by container mutation}}
}

// --- PRRT_kwDOWaTJHM7KTC_w: Negative (must NOT warn) ---

int ok_tie_rebind_clears_old_target() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto refs = std::tie(it);
    std::get<0>(refs) = b.begin();
    a.clear();
    return *it;
}

int ok_forward_as_tuple_rebind_clears_old_target() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto refs = std::forward_as_tuple(it);
    std::get<0>(refs) = b.begin();
    a.clear();
    return *it;
}

int ok_tie_direct_rebind_old_cleared_read_via_get() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto refs = std::tie(it);
    it = b.begin();
    a.clear();
    return *std::get<0>(refs);
}

int ok_tie_whole_tuple_assign_old_cleared() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto refs = std::tie(it);
    refs = std::make_tuple(b.begin());
    a.clear();
    return *it;
}

int ok_temp_tie_rebinds_previously_invalidated_iter(std::map<int, int>& m) {
    auto it = m.begin();
    m.clear();
    bool ok = false;
    std::tie(it, ok) = m.emplace(1, 2);
    return *it;
}

int ok_tie_rebind_previously_invalidated_iter_via_get() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto refs = std::tie(it);
    a.clear();
    std::get<0>(refs) = b.begin();
    return *it;
}

int ok_tie_swap_via_get_old_cleared() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it1 = a.begin();
    auto it2 = b.begin();
    auto refs = std::tie(it1);
    std::swap(std::get<0>(refs), it2);
    a.clear();
    return *it1;
}

int ok_tie_tuple_member_swap_old_cleared() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it1 = a.begin();
    auto it2 = b.begin();
    auto r1 = std::tie(it1);
    auto r2 = std::tie(it2);
    r1.swap(r2);
    a.clear();
    return *it1;
}

int ok_tie_structured_binding_rebind_old_cleared() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto [r0] = std::tie(it);
    r0 = b.begin();
    a.clear();
    return *it;
}

int ok_tie_structured_binding_direct_rebind_old_cleared() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto [r0] = std::tie(it);
    it = b.begin();
    a.clear();
    return *r0;
}

int ok_tie_container_ptr_rebind_old_cleared() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    std::vector<int>* vp = &a;
    auto refs = std::tie(vp);
    std::get<0>(refs) = &b;
    auto it = vp->begin();
    a.clear();
    return *it;
}

int ok_value_tuple_copy_from_tie_is_independent_snapshot() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto refs = std::tie(it);
    std::tuple<decltype(it)> val_t = refs;
    it = b.begin();
    b.clear();
    return *std::get<0>(val_t);
}

int ok_tie_ref_alias_to_invalidated_get_rebound_before_use() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto refs = std::tie(it);
    a.clear();
    auto& r = std::get<0>(refs);
    r = b.begin();
    return *it;
}

void bad_tie_string_view_whole_tuple_assign_from_string() {
    std::string s1 = "a", s2 = "b";
    std::string_view sv = s1;
    auto refs = std::tie(sv);
    refs = std::make_tuple(s2);
    s2.clear();
    use_sv(sv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void ok_tie_string_view_whole_tuple_assign_old_cleared() {
    std::string s1 = "a", s2 = "b";
    std::string_view sv = s1;
    auto refs = std::tie(sv);
    refs = std::make_tuple(s2);
    s1.clear();
    use_sv(sv);
}

int bad_tie_cond_local_and_param_weak_rebind(bool cond, std::vector<int>::iterator& ext_it) {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto refs = cond ? std::tie(it) : std::tie(ext_it);
    std::get<0>(refs) = b.begin();
    a.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_queue_string_view_pop_dangling() {
    std::queue<std::string> q;
    q.push(std::string("hello"));
    std::string_view sv = q.front();
    q.pop();
    use_sv(sv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

// ===========================================================================
// Round 26 (PRRT_kwDOWaTJHM7KTqUE): Track consuming moves through std::forward,
// std::move_if_noexcept, std::forward_like, and rvalue static_cast<T&&>
// ===========================================================================

void consume_uptr_by_val(std::unique_ptr<int>);
void observe_uptr_const_ref(const std::unique_ptr<int>&);
void observe_uptr_const_rref(const std::unique_ptr<int>&&);

struct ThrowingMoveBox {
    int val = 1;
    ThrowingMoveBox() = default;
    ThrowingMoveBox(const ThrowingMoveBox& o) : val(o.val) {}
    ThrowingMoveBox(ThrowingMoveBox&& o) : val(o.val) { o.val = 0; }
};

struct BaseForwardBox {
    std::unique_ptr<int> b;
    BaseForwardBox() = default;
    BaseForwardBox(BaseForwardBox&& o) noexcept : b(std::move(o.b)) {}
    BaseForwardBox& operator=(BaseForwardBox&& o) noexcept {
        b = std::move(o.b);
        return *this;
    }
};

struct DerivedForwardBox : BaseForwardBox {
    std::unique_ptr<int> d;
    DerivedForwardBox() = default;
    DerivedForwardBox(DerivedForwardBox&& o) noexcept
        : BaseForwardBox(std::move(o)), d(std::move(o.d)) {}
    DerivedForwardBox& operator=(DerivedForwardBox&& o) noexcept {
        BaseForwardBox::operator=(std::move(o));
        d = std::move(o.d);
        return *this;
    }
};

// --- Positive tests (must warn) ---

int bad_forward_move_ctor_exact_repro() {
    auto p = std::make_unique<int>(1);
    auto q = std::forward<decltype(p)>(p);
    (void)q;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_forward_rref_arg_move_ctor() {
    auto p = std::make_unique<int>(1);
    auto q = std::forward<std::unique_ptr<int>&&>(p);
    (void)q;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_forward_move_assign() {
    auto p = std::make_unique<int>(1);
    std::unique_ptr<int> q;
    q = std::forward<decltype(p)>(p);
    (void)q;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_forward_rvalue_and_by_value_calls() {
    auto p1 = std::make_unique<int>(1);
    consume_uptr_rvalue(std::forward<decltype(p1)>(p1));
    auto p2 = std::make_unique<int>(2);
    consume_uptr_by_val(std::forward<decltype(p2)>(p2));
    return *p1 + *p2; // expected-warning 2 {{use of object after std::move}}
}

int bad_forward_cond_both_branches(bool flag) {
    auto p = std::make_unique<int>(1);
    auto r = std::make_unique<int>(2);
    auto q = flag ? std::forward<decltype(p)>(p) : std::forward<decltype(r)>(r);
    (void)q;
    return *p + *r; // expected-warning 2 {{use of object after std::move}}
}

int bad_forward_cond_inside_forward(bool flag) {
    auto p = std::make_unique<int>(1);
    auto r = std::make_unique<int>(2);
    auto q = std::forward<decltype(p)>(flag ? p : r);
    (void)q;
    return *p + *r; // expected-warning 2 {{use of object after std::move}}
}

int bad_forward_comma_expr() {
    auto p = std::make_unique<int>(1);
    auto q = (comma_log_event(), std::forward<decltype(p)>(p));
    (void)q;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_forward_nested_move() {
    auto p = std::make_unique<int>(1);
    auto q = std::forward<decltype(p)>(std::move(p));
    (void)q;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_forward_via_rvalue_ref_alias() {
    auto p = std::make_unique<int>(1);
    auto&& r = std::forward<decltype(p)>(p);
    auto q = std::forward<decltype(r)>(r);
    (void)q;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_forward_container_move_ctor_invalidates_iter() {
    std::vector<int> v;
    v.push_back(1);
    auto it = v.begin();
    std::vector<int> v2 = std::forward<std::vector<int>>(v);
    (void)v2;
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_forward_container_move_assign_invalidates_iter() {
    std::vector<int> v;
    v.push_back(1);
    auto it = v.begin();
    std::vector<int> v2;
    v2 = std::forward<std::vector<int>>(v);
    (void)v2;
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_forward_container_cond_invalidates_both(bool flag) {
    std::vector<int> v1, v2;
    auto it1 = v1.begin();
    auto it2 = v2.begin();
    auto v3 = flag ? std::forward<std::vector<int>>(v1) : std::forward<std::vector<int>>(v2);
    (void)v3;
    return *it1 + *it2; // expected-warning 2 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_static_cast_rref_move_ctor() {
    auto p = std::make_unique<int>(1);
    auto q = static_cast<std::unique_ptr<int>&&>(p);
    (void)q;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_static_cast_rref_container_invalidates_iter() {
    std::vector<int> v;
    v.push_back(1);
    auto it = v.begin();
    std::vector<int> v2 = static_cast<std::vector<int>&&>(v);
    (void)v2;
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_move_if_noexcept_nothrow_uam_and_container() {
    auto p = std::make_unique<int>(1);
    auto q = std::move_if_noexcept(p);
    (void)q;
    std::vector<int> v;
    v.push_back(1);
    auto it = v.begin();
    std::vector<int> v2 = std::move_if_noexcept(v);
    (void)v2;
    return *p + *it; // expected-warning {{use of object after std::move}} expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_forward_like_rvalue_uam() {
    auto p = std::make_unique<int>(1);
    auto q = std::forward_like<int>(p);
    (void)q;
    return *p; // expected-warning {{use of object after std::move}}
}

template <class T>
int bad_generic_forward_uptr_sink(T&& x) {
    auto q = std::forward<T>(x);
    (void)q;
    return *x; // expected-warning {{use of object after std::move}}
}

int trigger_bad_generic_forward_uptr_sink() {
    auto p = std::make_unique<int>(7);
    return bad_generic_forward_uptr_sink(std::move(p));
}

template <class T>
int bad_generic_forward_vec_sink(T&& v) {
    auto it = v.begin();
    auto v2 = std::forward<T>(v);
    (void)v2;
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int trigger_bad_generic_forward_vec_sink() {
    std::vector<int> v;
    v.push_back(1);
    return bad_generic_forward_vec_sink(std::move(v));
}

// --- Negative tests (must NOT warn) ---

void ok_forward_lvalue_ref_copy_ctor() {
    std::string s("hello");
    std::string copy1 = std::forward<std::string&>(s);
    std::string copy2 = std::forward<const std::string&>(s);
    (void)copy1;
    (void)copy2;
    use_cstr(s.c_str());
}

int ok_forward_lvalue_ref_container_preserves_iter() {
    std::vector<int> v;
    v.push_back(1);
    auto it = v.begin();
    std::vector<int> copy = std::forward<std::vector<int>&>(v);
    (void)copy;
    return *it;
}

int ok_forward_standalone_unused() {
    auto p = std::make_unique<int>(1);
    (void)std::forward<decltype(p)>(p);
    return *p;
}

int ok_forward_const_observers_do_not_consume() {
    auto p = std::make_unique<int>(1);
    observe_uptr_const_ref(std::forward<decltype(p)>(p));
    observe_uptr_const_rref(std::forward<decltype(p)>(p));
    return *p;
}

int ok_forward_rvalue_ref_binding_not_consumed() {
    auto p = std::make_unique<int>(1);
    auto&& r = std::forward<decltype(p)>(p);
    (void)r;
    return *p;
}

void ok_static_cast_standalone_and_lvalue_copy() {
    std::string s("hello");
    (void)static_cast<std::string&&>(s);
    std::string copy = static_cast<std::string&>(s);
    (void)copy;
    use_cstr(s.c_str());
}

int ok_move_if_noexcept_throwing_move_copies() {
    ThrowingMoveBox b;
    ThrowingMoveBox c = std::move_if_noexcept(b);
    (void)c;
    return b.val;
}

void ok_forward_like_lvalue_and_const_do_not_consume() {
    std::string s("hello");
    std::string c1 = std::forward_like<int&>(s);
    std::string c2 = std::forward_like<const int>(s);
    (void)c1;
    (void)c2;
    use_cstr(s.c_str());
}

template <class T>
int ok_generic_forward_str_lvalue_only(T&& s) {
    auto q = std::forward<T>(s);
    (void)q;
    return static_cast<int>(s.size());
}

int trigger_ok_generic_forward_str_lvalue_only() {
    std::string s("hello");
    return ok_generic_forward_str_lvalue_only(s);
}

template <class T>
int ok_generic_forward_vec_lvalue_only(T&& v) {
    auto it = v.begin();
    auto v2 = std::forward<T>(v);
    (void)v2;
    return *it;
}

int trigger_ok_generic_forward_vec_lvalue_only() {
    std::vector<int> v;
    v.push_back(1);
    return ok_generic_forward_vec_lvalue_only(v);
}

int ok_forward_cond_const_true_untouched_branch() {
    auto p = std::make_unique<int>(1);
    auto r = std::make_unique<int>(2);
    auto q = true ? std::forward<decltype(p)>(p) : std::forward<decltype(r)>(r);
    (void)q;
    return *r;
}

int ok_forward_reassigned_before_use() {
    auto p = std::make_unique<int>(1);
    auto q = std::forward<decltype(p)>(p);
    (void)q;
    p = std::make_unique<int>(2);
    return *p;
}

int ok_forward_mixed_cond_lvalue_branch_stays_valid(bool flag) {
    std::string a("a");
    std::string b("b");
    std::string c = flag ? std::forward<std::string>(a) : std::forward<std::string&>(b);
    (void)c;
    return static_cast<int>(b.size());
}

int ok_derived_move_ctor_and_assign_valid() {
    DerivedForwardBox a;
    a.b = std::make_unique<int>(1);
    a.d = std::make_unique<int>(2);
    DerivedForwardBox b(std::move(a));
    DerivedForwardBox c;
    c = std::move(b);
    return *c.b + *c.d;
}

// =========================================================================
// PR #25 round 27: std::as_const, std::launder, std::to_address identity
// wrapper propagation (container identity, alias origins, local borrows,
// and non-consuming semantics).
// =========================================================================

int bad_as_const_vector_begin_clear() {
    std::vector<int> v;
    v.push_back(1);
    auto it = std::as_const(v).begin();
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_as_const_vector_data_clear() {
    std::vector<int> v;
    v.push_back(1);
    const int* p = std::as_const(v).data();
    v.clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_as_const_vector_subscript_clear() {
    std::vector<int> v;
    v.push_back(1);
    const int& r = std::as_const(v)[0];
    v.clear();
    return r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_as_const_string_view_mutate() {
    std::string s("hello");
    std::string_view sv = std::as_const(s);
    s.push_back('!');
    use_sv(sv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_as_const_span_clear() {
    std::vector<int> v;
    v.push_back(1);
    std::span<const int> sp(std::as_const(v));
    v.clear();
    return sp[0]; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_as_const_iter_copy_clear() {
    std::vector<int> v;
    v.push_back(1);
    auto it = v.begin();
    auto it2 = std::as_const(it);
    v.clear();
    return *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_as_const_addr_of_vec_clear() {
    std::vector<int> v;
    v.push_back(1);
    const auto* vp = &std::as_const(v);
    auto it = vp->begin();
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_as_const_ptr_preserves_tracking() {
    std::vector<int> v;
    v.push_back(1);
    auto* vp = &v;
    (void)std::as_const(vp);
    auto it1 = vp->begin();
    auto it2 = std::as_const(vp)->begin();
    v.clear();
    return *it1 + *it2; // expected-warning 2 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_as_const_tuple_get_clear() {
    std::vector<int> v;
    v.push_back(1);
    auto tup = std::make_pair(v.begin(), 0);
    v.clear();
    return *std::get<0>(std::as_const(tup)); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_as_const_tie_container_get_clear() {
    std::vector<int> v;
    v.push_back(1);
    auto t = std::tie(v);
    auto it = std::get<0>(std::as_const(t)).begin();
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_as_const_std_begin_clear() {
    std::vector<int> v;
    v.push_back(1);
    auto it = std::begin(std::as_const(v));
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_as_const_range_for_mutate() {
    std::vector<int> v;
    v.push_back(1);
    for (const auto& x : std::as_const(v)) {
        v.push_back(2);
        return x; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    return 0;
}

auto bad_as_const_local_addr_escape() {
    int x = 1;
    const int* p = &std::as_const(x);
    return [p]() { return *p; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_as_const_local_string_view_escape() {
    std::string s("hi");
    std::string_view sv = std::as_const(s);
    return [sv]() { return sv; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_as_const_ref_lambda_async_escape() {
    int x = 1;
    auto fn = [&x]() { return x; };
    std::async(std::as_const(fn)); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

int bad_launder_data_ptr_clear() {
    std::vector<int> v;
    v.push_back(1);
    int* p = std::launder(v.data());
    v.clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_launder_container_ptr_clear() {
    std::vector<int> v;
    v.push_back(1);
    auto* vp = std::launder(&v);
    auto it = vp->begin();
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_to_address_iter_clear() {
    std::vector<int> v;
    v.push_back(1);
    int* p = std::to_address(v.begin());
    v.clear();
    return *p; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_to_address_container_ptr_clear() {
    std::vector<int> v;
    v.push_back(1);
    auto* vp = std::to_address(&v);
    auto it = vp->begin();
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_as_const_vector_not_invalidated() {
    std::vector<int> v;
    v.push_back(1);
    auto it = std::as_const(v).begin();
    const int* p = std::as_const(v).data();
    const int& r = std::as_const(v)[0];
    return *it + *p + r;
}

int ok_as_const_does_not_trigger_uam() {
    auto p = std::make_unique<int>(1);
    observe_uptr_const_ref(std::as_const(p));
    const auto& r = std::as_const(p);
    std::string s("hello");
    std::string copy1 = std::as_const(s);
    std::string copy2 = std::move(std::as_const(s));
    (void)copy1;
    (void)copy2;
    use_cstr(s.c_str());
    return *p + *r;
}

int ok_as_const_range_for_read_only() {
    std::vector<int> v;
    v.push_back(1);
    int sum = 0;
    for (const auto& x : std::as_const(v)) {
        sum += x;
    }
    return sum;
}

int ok_to_address_deque_push_back_preserves_pointer() {
    std::deque<int> d;
    d.push_back(1);
    int* p = std::to_address(d.begin());
    d.push_back(2);
    return *p;
}

int bad_as_const_ref_to_container_clear() {
    std::vector<int> v;
    v.push_back(1);
    const auto& cr = std::as_const(v);
    auto it = cr.begin();
    v.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_as_const_nested_vec_elem_clear() {
    std::vector<std::vector<int>> vv;
    vv.push_back(std::vector<int>());
    auto it = std::as_const(vv)[0].begin();
    vv[0].clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_as_const_ref_to_iter_clear() {
    std::vector<int> v;
    v.push_back(1);
    auto it = v.begin();
    const auto& rit = std::as_const(it);
    v.clear();
    return *rit; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_as_const_ref_to_iter_rebound_before_use() {
    std::vector<int> v;
    v.push_back(1);
    auto it = v.begin();
    const auto& rit = std::as_const(it);
    v.clear();
    v.push_back(2);
    it = v.begin();
    return *rit;
}

auto bad_launder_local_addr_escape() {
    int x = 1;
    int* p = std::launder(&x);
    return [p]() { return *p; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// --- Round 28 regressions: PRRT_kwDOWaTJHM7KUW1W (structural iterator evidence) ---

struct Writer {
    std::vector<int> values;
};

struct Splitter {
    std::vector<int> values;
};

struct Limiter {
    std::vector<int> values;
};

struct Waiter {
    std::vector<int> values;
};

struct IterHolder {
    std::vector<int> values;
};

struct MatrixWriter {
    std::vector<int> values;
    MatrixWriter operator*(const MatrixWriter&) const { return MatrixWriter{}; }
    MatrixWriter& operator++() { return *this; }
};

struct BaseIteratorTag {
    struct tag {};
    using iterator_category = tag;
};

struct [[clang::annotate("safecpp.allow_view_field")]] DerivedTaggedCursor : BaseIteratorTag {
    int* p = nullptr;
    int& operator*() const { return *p; }
};

struct [[clang::annotate("safecpp.allow_view_field")]] CustomCursor {
    int* p = nullptr;
    int& operator*() const { return *p; }
    CustomCursor& operator++() {
        ++p;
        return *this;
    }
};

struct [[clang::annotate("safecpp.allow_view_field")]] CustomCursorContainer {
    int* buf = nullptr;
    CustomCursor begin() { return CustomCursor{buf}; }
    DerivedTaggedCursor cbegin() { return DerivedTaggedCursor{{}, buf}; }
    void clear() {}
};

int bad_writer_moved_container_invalidation() {
    Writer w;
    w.values.push_back(1);
    auto it = w.values.begin();
    Writer dst(std::move(w));
    dst.values.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_splitter_moved_container_invalidation() {
    Splitter s;
    s.values.push_back(1);
    auto it = s.values.begin();
    Splitter dst(std::move(s));
    dst.values.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_limiter_waiter_iterholder_moved_invalidation() {
    Limiter l;
    l.values.push_back(1);
    auto it_l = l.values.begin();
    Limiter l_dst(std::move(l));
    l_dst.values.clear();

    Waiter wt;
    wt.values.push_back(2);
    auto it_w = wt.values.begin();
    Waiter w_dst(std::move(wt));
    w_dst.values.clear();

    IterHolder ih;
    ih.values.push_back(3);
    auto it_h = ih.values.begin();
    IterHolder h_dst(std::move(ih));
    h_dst.values.clear();

    return *it_l + *it_w + *it_h; // expected-warning 3 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_matrix_writer_binary_star_not_iterator() {
    MatrixWriter m;
    m.values.push_back(1);
    auto it = m.values.begin();
    MatrixWriter dst(std::move(m));
    dst.values.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_writer_copy_does_not_invalidate() {
    Writer w;
    w.values.push_back(1);
    auto it = w.values.begin();
    Writer copy(w);
    copy.values.clear();
    return *it;
}

int ok_structural_iterator_move_preserves_valid_origin() {
    CustomCursorContainer c;
    auto it = c.begin();
    auto it2 = std::move(it);
    auto dit = c.cbegin();
    auto dit2 = std::move(dit);
    return *it2 + *dit2;
}

int bad_structural_iterator_move_then_clear() {
    CustomCursorContainer c;
    auto it = c.begin();
    auto it2 = std::move(it);
    auto dit = c.cbegin();
    auto dit2 = std::move(dit);
    c.clear();
    return *it2 + *dit2; // expected-warning 2 {{use of iterator, pointer, or view invalidated by container mutation}}
}

// --- Round 28 regressions: PRRT_kwDOWaTJHM7KUW1f (std::vector<bool>::reference proxy) ---

bool bad_vec_bool_subscript_reserve_read() {
    std::vector<bool> v;
    v.push_back(true);
    auto bit = v[0];
    v.reserve(v.capacity() + 1);
    return bit; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

bool bad_vec_bool_proxy_copy_clear_read() {
    std::vector<bool> v;
    v.push_back(true);
    auto bit = v[0];
    auto bit2 = bit;
    v.clear();
    return bit2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_vec_bool_proxy_write_after_clear() {
    std::vector<bool> v;
    v.push_back(true);
    auto bit = v[0];
    v.clear();
    bit = false; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_vec_bool_proxy_write_after_reserve() {
    std::vector<bool> v;
    v.push_back(true);
    auto bit = v[0];
    v.reserve(v.capacity() + 1);
    bit = false; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

bool bad_vec_bool_proxy_write_before_reserve_then_read() {
    std::vector<bool> v;
    v.push_back(true);
    auto bit = v[0];
    bit = false;
    v.reserve(v.capacity() + 1);
    return bit; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

bool bad_vec_bool_front_back_at_iter_deref_reserve() {
    std::vector<bool> v;
    v.push_back(true);
    auto f = v.front();
    auto b = v.back();
    auto a = v.at(0);
    auto it = v.begin();
    auto d = *it;
    v.reserve(v.capacity() + 1);
    return f || b || a || d; // expected-warning 4 {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_vec_bool_proxy_ref_and_ptr_write_after_clear() {
    std::vector<bool> v;
    v.push_back(true);
    auto bit = v[0];
    auto& rbit = bit;
    auto* pbit = &bit;
    v.clear();
    rbit = false; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    *pbit = true; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

bool bad_vec_bool_proxy_assign_from_other_keeps_lhs_origin() {
    std::vector<bool> v1;
    std::vector<bool> v2;
    v1.push_back(true);
    v2.push_back(false);
    auto b1 = v1[0];
    auto b2 = v2[0];
    b1 = b2;
    v1.clear();
    return b1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

bool ok_vec_bool_proxy_assign_from_other_not_invalidated_by_rhs_clear() {
    std::vector<bool> v1;
    std::vector<bool> v2;
    v1.push_back(true);
    v2.push_back(false);
    auto b1 = v1[0];
    auto b2 = v2[0];
    b1 = b2;
    v2.clear();
    return b1;
}

bool ok_vec_bool_proxy_read_write_before_invalidation() {
    std::vector<bool> v;
    v.push_back(true);
    auto bit = v[0];
    bit = false;
    bit.flip();
    v.flip();
    return bit;
}

bool ok_vec_bool_const_subscript_value_after_clear() {
    std::vector<bool> v;
    v.push_back(true);
    const std::vector<bool>& cv = v;
    bool val = cv[0];
    v.clear();
    return val;
}

bool ok_libcpp_style_bitset_bit_reference_assign_reset_set() {
    std::bitset<8> bs;
    auto r = bs[0];
    bs = std::bitset<8>(0x55ULL);
    bs.reset();
    bs.set();
    r = true;
    return r;
}

// --- std::exchange pointer-to-container and pointer-to-alias bindings ---

int bad_exchange_container_ptr_old_clear_invalidates_iter() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto* p = &a;
    auto* old = std::exchange(p, &b);
    old->clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_exchange_container_ptr_b_clear_does_not_invalidate_old_iter() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto* p = &a;
    auto* old = std::exchange(p, &b);
    auto it_old = old->begin();
    b.clear();
    return *it_old;
}

int ok_exchange_container_ptr_p_clear_does_not_invalidate_a_iter() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto* p = &a;
    auto* old = std::exchange(p, &b);
    p->clear();
    (void)old;
    return *it;
}

int bad_exchange_container_ptr_rebound_p_clear_invalidates_b_iter() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it_b = b.begin();
    auto* p = &a;
    auto* old = std::exchange(p, &b);
    p->clear();
    (void)old;
    return *it_b; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_container_ptr_direct_arrow_clear() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto* p = &a;
    std::exchange(p, &b)->clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_container_ptr_direct_arrow_begin_a_clear() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto* p = &a;
    auto it2 = std::exchange(p, &b)->begin();
    a.clear();
    return *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_exchange_container_ptr_direct_arrow_begin_b_clear() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto* p = &a;
    auto it2 = std::exchange(p, &b)->begin();
    b.clear();
    return *it2;
}

int bad_exchange_container_ptr_to_nullptr_old_clear() {
    std::vector<int> a;
    a.push_back(1);
    auto it = a.begin();
    auto* p = &a;
    auto* old = std::exchange(p, nullptr);
    old->clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_container_ptr_self_exchange_addr() {
    std::vector<int> a;
    a.push_back(1);
    auto it = a.begin();
    auto* p = &a;
    auto* old = std::exchange(p, &a);
    old->clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_container_ptr_self_exchange_var_p_clear() {
    std::vector<int> a;
    a.push_back(1);
    auto it = a.begin();
    auto* p = &a;
    auto* old = std::exchange(p, p);
    p->clear();
    (void)old;
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_container_ptr_lvalue_q_preserves_q_and_p() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it_b = b.begin();
    auto* p = &a;
    auto* q = &b;
    auto* old = std::exchange(p, q);
    q->clear();
    (void)old;
    return *it_b; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_container_ptr_lvalue_q_p_clear_invalidates_b() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it_b = b.begin();
    auto* p = &a;
    auto* q = &b;
    auto* old = std::exchange(p, q);
    p->clear();
    (void)old;
    return *it_b; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_nested_container_elem_ptr_old_clear() {
    std::vector<std::vector<int>> vv;
    vv.push_back(std::vector<int>());
    vv[0].push_back(1);
    std::vector<int> b;
    b.push_back(2);
    auto it = vv[0].begin();
    auto* p = &vv[0];
    auto* old = std::exchange(p, &b);
    old->clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

std::size_t bad_exchange_nested_container_elem_ptr_outer_push_invalidates_old() {
    std::vector<std::vector<int>> vv;
    vv.push_back(std::vector<int>());
    vv[0].push_back(1);
    std::vector<int> b;
    b.push_back(2);
    auto* p = &vv[0];
    auto* old = std::exchange(p, &b);
    vv.push_back(std::vector<int>());
    return old->size(); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_exchange_nested_container_elem_ptr_b_clear_safe() {
    std::vector<std::vector<int>> vv;
    vv.push_back(std::vector<int>());
    vv[0].push_back(1);
    std::vector<int> b;
    b.push_back(2);
    auto it = vv[0].begin();
    auto* p = &vv[0];
    auto* old = std::exchange(p, &b);
    b.clear();
    (void)old;
    return *it;
}

std::size_t ok_exchange_nested_container_elem_ptr_outer_push_rebound_p_safe() {
    std::vector<std::vector<int>> vv;
    vv.push_back(std::vector<int>());
    vv[0].push_back(1);
    std::vector<int> b;
    b.push_back(2);
    auto* p = &vv[0];
    auto* old = std::exchange(p, &b);
    vv.push_back(std::vector<int>());
    (void)old;
    return p->size();
}

int bad_exchange_container_ptr_conditional_old_clear(bool cond) {
    std::vector<int> a, b, c;
    a.push_back(1);
    b.push_back(2);
    c.push_back(3);
    auto it = a.begin();
    auto* p = &a;
    auto* old = cond ? std::exchange(p, &b) : &c;
    old->clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_exchange_container_ptr_conditional_b_survives_old_clear(bool cond) {
    std::vector<int> a, b, c;
    a.push_back(1);
    b.push_back(2);
    c.push_back(3);
    auto it_b = b.begin();
    auto* p = &a;
    auto* old = cond ? std::exchange(p, &b) : &c;
    old->clear();
    return *it_b;
}

int bad_exchange_container_ptr_comma_old_clear() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto* p = &a;
    auto* old = ((void)0, std::exchange(p, &b));
    old->clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_container_ptr_nested_exchange_chain() {
    std::vector<int> a, b, c;
    a.push_back(1);
    b.push_back(2);
    c.push_back(3);
    auto it_b = b.begin();
    auto* p = &a;
    auto* q = &b;
    auto* old = std::exchange(p, std::exchange(q, &c));
    p->clear();
    (void)old;
    return *it_b; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_alias_ptr_old_deref_after_a_clear() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto it2 = b.begin();
    auto* pit = &it;
    auto* old_pit = std::exchange(pit, &it2);
    a.clear();
    return **old_pit; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_exchange_alias_ptr_old_deref_after_b_clear() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto it2 = b.begin();
    auto* pit = &it;
    auto* old_pit = std::exchange(pit, &it2);
    b.clear();
    return **old_pit;
}

int ok_exchange_alias_ptr_rebound_pit_survives_a_clear() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto it2 = b.begin();
    auto* pit = &it;
    auto* old_pit = std::exchange(pit, &it2);
    a.clear();
    (void)old_pit;
    return **pit;
}

int bad_exchange_alias_ptr_direct_deref() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto it2 = b.begin();
    auto* pit = &it;
    a.clear();
    return **std::exchange(pit, &it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_alias_ptr_self_exchange() {
    std::vector<int> a;
    a.push_back(1);
    auto it = a.begin();
    auto* pit = &it;
    auto* old_pit = std::exchange(pit, pit);
    a.clear();
    (void)old_pit;
    return **pit; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_ptr_to_container_ptr_old_deref_clear() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto* p = &a;
    auto* q = &b;
    auto** pp = &p;
    auto** old_pp = std::exchange(pp, &q);
    (*old_pp)->clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_ptr_to_container_ptr_direct_deref_clear() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto* p = &a;
    auto* q = &b;
    auto** pp = &p;
    (*std::exchange(pp, &q))->clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_container_ptr_from_nullptr_rebind() {
    std::vector<int> a;
    a.push_back(1);
    auto it = a.begin();
    std::vector<int>* p = nullptr;
    auto* old = std::exchange(p, &a);
    p->clear();
    (void)old;
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_exchange_container_ptr_via_ref_alias() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto it = a.begin();
    auto* p = &a;
    auto*& rp = p;
    auto* old = std::exchange(rp, &b);
    old->clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

// =========================================================================
// Round-30 tests: std::iter_swap / std::ranges::iter_swap / ADL iter_swap
//                 and std::array::fill descendant invalidation
// =========================================================================

// --- Positive (MUST warn): iter_swap ---

std::function<int()> bad_std_iter_swap_callback_addr() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x] { return x; };
    std::iter_swap(&a, &b);
    return b; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_std_iter_swap_callback_tracked_ptrs() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x] { return x; };
    auto* pa = &a;
    auto* pb = &b;
    std::iter_swap(pa, pb);
    return b; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_std_iter_swap_callback_addressof_and_launder() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x] { return x; };
    std::iter_swap(std::addressof(a), std::launder(&b));
    return b; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_std_iter_swap_callback_conditional_ptr(bool cond) {
    int x = 1;
    std::function<int()> a, b, c;
    a = [&x] { return x; };
    std::iter_swap(&a, cond ? &b : &c);
    return b; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_std_iter_swap_callback_self_swap() {
    int x = 1;
    std::function<int()> a;
    a = [&x] { return x; };
    std::iter_swap(&a, &a);
    return a; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> g_round30_cb;

void bad_std_iter_swap_callback_to_global() {
    int x = 1;
    std::function<int()> a;
    a = [&x] { return x; };
    std::iter_swap(&g_round30_cb, &a); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_std_iter_swap_callback_to_out_param_ptr(std::function<int()>* out_cb) {
    int x = 1;
    std::function<int()> a;
    a = [&x] { return x; };
    std::iter_swap(&a, out_cb); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_std_iter_swap_callback_to_vec_iter(std::vector<std::function<int()>>& cbs) {
    int x = 1;
    std::function<int()> a;
    a = [&x] { return x; };
    std::iter_swap(cbs.begin(), &a); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_ranges_iter_swap_callback_addr() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x] { return x; };
    std::ranges::iter_swap(&a, &b);
    return b; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_ranges_iter_swap_callback_tracked_ptrs() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x] { return x; };
    auto* pa = &a;
    auto* pb = &b;
    std::ranges::iter_swap(pa, pb);
    return b; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

namespace custom_iter_swap_ns {
template <typename It1, typename It2>
void iter_swap(It1 a, It2 b) {
    std::swap(*a, *b);
}
}  // namespace custom_iter_swap_ns

std::function<int()> bad_qualified_adl_iter_swap_callback() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x] { return x; };
    custom_iter_swap_ns::iter_swap(&a, &b);
    return b; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

int bad_std_iter_swap_uam_transfers_moved_state() {
    std::unique_ptr<int> p1(new int(1));
    std::unique_ptr<int> p2(new int(2));
    auto taken = std::move(p1);
    (void)taken;
    std::iter_swap(&p1, &p2);
    return *p2; // expected-warning {{use of object after std::move}}
}

int bad_ranges_iter_swap_uam_transfers_moved_state() {
    std::unique_ptr<int> p1(new int(1));
    std::unique_ptr<int> p2(new int(2));
    auto taken = std::move(p1);
    (void)taken;
    auto* a = &p1;
    auto* b = &p2;
    std::ranges::iter_swap(a, b);
    return *p2; // expected-warning {{use of object after std::move}}
}

int bad_std_iter_swap_alias_slot_ptrs(std::vector<int>& a, std::vector<int>& b) {
    auto it1 = a.begin();
    auto it2 = b.begin();
    std::iter_swap(&it1, &it2);
    a.clear();
    return *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_std_iter_swap_container_ptrs() {
    std::vector<int> a, b;
    a.push_back(1);
    b.push_back(2);
    auto* p = &a;
    auto* q = &b;
    std::iter_swap(&p, &q);
    auto it = p->begin();
    b.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_std_iter_swap_pair_ptrs(std::vector<int>& a, std::vector<int>& b) {
    std::pair<std::vector<int>::iterator, int> p1{a.begin(), 1};
    std::pair<std::vector<int>::iterator, int> p2{b.begin(), 2};
    std::iter_swap(&p1, &p2);
    a.clear();
    return *p2.first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_std_iter_swap_nested_vec_iter_invalidates_inner() {
    std::vector<std::vector<int>> vv;
    vv.push_back(std::vector<int>{});
    vv.push_back(std::vector<int>{});
    vv[0].push_back(1);
    auto it = vv[0].begin();
    std::iter_swap(vv.begin(), vv.begin() + 1);
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_std_iter_swap_strings_invalidates_view() {
    std::string a("hello");
    std::string b("world");
    std::string_view sv = a;
    std::iter_swap(&a, &b);
    use_sv(sv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

// --- Negative (must NOT warn): iter_swap ---

std::function<int()> ok_std_iter_swap_callback_cleared() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x] { return x; };
    b = [x] { return x; };
    std::iter_swap(&a, &b);
    return a;
}

std::function<int()> ok_ranges_iter_swap_callback_double_swap_tracked_ptrs() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x] { return x; };
    b = [x] { return x; };
    auto* pa = &a;
    auto* pb = &b;
    std::ranges::iter_swap(pa, pb);
    std::ranges::iter_swap(pa, pb);
    return b;
}

std::function<int()> ok_qualified_adl_iter_swap_callback_safe() {
    int x = 1;
    std::function<int()> a, b;
    a = [&x] { return x; };
    b = [x] { return x; };
    custom_iter_swap_ns::iter_swap(&a, &b);
    return a;
}

int ok_std_iter_swap_uam_restores_moved_from() {
    std::unique_ptr<int> p1(new int(1));
    std::unique_ptr<int> p2(new int(2));
    auto taken = std::move(p1);
    (void)taken;
    std::iter_swap(&p1, &p2);
    return *p1;
}

int ok_std_iter_swap_alias_slot_other_clear(std::vector<int>& a, std::vector<int>& b) {
    auto it1 = a.begin();
    auto it2 = b.begin();
    std::iter_swap(&it1, &it2);
    a.clear();
    return *it1;
}

int ok_std_iter_swap_primitive_vec_elements_does_not_invalidate(std::vector<int>& v) {
    auto it = v.begin();
    std::iter_swap(v.begin(), v.begin() + 1);
    return *it;
}

int ok_std_iter_swap_primitive_vec_element_ptrs_does_not_invalidate(std::vector<int>& v) {
    auto it = v.begin();
    std::iter_swap(&v[0], &v[1]);
    return *it;
}

std::size_t ok_std_iter_swap_nested_vec_outer_iter_survives() {
    std::vector<std::vector<int>> vv;
    vv.push_back(std::vector<int>{});
    vv.push_back(std::vector<int>{});
    auto outer = vv.begin();
    std::iter_swap(vv.begin(), vv.begin() + 1);
    return outer->size();
}

// --- Positive (MUST warn): std::array::fill ---

int bad_array_fill_vector_subscript_iter() {
    std::array<std::vector<int>, 1> a{};
    a[0].push_back(1);
    auto it = a[0].begin();
    a.fill(std::vector<int>{});
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_array_fill_vector_element_ref() {
    std::array<std::vector<int>, 1> a{};
    a[0].push_back(1);
    int& r = a[0][0];
    a.fill(std::vector<int>{});
    return r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_array_fill_vector_span() {
    std::array<std::vector<int>, 1> a{};
    a[0].push_back(1);
    std::span<int> sp(a[0]);
    a.fill(std::vector<int>{});
    return sp[0]; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_array_fill_vector_front_back_at() {
    std::array<std::vector<int>, 2> a{};
    a[0].push_back(1);
    a[1].push_back(2);
    auto it_f = a.front().begin();
    auto it_b = a.back().begin();
    auto it_a = a.at(0).begin();
    a.fill(std::vector<int>{});
    return *it_f + *it_b + *it_a; // expected-warning 3 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_array_fill_vector_begin_arrow_and_data_arrow() {
    std::array<std::vector<int>, 1> a{};
    a[0].push_back(1);
    auto it1 = a.begin()->begin();
    auto it2 = a.data()->begin();
    auto it3 = (*a.begin()).begin();
    a.fill(std::vector<int>{});
    return *it1 + *it2 + *it3; // expected-warning 3 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_array_fill_vector_std_get() {
    std::array<std::vector<int>, 1> a{};
    a[0].push_back(1);
    auto it = std::get<0>(a).begin();
    a.fill(std::vector<int>{});
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_array_fill_vector_via_ptr_to_array() {
    std::array<std::vector<int>, 1> a{};
    a[0].push_back(1);
    auto it = a[0].begin();
    auto* pa = &a;
    pa->fill(std::vector<int>{});
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_array_fill_vector_via_ref_to_elem() {
    std::array<std::vector<int>, 1> a{};
    a[0].push_back(1);
    std::vector<int>& r = a[0];
    auto it = r.begin();
    a.fill(std::vector<int>{});
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_array_fill_string_view() {
    std::array<std::string, 2> a{std::string("hi"), std::string("lo")};
    std::string_view sv = a[0];
    a.fill(std::string("reset"));
    use_sv(sv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_array_fill_nested_array_of_vectors() {
    std::array<std::array<std::vector<int>, 1>, 1> aa{};
    aa[0][0].push_back(1);
    auto it = aa[0][0].begin();
    aa.fill(std::array<std::vector<int>, 1>{});
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

struct Round30ArrayHolder {
    std::vector<int> v;
};

int bad_array_fill_struct_with_vector() {
    std::array<Round30ArrayHolder, 1> a{};
    a[0].v.push_back(1);
    auto it = a[0].v.begin();
    a.fill(Round30ArrayHolder{});
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_array_fill_inside_outer_vector() {
    std::vector<std::array<std::vector<int>, 1>> v;
    v.push_back(std::array<std::vector<int>, 1>{});
    v[0][0].push_back(1);
    auto it = v[0][0].begin();
    v[0].fill(std::vector<int>{});
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

// --- Negative (must NOT warn): std::array::fill ---

int ok_array_fill_primitives_keep_iter_ref_ptr_span() {
    std::array<int, 3> a{1, 2, 3};
    auto it = a.begin();
    int& r = a[0];
    int* p = a.data();
    int* p2 = &a[1];
    std::span<int> sp(a);
    a.fill(42);
    return *it + r + *p + *p2 + sp[2];
}

int ok_array_fill_nested_primitive_arrays_keep_inner_iter() {
    std::array<std::array<int, 2>, 2> aa{{{1, 2}, {3, 4}}};
    auto outer_it = aa.begin();
    auto inner_it = aa[0].begin();
    int& r = aa[0][1];
    aa.fill(std::array<int, 2>{5, 6});
    return (*outer_it)[0] + *inner_it + r;
}

std::size_t ok_array_fill_outer_iter_ref_ptr_on_vector_array() {
    std::array<std::vector<int>, 1> a{};
    a[0].push_back(1);
    auto it = a.begin();
    std::vector<int>& ref = a[0];
    std::vector<int>* ptr = &a[0];
    a.fill(std::vector<int>{});
    return it->size() + ref.size() + ptr->size();
}

std::size_t ok_array_fill_nested_vector_array_intermediate_iter_survives() {
    std::array<std::array<std::vector<int>, 1>, 1> aa{};
    aa[0][0].push_back(1);
    auto mid_it = aa[0].begin();
    aa.fill(std::array<std::vector<int>, 1>{});
    return mid_it->size();
}

int ok_array_fill_pointer_elements_do_not_invalidate_pointee() {
    std::vector<int> v;
    v.push_back(1);
    std::array<std::vector<int>*, 1> a{&v};
    auto it = a[0]->begin();
    a.fill(nullptr);
    return *it;
}

void ok_array_fill_string_view_elements_do_not_invalidate_string() {
    std::string s("hello");
    std::array<std::string_view, 2> a{std::string_view(s), std::string_view(s)};
    auto it = a[0].begin();
    a.fill(std::string_view{});
    use_int(*it);
}

int ok_array_fill_unrelated_array() {
    std::array<std::vector<int>, 1> a{};
    std::array<std::vector<int>, 1> b{};
    b[0].push_back(1);
    auto it = b[0].begin();
    a.fill(std::vector<int>{});
    return *it;
}

int ok_array_fill_other_outer_vector_index() {
    std::vector<std::array<std::vector<int>, 1>> v;
    v.push_back(std::array<std::vector<int>, 1>{});
    v.push_back(std::array<std::vector<int>, 1>{});
    v[1][0].push_back(1);
    auto it = v[1][0].begin();
    v[0].fill(std::vector<int>{});
    return *it;
}

// ============================================================================
// Round-31 regressions:
//   Track consuming moves from structured-binding names (owning value bindings
//   and identity-preserving reference bindings).
// ============================================================================

struct Round31OwnedAgg {
    std::unique_ptr<int> p;
    std::unique_ptr<int> q;
    int tag;
};

struct [[clang::annotate("safecpp.allow_view_field")]] Round31RefAgg {
    std::unique_ptr<int>& p;
};

// --- Positive (MUST warn): owning structured-binding elements ---

int bad_sb_value_pair_move_and_deref() {
    auto [p, tag] = std::pair<std::unique_ptr<int>, int>{std::make_unique<int>(42), 0};
    auto taken = std::move(p);
    (void)taken;
    (void)tag;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_sb_value_tuple_pair_move_and_deref() {
    auto [p, tag] = std::tuple_pair<std::unique_ptr<int>, int>{std::make_unique<int>(42), 0};
    auto taken = std::move(p);
    (void)taken;
    (void)tag;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_sb_value_tuple_move_and_deref() {
    auto [a, b] = std::tuple<std::unique_ptr<int>, std::unique_ptr<int>>(
        std::make_unique<int>(1), std::make_unique<int>(2));
    auto taken = std::move(a);
    (void)taken;
    use_int(*b);
    return *a; // expected-warning {{use of object after std::move}}
}

int bad_sb_value_aggregate_move_and_deref() {
    auto [p, q, tag] = Round31OwnedAgg{std::make_unique<int>(1), std::make_unique<int>(2), 3};
    auto taken = std::move(p);
    (void)taken;
    use_int(*q + tag);
    return *p; // expected-warning {{use of object after std::move}}
}

void bad_sb_value_c_array_move_and_use() {
    std::string arr[2] = {std::string("a"), std::string("b")};
    auto [a, b] = arr;
    consume_str_val(std::move(a));
    use_cstr(b.c_str());
    use_cstr(a.c_str()); // expected-warning {{use of object after std::move}}
}

int bad_sb_value_std_array_move_and_deref() {
    auto [a, b] = std::array<std::unique_ptr<int>, 2>{
        std::make_unique<int>(1), std::make_unique<int>(2)};
    auto taken = std::move(a);
    (void)taken;
    use_int(*b);
    return *a; // expected-warning {{use of object after std::move}}
}

int bad_sb_rvalue_temp_lifetime_ext_move_and_deref() {
    auto&& [p, tag] = std::tuple_pair<std::unique_ptr<int>, int>{std::make_unique<int>(42), 0};
    auto taken = std::move(p);
    (void)taken;
    (void)tag;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_sb_value_move_via_ref_and_ptr() {
    auto [p, tag] = std::tuple_pair<std::unique_ptr<int>, int>{std::make_unique<int>(42), 0};
    auto& rp = p;
    auto* pp = &p;
    auto taken = std::move(rp);
    (void)taken;
    (void)tag;
    use_int(**pp); // expected-warning {{use of object after std::move}}
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_sb_value_move_via_ptr_deref() {
    auto [p, tag] = std::tuple_pair<std::unique_ptr<int>, int>{std::make_unique<int>(42), 0};
    auto* pp = &p;
    auto taken = std::move(*pp);
    (void)taken;
    (void)tag;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_sb_value_conditional_branch_move(bool cond) {
    auto [p, tag] = std::tuple_pair<std::unique_ptr<int>, int>{std::make_unique<int>(42), 0};
    if (cond) {
        auto taken = std::move(p);
        (void)taken;
    }
    (void)tag;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_sb_value_swap_transfers_moved_state() {
    auto [p, tag] = std::tuple_pair<std::unique_ptr<int>, int>{std::make_unique<int>(1), 0};
    auto q = std::make_unique<int>(2);
    auto taken = std::move(p);
    (void)taken;
    (void)tag;
    std::swap(p, q);
    use_int(*p);
    return *q; // expected-warning {{use of object after std::move}}
}

int bad_sb_value_iter_swap_transfers_moved_state() {
    auto [p, tag] = std::tuple_pair<std::unique_ptr<int>, int>{std::make_unique<int>(1), 0};
    auto q = std::make_unique<int>(2);
    auto taken = std::move(p);
    (void)taken;
    (void)tag;
    std::iter_swap(&p, &q);
    use_int(*p);
    return *q; // expected-warning {{use of object after std::move}}
}

int bad_sb_value_lambda_init_capture_move() {
    auto [p, tag] = std::tuple_pair<std::unique_ptr<int>, int>{std::make_unique<int>(1), 0};
    auto fn = [q = std::move(p)]() { return *q; };
    (void)fn;
    (void)tag;
    return *p; // expected-warning {{use of object after std::move}}
}

// --- Positive (MUST warn): reference-element structured bindings ---

int bad_sb_tie_move_binding_use_orig() {
    auto u = std::make_unique<int>(42);
    int tag0 = 0;
    auto [rp, rt] = std::tie(u, tag0);
    auto taken = std::move(rp);
    (void)taken;
    (void)rt;
    return *u; // expected-warning {{use of object after std::move}}
}

int bad_sb_tie_move_orig_use_binding() {
    auto u = std::make_unique<int>(42);
    int tag0 = 0;
    auto [rp, rt] = std::tie(u, tag0);
    auto taken = std::move(u);
    (void)taken;
    (void)rt;
    return *rp; // expected-warning {{use of object after std::move}}
}

int bad_sb_ref_to_tie_var_preserves_identity() {
    auto u = std::make_unique<int>(42);
    int tag0 = 0;
    auto refs = std::tie(u, tag0);
    auto& [rp, rt] = refs;
    auto taken = std::move(rp);
    (void)taken;
    (void)rt;
    return *u; // expected-warning {{use of object after std::move}}
}

int bad_sb_forward_as_tuple_move_binding() {
    auto u = std::make_unique<int>(42);
    auto [rp] = std::forward_as_tuple(std::move(u));
    auto taken = std::move(rp);
    (void)taken;
    return *u; // expected-warning {{use of object after std::move}}
}

int bad_sb_ref_aggregate_move_binding_use_orig() {
    auto u = std::make_unique<int>(42);
    auto [rp] = Round31RefAgg{u};
    auto taken = std::move(rp);
    (void)taken;
    return *u; // expected-warning {{use of object after std::move}}
}

int bad_sb_tie_to_pair_field_move_and_use_field() {
    std::tuple_pair<std::unique_ptr<int>, int> pv{std::make_unique<int>(42), 0};
    auto [rp] = std::tie(pv.first);
    auto taken = std::move(rp);
    (void)taken;
    return *pv.first; // expected-warning {{use of object after std::move}}
}

// --- Positive (MUST warn): reference decomposition bindings (`auto& [..] = obj`) ---

int bad_sb_ref_pair_move_binding_use_binding_and_field() {
    std::tuple_pair<std::unique_ptr<int>, int> pv{std::make_unique<int>(42), 0};
    auto& [p, tag] = pv;
    auto taken = std::move(p);
    (void)taken;
    use_int(tag + pv.second);
    use_int(*pv.first); // expected-warning {{use of object after std::move}}
    use_int(*std::get<0>(pv)); // expected-warning {{use of object after std::move}}
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_sb_ref_pair_two_bindings_share_identity() {
    std::tuple_pair<std::unique_ptr<int>, int> pv{std::make_unique<int>(42), 0};
    auto& [p1, t1] = pv;
    auto& [p2, t2] = pv;
    auto taken = std::move(p1);
    (void)taken;
    (void)t1;
    (void)t2;
    return *p2; // expected-warning {{use of object after std::move}}
}

int bad_sb_ref_pair_move_whole_use_binding() {
    std::tuple_pair<std::unique_ptr<int>, int> pv{std::make_unique<int>(42), 0};
    auto& [p, tag] = pv;
    auto pv2 = std::move(pv);
    (void)pv2;
    (void)tag;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_sb_ref_pair_move_whole_before_binding() {
    std::tuple_pair<std::unique_ptr<int>, int> pv{std::make_unique<int>(42), 0};
    auto pv2 = std::move(pv);
    (void)pv2;
    auto& [p, tag] = pv;
    (void)tag;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_sb_ref_pair_move_field_use_binding() {
    std::tuple_pair<std::unique_ptr<int>, int> pv{std::make_unique<int>(42), 0};
    auto& [p, tag] = pv;
    auto taken = std::move(pv.first);
    (void)taken;
    (void)tag;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_sb_rval_ref_pair_move_binding() {
    std::tuple_pair<std::unique_ptr<int>, int> pv{std::make_unique<int>(42), 0};
    auto&& [p, tag] = pv;
    auto taken = std::move(p);
    (void)taken;
    (void)tag;
    return *pv.first; // expected-warning {{use of object after std::move}}
}

int bad_sb_rval_ref_std_move_pair_move_binding() {
    std::tuple_pair<std::unique_ptr<int>, int> pv{std::make_unique<int>(42), 0};
    auto&& [p, tag] = std::move(pv);
    auto taken = std::move(p);
    (void)taken;
    (void)tag;
    return *pv.first; // expected-warning {{use of object after std::move}}
}

int bad_sb_ref_aggregate_move_binding_use_field() {
    Round31OwnedAgg s{std::make_unique<int>(1), std::make_unique<int>(2), 3};
    auto& [p, q, tag] = s;
    auto taken = std::move(p);
    (void)taken;
    use_int(*q + *s.q + tag + s.tag);
    use_int(*s.p); // expected-warning {{use of object after std::move}}
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_sb_ref_c_array_move_binding_use_elem() {
    std::unique_ptr<int> arr[2] = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto& [a, b] = arr;
    auto taken = std::move(a);
    (void)taken;
    use_int(*b + *arr[1]);
    use_int(*arr[0]); // expected-warning {{use of object after std::move}}
    return *a; // expected-warning {{use of object after std::move}}
}

void bad_sb_ref_std_array_move_binding_use_elem() {
    std::array<std::string, 2> arr{std::string("hi"), std::string("lo")};
    auto& [a, b] = arr;
    consume_str_val(std::move(a));
    use_cstr(b.c_str());
    use_cstr(arr[1].c_str());
    use_cstr(arr[0].c_str()); // expected-warning {{use of object after std::move}}
    use_cstr(arr.at(0).c_str()); // expected-warning {{use of object after std::move}}
    use_cstr(arr.front().c_str()); // expected-warning {{use of object after std::move}}
    use_cstr(a.c_str()); // expected-warning {{use of object after std::move}}
}

int bad_sb_ref_swap_whole_pair_relocates_subobject_move() {
    std::tuple_pair<std::unique_ptr<int>, int> pv1{std::make_unique<int>(1), 0};
    std::tuple_pair<std::unique_ptr<int>, int> pv2{std::make_unique<int>(2), 0};
    auto& [p1, t1] = pv1;
    auto& [p2, t2] = pv2;
    auto taken = std::move(p1);
    (void)taken;
    (void)t1;
    (void)t2;
    std::swap(pv1, pv2);
    use_int(*p1);
    return *p2; // expected-warning {{use of object after std::move}}
}

int bad_sb_ref_by_value_param_pair(std::tuple_pair<std::unique_ptr<int>, int> pv) {
    auto& [p, tag] = pv;
    auto taken = std::move(p);
    (void)taken;
    (void)tag;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_sb_nested_ref_pair_move_and_use_outer_field() {
    std::tuple_pair<std::tuple_pair<std::unique_ptr<int>, int>, int> outer{
        std::tuple_pair<std::unique_ptr<int>, int>{std::make_unique<int>(42), 1}, 2};
    auto& [inner, outer_tag] = outer;
    auto& [p, inner_tag] = inner;
    auto taken = std::move(p);
    (void)taken;
    (void)outer_tag;
    (void)inner_tag;
    return *outer.first.first; // expected-warning {{use of object after std::move}}
}

// --- Negative (must NOT warn): reinit, reset, swap, sibling isolation, loops ---

int ok_sb_value_reassign_reset_swap_iter_swap(int* raw) {
    auto [p, tag] = std::tuple_pair<std::unique_ptr<int>, int>{std::make_unique<int>(42), 7};
    auto taken = std::move(p);
    use_int(tag);
    p = std::make_unique<int>(1);
    use_int(*p);

    auto taken2 = std::move(p);
    p.reset(raw);
    use_int(*p);

    auto q = std::make_unique<int>(2);
    auto taken3 = std::move(p);
    std::swap(p, q);
    use_int(*p);

    auto q2 = std::make_unique<int>(22);
    auto taken4 = std::move(p);
    std::iter_swap(&p, &q2);
    use_int(*p);

    auto r = std::make_unique<int>(3);
    auto taken5 = std::move(p);
    p.swap(r);
    use_int(*p);

    (void)taken;
    (void)taken2;
    (void)taken3;
    (void)taken4;
    (void)taken5;
    return *p;
}

void ok_sb_value_out_param_and_ptr_reset() {
    auto [s, tag] = std::tuple_pair<std::string, int>{std::string("hi"), 1};
    consume_str_val(std::move(s));
    fill_str_out(s);
    use_cstr(s.c_str());

    consume_str_val(std::move(s));
    fill_str_ptr_out(&s);
    use_cstr(s.c_str());

    auto* ps = &s;
    consume_str_val(std::move(s));
    ps->clear();
    use_cstr(s.c_str());
    use_int(tag);
}

int ok_sb_value_loop_reinitializes_binding() {
    int sum = 0;
    for (int i = 0; i < 3; ++i) {
        auto [p, tag] = std::tuple_pair<std::unique_ptr<int>, int>{std::make_unique<int>(i), i};
        auto taken = std::move(p);
        sum += *taken + tag;
    }
    return sum;
}

int ok_sb_tie_reinit_restores_both() {
    auto u = std::make_unique<int>(42);
    int tag0 = 0;
    auto [rp, rt] = std::tie(u, tag0);
    auto taken = std::move(rp);
    u = std::make_unique<int>(7);
    use_int(*rp);

    auto taken2 = std::move(u);
    rp = std::make_unique<int>(8);
    use_int(*u);

    auto refs = std::tie(u, tag0);
    auto& [rp2, rt2] = refs;
    auto taken3 = std::move(rp2);
    u = std::make_unique<int>(9);
    (void)taken;
    (void)taken2;
    (void)taken3;
    (void)rt;
    (void)rt2;
    return *rp2;
}

int ok_sb_forward_as_tuple_bind_only_does_not_move() {
    auto u = std::make_unique<int>(42);
    auto [rp] = std::forward_as_tuple(std::move(u));
    return *u + *rp;
}

int ok_sb_ref_pair_reinit_via_field_get_or_whole(int* raw) {
    std::tuple_pair<std::unique_ptr<int>, int> pv{std::make_unique<int>(42), 1};
    auto& [p, tag] = pv;

    auto t1 = std::move(p);
    pv.first = std::make_unique<int>(2);
    use_int(*p + *pv.first);

    auto t2 = std::move(p);
    std::get<0>(pv) = std::make_unique<int>(3);
    use_int(*p + *std::get<0>(pv));

    auto t3 = std::move(p);
    pv.first.reset(raw);
    use_int(*p);

    auto t4 = std::move(p);
    pv = std::tuple_pair<std::unique_ptr<int>, int>{std::make_unique<int>(4), 2};
    use_int(*p + tag);

    auto t5 = std::move(pv);
    p = std::make_unique<int>(5);
    use_int(*p + *pv.first);

    (void)t1;
    (void)t2;
    (void)t3;
    (void)t4;
    (void)t5;
    return *p;
}

void ok_sb_ref_std_array_reinit_and_fill() {
    std::array<std::string, 2> arr{std::string("a"), std::string("b")};
    auto& [a, b] = arr;
    consume_str_val(std::move(a));
    arr[0] = std::string("restored");
    use_cstr(a.c_str());

    consume_str_val(std::move(a));
    arr.fill(std::string("filled"));
    use_cstr(a.c_str());
    use_cstr(b.c_str());
}

int ok_sb_ref_c_array_loop_reinit() {
    int sum = 0;
    for (int i = 0; i < 2; ++i) {
        std::unique_ptr<int> arr[2] = {std::make_unique<int>(i), std::make_unique<int>(i + 1)};
        auto& [a, b] = arr;
        auto taken = std::move(a);
        sum += *taken + *b;
    }
    return sum;
}

int ok_sb_ref_conditional_move_then_reinit_both_paths(bool cond) {
    std::tuple_pair<std::unique_ptr<int>, int> pv{std::make_unique<int>(1), 0};
    auto& [p, tag] = pv;
    if (cond) {
        auto taken = std::move(p);
        (void)taken;
        p = std::make_unique<int>(2);
    }
    (void)tag;
    return *p;
}

void ok_sb_ref_lvalue_param_external_refill(
    std::tuple_pair<std::unique_ptr<int>, int>& param_pair,
    void (*refill)(std::tuple_pair<std::unique_ptr<int>, int>&)) {
    auto& [p, tag] = param_pair;
    auto taken = std::move(p);
    (void)taken;
    (void)tag;
    refill(param_pair);
    use_int(*p);
}

int ok_sb_const_ref_std_move_copies() {
    std::tuple_pair<std::string, int> pv{std::string("hello"), 0};
    const auto& [s, tag] = pv;
    consume_str_val(std::move(s));
    use_cstr(s.c_str());
    return tag;
}

int ok_sb_nested_ref_pair_reinit_outer_inner() {
    std::tuple_pair<std::tuple_pair<std::unique_ptr<int>, int>, int> outer{
        std::tuple_pair<std::unique_ptr<int>, int>{std::make_unique<int>(42), 1}, 2};
    auto& [inner, outer_tag] = outer;
    auto& [p, inner_tag] = inner;
    auto taken = std::move(p);
    (void)taken;
    outer.first = std::tuple_pair<std::unique_ptr<int>, int>{std::make_unique<int>(7), 3};
    return *p + inner_tag + outer_tag;
}

// ============================================================================
// Round-32 regressions:
//   Propagate capture/local-borrow state through structured bindings (owning
//   and reference bindings, nested tuples/pairs, aggregates, C arrays and
//   std::array, std::tie / std::forward_as_tuple, reassignments, swaps,
//   std::iter_swap, and std::exchange).
// ============================================================================

struct Round32CbAgg {
    std::function<int()> cb;
    int tag;
};

template <typename F>
struct Round32GenAgg {
    F cb;
    int tag;
};

struct [[clang::annotate("safecpp.allow_view_field")]] Round32RefCbAgg {
    std::function<int()>& cb;
    int tag;
};

static int g_round32_int = 11;
static std::pair<std::function<int()>, int> g_round32_pair;

// --- Positive (MUST warn): owning structured bindings ---

auto bad_sb_cap_pair_return() {
    int x = 1;
    auto [cb, tag] = std::make_pair([&x]() { return x; }, 0);
    (void)tag;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_sb_cap_tuple_pair_return() {
    int x = 1;
    auto fn = [&x]() { return x; };
    auto [cb, tag] = std::tuple_pair<decltype(fn), int>{fn, 0};
    (void)tag;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_sb_cap_tuple_return() {
    int x = 1;
    auto [cb, tag] = std::make_tuple([&x]() { return x; }, 0);
    (void)tag;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_sb_cap_move_return() {
    int x = 1;
    auto [cb, tag] = std::make_pair([&x]() { return x; }, 0);
    (void)tag;
    return std::move(cb); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_sb_cap_generic_aggregate_return() {
    int x = 1;
    auto fn = [&x]() { return x; };
    auto [cb, tag] = Round32GenAgg<decltype(fn)>{fn, 0};
    (void)tag;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_sb_cap_std_function_aggregate_copy_return() {
    int x = 1;
    Round32CbAgg agg;
    agg.cb = [&x]() { return x; };
    agg.tag = 0;
    auto [cb, tag] = agg;
    (void)tag;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_sb_cap_c_array_return() {
    int x = 1;
    std::function<int()> arr[2];
    arr[0] = [&x]() { return x; };
    arr[1] = []() { return 1; };
    auto [cb, ok] = arr;
    (void)ok;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_sb_cap_std_array_return() {
    int x = 1;
    std::array<std::function<int()>, 2> arr;
    arr[0] = [&x]() { return x; };
    arr[1] = []() { return 1; };
    auto [cb, ok] = arr;
    (void)ok;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_sb_cap_nested_pair_return() {
    int x = 1;
    auto [inner, outer_tag] = std::make_pair(std::make_pair([&x]() { return x; }, 0), 1);
    auto [cb, inner_tag] = inner;
    (void)outer_tag;
    (void)inner_tag;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_sb_cap_rvalue_temp_lifetime_ext() {
    int x = 1;
    auto&& [cb, tag] = std::make_pair([&x]() { return x; }, 0);
    (void)tag;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_sb_cap_const_ref_temp_lifetime_ext() {
    int x = 1;
    const auto& [cb, tag] = std::make_tuple([&x]() { return x; }, 0);
    (void)tag;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_sb_cap_escape_sinks(std::function<int()>& out_cb) {
    int x = 1;
    auto [cb, tag] = std::make_pair([&x]() { return x; }, 0);
    (void)tag;
    g_int_cb = cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
    out_cb = cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
    store_global_int_cb(cb); // expected-warning {{escaping lambda captures local variable or this by reference}}
    schedule_async(cb); // expected-warning {{escaping lambda captures local variable or this by reference}}
    std::thread t(cb); // expected-warning {{escaping lambda captures local variable or this by reference}}
    t.join();
    static auto saved = cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
    (void)saved;
}

auto bad_sb_cap_wrapped_by_val_in_lambda() {
    int x = 1;
    auto [cb, tag] = std::make_pair([&x]() { return x; }, 0);
    (void)tag;
    return [cb]() { return cb(); }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_sb_local_borrow_ptr_in_pair() {
    int x = 1;
    auto [ptr, tag] = std::make_pair(&x, 0);
    (void)tag;
    return [ptr]() { return *ptr; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// --- Positive (MUST warn): reference structured bindings, tie, forward_as_tuple ---

auto bad_sb_cap_ref_pair_return() {
    int x = 1;
    auto p = std::make_pair([&x]() { return x; }, 0);
    auto& [cb, tag] = p;
    (void)tag;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_sb_cap_ref_binding_assign_updates_pair() {
    int x = 1;
    std::pair<std::function<int()>, int> p;
    auto& [cb, tag] = p;
    cb = [&x]() { return x; };
    (void)tag;
    return p.first; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_sb_cap_ref_nested_binding_assign_updates_outer() {
    int x = 1;
    std::pair<std::pair<std::function<int()>, int>, int> nested;
    auto& [inner, outer_tag] = nested;
    auto& [cb, inner_tag] = inner;
    cb = [&x]() { return x; };
    (void)outer_tag;
    (void)inner_tag;
    return nested.first.first; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_sb_cap_ref_pair_field_assign_observed_by_binding() {
    int x = 1;
    std::pair<std::function<int()>, int> p;
    auto& [cb, tag] = p;
    p.first = [&x]() { return x; };
    (void)tag;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_sb_cap_tie_return() {
    int x = 1;
    std::function<int()> f;
    f = [&x]() { return x; };
    int tag0 = 0;
    auto [cb, tag] = std::tie(f, tag0);
    (void)tag;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_sb_cap_tie_assign_through_binding() {
    int x = 1;
    std::function<int()> f;
    int tag0 = 0;
    auto [cb, tag] = std::tie(f, tag0);
    cb = [&x]() { return x; };
    (void)tag;
    return f; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_sb_cap_forward_as_tuple_lvalue() {
    int x = 1;
    std::function<int()> f;
    f = [&x]() { return x; };
    int tag0 = 0;
    auto [cb, tag] = std::forward_as_tuple(f, tag0);
    (void)tag;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_sb_cap_forward_as_tuple_temp() {
    int x = 1;
    auto [cb, tag] = std::forward_as_tuple([&x]() { return x; }, 0);
    (void)tag;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_sb_cap_ref_agg_binding() {
    int x = 1;
    std::function<int()> f;
    f = [&x]() { return x; };
    auto [cb, tag] = Round32RefCbAgg{f, 0};
    (void)tag;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_sb_cap_ref_global_pair_assign() {
    int x = 1;
    auto& [cb, tag] = g_round32_pair;
    (void)tag;
    cb = [&x]() { return x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_sb_cap_tie_global_cb_assign() {
    int x = 1;
    int tag0 = 0;
    auto [cb, tag] = std::tie(g_int_cb, tag0);
    (void)tag;
    cb = [&x]() { return x; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// --- Positive (MUST warn): swap, iter_swap, exchange, conditional merge ---

std::function<int()> bad_sb_cap_owning_swap_transfers() {
    int x = 1;
    auto [cb1, cb2] = std::pair<std::function<int()>, std::function<int()>>{};
    cb1 = [&x]() { return x; };
    cb2 = []() { return 1; };
    std::swap(cb1, cb2);
    return cb2; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_sb_cap_owning_iter_swap_transfers() {
    int x = 1;
    auto [cb1, cb2] = std::pair<std::function<int()>, std::function<int()>>{};
    cb1 = [&x]() { return x; };
    cb2 = []() { return 1; };
    std::iter_swap(&cb1, &cb2);
    return cb2; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_sb_cap_ref_swap_transfers_to_other() {
    int x = 1;
    std::pair<std::function<int()>, int> p;
    p.first = [&x]() { return x; };
    std::function<int()> other;
    other = []() { return 1; };
    auto& [cb, tag] = p;
    (void)tag;
    std::swap(cb, other);
    return other; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_sb_cap_swap_to_global() {
    int x = 1;
    auto [cb, tag] = std::pair<std::function<int()>, int>{};
    cb = [&x]() { return x; };
    (void)tag;
    std::swap(cb, g_int_cb); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_sb_cap_exchange_pair_structured_binding() {
    int x = 1;
    std::pair<std::function<int()>, int> p;
    p.first = [&x]() { return x; };
    std::pair<std::function<int()>, int> safe_p;
    safe_p.first = []() { return 1; };
    auto [old_cb, old_tag] = std::exchange(p, safe_p);
    (void)old_tag;
    return old_cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_sb_cap_conditional_branch(bool cond) {
    int x = 1;
    auto [cb, tag] = std::pair<std::function<int()>, int>{};
    if (cond) {
        cb = [&x]() { return x; };
    }
    (void)tag;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// --- Negative (MUST NOT warn): value capture, global/static/param, safe sibling, cleared ---

auto ok_sb_cap_by_value_return() {
    int x = 1;
    auto [cb, tag] = std::make_pair([x]() { return x; }, 0);
    (void)tag;
    return cb;
}

auto ok_sb_cap_static_global_param(int* ext_ptr, int param_val) {
    static int s_local = 7;
    auto [cb_g, cb_s, cb_p, cb_v] = std::make_tuple(
        [&]() { return g_round32_int; },
        [&]() { return s_local; },
        [ext_ptr]() { return *ext_ptr; },
        [param_val]() { return param_val; });
    return std::make_tuple(cb_g, cb_s, cb_p, cb_v);
}

int ok_sb_cap_return_safe_sibling_from_pair() {
    int x = 1;
    auto [cb, tag] = std::make_pair([&x]() { return x; }, 42);
    use_int(cb());
    return tag;
}

int ok_sb_cap_return_safe_siblings_from_nested() {
    int x = 1;
    auto [inner, outer_tag] = std::make_pair(std::make_pair([&x]() { return x; }, 10), 20);
    auto [cb, inner_tag] = inner;
    use_int(cb());
    return inner_tag + outer_tag;
}

std::function<int()> ok_sb_cap_return_safe_sibling_c_array_and_std_array() {
    int x = 1;
    std::function<int()> carr[2];
    carr[0] = [&x]() { return x; };
    carr[1] = []() { return 1; };
    auto [bad_c, good_c] = carr;
    use_int(bad_c());

    std::array<std::function<int()>, 2> sarr;
    sarr[0] = [&x]() { return x; };
    sarr[1] = []() { return 2; };
    auto [bad_s, good_s] = sarr;
    use_int(bad_s());
    (void)good_c;
    return good_s;
}

int ok_sb_cap_return_safe_sibling_from_forward_as_tuple() {
    int x = 1;
    auto [cb, tag] = std::forward_as_tuple([&x]() { return x; }, 5);
    use_int(cb());
    return tag;
}

std::function<int()> ok_sb_cap_owning_reassigned_clears() {
    int x = 1;
    auto [cb, tag] = std::pair<std::function<int()>, int>{};
    cb = [&x]() { return x; };
    cb = []() { return 1; };
    (void)tag;
    return cb;
}

std::function<int()> ok_sb_cap_ref_binding_reassign_clears_pair() {
    int x = 1;
    std::pair<std::function<int()>, int> p;
    p.first = [&x]() { return x; };
    auto& [cb, tag] = p;
    cb = []() { return 1; };
    (void)tag;
    return p.first;
}

std::function<int()> ok_sb_cap_ref_pair_field_reassign_clears_binding() {
    int x = 1;
    std::pair<std::function<int()>, int> p;
    p.first = [&x]() { return x; };
    auto& [cb, tag] = p;
    p.first = []() { return 1; };
    (void)tag;
    return cb;
}

std::function<int()> ok_sb_cap_tie_reassign_clears_both_directions() {
    int x = 1;
    std::function<int()> f1;
    f1 = [&x]() { return x; };
    int t1 = 0;
    auto [cb1, tag1] = std::tie(f1, t1);
    cb1 = []() { return 1; };
    (void)tag1;

    std::function<int()> f2;
    f2 = [&x]() { return x; };
    int t2 = 0;
    auto [cb2, tag2] = std::tie(f2, t2);
    f2 = []() { return 2; };
    (void)tag2;
    (void)f1;
    return cb2;
}

std::function<int()> ok_sb_cap_swap_and_iter_swap_clear() {
    int x = 1;
    auto [cb1, cb2] = std::pair<std::function<int()>, std::function<int()>>{};
    cb1 = [&x]() { return x; };
    cb2 = []() { return 1; };
    std::swap(cb1, cb2);
    // Now cb1 is safe, cb2 is dangling.
    std::function<int()> safe;
    safe = []() { return 2; };
    std::iter_swap(&cb2, &safe);
    // Now cb2 is safe, safe is dangling.
    (void)cb1;
    return cb2;
}

std::function<int()> ok_sb_cap_exchange_clears_pair_and_binding() {
    int x = 1;
    std::pair<std::function<int()>, int> p;
    p.first = [&x]() { return x; };
    std::pair<std::function<int()>, int> safe_p;
    safe_p.first = []() { return 1; };
    auto [old_cb, old_tag] = std::exchange(p, safe_p);
    use_int(old_cb() + old_tag);
    return p.first;
}

auto ok_sb_local_borrow_reassigned_to_external_ptr(int* ext_ptr) {
    int x = 1;
    auto p = std::make_pair(&x, 0);
    auto& [ptr, tag] = p;
    ptr = ext_ptr;
    return [ptr, tag]() { return *ptr + tag; };
}

auto ok_sb_local_borrow_return_safe_sibling() {
    int x = 1;
    auto [ptr, tag] = std::make_pair(&x, 99);
    use_int(*ptr);
    return [tag]() { return tag; };
}

// ============================================================================
// Round 33: User-defined constructor capture state preservation on member access
// (visible member initializers, delegating ctors, base initializers, ctor body
// assignments, reference fields, and opaque out-of-line constructors).
// ============================================================================

template <class F>
struct R33Box {
    F cb;
    explicit R33Box(F f) : cb(f) {}
};

template <class F1, class F2>
struct R33Box2 {
    F1 bad;
    F2 safe;
    R33Box2(F1 a, F2 b) : bad(std::move(a)), safe(std::move(b)) {}
};

struct R33FnBox {
    std::function<int()> cb;
    template <class F>
    explicit R33FnBox(F f) : cb(std::move(f)) {}
};

template <class F>
struct R33DelegBox {
    F cb;
    int tag;
    R33DelegBox(F f, int t) : cb(std::move(f)), tag(t) {}
    explicit R33DelegBox(F f) : R33DelegBox(std::move(f), 0) {}
};

template <class F1, class F2>
struct R33DerivedBox : R33Box<F1> {
    F2 safe;
    R33DerivedBox(F1 a, F2 b) : R33Box<F1>(std::move(a)), safe(std::move(b)) {}
};

template <class F>
struct R33OuterBox {
    R33Box<F> inner;
    int tag;
    R33OuterBox(F f, int t) : inner(std::move(f)), tag(t) {}
};

struct R33BodyAssignBox {
    std::function<int()> cb;
    std::function<int()> safe;
    template <class F1, class F2>
    R33BodyAssignBox(F1 a, F2 b) {
        auto tmp = std::move(a);
        cb = std::move(tmp);
        safe = std::move(b);
    }
};

struct R33BodyCondBox {
    std::function<int()> cb;
    template <class F>
    R33BodyCondBox(F f, bool cond) {
        if (cond) {
            cb = std::move(f);
        }
    }
};

struct R33BodyEarlyRetBox {
    std::function<int()> cb;
    template <class F>
    R33BodyEarlyRetBox(F f, bool early) : cb(std::move(f)) {
        if (early) return;
        cb = []() { return 0; };
    }
};

struct R33BodyOverwriteBox {
    std::function<int()> cb;
    template <class F>
    explicit R33BodyOverwriteBox(F f) : cb(std::move(f)) {
        cb = []() { return 0; };
    }
};

struct R33BodyHelperBox {
    std::function<int()> cb;
    int tag = 0;
    void store_cb(const std::function<int()>& f);
    explicit R33BodyHelperBox(const std::function<int()>& f) {
        store_cb(f);
    }
};

struct R33MultiBase1 {
    std::function<int()> cb1;
};

struct R33MultiBase2 {
    std::function<int()> cb2;
};

struct R33MultiBox : R33MultiBase1, R33MultiBase2 {
    int tag = 0;
    template <class F1, class F2>
    R33MultiBox(F1 a, F2 b) {
        cb1 = std::move(a);
        cb2 = std::move(b);
    }
};

template <class F>
struct [[clang::annotate("safecpp.allow_view_field")]] R33RefBox {
    F& cb;
    explicit R33RefBox(F& f) : cb(f) {}
};

struct R33TagFromCallBox {
    int tag;
    template <class F>
    explicit R33TagFromCallBox(F f) : tag(f()) {}
};

struct R33OpaqueBox {
    std::function<int()> cb;
    int tag;
    explicit R33OpaqueBox(const std::function<int()>& f);
};

struct R33OpaqueInner {
    std::function<int()> cb;
    int tag;
};

struct R33OpaqueNested {
    R33OpaqueInner inner;
    int outer_tag;
    explicit R33OpaqueNested(const std::function<int()>& f);
};

struct [[clang::annotate("safecpp.allow_view_field")]] R33OpaqueErased {
    std::function<int()> cb;
    void* raw_ctx;
    int tag;
    explicit R33OpaqueErased(const std::function<int()>& f);
};

struct R33OpaqueFnBox {
    std::function<int()> cb;
    int tag;
    explicit R33OpaqueFnBox(const std::function<int()>& f);
};

template <class F>
void r33_async_sink(SAFECPP_ASYNC_RETAINED F f) {
    (void)f;
}

// --- Positive (MUST warn): visible user-defined constructors ---

auto bad_r33_ctor_member_return() {
    int x = 1;
    R33Box b([&x] { return x; });
    return b.cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r33_ctor_temp_member_return() {
    int x = 1;
    return R33Box([&x] { return x; }).cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r33_ctor_structured_binding_return() {
    int x = 1;
    R33Box b([&x] { return x; });
    auto [cb] = b;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r33_ctor_std_move_member_return() {
    int x = 1;
    R33Box b([&x] { return x; });
    return std::move(b.cb); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_r33_ctor_member_async_and_global_sinks() {
    int x = 1;
    R33Box b([&x] { return x; });
    r33_async_sink(b.cb); // expected-warning {{escaping lambda captures local variable or this by reference}}
    g_int_cb = b.cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r33_ctor_member_ref_and_ptr() {
    int x = 1;
    R33Box b([&x] { return x; });
    auto& r = b.cb;
    return r; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r33_ctor_member_arrow_ptr() {
    int x = 1;
    R33Box b([&x] { return x; });
    auto* p = &b;
    return p->cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r33_deleg_ctor_member_return() {
    int x = 1;
    R33DelegBox b([&x] { return x; });
    return b.cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r33_derived_base_init_return() {
    int x = 1;
    R33DerivedBox b([&x] { return x; }, [] { return 0; });
    return b.cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r33_nested_outer_ctor_return() {
    int x = 1;
    R33OuterBox o([&x] { return x; }, 7);
    return o.inner.cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r33_body_assign_ctor_return() {
    int x = 1;
    R33BodyAssignBox b([&x] { return x; }, [] { return 0; });
    return b.cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r33_body_cond_ctor_return(bool cond) {
    int x = 1;
    R33BodyCondBox b([&x] { return x; }, cond);
    return b.cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r33_body_early_ret_ctor_return(bool early) {
    int x = 1;
    R33BodyEarlyRetBox b([&x] { return x; }, early);
    return b.cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r33_body_helper_method_ctor_return() {
    int x = 1;
    std::function<int()> f;
    f = [&x] { return x; };
    R33BodyHelperBox b(f);
    return b.cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r33_multi_base_ctor_return() {
    int x = 1;
    R33MultiBox m([&x] { return x; }, [] { return 0; });
    return m.cb1; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r33_ref_field_ctor_return() {
    int x = 1;
    std::function<int()> f;
    f = [&x] { return x; };
    R33RefBox b(f);
    return b.cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// --- Positive (MUST warn): opaque out-of-line constructors ---

std::function<int()> bad_r33_opaque_ctor_member_return() {
    int x = 1;
    std::function<int()> f;
    f = [&x] { return x; };
    R33OpaqueBox b(f);
    return b.cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r33_opaque_ctor_temp_member_return() {
    int x = 1;
    std::function<int()> f;
    f = [&x] { return x; };
    return R33OpaqueBox(f).cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r33_opaque_ctor_sb_return() {
    int x = 1;
    std::function<int()> f;
    f = [&x] { return x; };
    R33OpaqueBox b(f);
    auto [cb, tag] = b;
    (void)tag;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r33_opaque_ctor_ref_sb_return() {
    int x = 1;
    std::function<int()> f;
    f = [&x] { return x; };
    R33OpaqueBox b(f);
    auto& [cb, tag] = b;
    (void)tag;
    return cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r33_opaque_nested_ref_return() {
    int x = 1;
    std::function<int()> f;
    f = [&x] { return x; };
    R33OpaqueNested o(f);
    auto& r = o.inner.cb;
    return r; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r33_opaque_erased_cb_return() {
    int x = 1;
    std::function<int()> f;
    f = [&x] { return x; };
    R33OpaqueErased e(f);
    return e.cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// --- Negative (MUST NOT warn): safe sibling, overwrite, non-callable scalar, by-value ---

auto ok_r33_ctor_safe_sibling_field() {
    int x = 1;
    R33Box2 b([&x] { return x; }, [] { return 42; });
    use_int(b.bad());
    return b.safe;
}

auto ok_r33_ctor_temp_safe_sibling_field() {
    int x = 1;
    return R33Box2([&x] { return x; }, [] { return 42; }).safe;
}

auto ok_r33_ctor_sb_safe_sibling() {
    int x = 1;
    R33Box2 b([&x] { return x; }, [] { return 42; });
    auto [bad, safe] = b;
    use_int(bad());
    return safe;
}

auto ok_r33_derived_safe_sibling() {
    int x = 1;
    R33DerivedBox b([&x] { return x; }, [] { return 42; });
    use_int(b.cb());
    return b.safe;
}

std::function<int()> ok_r33_body_assign_safe_sibling() {
    int x = 1;
    R33BodyAssignBox b([&x] { return x; }, [] { return 42; });
    use_int(b.cb());
    return b.safe;
}

std::function<int()> ok_r33_ctor_overwrite_field_clears() {
    int x = 1;
    R33FnBox b([&x] { return x; });
    b.cb = [] { return 0; };
    return b.cb;
}

std::function<int()> ok_r33_ctor_overwrite_through_ref_clears() {
    int x = 1;
    R33FnBox b([&x] { return x; });
    auto& r = b.cb;
    r = [] { return 0; };
    return b.cb;
}

std::function<int()> ok_r33_body_uncond_overwrite_clears() {
    int x = 1;
    R33BodyOverwriteBox b([&x] { return x; });
    return b.cb;
}

std::function<int()> ok_r33_ref_field_ctor_cleared_referent() {
    int x = 1;
    std::function<int()> f;
    f = [&x] { return x; };
    R33RefBox b(f);
    f = [] { return 0; };
    return b.cb;
}

int ok_r33_non_callable_scalar_fields() {
    int x = 1;
    std::function<int()> f;
    f = [&x] { return x; };
    R33DelegBox d([&x] { return x; });
    R33OpaqueBox o(f);
    R33OpaqueErased e(f);
    R33OpaqueNested n(f);
    R33TagFromCallBox t([&x] { return x; });
    R33BodyHelperBox h(f);
    R33MultiBox m([&x] { return x; }, [] { return 0; });
    return d.tag + o.tag + e.tag + n.inner.tag + n.outer_tag + t.tag + h.tag + m.tag;
}

auto ok_r33_by_value_capture_in_box() {
    int x = 1;
    std::function<int()> f;
    f = [x] { return x; };
    R33Box b([x] { return x; });
    R33OpaqueBox o(f);
    (void)o.tag;
    return b.cb;
}

std::function<int()> ok_r33_opaque_fn_box_overwrite_clears() {
    int x = 1;
    std::function<int()> f;
    f = [&x] { return x; };
    R33OpaqueFnBox b(f);
    b.cb = [] { return 0; };
    return b.cb;
}

// =========================================================================
// Round-34 tests: std::ranges::iter_move / free iter_move consuming moves,
// container invalidation, and callback capture propagation
// =========================================================================

namespace r34_adl {
template <typename T>
constexpr T&& iter_move(T* p) noexcept {
    return std::move(*p);
}
}  // namespace r34_adl

struct R34Holder {
    std::unique_ptr<int> p;
    std::unique_ptr<int> q;
};

void r34_sink_by_val(std::unique_ptr<int> p) { (void)p; }
void r34_sink_rref(std::unique_ptr<int>&& p) { auto taken = std::move(p); (void)taken; }
void r34_observe_const_ref(const std::unique_ptr<int>& p) { (void)p; }

// --- Positive (MUST warn): consuming moves via std::ranges::iter_move & free iter_move ---

int bad_r34_iter_move_move_ctor() {
    auto p = std::make_unique<int>(42);
    auto taken = std::ranges::iter_move(&p);
    (void)taken;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_move_assign() {
    auto p = std::make_unique<int>(42);
    std::unique_ptr<int> taken;
    taken = std::ranges::iter_move(&p);
    (void)taken;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_by_val_arg() {
    auto p = std::make_unique<int>(42);
    r34_sink_by_val(std::ranges::iter_move(&p));
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_rref_arg() {
    auto p = std::make_unique<int>(42);
    r34_sink_rref(std::ranges::iter_move(&p));
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_copied_cpo() {
    auto p = std::make_unique<int>(42);
    auto im = std::ranges::iter_move;
    auto taken = im(&p);
    (void)taken;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_explicit_operator_call() {
    auto p = std::make_unique<int>(42);
    auto taken = std::ranges::iter_move.operator()(&p);
    (void)taken;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_free_qualified() {
    auto p = std::make_unique<int>(42);
    auto taken = r34_adl::iter_move(&p);
    (void)taken;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_tracked_ptr() {
    auto p = std::make_unique<int>(42);
    auto* ptr = &p;
    auto taken = std::ranges::iter_move(ptr);
    (void)taken;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_addressof() {
    auto p = std::make_unique<int>(42);
    auto taken = std::ranges::iter_move(std::addressof(p));
    (void)taken;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_launder() {
    auto p = std::make_unique<int>(42);
    auto taken = std::ranges::iter_move(std::launder(&p));
    (void)taken;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_to_address() {
    auto p = std::make_unique<int>(42);
    auto* ptr = &p;
    auto taken = std::ranges::iter_move(std::to_address(ptr));
    (void)taken;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_make_move_iterator() {
    auto p = std::make_unique<int>(42);
    auto taken = std::ranges::iter_move(std::make_move_iterator(&p));
    (void)taken;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_cond_ptr(bool cond) {
    auto p1 = std::make_unique<int>(1);
    auto p2 = std::make_unique<int>(2);
    auto taken = std::ranges::iter_move(cond ? &p1 : &p2);
    (void)taken;
    return *p1; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_structured_binding_owning() {
    auto [a, b] = std::pair<std::unique_ptr<int>, std::unique_ptr<int>>{
        std::make_unique<int>(1), std::make_unique<int>(2)};
    auto taken = std::ranges::iter_move(&b);
    (void)a;
    (void)taken;
    return *b; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_structured_binding_ref() {
    auto pr = std::pair<std::unique_ptr<int>, std::unique_ptr<int>>{
        std::make_unique<int>(1), std::make_unique<int>(2)};
    auto& [a, b] = pr;
    auto taken = std::ranges::iter_move(&b);
    (void)a;
    (void)taken;
    return *pr.second; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_subobject_field() {
    R34Holder h{std::make_unique<int>(1), std::make_unique<int>(2)};
    auto taken = std::ranges::iter_move(&h.p);
    (void)taken;
    return *h.p; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_std_array_begin() {
    std::array<std::unique_ptr<int>, 2> arr{
        std::make_unique<int>(1), std::make_unique<int>(2)};
    auto taken = std::ranges::iter_move(arr.begin());
    (void)taken;
    return *arr[0]; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_c_array_decay() {
    std::unique_ptr<int> arr[2] = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto taken = std::ranges::iter_move(arr);
    (void)taken;
    return *arr[0]; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_deferred_rref_consumed() {
    auto p = std::make_unique<int>(42);
    auto&& r = std::ranges::iter_move(&p);
    auto taken = std::move(r);
    (void)taken;
    return *p; // expected-warning {{use of object after std::move}}
}

int bad_r34_iter_move_already_moved_via_ptr() {
    auto p = std::make_unique<int>(42);
    auto* ptr = &p;
    auto first = std::move(p);
    auto second = std::ranges::iter_move(ptr); // expected-warning {{use of object after std::move}}
    (void)first;
    (void)second;
    return 0;
}

int bad_r34_iter_move_exchange_arg() {
    auto p = std::make_unique<int>(42);
    auto q = std::make_unique<int>(7);
    auto old = std::exchange(q, std::ranges::iter_move(&p));
    (void)old;
    (void)q;
    return *p; // expected-warning {{use of object after std::move}}
}

// --- Positive (MUST warn): container invalidation via std::ranges::iter_move ---

int bad_r34_iter_move_vector_invalidates_iter() {
    std::vector<int> v;
    auto it = v.begin();
    auto v2 = std::ranges::iter_move(&v);
    (void)v2;
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r34_iter_move_vector_via_ptr_invalidates_iter() {
    std::vector<int> v;
    auto it = v.begin();
    auto* vp = &v;
    auto v2 = std::ranges::iter_move(vp);
    (void)v2;
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r34_iter_move_nested_vector_iter_invalidates_inner() {
    std::vector<std::vector<int>> vv;
    auto inner = vv[0].begin();
    auto outer = vv.begin();
    auto v2 = std::ranges::iter_move(outer);
    (void)v2;
    return *inner; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

std::size_t bad_r34_iter_move_string_elem_invalidates_sv() {
    std::vector<std::string> vs;
    std::string_view sv = vs[0];
    auto s = std::ranges::iter_move(vs.begin());
    (void)s;
    return sv.size(); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r34_iter_move_deferred_vector_rref_invalidates_iter() {
    std::vector<int> v;
    auto it = v.begin();
    auto&& rv = std::ranges::iter_move(&v);
    auto v2 = std::move(rv);
    (void)v2;
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r34_iter_move_std_array_vector_begin_invalidates_elem0() {
    std::array<std::vector<int>, 2> arr;
    auto it0 = arr[0].begin();
    auto v2 = std::ranges::iter_move(arr.begin());
    (void)v2;
    return *it0; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

// --- Positive (MUST warn): callback capture propagation through std::ranges::iter_move ---

auto bad_r34_iter_move_lambda_capture_return() {
    int x = 1;
    auto f1 = [&x] { return x; };
    auto f2 = std::ranges::iter_move(&f1);
    return f2; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r34_iter_move_lambda_via_ptr_return() {
    int x = 1;
    auto f1 = [&x] { return x; };
    auto* pf = &f1;
    auto f2 = std::ranges::iter_move(pf);
    return f2; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r34_iter_move_std_function_assign_return() {
    int x = 1;
    std::function<int()> f1;
    f1 = [&x] { return x; };
    std::function<int()> f2;
    f2 = std::ranges::iter_move(&f1);
    return f2; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r34_iter_move_box_field_return() {
    int x = 1;
    R33Box b([&x] { return x; });
    auto b2 = std::ranges::iter_move(&b);
    return b2.cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r34_iter_move_lambda_rref_return() {
    int x = 1;
    auto f1 = [&x] { return x; };
    auto&& rf = std::ranges::iter_move(&f1);
    return rf; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// --- Negative (MUST NOT warn): unconsumed, const, reinitialized, unrelated siblings, safe cb ---

int ok_r34_iter_move_discarded() {
    auto p = std::make_unique<int>(42);
    (void)std::ranges::iter_move(&p);
    return *p;
}

int ok_r34_iter_move_rref_unconsumed() {
    auto p = std::make_unique<int>(42);
    auto&& r = std::ranges::iter_move(&p);
    (void)r;
    return *p;
}

int ok_r34_iter_move_const_ref_unconsumed() {
    auto p = std::make_unique<int>(42);
    const auto& cr = std::ranges::iter_move(&p);
    (void)cr;
    return *p;
}

int ok_r34_iter_move_const_ref_param() {
    auto p = std::make_unique<int>(42);
    r34_observe_const_ref(std::ranges::iter_move(&p));
    return *p;
}

int ok_r34_iter_move_vector_rref_unconsumed() {
    std::vector<int> v;
    auto it = v.begin();
    auto&& rv = std::ranges::iter_move(&v);
    (void)rv;
    return *it;
}

int ok_r34_iter_move_forward_as_tuple_unconsumed() {
    auto p = std::make_unique<int>(42);
    auto t = std::forward_as_tuple(std::ranges::iter_move(&p));
    (void)t;
    return *p;
}

int ok_r34_iter_move_const_vector_copies() {
    const std::vector<int> cv;
    auto it = cv.begin();
    auto v2 = std::ranges::iter_move(&cv);
    (void)v2;
    return *it;
}

int ok_r34_iter_move_reinitialized() {
    auto p = std::make_unique<int>(42);
    auto taken = std::ranges::iter_move(&p);
    (void)taken;
    p = std::make_unique<int>(7);
    return *p;
}

int ok_r34_iter_move_reinitialized_via_ptr() {
    auto p = std::make_unique<int>(42);
    auto* ptr = &p;
    auto taken = std::ranges::iter_move(ptr);
    (void)taken;
    *ptr = std::make_unique<int>(7);
    return *p;
}

int ok_r34_iter_move_unrelated_siblings() {
    auto [a, b] = std::pair<std::unique_ptr<int>, std::unique_ptr<int>>{
        std::make_unique<int>(1), std::make_unique<int>(2)};
    auto t1 = std::ranges::iter_move(&b);
    (void)t1;

    R34Holder h{std::make_unique<int>(3), std::make_unique<int>(4)};
    auto t2 = std::ranges::iter_move(&h.p);
    (void)t2;

    std::array<std::unique_ptr<int>, 2> arr{
        std::make_unique<int>(5), std::make_unique<int>(6)};
    auto t3 = std::ranges::iter_move(arr.begin());
    (void)t3;

    std::vector<std::vector<int>> vv;
    auto it1 = vv[1].begin();
    auto v2 = std::ranges::iter_move(&vv[0]);
    (void)v2;

    std::array<std::vector<int>, 2> arr_v;
    auto arr_it1 = arr_v[1].begin();
    auto arr_v0 = std::ranges::iter_move(arr_v.begin());
    (void)arr_v0;

    return *a + *h.q + *arr[1] + *it1 + *arr_it1;
}

int ok_r34_iter_move_pointer_element_copied(std::vector<int*>& vp) {
    int* p = std::ranges::iter_move(vp.begin());
    vp.clear();
    return *p;
}

bool ok_r34_iter_move_string_elem_outer_iter_valid() {
    std::vector<std::string> vs;
    auto it = vs.begin();
    auto s = std::ranges::iter_move(it);
    (void)s;
    return it == vs.end();
}

auto ok_r34_iter_move_safe_callbacks() {
    int x = 1;
    auto f1 = [&x] { return x; };
    auto f2 = std::ranges::iter_move(&f1);
    use_int(f2());

    std::function<int()> fn1;
    fn1 = [&x] { return x; };
    fn1 = [] { return 0; };
    std::function<int()> fn2;
    fn2 = std::ranges::iter_move(&fn1);
    use_int(fn2());

    R33Box2 b2([&x] { return x; }, [] { return 42; });
    auto b2_moved = std::ranges::iter_move(&b2);
    use_int(b2_moved.bad());
    return b2_moved.safe;
}

// ============================================================================
// Round 35: non-ranges std::uninitialized_move_n pair result iterator tracking
// ============================================================================

int bad_r35_uninitialized_move_n_second_member() {
    std::vector<int> src;
    std::vector<int> dst;
    auto res = std::uninitialized_move_n(src.begin(), 1, dst.begin());
    auto it = res.second;
    --it;
    dst.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r35_uninitialized_move_n_first_member() {
    std::vector<int> src;
    std::vector<int> dst;
    auto res = std::uninitialized_move_n(src.begin(), 1, dst.begin());
    auto it = res.first;
    --it;
    src.clear();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r35_uninitialized_move_n_direct_member_and_get(std::vector<int>& src,
                                                        std::vector<int>& dst) {
    auto it_in_direct = std::uninitialized_move_n(src.begin(), 1, dst.begin()).first;
    auto it_out_direct = std::uninitialized_move_n(src.begin(), 1, dst.begin()).second;
    auto res = std::uninitialized_move_n(src.begin(), 1, dst.begin());
    auto it_in_get = std::get<0>(res);
    auto it_out_get = std::get<1>(res);
    auto it_in_call_get = std::get<0>(std::uninitialized_move_n(src.begin(), 1, dst.begin()));
    auto it_out_call_get = std::get<1>(std::uninitialized_move_n(src.begin(), 1, dst.begin()));

    src.clear();
    use_int(*it_in_direct); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_in_get); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_in_call_get); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_out_direct);
    use_int(*it_out_get);
    use_int(*it_out_call_get);

    dst.clear();
    use_int(*it_out_direct); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_out_get); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_out_call_get); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r35_uninitialized_move_n_structured_binding(std::vector<int>& src,
                                                     std::vector<int>& dst) {
    auto [in_it, out_it] = std::uninitialized_move_n(src.begin(), 1, dst.begin());
    --in_it;
    --out_it;

    src.clear();
    use_int(*in_it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*out_it);

    dst.clear();
    use_int(*out_it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r35_uninitialized_move_n_exec_policy(std::vector<int>& src,
                                              std::vector<int>& dst) {
    auto res = std::uninitialized_move_n(std::execution::par, src.begin(), 1, dst.begin());
    auto [in_it, out_it] =
        std::uninitialized_move_n(std::execution::par, src.begin(), 1, dst.begin());

    src.clear();
    use_int(*res.first); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*in_it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*res.second);
    use_int(*out_it);

    dst.clear();
    use_int(*res.second); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*out_it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r35_uninitialized_move_n_tie_assign(std::vector<int>& src,
                                             std::vector<int>& dst) {
    auto in_it = src.begin();
    auto out_it = dst.begin();
    std::tie(in_it, out_it) = std::uninitialized_move_n(src.begin(), 1, dst.begin());

    src.clear();
    use_int(*in_it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*out_it);

    dst.clear();
    use_int(*out_it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r35_uninitialized_move_n_raw_pointers(std::vector<int>& src,
                                               std::vector<int>& dst) {
    auto res = std::uninitialized_move_n(src.data(), 1, dst.data());
    auto* p_in = res.first;
    auto* p_out = res.second;
    --p_in;
    --p_out;

    dst.clear();
    use_int(*p_in);
    use_int(*p_out); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    src.clear();
    use_int(*p_in); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_r35_uninitialized_move_n_disjoint_origins() {
    std::vector<int> src1;
    std::vector<int> dst1;
    auto res1 = std::uninitialized_move_n(src1.begin(), 1, dst1.begin());
    auto [in1, out1] = std::uninitialized_move_n(src1.begin(), 1, dst1.begin());
    auto res1_par = std::uninitialized_move_n(std::execution::par, src1.begin(), 1, dst1.begin());
    src1.clear();
    int acc = *res1.second + *std::get<1>(res1) + *out1 + *res1_par.second;

    std::vector<int> src2;
    std::vector<int> dst2;
    auto res2 = std::uninitialized_move_n(src2.begin(), 1, dst2.begin());
    auto [in2, out2] = std::uninitialized_move_n(src2.begin(), 1, dst2.begin());
    auto res2_par = std::uninitialized_move_n(std::execution::par, src2.begin(), 1, dst2.begin());
    dst2.clear();
    acc += *res2.first + *std::get<0>(res2) + *in2 + *res2_par.first;

    return acc;
}

// ============================================================================
// Round 36: destructive reset / emplace / assignment invalidation on standard
// owning wrappers (std::optional, std::unique_ptr, std::shared_ptr, std::any,
// std::variant, std::expected) without false positives on std::bitset::reset()
// or unrelated / re-emplaced values.
// ============================================================================

int bad_r36_optional_emplace_iter_reset() {
    std::optional<std::vector<int>> o;
    auto& v = o.emplace(1, 42);
    auto it = v.begin();
    o.reset();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r36_optional_direct_refs_and_ptrs_reset() {
    std::optional<std::vector<int>> o;
    auto& v = o.emplace(1, 42);
    auto& r1 = *o;
    auto& r2 = o.value();
    auto* p = &*o;
    auto it1 = o->begin();
    auto it2 = (*o).begin();
    auto it3 = o.value().begin();
    o.reset();
    use_int(v[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r1[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r2[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int((*p)[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return *it3; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r36_optional_string_view_and_assign_reset(std::optional<std::vector<int>>& other) {
    std::optional<std::string> os;
    os.emplace("hello");
    std::string_view sv1 = *os;
    std::string_view sv2 = os.value();
    os.reset();
    use_sv(sv1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_sv(sv2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::optional<std::vector<int>> o1;
    auto& v1 = o1.emplace(1, 42);
    auto it1 = v1.begin();
    o1.emplace(1, 7);
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::optional<std::vector<int>> o2;
    auto& v2 = o2.emplace(1, 42);
    auto it2 = v2.begin();
    o2 = std::nullopt;
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::optional<std::vector<int>> o3;
    auto& v3 = o3.emplace(1, 42);
    auto it3 = v3.begin();
    o3 = {};
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::optional<std::vector<int>> o4;
    auto& v4 = o4.emplace(1, 42);
    auto it4 = v4.begin();
    o4 = other;
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r36_optional_via_ptr_and_nested_reset() {
    std::optional<std::vector<int>> o;
    o.emplace(1, 42);
    auto* po = &o;
    auto it_p = po->value().begin();
    po->reset();
    use_int(*it_p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::optional<std::optional<std::vector<int>>> oo;
    auto& inner = oo.emplace();
    auto& v = inner.emplace(1, 42);
    auto it1 = v.begin();
    auto it2 = (*(*oo)).begin();
    auto it3 = oo->value().begin();
    oo.reset();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    return inner.has_value() ? 1 : 0; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r36_nested_optional_inner_reset() {
    std::optional<std::optional<std::vector<int>>> oo;
    auto& inner = oo.emplace();
    auto& v = inner.emplace(1, 42);
    auto it = v.begin();
    oo->reset();
    use_int(inner.has_value() ? 1 : 0);
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r36_unique_and_shared_ptr_reset() {
    auto u = std::make_unique<std::vector<int>>(1, 42);
    auto it1 = u->begin();
    auto it2 = (*u).begin();
    auto* p = u.get();
    auto it3 = p->begin();
    auto& r = *u;
    u.reset();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int((*p)[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto u2 = std::make_unique<std::vector<int>>(1, 42);
    auto it_u2 = u2->begin();
    u2 = nullptr;
    use_int(*it_u2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::unique_ptr<int[]> arr;
    int& elem = arr[0];
    arr.reset();
    use_int(elem); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto s = std::make_shared<std::vector<int>>(1, 42);
    auto sit1 = s->begin();
    auto* sp = s.get();
    auto sit2 = sp->begin();
    auto& sr = *s;
    s.reset();
    use_int(*sit1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*sit2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int((*sp)[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(sr[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r36_any_variant_expected_reset_and_emplace() {
    std::any a;
    auto& av = a.emplace<std::vector<int>>(1, 42);
    auto ait1 = av.begin();
    auto& av2 = std::any_cast<std::vector<int>&>(a);
    auto ait2 = av2.begin();
    auto* ap = std::any_cast<std::vector<int>>(&a);
    auto ait3 = ap->begin();
    a.reset();
    use_int(*ait1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*ait2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*ait3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(av[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::variant<int, std::vector<int>> var;
    auto& vv = var.emplace<std::vector<int>>(1, 42);
    auto vit1 = vv.begin();
    auto& vv2 = std::get<std::vector<int>>(var);
    auto vit2 = vv2.begin();
    auto* vp = std::get_if<std::vector<int>>(&var);
    auto vit3 = vp->begin();
    var.emplace<int>(7);
    use_int(*vit1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*vit2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*vit3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(vv[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::expected<std::vector<int>, int> ex;
    auto& ev = ex.emplace(1, 42);
    auto eit1 = ev.begin();
    auto eit2 = ex->begin();
    auto& ev2 = ex.value();
    ex.emplace(1, 7);
    use_int(*eit1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*eit2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(ev2[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::expected<std::vector<int>, int> ex2;
    auto& ev3 = ex2.emplace(1, 42);
    auto eit3 = ev3.begin();
    ex2 = std::unexpected<int>(1);
    use_int(*eit3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

struct R36CustomCounter {
    std::vector<int> items;
    void reset() noexcept {}
};

int ok_r36_wrapper_safe_patterns(int& external_val) {
    // std::bitset::reset() does NOT invalidate anything.
    std::bitset<8> bs;
    auto bref = bs[0];
    bs.reset();
    int acc = bref ? 1 : 0;

    // Fresh iterator/reference after o.reset() + o.emplace(...) is SAFE.
    std::optional<std::vector<int>> o;
    auto& v1 = o.emplace(1, 42);
    (void)v1;
    o.reset();
    auto& v2 = o.emplace(1, 7);
    auto it2 = v2.begin();
    acc += *it2;

    // Inner container mutation does not invalidate outer wrapper reference/pointer.
    auto* p = &*o;
    v2.push_back(99);
    acc += static_cast<int>(v2.size() + p->size());

    // Unrelated optional/vector variables remain unaffected.
    std::optional<std::vector<int>> o_other;
    auto it_still_valid = o->begin();
    std::vector<int> unrelated_vec;
    auto it_vec = unrelated_vec.begin();
    o_other.reset();
    acc += *it_still_valid + *it_vec;

    // Non-owning value reads from optional/any stay valid after reset.
    std::optional<int*> opt_ptr(&external_val);
    int* copied_ptr = *opt_ptr;
    opt_ptr.reset();
    acc += *copied_ptr;

    std::optional<int> opt_int(5);
    int copied_val = opt_int.value_or(0);
    opt_int.reset();
    acc += copied_val;

    std::any a_int(42);
    int copied_any = std::any_cast<int>(a_int);
    a_int.reset();
    acc += copied_any;

    // Moving or releasing a unique_ptr transfers ownership without destroying the heap pointee.
    auto u = std::make_unique<std::vector<int>>(1, 42);
    auto u_it = u->begin();
    auto u_moved = std::move(u);
    acc += *u_it;

    auto u_rel = std::make_unique<std::vector<int>>(1, 42);
    auto u_rel_it = u_rel->begin();
    auto* raw_vec = u_rel.release();
    acc += *u_rel_it + static_cast<int>(raw_vec->size());

    // Fresh iterator after unique_ptr::reset(new_ptr) is safe; inner push_back keeps ref/ptr valid.
    u_moved.reset(raw_vec);
    auto& u_ref = *u_moved;
    auto* u_ptr = u_moved.get();
    u_ref.push_back(1);
    acc += static_cast<int>(u_ref.size() + u_ptr->size());

    // Custom non-wrapper .reset() does not invalidate unrelated members.
    R36CustomCounter counter;
    auto cit = counter.items.begin();
    counter.reset();
    acc += *cit;

    return acc;
}

// ============================================================================
// Round 37 (PRRT_kwDOWaTJHM7KdM_5, PRRT_kwDOWaTJHM7KdM_-):
//   Preserve smart-pointer pointee identity across moves, move-assignments,
//   std::exchange, swaps, std::iter_swap, std::ranges::iter_move, scope exit
//   destruction, shared_ptr copies/resets, and unique_ptr::release() / delete /
//   re-adoption without false positives.
// ============================================================================

int bad_r37_unique_ptr_move_ctor_reset() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    auto b = std::move(a);
    b.reset();
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r37_unique_ptr_move_ctor_assign_nullptr() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    auto b = std::move(a);
    b = nullptr;
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r37_unique_ptr_move_ctor_assign_make_unique() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    auto b = std::move(a);
    b = std::make_unique<std::vector<int>>(1, 99);
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r37_unique_ptr_move_ctor_mutate_and_direct_aliases() {
    auto a1 = std::make_unique<std::vector<int>>(1, 42);
    auto it1 = a1->begin();
    auto b1 = std::move(a1);
    b1->clear();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a2 = std::make_unique<std::vector<int>>(1, 42);
    auto it2 = a2->begin();
    auto b2 = std::move(a2);
    b2->push_back(7);
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a3 = std::make_unique<std::vector<int>>(1, 42);
    auto& r3 = *a3;
    auto* p3 = a3.get();
    auto b3 = std::move(a3);
    b3.reset();
    use_int(r3[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int((*p3)[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r37_unique_ptr_move_assign_old_and_new() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto b = std::make_unique<std::vector<int>>(1, 7);
    auto it_a = a->begin();
    auto it_b = b->begin();
    b = std::move(a);
    use_int(*it_b); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it_a);
    b.reset();
    use_int(*it_a); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r37_unique_ptr_exchange_and_iter_move() {
    auto a1 = std::make_unique<std::vector<int>>(1, 42);
    auto it1 = a1->begin();
    auto b1 = std::exchange(a1, nullptr);
    b1.reset();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a2 = std::make_unique<std::vector<int>>(1, 42);
    auto it2 = a2->begin();
    auto b2 = std::exchange(a2, nullptr);
    b2->clear();
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a3 = std::make_unique<std::vector<int>>(1, 42);
    auto it3 = a3->begin();
    (void)std::exchange(a3, nullptr);
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a4 = std::make_unique<std::vector<int>>(1, 42);
    auto it4 = a4->begin();
    auto b4 = std::ranges::iter_move(&a4);
    b4.reset();
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a5 = std::make_unique<std::vector<int>>(1, 42);
    auto it5 = a5->begin();
    auto b5 = std::ranges::iter_move(&a5);
    b5->clear();
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r37_unique_ptr_swaps() {
    auto a1 = std::make_unique<std::vector<int>>(1, 42);
    auto b1 = std::make_unique<std::vector<int>>(1, 7);
    auto it1 = a1->begin();
    std::swap(a1, b1);
    b1.reset();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a2 = std::make_unique<std::vector<int>>(1, 42);
    auto b2 = std::make_unique<std::vector<int>>(1, 7);
    auto it2 = a2->begin();
    a2.swap(b2);
    b2->clear();
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a3 = std::make_unique<std::vector<int>>(1, 42);
    auto b3 = std::make_unique<std::vector<int>>(1, 7);
    auto it3 = a3->begin();
    std::ranges::swap(a3, b3);
    b3.reset();
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a4 = std::make_unique<std::vector<int>>(1, 42);
    auto b4 = std::make_unique<std::vector<int>>(1, 7);
    auto it4 = a4->begin();
    std::iter_swap(&a4, &b4);
    b4.reset();
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a5 = std::make_unique<std::vector<int>>(1, 42);
    auto b5 = std::make_unique<std::vector<int>>(1, 7);
    auto it5 = a5->begin();
    std::ranges::iter_swap(&a5, &b5);
    b5.reset();
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r37_unique_ptr_inner_block_dtor() {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    {
        auto b = std::move(a);
        (void)b;
    }
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r37_unique_ptr_conditional_move_inner_block(bool cond) {
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    if (cond) {
        auto b = std::move(a);
        (void)b;
    }
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r37_unique_ptr_holder_inner_block_dtor() {
    struct Holder {
        std::unique_ptr<std::vector<int>> p;
    };
    auto a = std::make_unique<std::vector<int>>(1, 42);
    auto it = a->begin();
    {
        Holder h{std::move(a)};
        (void)h;
    }
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r37_unique_ptr_make_pair_reset_and_scope() {
    auto a1 = std::make_unique<std::vector<int>>(1, 42);
    auto it1 = a1->begin();
    auto p1 = std::make_pair(std::move(a1), 1);
    a1.reset();
    use_int(*it1);
    p1.first.reset();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a2 = std::make_unique<std::vector<int>>(1, 42);
    auto it2 = a2->begin();
    {
        auto p2 = std::make_pair(std::move(a2), 1);
        (void)p2;
    }
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r37_discarded_smart_ptr_temporaries_and_braceless_stmts(bool cond, int sel) {
    auto a1 = std::make_unique<std::vector<int>>(1, 42);
    auto it1 = a1->begin();
    std::unique_ptr<std::vector<int>>(std::move(a1));
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a2 = std::make_unique<std::vector<int>>(1, 42);
    auto it2 = a2->begin();
    std::unique_ptr<std::vector<int>>{std::move(a2)};
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a3 = std::make_unique<std::vector<int>>(1, 42);
    auto it3 = a3->begin();
    std::unique_ptr<std::vector<int>>(a3.release());
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a4 = std::make_unique<std::vector<int>>(1, 42);
    auto it4 = a4->begin();
    if (cond)
        std::exchange(a4, nullptr);
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a5 = std::make_unique<std::vector<int>>(1, 42);
    auto it5 = a5->begin();
    if (cond)
        use_int(1);
    else
        std::unique_ptr<std::vector<int>>(std::move(a5));
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a6 = std::make_unique<std::vector<int>>(1, 42);
    auto it6 = a6->begin();
    for (int i = 0; i < 1; ++i)
        std::exchange(a6, nullptr);
    use_int(*it6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a7 = std::make_unique<std::vector<int>>(1, 42);
    auto it7 = a7->begin();
    switch (sel) {
        case 0:
            std::exchange(a7, nullptr);
            break;
        default:
            break;
    }
    use_int(*it7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a8 = std::make_unique<std::vector<int>>(1, 42);
    auto a9 = std::make_unique<std::vector<int>>(1, 7);
    auto it8 = a8->begin();
    auto it9 = a9->begin();
    (void)(cond ? std::exchange(a8, nullptr) : std::exchange(a9, nullptr));
    use_int(*it8); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it9); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r37_structured_binding_smart_ptr_propagation() {
    struct Holder {
        std::unique_ptr<std::vector<int>> p;
        int tag;
    };

    auto a1 = std::make_unique<std::vector<int>>(1, 42);
    auto it1 = a1->begin();
    auto [u1, n1] = std::make_pair(std::move(a1), 1);
    (void)n1;
    a1.reset();
    use_int(*it1);
    u1.reset();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a2 = std::make_unique<std::vector<int>>(1, 42);
    auto it2 = a2->begin();
    {
        auto [u2, n2] = std::make_pair(std::move(a2), 1);
        (void)u2;
        (void)n2;
    }
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a3 = std::make_unique<std::vector<int>>(1, 42);
    auto it3 = a3->begin();
    auto [u3, n3] = std::make_tuple(std::move(a3), 1);
    (void)n3;
    u3->clear();
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a4 = std::make_unique<std::vector<int>>(1, 42);
    auto it4 = a4->begin();
    {
        auto [u4, n4] = Holder{std::move(a4), 1};
        (void)u4;
        (void)n4;
    }
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a5 = std::make_unique<std::vector<int>>(1, 42);
    auto it5 = a5->begin();
    auto p5 = std::make_pair(std::move(a5), 1);
    auto [u5, n5] = std::move(p5);
    (void)n5;
    p5.first.reset();
    use_int(*it5);
    u5.reset();
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto s6 = std::make_shared<std::vector<int>>(1, 42);
    auto it6 = s6->begin();
    auto [su6, sn6] = std::make_pair(s6, 1);
    (void)sn6;
    su6->clear();
    use_int(*it6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r37_shared_ptr_move_copy_and_scope() {
    auto a1 = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = a1->begin();
    auto b1 = std::move(a1);
    b1.reset();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a2 = std::make_shared<std::vector<int>>(1, 42);
    auto it2 = a2->begin();
    auto b2 = a2;
    b2->clear();
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a3 = std::make_shared<std::vector<int>>(1, 42);
    auto it3 = a3->begin();
    auto b3 = a3;
    b3.reset();
    use_int(*it3);
    a3.reset();
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a4 = std::make_shared<std::vector<int>>(1, 42);
    auto it4 = a4->begin();
    {
        auto b4 = std::move(a4);
        (void)b4;
    }
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a5 = std::make_shared<std::vector<int>>(1, 42);
    auto it5 = a5->begin();
    {
        auto b5 = a5;
        a5.reset();
        use_int(*it5);
    }
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto u6 = std::make_unique<std::vector<int>>(1, 42);
    auto it6 = u6->begin();
    std::shared_ptr<std::vector<int>> s6 = std::move(u6);
    s6.reset();
    use_int(*it6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r37_unique_ptr_release_mutate_delete_readopt() {
    auto a1 = std::make_unique<std::vector<int>>(1, 42);
    auto it1 = a1->begin();
    auto* raw1 = a1.release();
    raw1->clear();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a2 = std::make_unique<std::vector<int>>(1, 42);
    auto it2 = a2->begin();
    auto* raw2 = a2.release();
    raw2->push_back(99);
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a3 = std::make_unique<std::vector<int>>(1, 42);
    auto it3 = a3->begin();
    a3.release()->clear();
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a4 = std::make_unique<std::vector<int>>(1, 42);
    auto it4 = a4->begin();
    auto& r4 = *a4;
    auto* raw4 = a4.release();
    delete raw4;
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(r4[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(static_cast<int>(raw4->size())); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a5 = std::make_unique<std::vector<int>>(1, 42);
    auto it5 = a5->begin();
    delete a5.release();
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a6 = std::make_unique<std::vector<int>>(1, 42);
    auto it6 = a6->begin();
    std::unique_ptr<std::vector<int>> b6(a6.release());
    b6.reset();
    use_int(*it6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a7 = std::make_unique<std::vector<int>>(1, 42);
    auto it7 = a7->begin();
    auto* raw7 = a7.release();
    std::unique_ptr<std::vector<int>> b7(raw7);
    b7.reset();
    use_int(*it7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a8 = std::make_unique<std::vector<int>>(1, 42);
    auto it8 = a8->begin();
    std::unique_ptr<std::vector<int>> b8;
    b8.reset(a8.release());
    b8.reset();
    use_int(*it8); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a9 = std::make_unique<std::vector<int>>(1, 42);
    auto it9 = a9->begin();
    auto* raw9 = a9.release();
    {
        std::unique_ptr<std::vector<int>> b9(raw9);
        (void)b9;
    }
    use_int(*it9); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a10 = std::make_unique<int>(42);
    int* p10 = a10.get();
    int* raw10 = a10.release();
    delete raw10;
    use_int(*p10); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_r37_smart_ptr_move_swap_release_safe_patterns() {
    int acc = 0;

    // Move without resetting/mutating new owner; resetting old moved-from owner is a no-op.
    auto a1 = std::make_unique<std::vector<int>>(1, 42);
    auto it1 = a1->begin();
    auto b1 = std::move(a1);
    a1.reset();
    acc += *it1;

    // Re-populating and resetting old moved-from owner touches only its new allocation.
    a1 = std::make_unique<std::vector<int>>(1, 99);
    a1.reset();
    acc += *it1;

    // Move into inner block, then move back before block exit.
    {
        auto tmp = std::move(b1);
        b1 = std::move(tmp);
    }
    acc += *it1;

    // std::exchange / std::ranges::iter_move detach old owner; old owner reset is a no-op.
    auto a2 = std::make_unique<std::vector<int>>(1, 42);
    auto it2 = a2->begin();
    auto b2 = std::exchange(a2, nullptr);
    a2.reset();
    acc += *it2;
    (void)b2;

    auto a3 = std::make_unique<std::vector<int>>(1, 42);
    auto it3 = a3->begin();
    auto b3 = std::ranges::iter_move(&a3);
    a3.reset();
    acc += *it3;
    (void)b3;

    // Swapping transfers ownership cleanly: resetting the owner holding the OTHER pointee is safe.
    auto s1 = std::make_unique<std::vector<int>>(1, 1);
    auto s2 = std::make_unique<std::vector<int>>(1, 2);
    auto it_s2 = s2->begin();
    std::swap(s1, s2);
    s2.reset();
    acc += *it_s2;

    auto s3 = std::make_unique<std::vector<int>>(1, 3);
    auto s4 = std::make_unique<std::vector<int>>(1, 4);
    auto it_s3 = s3->begin();
    s3.swap(s4);
    s3.reset();
    acc += *it_s3;

    auto s5 = std::make_unique<std::vector<int>>(1, 5);
    auto s6 = std::make_unique<std::vector<int>>(1, 6);
    auto it_s6 = s6->begin();
    std::iter_swap(&s5, &s6);
    s6.reset();
    acc += *it_s6;

    // shared_ptr: resetting one copy while another live copy still owns the pointee is safe.
    auto sp1 = std::make_shared<std::vector<int>>(1, 42);
    auto sp_it1 = sp1->begin();
    auto sp2 = sp1;
    sp2.reset();
    acc += *sp_it1;

    // shared_ptr copy destroyed at inner block exit while outer owner survives is safe.
    {
        auto sp3 = sp1;
        (void)sp3;
    }
    acc += *sp_it1;

    // shared_ptr moved-from source reset is a no-op.
    auto sp4 = std::move(sp1);
    sp1.reset();
    acc += *sp_it1;
    (void)sp4;

    // unique_ptr::release() detaches owner without destroying pointee; resetting old owner is safe.
    auto r1 = std::make_unique<std::vector<int>>(1, 42);
    auto rit1 = r1->begin();
    auto* raw1 = r1.release();
    r1.reset();
    acc += *rit1 + static_cast<int>(raw1->size());

    // Mutating through released raw pointer does not invalidate the raw pointer itself.
    auto r2 = std::make_unique<std::vector<int>>(1, 42);
    auto* raw2 = r2.release();
    raw2->clear();
    acc += static_cast<int>(raw2->size());

    // Releasing inside an inner block prevents block-exit destructor from destroying the pointee.
    auto r3 = std::make_unique<std::vector<int>>(1, 42);
    auto rit3 = r3->begin();
    std::vector<int>* leaked = nullptr;
    {
        auto tmp = std::move(r3);
        leaked = tmp.release();
    }
    acc += *rit3 + static_cast<int>(leaked->size());

    // Re-adopting released pointer into b keeps it alive when old owner a is reset.
    auto r4 = std::make_unique<std::vector<int>>(1, 42);
    auto rit4 = r4->begin();
    std::unique_ptr<std::vector<int>> rb4(r4.release());
    r4.reset();
    acc += *rit4;
    (void)rb4;

    // Moving unique_ptr into a container detaches old owner so old.reset() is a no-op.
    auto r5 = std::make_unique<std::vector<int>>(1, 42);
    auto rit5 = r5->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners;
    owners.push_back(std::move(r5));
    r5.reset();
    acc += *rit5;

    // Structured bindings: shared_ptr copy destroyed/reset while original survives is safe,
    // and moving unique_ptr back out before block exit is safe.
    auto sb_sp = std::make_shared<std::vector<int>>(1, 42);
    auto sb_sp_it = sb_sp->begin();
    {
        auto [su, tag] = std::make_pair(sb_sp, 1);
        (void)tag;
        su.reset();
    }
    acc += *sb_sp_it;

    auto sb_u = std::make_unique<std::vector<int>>(1, 42);
    auto sb_u_it = sb_u->begin();
    {
        auto [u, tag] = std::make_pair(std::move(sb_u), 1);
        (void)tag;
        sb_u = std::move(u);
    }
    acc += *sb_u_it;

    // Discarded shared_ptr temporary copy does not destroy pointee while live owner survives.
    (void)std::shared_ptr<std::vector<int>>(sb_sp);
    std::shared_ptr<std::vector<int>>{sb_sp};
    acc += *sb_sp_it;

    return acc;
}

// ============================================================================
// Round 38 regression tests:
//   1. std::shared_ptr aliasing constructors (lvalue & C++20 rvalue)
//   2. Smart-pointer pointee ownership transferred into standard containers
// ============================================================================

struct AliasingBox {
    std::vector<int> v;
    std::vector<int> other;
    int scalar = 42;
};

void bad_r38_shared_ptr_aliasing_ctor_mutations() {
    // Direct lvalue aliasing ctor: mutating via alias->clear() invalidates v's iterator.
    std::vector<int> v1(1, 42);
    auto it1 = v1.begin();
    auto owner1 = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias1(owner1, &v1);
    alias1->clear();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Dereference (*alias).push_back(...) and alias.get()->clear() also target v.
    std::vector<int> v2(1, 42);
    auto it2 = v2.begin();
    auto owner2 = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias2(owner2, &v2);
    (*alias2).push_back(99);
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<int> v3(1, 42);
    auto it3 = v3.begin();
    auto owner3 = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias3(owner3, &v3);
    alias3.get()->clear();
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // C++20 rvalue aliasing ctor: shared_ptr(shared_ptr<Y>&&, element_type*).
    std::vector<int> v4(1, 42);
    auto it4 = v4.begin();
    auto owner4 = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias4(std::move(owner4), &v4);
    alias4->clear();
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Copy, move, and swap preserve stored-pointer identity on aliasing shared_ptr.
    std::vector<int> v5(1, 42);
    auto it5 = v5.begin();
    auto owner5 = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias5(owner5, &v5);
    auto alias5_copy = alias5;
    alias5_copy->clear();
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<int> v6(1, 42);
    auto it6 = v6.begin();
    auto owner6 = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias6(owner6, &v6);
    auto alias6_moved = std::move(alias6);
    alias6_moved->clear();
    use_int(*it6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<int> v7(1, 42);
    auto it7 = v7.begin();
    auto owner7 = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias7(owner7, &v7);
    auto other7 = std::make_shared<std::vector<int>>(1, 7);
    std::swap(alias7, other7);
    other7->clear();
    use_int(*it7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Aliasing a member of an owned heap object: destroying both owner and alias destroys Box.
    auto box8 = std::make_shared<AliasingBox>();
    auto it8 = box8->v.begin();
    std::shared_ptr<std::vector<int>> alias8(box8, &box8->v);
    box8.reset();
    use_int(*it8);
    alias8.reset();
    use_int(*it8); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // C++20 rvalue aliasing ctor of owned member: alias alone owns Box; resetting alias destroys it.
    auto box9 = std::make_shared<AliasingBox>();
    auto it9 = box9->v.begin();
    auto* vp9 = &box9->v;
    std::shared_ptr<std::vector<int>> alias9(std::move(box9), vp9);
    box9.reset();
    use_int(*it9);
    alias9.reset();
    use_int(*it9); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Mutating v directly invalidates iterators obtained through alias->begin().
    std::vector<int> v10(1, 42);
    auto owner10 = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias10(owner10, &v10);
    auto it10 = alias10->begin();
    v10.clear();
    use_int(*it10); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Aliasing a local struct field &s.v.
    AliasingBox s11;
    auto it11 = s11.v.begin();
    auto owner11 = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias11(owner11, &s11.v);
    alias11->clear();
    use_int(*it11); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_r38_shared_ptr_aliasing_ctor_safe() {
    int acc = 0;

    // Resetting/nulling/destroying an aliasing shared_ptr pointing to a separate live local
    // destroys only owner's control block, NOT v.
    std::vector<int> v1(1, 42);
    auto it1 = v1.begin();
    auto owner1 = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias1(owner1, &v1);
    alias1.reset();
    acc += *it1;

    std::vector<int> v2(1, 42);
    auto it2 = v2.begin();
    {
        auto owner2 = std::make_shared<int>(0);
        std::shared_ptr<std::vector<int>> alias2(std::move(owner2), &v2);
        auto it2_alias = alias2->begin();
        alias2 = nullptr;
        acc += *it2 + *it2_alias;
    }
    acc += *it2;

    // Aliasing owner->v keeps Box alive after owner.reset() while alias lives.
    auto box3 = std::make_shared<AliasingBox>();
    auto it3 = box3->v.begin();
    auto it3_other = box3->other.begin();
    std::shared_ptr<std::vector<int>> alias3(box3, &box3->v);
    box3.reset();
    alias3->clear();
    // Clearing alias3->v does NOT invalidate box3->other!
    acc += *it3_other;
    (void)it3;

    // Aliasing ctor with independent vector does not mutate owner's vector.
    auto owner4 = std::make_shared<std::vector<int>>(1, 42);
    auto it4 = owner4->begin();
    std::vector<int> separate4(1, 7);
    std::shared_ptr<std::vector<int>> alias4(owner4, &separate4);
    alias4->clear();
    acc += *it4;

    return acc;
}

void bad_r38_container_smart_ptr_ownership() {
    // vector::push_back + clear
    auto p1 = std::make_unique<std::vector<int>>(1, 42);
    auto it1 = p1->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners1;
    owners1.push_back(std::move(p1));
    owners1.clear();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // vector::emplace_back + pop_back
    auto p2 = std::make_unique<std::vector<int>>(1, 42);
    auto it2 = p2->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners2;
    owners2.emplace_back(std::move(p2));
    owners2.pop_back();
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // vector::insert + erase
    auto p3 = std::make_unique<std::vector<int>>(1, 42);
    auto it3 = p3->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners3;
    owners3.insert(owners3.begin(), std::move(p3));
    owners3.erase(owners3.begin());
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // vector::push_back + resize(0)
    auto p4 = std::make_unique<std::vector<int>>(1, 42);
    auto it4 = p4->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners4;
    owners4.push_back(std::move(p4));
    owners4.resize(0);
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // vector::push_back + scope exit
    auto p5 = std::make_unique<std::vector<int>>(1, 42);
    auto it5 = p5->begin();
    {
        std::vector<std::unique_ptr<std::vector<int>>> owners5;
        owners5.push_back(std::move(p5));
    }
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // vector reassignment `owners = {}`
    auto p6 = std::make_unique<std::vector<int>>(1, 42);
    auto it6 = p6->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners6;
    owners6.push_back(std::move(p6));
    owners6 = {};
    use_int(*it6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Element assignment via operator[], at(), front(), back() + clear
    auto p7 = std::make_unique<std::vector<int>>(1, 42);
    auto it7 = p7->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners7(1);
    owners7[0] = std::move(p7);
    owners7.clear();
    use_int(*it7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p8 = std::make_unique<std::vector<int>>(1, 42);
    auto it8 = p8->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners8(1);
    owners8.back() = std::move(p8);
    owners8.clear();
    use_int(*it8); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // deque push_front + pop_front
    auto p9 = std::make_unique<std::vector<int>>(1, 42);
    auto it9 = p9->begin();
    std::deque<std::unique_ptr<std::vector<int>>> dq9;
    dq9.push_front(std::move(p9));
    dq9.pop_front();
    use_int(*it9); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // list emplace_front + clear
    auto p10 = std::make_unique<std::vector<int>>(1, 42);
    auto it10 = p10->begin();
    std::list<std::unique_ptr<std::vector<int>>> ls10;
    ls10.emplace_front(std::move(p10));
    ls10.clear();
    use_int(*it10); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // forward_list push_front + pop_front
    auto p11 = std::make_unique<std::vector<int>>(1, 42);
    auto it11 = p11->begin();
    std::forward_list<std::unique_ptr<std::vector<int>>> fl11;
    fl11.push_front(std::move(p11));
    fl11.pop_front();
    use_int(*it11); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // map emplace / try_emplace / insert_or_assign + erase / clear
    auto p12 = std::make_unique<std::vector<int>>(1, 42);
    auto it12 = p12->begin();
    std::map<int, std::unique_ptr<std::vector<int>>> m12;
    m12.try_emplace(1, std::move(p12));
    m12.erase(1);
    use_int(*it12); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p13 = std::make_unique<std::vector<int>>(1, 42);
    auto it13 = p13->begin();
    std::unordered_map<int, std::unique_ptr<std::vector<int>>> um13;
    um13.insert_or_assign(1, std::move(p13));
    um13.clear();
    use_int(*it13); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // set emplace + clear
    auto p14 = std::make_unique<std::vector<int>>(1, 42);
    auto it14 = p14->begin();
    std::set<std::unique_ptr<std::vector<int>>> s14;
    s14.emplace(std::move(p14));
    s14.clear();
    use_int(*it14); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // shared_ptr moved into container + clear (no remaining live owner)
    auto sp15 = std::make_shared<std::vector<int>>(1, 42);
    auto it15 = sp15->begin();
    std::vector<std::shared_ptr<std::vector<int>>> sp_owners15;
    sp_owners15.push_back(std::move(sp15));
    sp_owners15.clear();
    use_int(*it15); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // shared_ptr copied into container, local reset, then container cleared
    auto sp16 = std::make_shared<std::vector<int>>(1, 42);
    auto it16 = sp16->begin();
    std::vector<std::shared_ptr<std::vector<int>>> sp_owners16;
    sp_owners16.push_back(sp16);
    sp16.reset();
    use_int(*it16);
    sp_owners16.clear();
    use_int(*it16); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // shared_ptr vector::assign destroys previous elements
    auto sp17 = std::make_shared<std::vector<int>>(1, 42);
    auto it17 = sp17->begin();
    std::vector<std::shared_ptr<std::vector<int>>> sp_owners17;
    sp_owners17.push_back(std::move(sp17));
    sp_owners17.assign(1, std::make_shared<std::vector<int>>(1, 99));
    use_int(*it17); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Mutating through stored element after push_back (`owners[0]->clear()` / `owners.back()->clear()`).
    auto p18 = std::make_unique<std::vector<int>>(1, 42);
    auto it18 = p18->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners18;
    owners18.push_back(std::move(p18));
    owners18[0]->clear();
    use_int(*it18); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_r38_container_smart_ptr_safe_patterns() {
    int acc = 0;

    // Reallocating / growing container operations MUST NOT invalidate heap pointee iterators!
    auto p1 = std::make_unique<std::vector<int>>(1, 42);
    auto it1 = p1->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners1;
    owners1.push_back(std::move(p1));
    owners1.reserve(100);
    owners1.push_back(std::make_unique<std::vector<int>>(1, 99));
    owners1.emplace_back(std::make_unique<std::vector<int>>(1, 100));
    owners1.shrink_to_fit();
    p1.reset();
    acc += *it1;

    // shared_ptr copied into container stays alive when container is cleared if local copy lives.
    auto sp2 = std::make_shared<std::vector<int>>(1, 42);
    auto it2 = sp2->begin();
    std::vector<std::shared_ptr<std::vector<int>>> owners2;
    owners2.push_back(sp2);
    owners2.clear();
    acc += *it2;

    // Moving container transfers ownership cleanly; clearing the moved-from container is safe.
    auto p3 = std::make_unique<std::vector<int>>(1, 42);
    auto it3 = p3->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners3;
    owners3.push_back(std::move(p3));
    auto owners3_dst = std::move(owners3);
    owners3.clear();
    acc += *it3;
    (void)owners3_dst;

    // Swapping containers transfers ownership; clearing the other container is safe.
    auto p4 = std::make_unique<std::vector<int>>(1, 42);
    auto it4 = p4->begin();
    std::vector<std::unique_ptr<std::vector<int>>> owners4a;
    std::vector<std::unique_ptr<std::vector<int>>> owners4b;
    owners4a.push_back(std::move(p4));
    std::swap(owners4a, owners4b);
    owners4a.clear();
    acc += *it4;
    (void)owners4b;

    // Map insertion of another key does not invalidate existing pointees.
    auto p5 = std::make_unique<std::vector<int>>(1, 42);
    auto it5 = p5->begin();
    std::unordered_map<int, std::unique_ptr<std::vector<int>>> m5;
    m5.try_emplace(1, std::move(p5));
    m5.reserve(64);
    m5.insert_or_assign(2, std::make_unique<std::vector<int>>(1, 99));
    acc += *it5;

    return acc;
}

// ============================================================================
// Round 39 regression tests:
//   1. std::shared_ptr standard pointer casts (static/dynamic/const/reinterpret,
//      lvalue & C++20 rvalue overloads, aliasing shared_ptr preservation)
//   2. Local owning storage invalidation at scope exit (CFGLifetimeEnds)
// ============================================================================

struct CastBase {
    virtual ~CastBase() = default;
    std::vector<int> v;
};

struct CastDerived : CastBase {};

struct ScopeBox {
    std::vector<int> v;
};

struct [[clang::annotate("safecpp.allow_view_field")]] ScopeViewPtrRefBox {
    std::vector<int>* vp;
    std::vector<int>& vr;
    std::span<int> sp;
};

struct ScopeSmartPtrBox {
    std::unique_ptr<std::vector<int>> u;
    std::vector<int> v;
};

extern std::span<int> get_ext_span_r39();
extern std::vector<int>* get_ext_vec_ptr_r39();
extern ScopeViewPtrRefBox get_ext_view_ptr_ref_box_r39();
extern std::vector<std::string_view> get_ext_svs_r39();

void bad_r39_shared_ptr_casts() {
    // static_pointer_cast (lvalue): mutating a invalidates b->begin().
    auto a1 = std::make_shared<std::vector<int>>(1, 42);
    auto b1 = std::static_pointer_cast<std::vector<int>>(a1);
    auto it1 = b1->begin();
    a1->clear();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // static_pointer_cast (lvalue): mutating b invalidates a->begin().
    auto a2 = std::make_shared<std::vector<int>>(1, 42);
    auto b2 = std::static_pointer_cast<std::vector<int>>(a2);
    auto it2 = a2->begin();
    b2->clear();
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // static_pointer_cast through void* round-trip.
    auto a3 = std::make_shared<std::vector<int>>(1, 42);
    std::shared_ptr<void> vp3 = a3;
    auto b3 = std::static_pointer_cast<std::vector<int>>(vp3);
    auto it3 = b3->begin();
    a3->clear();
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // const_pointer_cast (lvalue): mutating mutable cast invalidates const owner iterator.
    std::shared_ptr<const std::vector<int>> a4 = std::make_shared<std::vector<int>>(1, 42);
    auto b4 = std::const_pointer_cast<std::vector<int>>(a4);
    auto it4 = a4->begin();
    b4->clear();
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // dynamic_pointer_cast (lvalue): mutating through derived invalidates base iterator.
    auto a5 = std::make_shared<CastDerived>();
    std::shared_ptr<CastBase> base5 = a5;
    auto b5 = std::dynamic_pointer_cast<CastDerived>(base5);
    auto it5 = b5->v.begin();
    a5->v.clear();
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // reinterpret_pointer_cast (lvalue): mutating original invalidates cast iterator.
    auto a6 = std::make_shared<std::vector<int>>(1, 42);
    auto b6 = std::reinterpret_pointer_cast<std::vector<int>>(a6);
    auto it6 = b6->begin();
    a6->clear();
    use_int(*it6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // C++20 rvalue static_pointer_cast: b is sole owner, b.reset() destroys pointee.
    auto a7 = std::make_shared<std::vector<int>>(1, 42);
    auto b7 = std::static_pointer_cast<std::vector<int>>(std::move(a7));
    auto it7 = b7->begin();
    b7.reset();
    use_int(*it7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // C++20 rvalue const_pointer_cast: b is sole owner, b.reset() destroys pointee.
    std::shared_ptr<const std::vector<int>> a8 = std::make_shared<std::vector<int>>(1, 42);
    auto b8 = std::const_pointer_cast<std::vector<int>>(std::move(a8));
    auto it8 = b8->begin();
    b8.reset();
    use_int(*it8); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // C++20 rvalue reinterpret_pointer_cast: b is sole owner, b.reset() destroys pointee.
    auto a9 = std::make_shared<std::vector<int>>(1, 42);
    auto b9 = std::reinterpret_pointer_cast<std::vector<int>>(std::move(a9));
    auto it9 = b9->begin();
    b9.reset();
    use_int(*it9); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // C++20 rvalue dynamic_pointer_cast: if cast succeeded, b.reset() destroys pointee.
    auto a10 = std::make_shared<CastDerived>();
    std::shared_ptr<CastBase> base10 = std::move(a10);
    auto b10 = std::dynamic_pointer_cast<CastDerived>(std::move(base10));
    auto it10 = b10->v.begin();
    b10.reset();
    use_int(*it10); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Direct temporary cast expression: static_pointer_cast(a)->begin() + a->clear().
    auto a11 = std::make_shared<std::vector<int>>(1, 42);
    auto it11 = std::static_pointer_cast<std::vector<int>>(a11)->begin();
    a11->clear();
    use_int(*it11); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Discarded C++20 rvalue cast destroys the transferred pointee at end of full-expression.
    auto a12 = std::make_shared<std::vector<int>>(1, 42);
    auto it12 = a12->begin();
    (void)std::static_pointer_cast<std::vector<int>>(std::move(a12));
    use_int(*it12); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Aliasing shared_ptr passed through const_pointer_cast preserves BOTH stored pointer
    // AND control-block ownership.
    std::vector<int> v13(1, 42);
    auto it13 = v13.begin();
    auto owner13 = std::make_shared<int>(0);
    std::shared_ptr<const std::vector<int>> alias13(owner13, &v13);
    auto mut13 = std::const_pointer_cast<std::vector<int>>(alias13);
    mut13->clear();
    use_int(*it13); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto box14 = std::make_shared<AliasingBox>();
    auto it14 = box14->v.begin();
    std::shared_ptr<const std::vector<int>> alias14(box14, &box14->v);
    auto mut14 = std::const_pointer_cast<std::vector<int>>(std::move(alias14));
    box14.reset();
    use_int(*it14);
    mut14.reset();
    use_int(*it14); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_r39_shared_ptr_casts_safe() {
    int acc = 0;

    // Shared ownership preserved across lvalue static_pointer_cast: resetting a does NOT
    // invalidate b while b lives.
    auto a1 = std::make_shared<std::vector<int>>(1, 42);
    auto b1 = std::static_pointer_cast<std::vector<int>>(a1);
    auto it1 = b1->begin();
    a1.reset();
    acc += *it1;

    // Assignment from lvalue cast does NOT detach a.
    auto a2 = std::make_shared<std::vector<int>>(1, 42);
    auto it2 = a2->begin();
    std::shared_ptr<std::vector<int>> b2;
    b2 = std::static_pointer_cast<std::vector<int>>(a2);
    b2.reset();
    acc += *it2;

    // C++20 rvalue static_pointer_cast: a is detached, so a.reset() is a no-op and does NOT
    // invalidate b's pointee.
    auto a3 = std::make_shared<std::vector<int>>(1, 42);
    auto b3 = std::static_pointer_cast<std::vector<int>>(std::move(a3));
    auto it3 = b3->begin();
    a3.reset();
    acc += *it3;

    // C++20 rvalue dynamic_pointer_cast leaving inner scope while outer b lives.
    std::shared_ptr<CastDerived> b4;
    int* p4 = nullptr;
    {
        auto a4 = std::make_shared<CastDerived>();
        p4 = a4->v.data();
        b4 = std::dynamic_pointer_cast<CastDerived>(std::move(a4));
    }
    if (b4) {
        acc += *p4;
    }

    // C++20 rvalue dynamic_pointer_cast failed branch: a is NOT marked definitely moved-from.
    auto a5 = std::make_shared<CastDerived>();
    std::shared_ptr<CastBase> base5 = std::move(a5);
    auto d5 = std::dynamic_pointer_cast<CastDerived>(std::move(base5));
    if (!d5) {
        acc += static_cast<int>(base5->v.size());
    }

    // Discarded lvalue cast does NOT destroy pointee while original owner lives.
    auto a6 = std::make_shared<std::vector<int>>(1, 42);
    auto it6 = a6->begin();
    (void)std::static_pointer_cast<std::vector<int>>(a6);
    acc += *it6;

    // Aliasing shared_ptr to live local vector passed through const_pointer_cast: resetting
    // both owner and cast destroys only owner's control block, NOT v.
    std::vector<int> v7(1, 42);
    auto it7 = v7.begin();
    {
        auto owner7 = std::make_shared<int>(0);
        std::shared_ptr<const std::vector<int>> alias7(owner7, &v7);
        auto mut7 = std::const_pointer_cast<std::vector<int>>(std::move(alias7));
        mut7.reset();
    }
    acc += *it7;

    return acc;
}

void bad_r39_scope_exit_container_aliases() {
    // Direct Codex repro: vector::data() escapes inner scope.
    int* p1 = nullptr;
    {
        std::vector<int> v1(1, 42);
        p1 = v1.data();
    }
    use_int(*p1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Iterator escaping inner scope.
    std::vector<int>::iterator it2;
    {
        std::vector<int> v2(1, 42);
        it2 = v2.begin();
    }
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // std::span escaping inner scope.
    std::span<int> sp3;
    {
        std::vector<int> v3(1, 42);
        sp3 = v3;
    }
    use_int(sp3[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // std::string_view escaping inner scope.
    std::string_view sv4;
    {
        std::string s4 = "hello";
        sv4 = s4;
    }
    use_int(static_cast<int>(sv4[0])); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Local struct containing vector escaping inner scope.
    int* p5 = nullptr;
    {
        ScopeBox sb5;
        p5 = sb5.v.data();
    }
    use_int(*p5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // std::optional escaping inner scope.
    int* p6 = nullptr;
    {
        std::optional<int> o6(42);
        p6 = &*o6;
    }
    use_int(*p6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // std::array escaping inner scope.
    int* p7 = nullptr;
    {
        std::array<int, 2> a7{{42, 7}};
        p7 = a7.data();
    }
    use_int(*p7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // std::list element pointer escaping inner scope.
    int* p8 = nullptr;
    {
        std::list<int> l8;
        p8 = &l8.front();
    }
    use_int(*p8); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Owning structured binding escaping inner scope.
    int* p9 = nullptr;
    {
        auto [v9, n9] = std::make_pair(std::vector<int>(1, 42), 1);
        p9 = v9.data();
        (void)n9;
    }
    use_int(*p9); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Pointer taken from local vector inside loop, dereferenced after loop exit.
    int* p10 = nullptr;
    for (int i = 0; i < 2; ++i) {
        std::vector<int> v10(1, 42);
        p10 = v10.data();
        use_int(*p10);
    }
    use_int(*p10); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_r39_scope_exit_exclusions() {
    int acc = 0;

    // Reference to outer container leaving scope MUST NOT invalidate outer.
    std::vector<int> outer1(1, 42);
    int* p1 = nullptr;
    {
        std::vector<int>& r1 = outer1;
        p1 = r1.data();
    }
    acc += *p1;

    // Const reference to outer element leaving scope MUST NOT invalidate outer.
    std::vector<int> outer2(1, 42);
    const int* p2 = nullptr;
    {
        const int& cr2 = outer2[0];
        p2 = &cr2;
    }
    acc += *p2;

    // Non-owning view/span/iterator of outer container leaving scope MUST NOT invalidate outer.
    std::vector<int> outer3(1, 42);
    int* p3 = nullptr;
    {
        std::span<int> sp3 = outer3;
        auto it3 = outer3.begin();
        p3 = sp3.data();
        (void)it3;
    }
    acc += *p3;

    // Untracked external span/pointer leaving scope MUST NOT falsely invalidate aliases.
    int* p4 = nullptr;
    {
        std::span<int> sp4 = get_ext_span_r39();
        p4 = sp4.data();
    }
    acc += *p4;

    int* p5 = nullptr;
    {
        std::vector<int>* q5 = get_ext_vec_ptr_r39();
        p5 = q5->data();
    }
    acc += *p5;

    // Struct with pointer/reference/span fields from external source leaving scope MUST NOT
    // falsely invalidate aliases of the external targets.
    int* p6a = nullptr;
    int* p6b = nullptr;
    int* p6c = nullptr;
    {
        ScopeViewPtrRefBox box6 = get_ext_view_ptr_ref_box_r39();
        p6a = box6.vp->data();
        p6b = box6.vr.data();
        p6c = box6.sp.data();
    }
    acc += *p6a + *p6b + *p6c;

    // Vector of non-owning string_views leaving scope MUST NOT invalidate pointers to
    // underlying external strings.
    const char* p7 = nullptr;
    {
        std::vector<std::string_view> svs7 = get_ext_svs_r39();
        p7 = svs7[0].data();
    }
    acc += static_cast<int>(*p7);

    // unique_ptr moved out to outer owner MUST NOT be invalidated at inner scope exit.
    int* p8 = nullptr;
    std::unique_ptr<int> keep8;
    {
        auto u8 = std::make_unique<int>(42);
        p8 = u8.get();
        keep8 = std::move(u8);
    }
    acc += *p8;

    // Struct holding unique_ptr moved out to outer owner MUST NOT invalidate moved-out heap pointee.
    int* p9 = nullptr;
    std::unique_ptr<std::vector<int>> keep9;
    {
        ScopeSmartPtrBox sb9;
        sb9.u = std::make_unique<std::vector<int>>(1, 42);
        p9 = sb9.u->data();
        keep9 = std::move(sb9.u);
    }
    acc += *p9;

    // shared_ptr copy leaving inner scope while outer shared_ptr survives MUST NOT invalidate.
    auto a10 = std::make_shared<int>(42);
    int* p10 = a10.get();
    {
        auto b10 = a10;
    }
    acc += *p10;

    // Reference structured binding and std::tie structured binding leaving scope MUST NOT
    // invalidate outer container.
    auto pair11 = std::make_pair(std::vector<int>(1, 42), 1);
    int* p11 = nullptr;
    {
        auto& [v11, n11] = pair11;
        p11 = v11.data();
        (void)n11;
    }
    acc += *p11;

    std::vector<int> outer12(1, 42);
    int x12 = 1;
    int* p12 = nullptr;
    {
        auto [r12, rx12] = std::tie(outer12, x12);
        p12 = r12.data();
        (void)rx12;
    }
    acc += *p12;

    // std::list whole-list splice into outer list transfers node ownership cleanly.
    std::list<int> outer13;
    int* p13 = nullptr;
    {
        std::list<int> inner13;
        p13 = &inner13.front();
        outer13.splice(outer13.end(), inner13);
    }
    acc += *p13;

    // std::reference_wrapper leaving scope MUST NOT invalidate outer container.
    std::vector<int> outer14(1, 42);
    int* p14 = nullptr;
    {
        auto rw14 = std::ref(outer14);
        p14 = rw14.get().data();
    }
    acc += *p14;

    return acc;
}

// ============================================================================
// Round 40 regression tests:
//   1. std::dynamic_pointer_cast may fail (result potentially empty)
//   2. Smart-pointer ownership held by value-capturing lambdas
// ============================================================================

struct LambdaHolderBox {
    std::shared_ptr<std::vector<int>> p;
};

void bad_r40_dynamic_pointer_cast_may_fail() {
    // Direct Codex repro: failed dynamic_pointer_cast produces empty shared_ptr; resetting
    // original owner destroys pointee even while b is alive.
    auto a1 = std::make_shared<CastBase>();
    auto b1 = std::dynamic_pointer_cast<CastDerived>(a1);
    auto it1 = a1->v.begin();
    a1.reset();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    (void)b1;

    // Aliasing through dynamic_pointer_cast is still tracked when a mutates pointee.
    auto a2 = std::make_shared<CastBase>();
    auto b2 = std::dynamic_pointer_cast<CastDerived>(a2);
    auto it2 = b2->v.begin();
    a2->v.clear();
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // C++20 rvalue dynamic_pointer_cast: resetting b destroys pointee if cast succeeded.
    auto a3 = std::make_shared<CastBase>();
    auto b3 = std::dynamic_pointer_cast<CastDerived>(std::move(a3));
    auto it3 = b3->v.begin();
    b3.reset();
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // C++20 rvalue dynamic_pointer_cast: resetting a destroys pointee if cast failed.
    auto a4 = std::make_shared<CastBase>();
    auto b4 = std::dynamic_pointer_cast<CastDerived>(std::move(a4));
    auto it4 = a4->v.begin();
    a4.reset();
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    (void)b4;

    // C++20 rvalue dynamic_pointer_cast: source leaving scope destroys pointee if cast failed.
    std::shared_ptr<CastDerived> b5;
    int* p5 = nullptr;
    {
        auto a5 = std::make_shared<CastBase>();
        p5 = a5->v.data();
        b5 = std::dynamic_pointer_cast<CastDerived>(std::move(a5));
    }
    use_int(*p5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    (void)b5;

    // Storing dynamic_pointer_cast result in a container does NOT guarantee ownership.
    auto a6 = std::make_shared<CastBase>();
    auto it6 = a6->v.begin();
    std::vector<std::shared_ptr<CastDerived>> owners6;
    owners6.push_back(std::dynamic_pointer_cast<CastDerived>(a6));
    a6.reset();
    use_int(*it6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Capturing dynamic_pointer_cast result by value in a lambda does NOT guarantee ownership.
    auto a7 = std::make_shared<CastBase>();
    auto it7 = a7->v.begin();
    auto keep7 = [b7 = std::dynamic_pointer_cast<CastDerived>(a7)] { return static_cast<bool>(b7); };
    a7.reset();
    use_int(*it7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    (void)keep7;

    // Copying a downcast result preserves may_be_empty.
    auto a8 = std::make_shared<CastBase>();
    auto b8 = std::dynamic_pointer_cast<CastDerived>(a8);
    auto c8 = b8;
    auto it8 = a8->v.begin();
    a8.reset();
    use_int(*it8); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    (void)c8;

    // Aliasing shared_ptr (whose stored pointer may be null) through same-type
    // dynamic_pointer_cast can return empty.
    auto owner9 = std::make_shared<CastDerived>();
    std::shared_ptr<CastDerived> alias9(owner9, static_cast<CastDerived*>(nullptr));
    auto b9 = std::dynamic_pointer_cast<CastDerived>(alias9);
    auto it9 = owner9->v.begin();
    owner9.reset();
    alias9.reset();
    use_int(*it9); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    (void)b9;
}

int ok_r40_dynamic_pointer_cast_upcast_safe() {
    int acc = 0;

    // Guaranteed public unambiguous upcast Derived -> Base preserves ownership.
    auto a1 = std::make_shared<CastDerived>();
    auto b1 = std::dynamic_pointer_cast<CastBase>(a1);
    auto it1 = a1->v.begin();
    a1.reset();
    acc += *it1;
    (void)b1;

    // Guaranteed same-type non-aliasing cast Derived -> Derived preserves ownership.
    auto a2 = std::make_shared<CastDerived>();
    auto b2 = std::dynamic_pointer_cast<CastDerived>(a2);
    auto it2 = a2->v.begin();
    a2.reset();
    acc += *it2;
    (void)b2;

    return acc;
}

int ok_r40_lambda_capture_smart_ptr_safe(std::shared_ptr<std::vector<int>> param_p,
                                         LambdaHolderBox& param_box) {
    int acc = 0;

    // Direct Codex repro: by-value capture keeps shared_ptr allocation alive after p.reset().
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = p1->begin();
    auto keep1 = [p1] { return p1->size(); };
    p1.reset();
    acc += *it1;
    (void)keep1;

    // Implicit by-value capture [=].
    auto p2 = std::make_shared<std::vector<int>>(1, 42);
    auto it2 = p2->begin();
    auto keep2 = [=] { return p2->size(); };
    p2.reset();
    acc += *it2;
    (void)keep2;

    // Init-capture by value [q = p].
    auto p3 = std::make_shared<std::vector<int>>(1, 42);
    auto it3 = p3->begin();
    auto keep3 = [q3 = p3] { return q3->size(); };
    p3.reset();
    acc += *it3;
    (void)keep3;

    // Init-capture moving shared_ptr [q = std::move(p)].
    auto p4 = std::make_shared<std::vector<int>>(1, 42);
    auto it4 = p4->begin();
    auto keep4 = [q4 = std::move(p4)] { return q4->size(); };
    acc += *it4;
    (void)keep4;

    // Init-capture moving unique_ptr [u = std::move(u)].
    auto u5 = std::make_unique<std::vector<int>>(1, 42);
    auto it5 = u5->begin();
    auto keep5 = [u5 = std::move(u5)] { return u5->size(); };
    acc += *it5;
    (void)keep5;

    // Copying closure keeps pointee alive after copy leaves inner scope.
    auto p6 = std::make_shared<std::vector<int>>(1, 42);
    auto it6 = p6->begin();
    auto keep6 = [p6] { return p6->size(); };
    {
        auto copy6 = keep6;
        p6.reset();
        (void)copy6;
    }
    acc += *it6;
    (void)keep6;

    // Moving closure into outer vector transfers ownership across inner scope exit.
    auto p7 = std::make_shared<std::vector<int>>(1, 42);
    auto it7 = p7->begin();
    auto keep7 = [p7] { return p7->size(); };
    std::vector<decltype(keep7)> outer7;
    {
        auto inner7 = std::move(keep7);
        outer7.push_back(std::move(inner7));
        p7.reset();
    }
    acc += *it7;
    (void)outer7;

    // Capturing struct holding shared_ptr by value (local and parameter).
    auto p8 = std::make_shared<std::vector<int>>(1, 42);
    LambdaHolderBox box8{p8};
    auto it8 = box8.p->begin();
    auto keep8 = [box8] { return box8.p->size(); };
    p8.reset();
    box8.p.reset();
    acc += *it8;
    (void)keep8;

    auto it8b = param_box.p->begin();
    auto keep8b = [param_box] { return param_box.p->size(); };
    param_box.p.reset();
    acc += *it8b;
    (void)keep8b;

    // Capturing container of shared_ptr by value.
    auto p9 = std::make_shared<std::vector<int>>(1, 42);
    auto it9 = p9->begin();
    std::vector<std::shared_ptr<std::vector<int>>> vec9;
    vec9.push_back(p9);
    auto keep9 = [vec9] { return vec9[0]->size(); };
    vec9.clear();
    p9.reset();
    acc += *it9;
    (void)keep9;

    // Nested closure capturing another closure by value.
    auto p10 = std::make_shared<std::vector<int>>(1, 42);
    auto it10 = p10->begin();
    auto inner10 = [p10] { return p10->size(); };
    auto outer10 = [inner10 = std::move(inner10)] { return inner10(); };
    p10.reset();
    acc += *it10;
    (void)outer10;

    // std::function storing value-capturing lambda keeps shared_ptr alive.
    auto p11 = std::make_shared<std::vector<int>>(1, 42);
    auto it11 = p11->begin();
    std::function<int()> fn11 = [p11] { return static_cast<int>(p11->size()); };
    p11.reset();
    acc += *it11;
    (void)fn11;

    // Lifetime-extended const reference to lambda keeps shared_ptr alive in scope.
    auto p12 = std::make_shared<std::vector<int>>(1, 42);
    auto it12 = p12->begin();
    const auto& keep12 = [p12] { return p12->size(); };
    p12.reset();
    acc += *it12;
    (void)keep12;

    // Structured binding of pair containing a value-capturing lambda.
    auto p13 = std::make_shared<std::vector<int>>(1, 42);
    auto it13 = p13->begin();
    auto [keep13, tag13] = std::make_pair([p13] { return p13->size(); }, 1);
    p13.reset();
    acc += *it13;
    (void)keep13;
    (void)tag13;

    // Parameter shared_ptr captured by value.
    auto it14 = param_p->begin();
    auto keep14 = [param_p] { return param_p->size(); };
    param_p.reset();
    acc += *it14;
    (void)keep14;

    return acc;
}

void bad_r40_lambda_capture_smart_ptr() {
    // Value-capturing lambda leaving inner scope destroys its captured shared_ptr.
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = p1->begin();
    {
        auto keep1 = [p1] { return p1->size(); };
        p1.reset();
        (void)keep1;
    }
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Move init-capture of unique_ptr leaving inner scope destroys it.
    auto u2 = std::make_unique<std::vector<int>>(1, 42);
    auto it2 = u2->begin();
    {
        auto keep2 = [u2 = std::move(u2)] { return u2->size(); };
        (void)keep2;
    }
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Move init-capture of shared_ptr leaving inner scope destroys it.
    auto p3 = std::make_shared<std::vector<int>>(1, 42);
    auto it3 = p3->begin();
    {
        auto keep3 = [q3 = std::move(p3)] { return q3->size(); };
        (void)keep3;
    }
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // By-reference capture [&p] MUST NOT keep shared_ptr alive.
    auto p4 = std::make_shared<std::vector<int>>(1, 42);
    auto it4 = p4->begin();
    auto keep4 = [&p4] { return p4->size(); };
    p4.reset();
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    (void)keep4;

    // By-reference init-capture [&q = p] MUST NOT keep shared_ptr alive.
    auto p5 = std::make_shared<std::vector<int>>(1, 42);
    auto it5 = p5->begin();
    auto keep5 = [&q5 = p5] { return q5->size(); };
    p5.reset();
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    (void)keep5;

    // Discarded temporary lambda (void)[p]{}; MUST NOT keep p alive past the full-expression.
    auto p6 = std::make_shared<std::vector<int>>(1, 42);
    auto it6 = p6->begin();
    (void)[p6] {};
    p6.reset();
    use_int(*it6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Discarded temporary lambda moving unique_ptr destroys it at the semicolon.
    auto u7 = std::make_unique<std::vector<int>>(1, 42);
    auto it7 = u7->begin();
    (void)[u7 = std::move(u7)] {};
    use_int(*it7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Immediately-invoked temporary lambda moving unique_ptr destroys it after invocation.
    auto u8 = std::make_unique<std::vector<int>>(1, 42);
    auto it8 = u8->begin();
    (void)[u8 = std::move(u8)] { return u8->size(); }();
    use_int(*it8); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Immediately-invoked temporary lambda capturing shared_ptr dies after invocation.
    auto p9 = std::make_shared<std::vector<int>>(1, 42);
    auto it9 = p9->begin();
    (void)[p9] { return p9->size(); }();
    p9.reset();
    use_int(*it9); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Moved-from closure no longer owns p once destination closure leaves inner scope.
    auto p10 = std::make_shared<std::vector<int>>(1, 42);
    auto it10 = p10->begin();
    auto keep10 = [p10] { return p10->size(); };
    {
        auto moved10 = std::move(keep10);
        p10.reset();
        (void)moved10;
    }
    use_int(*it10); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // std::function reassigned to empty lambda releases captured shared_ptr.
    auto p11 = std::make_shared<std::vector<int>>(1, 42);
    auto it11 = p11->begin();
    std::function<int()> fn11 = [p11] { return static_cast<int>(p11->size()); };
    p11.reset();
    fn11 = [] { return 0; };
    use_int(*it11); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // std::vector<closure> clear releases moved-in closure's captured shared_ptr.
    auto p12 = std::make_shared<std::vector<int>>(1, 42);
    auto it12 = p12->begin();
    auto keep12 = [p12] { return p12->size(); };
    std::vector<decltype(keep12)> vec12;
    vec12.push_back(std::move(keep12));
    p12.reset();
    vec12.clear();
    use_int(*it12); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // std::weak_ptr init-capture MUST NOT keep shared_ptr alive.
    auto p13 = std::make_shared<std::vector<int>>(1, 42);
    auto it13 = p13->begin();
    auto keep13 = [wp13 = std::weak_ptr<std::vector<int>>(p13)] { return wp13.lock(); };
    p13.reset();
    use_int(*it13); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    (void)keep13;

    // std::reference_wrapper init-capture MUST NOT keep shared_ptr alive.
    auto p14 = std::make_shared<std::vector<int>>(1, 42);
    auto it14 = p14->begin();
    auto keep14 = [rw14 = std::reference_wrapper<std::shared_ptr<std::vector<int>>>(p14)] {
        return rw14.get()->size();
    };
    p14.reset();
    use_int(*it14); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    (void)keep14;

    // Lifetime-extended const reference to lambda releases ownership at scope exit.
    auto p15 = std::make_shared<std::vector<int>>(1, 42);
    auto it15 = p15->begin();
    {
        const auto& keep15 = [p15] { return p15->size(); };
        p15.reset();
        (void)keep15;
    }
    use_int(*it15); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

// ===========================================================================
// Round 41 (PRRT_kwDOWaTJHM7Kgqf-, PRRT_kwDOWaTJHM7KgqgG):
//   1. Process temporary smart-pointer destruction at full-expression boundaries
//   2. Preserve shared pointee identity through std::weak_ptr::lock()
// ===========================================================================

struct R41Holder {
    std::shared_ptr<std::vector<int>> sp;
};

struct R41CustomUniqueBox {
    std::unique_ptr<std::vector<int>> u;
    explicit R41CustomUniqueBox(std::unique_ptr<std::vector<int>> p) : u(std::move(p)) {}
};

struct R41WeakBox {
    std::weak_ptr<std::vector<int>> w;
};

std::shared_ptr<std::vector<int>> r41_get_cached_shared();
std::unique_ptr<std::vector<int>> r41_make_custom_unique();
void r41_consume_int(int);

void bad_r41_temp_smart_ptr_full_expr_dtor(bool cond) {
    // Direct Codex repro: owning shared_ptr temporary used as receiver dies at semicolon.
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = std::shared_ptr<std::vector<int>>(std::move(p1))->begin();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Owning unique_ptr move temporary used as receiver dies at semicolon.
    auto u2 = std::make_unique<std::vector<int>>(1, 42);
    auto it2 = std::unique_ptr<std::vector<int>>(std::move(u2))->begin();
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Temporary make_shared / make_unique / custom unique_ptr factory used as receiver.
    auto it3 = std::make_shared<std::vector<int>>(1, 42)->begin();
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it4 = std::make_unique<std::vector<int>>(1, 42)->begin();
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto it5 = r41_make_custom_unique()->begin();
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Temporary static_pointer_cast / std::exchange moving sole owner.
    auto p6 = std::make_shared<std::vector<int>>(1, 42);
    auto it6 = std::static_pointer_cast<std::vector<int>>(std::move(p6))->begin();
    use_int(*it6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p7 = std::make_shared<std::vector<int>>(1, 42);
    auto it7 = std::exchange(p7, nullptr)->begin();
    use_int(*it7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Temporary data() pointer in initializer and assignment.
    auto* raw8 = std::make_unique<std::vector<int>>(1, 42)->data();
    use_int(*raw8); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto u9 = std::make_unique<std::vector<int>>(1, 42);
    int* q9 = nullptr;
    q9 = std::unique_ptr<std::vector<int>>(std::move(u9))->data();
    use_int(*q9); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Temporary destroyed in if-condition, short-circuiting && / ||, and ternary.
    auto p10 = std::make_shared<std::vector<int>>(1, 42);
    auto it10 = p10->begin();
    if (std::shared_ptr<std::vector<int>>(std::move(p10))->empty()) {}
    use_int(*it10); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p11 = std::make_shared<std::vector<int>>(1, 42);
    auto it11 = p11->begin();
    if (cond && std::shared_ptr<std::vector<int>>(std::move(p11))->empty()) {}
    use_int(*it11); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p12 = std::make_shared<std::vector<int>>(1, 42);
    auto it12 = (cond ? std::make_shared<std::vector<int>>(1, 42) : p12)->begin();
    use_int(*it12); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Composite temporaries holding moved smart pointers (aggregate, pair, vector, custom box).
    auto p13 = std::make_shared<std::vector<int>>(1, 42);
    auto it13 = R41Holder{std::move(p13)}.sp->begin();
    use_int(*it13); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p14 = std::make_shared<std::vector<int>>(1, 42);
    auto it14 = std::pair<std::shared_ptr<std::vector<int>>, int>(std::move(p14), 1).first->begin();
    use_int(*it14); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p15 = std::make_shared<std::vector<int>>(1, 42);
    auto it15 = std::array<std::shared_ptr<std::vector<int>>, 1>{std::move(p15)}[0]->begin();
    use_int(*it15); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto u16 = std::make_unique<std::vector<int>>(1, 42);
    auto it16 = u16->begin();
    (void)R41CustomUniqueBox(std::move(u16)).u->size();
    use_int(*it16); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Aliasing shared_ptr temporary moving its own vector's control block.
    auto p17 = std::make_shared<std::vector<int>>(1, 42);
    auto* raw17 = std::shared_ptr<int>(std::move(p17), p17->data()).get();
    use_int(*raw17); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Temporary unique_ptr swap destroys the swapped-out old allocation at the semicolon.
    auto u18 = std::make_unique<std::vector<int>>(1, 42);
    auto it18 = u18->begin();
    std::make_unique<std::vector<int>>(1, 99).swap(u18);
    use_int(*it18); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_r41_temp_smart_ptr_safe(bool cond) {
    int acc = 0;

    // Copied shared_ptr temporary dies, but `p` still owns the vector.
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = std::shared_ptr<std::vector<int>>(p1)->begin();
    acc += *it1;

    // Copy-elided / moved into `q`: `q` owns the vector.
    auto p2 = std::make_shared<std::vector<int>>(1, 42);
    auto q2 = std::shared_ptr<std::vector<int>>(std::move(p2));
    auto it2 = q2->begin();
    acc += *it2;

    // Lifetime-extended const reference keeps temporary alive for scope.
    const auto& q3 = std::make_shared<std::vector<int>>(1, 42);
    auto it3 = q3->begin();
    acc += *it3;

    // Dereferenced BEFORE the full-expression ends.
    int x4 = *std::make_shared<std::vector<int>>(1, 42)->begin();
    acc += x4;

    // Passed into a call within the same full-expression.
    r41_consume_int(*std::make_shared<std::vector<int>>(1, 42)->begin());

    // By-value constructor parameter consumes temporary without invalidating constructed owner.
    auto u5 = std::make_unique<std::vector<int>>(1, 42);
    auto it5 = u5->begin();
    R41CustomUniqueBox box5(std::move(u5));
    acc += *it5;
    (void)box5;

    // Short-circuiting with copied shared_ptr temporary keeps `p` alive.
    auto p6 = std::make_shared<std::vector<int>>(1, 42);
    auto it6 = p6->begin();
    if (cond && std::shared_ptr<std::vector<int>>(p6)->empty()) {}
    acc += *it6;

    // Ternary of copied shared_ptr temporaries keeps both owners alive.
    auto p7a = std::make_shared<std::vector<int>>(1, 42);
    auto p7b = std::make_shared<std::vector<int>>(1, 99);
    auto it7 = (cond ? std::shared_ptr<std::vector<int>>(p7a)
                     : std::shared_ptr<std::vector<int>>(p7b))
                   ->begin();
    acc += *it7;

    // Move-assignment from temporary consumes temporary before its dtor runs.
    std::unique_ptr<std::vector<int>> u8;
    u8 = std::make_unique<std::vector<int>>(1, 42);
    auto it8 = u8->begin();
    acc += *it8;

    // Moving subobject out of temporary pair transfers ownership into `q9`.
    auto u9 = std::make_unique<std::vector<int>>(1, 42);
    auto it9 = u9->begin();
    auto q9 = std::pair<std::unique_ptr<std::vector<int>>, int>(std::move(u9), 1).first;
    acc += *it9;
    (void)q9;

    // Opaque function returning shared_ptr may share external ownership: zero false positive.
    auto it10 = r41_get_cached_shared()->begin();
    acc += *it10;

    // Temporary unique_ptr::release() detaches before temporary dtor runs.
    auto* raw11 = std::make_unique<std::vector<int>>(1, 42).release();
    acc += raw11->front();

    // Aliasing shared_ptr temporary pointing to live local vector does not invalidate local vector.
    std::vector<int> local12(1, 42);
    auto owner12 = std::make_shared<int>(0);
    auto it12 = std::shared_ptr<std::vector<int>>(std::move(owner12), &local12)->begin();
    acc += *it12;

    // Immediate lambda dereference happens before full-expression temporary dtor.
    auto p13 = std::make_shared<std::vector<int>>(1, 42);
    acc += *[q13 = std::move(p13)] { return q13->begin(); }();

    return acc;
}

void bad_r41_weak_ptr_lock(bool cond,
                           std::shared_ptr<CastDerived> param_d,
                           std::weak_ptr<std::vector<int>> param_w) {
    // Direct Codex repro: weak_ptr::lock() preserves shared pointee identity.
    auto a1 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w1 = a1;
    auto b1 = w1.lock();
    auto it1 = b1->begin();
    a1->clear();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Reverse direction: mutating through locked shared_ptr invalidates original's iterator.
    auto a2 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w2(a2);
    auto b2 = w2.lock();
    auto it2 = a2->begin();
    b2->clear();
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // lock() may return empty, so `b3` must NOT suppress `a3.reset()` invalidation.
    auto a3 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w3 = a3;
    auto b3 = w3.lock();
    auto it3 = b3->begin();
    a3.reset();
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // weak_ptr itself MUST NOT keep shared_ptr allocation alive.
    auto a4 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w4 = a4;
    auto it4 = a4->begin();
    a4.reset();
    (void)w4;
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Assignment, copy, move, swap, and std::exchange propagate observed identity.
    auto a5 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w5a;
    w5a = a5;
    auto w5b = w5a;
    auto w5c = std::move(w5b);
    std::weak_ptr<std::vector<int>> w5d;
    w5d.swap(w5c);
    auto w5e = std::exchange(w5d, std::weak_ptr<std::vector<int>>{});
    auto b5 = w5e.lock();
    auto it5 = b5->begin();
    a5->clear();
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Conditional weak_ptr assignment joined across CFG paths.
    auto a6 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w6;
    if (cond) w6 = a6;
    auto b6 = w6.lock();
    auto it6 = b6->begin();
    a6->clear();
    use_int(*it6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Struct field and container holding weak_ptr.
    auto a7 = std::make_shared<std::vector<int>>(1, 42);
    R41WeakBox box7{a7};
    auto b7 = box7.w.lock();
    auto it7 = b7->begin();
    a7->clear();
    use_int(*it7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a8 = std::make_shared<std::vector<int>>(1, 42);
    std::vector<std::weak_ptr<std::vector<int>>> ws8;
    ws8.push_back(a8);
    auto b8 = ws8[0].lock();
    auto it8 = b8->begin();
    a8->clear();
    use_int(*it8); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Aliasing shared_ptr -> weak_ptr -> lock() preserves stored-pointer target.
    std::vector<int> v9(1, 42);
    auto owner9 = std::make_shared<int>(0);
    std::shared_ptr<std::vector<int>> alias9(owner9, &v9);
    std::weak_ptr<std::vector<int>> w9 = alias9;
    auto b9 = w9.lock();
    auto it9 = b9->begin();
    v9.clear();
    use_int(*it9); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Direct shared_ptr construction from weak_ptr + derived-to-base weak_ptr conversion.
    auto a10 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w10 = a10;
    std::shared_ptr<std::vector<int>> b10(w10);
    auto it10 = b10->begin();
    a10->clear();
    use_int(*it10); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::weak_ptr<CastBase> w11;
    w11 = param_d;
    auto b11 = w11.lock();
    auto it11 = b11->v.begin();
    param_d->v.clear();
    use_int(*it11); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Repeated lock() on the same weak_ptr parameter shares identity.
    auto b12a = param_w.lock();
    auto b12b = param_w.lock();
    auto it12 = b12a->begin();
    b12b->clear();
    use_int(*it12); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Temporary lock() receiver followed by clear() or after a.reset().
    auto a13 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w13 = a13;
    auto it13 = w13.lock()->begin();
    a13->clear();
    use_int(*it13); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int ok_r41_weak_ptr_safe() {
    int acc = 0;

    // Default-constructed weak_ptr does not alias `a`.
    auto a1 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w1;
    auto b1 = w1.lock();
    if (b1) {
        auto it1 = b1->begin();
        a1->clear();
        acc += *it1;
    }

    // Reset weak_ptr does not alias `a`.
    auto a2 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w2 = a2;
    w2.reset();
    auto b2 = w2.lock();
    if (b2) {
        auto it2 = b2->begin();
        a2->clear();
        acc += *it2;
    }

    // Empty-assigned weak_ptr does not alias `a`.
    auto a3 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w3 = a3;
    w3 = std::weak_ptr<std::vector<int>>{};
    auto b3 = w3.lock();
    if (b3) {
        auto it3 = b3->begin();
        a3->clear();
        acc += *it3;
    }

    // Swapping with empty weak_ptr detaches `w4` from `a4`.
    auto a4 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w4 = a4;
    std::weak_ptr<std::vector<int>> w4_empty;
    std::swap(w4, w4_empty);
    auto b4 = w4.lock();
    if (b4) {
        auto it4 = b4->begin();
        a4->clear();
        acc += *it4;
    }

    // Temporary lock() while `a5` remains alive does not invalidate iterator at semicolon.
    auto a5 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w5 = a5;
    auto it5 = w5.lock()->begin();
    acc += *it5;

    // Resetting or destroying weak_ptr never invalidates `a6`'s iterator.
    auto a6 = std::make_shared<std::vector<int>>(1, 42);
    auto it6 = a6->begin();
    {
        std::weak_ptr<std::vector<int>> w6 = a6;
        w6.reset();
    }
    acc += *it6;

    return acc;
}

struct R42PairHolder {
    std::shared_ptr<std::vector<int>> a;
    std::shared_ptr<std::vector<int>> b;
};

struct R42NestedHolder {
    R42PairHolder inner;
};

struct R42Resettable {
    std::shared_ptr<std::vector<int>> a;
    void drop();
    int peek() const;
};

struct [[clang::annotate("safecpp.allow_view_field")]] R42RefHolder {
    std::shared_ptr<std::vector<int>>& sp;
};

struct R42DropBox {
    explicit R42DropBox(std::shared_ptr<std::vector<int>>) {}
    ~R42DropBox() {}
};

void r42_take_shared(std::shared_ptr<std::vector<int>>);
void r42_opaque_lref(std::shared_ptr<std::vector<int>>&);
void r42_opaque_rref(std::shared_ptr<std::vector<int>>&&);
void r42_opaque_cref(const std::shared_ptr<std::vector<int>>&);

int ok_r42_temp_shared_ptr_keeps_alive(bool cond, std::shared_ptr<std::vector<int>> param_p) {
    int acc = 0;

    // Direct Codex P2 repro: live temporary shared_ptr keeps vector alive across p.reset().
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = p1->begin();
    int v1 = (std::shared_ptr<std::vector<int>>(p1), (p1.reset(), *it1));
    acc += v1;

    // Parameter shared_ptr kept alive by live temporary copy across param_p.reset().
    auto it2 = param_p->begin();
    int v2 = (std::shared_ptr<std::vector<int>>(param_p), (param_p.reset(), *it2));
    acc += v2;

    // Two live temporaries keep vector alive across p.reset() inside full-expression.
    auto p3 = std::make_shared<std::vector<int>>(1, 42);
    auto it3 = p3->begin();
    int v3 = (std::shared_ptr<std::vector<int>>(p3), std::shared_ptr<std::vector<int>>(p3),
              (p3.reset(), *it3));
    acc += v3;

    // Composite aggregate temporary holding shared_ptr keeps vector alive until semicolon.
    auto p4 = std::make_shared<std::vector<int>>(1, 42);
    auto it4 = p4->begin();
    int v4 = ((void)R41Holder{p4}, (p4.reset(), *it4));
    acc += v4;

    // Composite std::pair and std::array temporaries holding shared_ptr.
    auto p5 = std::make_shared<std::vector<int>>(1, 42);
    auto it5 = p5->begin();
    int v5 = ((void)std::pair<std::shared_ptr<std::vector<int>>, int>(p5, 0), (p5.reset(), *it5));
    acc += v5;

    auto p6 = std::make_shared<std::vector<int>>(1, 42);
    auto it6 = p6->begin();
    int v6 = ((void)std::array<std::shared_ptr<std::vector<int>>, 1>{p6}, (p6.reset(), *it6));
    acc += v6;

    // Lambda closure capturing shared_ptr by value keeps vector alive until semicolon.
    auto p7 = std::make_shared<std::vector<int>>(1, 42);
    auto it7 = p7->begin();
    int v7 = ((void)[p7] {}, (p7.reset(), *it7));
    acc += v7;

    // Multi-capture lambda temporary survives an inner branch join without losing ownership.
    auto p8a = std::make_shared<std::vector<int>>(1, 42);
    auto p8b = std::make_shared<std::vector<int>>(1, 99);
    auto it8 = p8a->begin();
    int v8 = ((void)[p8a, p8b] {}, (void)(cond ? 1 : 2), (p8a.reset(), *it8));
    acc += v8;

    // Temporary vector copy from a container with guaranteed ownership keeps vector alive.
    auto p9 = std::make_shared<std::vector<int>>(1, 42);
    auto it9 = p9->begin();
    std::vector<std::shared_ptr<std::vector<int>>> vec9;
    vec9.push_back(p9);
    int v9 = (std::vector<std::shared_ptr<std::vector<int>>>(vec9), (vec9.clear(), p9.reset(), *it9));
    acc += v9;

    // std::exchange returns a temporary shared_ptr keeping old pointee alive until semicolon.
    auto p10 = std::make_shared<std::vector<int>>(1, 42);
    auto it10 = p10->begin();
    int v10 = (std::exchange(p10, nullptr), *it10);
    acc += v10;

    // Temporary created unconditionally on the branch where p.reset() and *it execute.
    auto p11 = std::make_shared<std::vector<int>>(1, 42);
    auto it11 = p11->begin();
    int v11 = cond ? (std::shared_ptr<std::vector<int>>(p11), (p11.reset(), *it11)) : 0;
    acc += v11;

    // Aliasing shared_ptr temporary shares control block and keeps pointee alive.
    auto p12 = std::make_shared<std::vector<int>>(1, 42);
    auto it12 = p12->begin();
    int dummy12 = 0;
    int v12 = (std::shared_ptr<int>(p12, &dummy12), (p12.reset(), *it12));
    acc += v12;

    // Two-field composite temporary: resetting field `a` leaves field `b` owning `p13`.
    auto p13 = std::make_shared<std::vector<int>>(1, 42);
    auto it13 = p13->begin();
    int v13 = (R42PairHolder{p13, p13}.a.reset(), (p13.reset(), *it13));
    acc += v13;

    // Const method / const-ref observer / non-mutable lambda call do not downgrade temporary.
    auto p14 = std::make_shared<std::vector<int>>(1, 42);
    auto it14 = p14->begin();
    int v14 = ((void)R42Resettable{p14}.peek(), (p14.reset(), *it14));
    acc += v14;

    auto p15 = std::make_shared<std::vector<int>>(1, 42);
    auto it15 = p15->begin();
    int v15 = (r42_opaque_cref(std::array<std::shared_ptr<std::vector<int>>, 1>{p15}[0]),
               (p15.reset(), *it15));
    acc += v15;

    auto p16 = std::make_shared<std::vector<int>>(1, 42);
    auto it16 = p16->begin();
    int v16 = ((void)[p16]() { return p16->size(); }(), (p16.reset(), *it16));
    acc += v16;

    // Swapping one field of a two-field composite temporary keeps sibling field `b` alive.
    auto p17 = std::make_shared<std::vector<int>>(1, 42);
    auto it17 = p17->begin();
    std::shared_ptr<std::vector<int>> empty17;
    int v17 = (R42PairHolder{p17, p17}.a.swap(empty17), empty17.reset(), p17.reset(), *it17);
    acc += v17;

    return acc;
}

void bad_r42_temp_shared_ptr_ownership(bool cond, std::size_t n) {
    // Temporary dies at semicolon; dereference after semicolon MUST still warn.
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = p1->begin();
    (std::shared_ptr<std::vector<int>>(p1), p1.reset());
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Two temporaries both die at semicolon; second dtor excludes itself and invalidates.
    auto p2 = std::make_shared<std::vector<int>>(1, 42);
    auto it2 = p2->begin();
    (std::shared_ptr<std::vector<int>>(p2), std::shared_ptr<std::vector<int>>(p2), p2.reset());
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Composite aggregate temporary dies at semicolon; dereference after semicolon warns.
    auto p3 = std::make_shared<std::vector<int>>(1, 42);
    auto it3 = p3->begin();
    ((void)R41Holder{p3}, p3.reset());
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Composite lambda temporary dies at semicolon; dereference after semicolon warns.
    auto p4 = std::make_shared<std::vector<int>>(1, 42);
    auto it4 = p4->begin();
    ((void)[p4] {}, p4.reset());
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Conditional temporary on only ONE arm of ternary must NOT count as guaranteed owner.
    auto p5 = std::make_shared<std::vector<int>>(1, 42);
    auto it5 = p5->begin();
    int v5 = ((cond ? (void)std::shared_ptr<std::vector<int>>(p5) : (void)0),
              (p5.reset(), *it5)); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v5);

    // Conditional temporary inside short-circuit && must NOT count as guaranteed owner.
    auto p6 = std::make_shared<std::vector<int>>(1, 42);
    auto it6 = p6->begin();
    int v6 = ((void)(cond && (std::shared_ptr<std::vector<int>>(p6), true)),
              (p6.reset(), *it6)); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v6);

    // Composite temporary initialized with conditional field must NOT guarantee ownership.
    auto p7 = std::make_shared<std::vector<int>>(1, 42);
    auto it7 = p7->begin();
    int v7 = ((void)R41Holder{cond ? p7 : std::shared_ptr<std::vector<int>>{}},
              (p7.reset(), *it7)); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v7);

    // Potentially empty dynamic_pointer_cast temporary must NOT suppress invalidation.
    auto p8 = std::make_shared<CastBase>();
    auto it8 = p8->v.begin();
    int v8 = (std::dynamic_pointer_cast<CastDerived>(p8),
              (p8.reset(), *it8)); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v8);

    // Potentially empty weak_ptr::lock() temporary must NOT suppress invalidation.
    auto p9 = std::make_shared<std::vector<int>>(1, 42);
    std::weak_ptr<std::vector<int>> w9 = p9;
    auto it9 = p9->begin();
    int v9 = (w9.lock(),
              (p9.reset(), *it9)); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v9);

    // Consumed temporary (passed by value) is no longer guaranteed live at p.reset().
    auto p10 = std::make_shared<std::vector<int>>(1, 42);
    auto it10 = p10->begin();
    int v10 = (r42_take_shared(std::shared_ptr<std::vector<int>>(p10)),
               (p10.reset(), *it10)); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v10);

    // Resetting the sole temporary owner invalidates immediately.
    auto p11 = std::make_shared<std::vector<int>>(1, 42);
    auto it11 = p11->begin();
    int v11 = (std::shared_ptr<std::vector<int>>(std::move(p11)).reset(),
               *it11); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v11);

    // Resetting the temporary copy before p.reset() leaves no live owner at p.reset().
    auto p12 = std::make_shared<std::vector<int>>(1, 42);
    auto it12 = p12->begin();
    int v12 = (std::shared_ptr<std::vector<int>>(p12).reset(),
               (p12.reset(), *it12)); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v12);

    // Assigning nullptr to the temporary copy before p.reset() leaves no live owner.
    auto p13 = std::make_shared<std::vector<int>>(1, 42);
    auto it13 = p13->begin();
    int v13 = ((std::shared_ptr<std::vector<int>>(p13) = nullptr),
               (p13.reset(), *it13)); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v13);

    // Resetting the sole subobject field of a composite temporary invalidates immediately.
    auto p14 = std::make_shared<std::vector<int>>(1, 42);
    auto it14 = p14->begin();
    int v14 = (R41Holder{std::move(p14)}.sp.reset(),
               *it14); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v14);

    // Non-owning temporaries (weak_ptr, ref-capturing lambda, ref-field holder, dropping ctor).
    auto p15 = std::make_shared<std::vector<int>>(1, 42);
    auto it15 = p15->begin();
    int v15 = (std::weak_ptr<std::vector<int>>(p15),
               (p15.reset(), *it15)); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v15);

    auto p16 = std::make_shared<std::vector<int>>(1, 42);
    auto it16 = p16->begin();
    int v16 = ((void)[&p16] {},
               (p16.reset(), *it16)); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v16);

    auto p17 = std::make_shared<std::vector<int>>(1, 42);
    auto it17 = p17->begin();
    int v17 = ((void)R42RefHolder{p17},
               (p17.reset(), *it17)); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v17);

    auto p18 = std::make_shared<std::vector<int>>(1, 42);
    auto it18 = p18->begin();
    int v18 = (R42DropBox(p18),
               (p18.reset(), *it18)); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v18);

    // Fill vector temporary with runtime count `n` (could be 0) cannot guarantee ownership.
    auto p19 = std::make_shared<std::vector<int>>(1, 42);
    auto it19 = p19->begin();
    int v19 = (std::vector<std::shared_ptr<std::vector<int>>>(n, p19),
               (p19.reset(), *it19)); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v19);

    // Copied vector temporary after pop_back() cannot guarantee ownership.
    auto p20 = std::make_shared<std::vector<int>>(1, 42);
    auto it20 = p20->begin();
    std::vector<std::shared_ptr<std::vector<int>>> vec20;
    vec20.push_back(p20);
    vec20.pop_back();
    int v20 = (std::vector<std::shared_ptr<std::vector<int>>>(vec20),
               (p20.reset(), *it20)); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v20);

    // Accessor / nested subobject .reset() and operator= on temporaries.
    auto p21 = std::make_shared<std::vector<int>>(1, 42);
    auto it21 = p21->begin();
    int v21 = (std::array<std::shared_ptr<std::vector<int>>, 1>{p21}[0].reset(),
               p21.reset(), *it21); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v21);

    auto p22 = std::make_shared<std::vector<int>>(1, 42);
    auto it22 = p22->begin();
    int v22 = ((std::array<std::shared_ptr<std::vector<int>>, 1>{p22}.front() = nullptr),
               p22.reset(), *it22); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v22);

    auto p23 = std::make_shared<std::vector<int>>(1, 42);
    auto it23 = p23->begin();
    int v23 = (R42NestedHolder{R42PairHolder{p23, nullptr}}.inner.a.reset(),
               p23.reset(), *it23); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v23);

    // Subobject/composite .swap(), std::swap(), and std::exchange() on temporaries.
    auto p24 = std::make_shared<std::vector<int>>(1, 42);
    auto it24 = p24->begin();
    std::shared_ptr<std::vector<int>> empty24;
    int v24 = (R41Holder{p24}.sp.swap(empty24), empty24.reset(),
               p24.reset(), *it24); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v24);

    auto p25 = std::make_shared<std::vector<int>>(1, 42);
    auto it25 = p25->begin();
    std::shared_ptr<std::vector<int>> empty25;
    int v25 = (std::swap(empty25, std::array<std::shared_ptr<std::vector<int>>, 1>{p25}[0]),
               empty25.reset(), p25.reset(), *it25); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v25);

    auto p26 = std::make_shared<std::vector<int>>(1, 42);
    auto it26 = p26->begin();
    int v26 = (std::exchange(std::array<std::shared_ptr<std::vector<int>>, 1>{p26}[0], nullptr).reset(),
               p26.reset(), *it26); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v26);

    auto p27 = std::make_shared<std::vector<int>>(1, 42);
    auto it27 = p27->begin();
    std::vector<std::shared_ptr<std::vector<int>>> vec27;
    vec27.push_back(p27);
    std::vector<std::shared_ptr<std::vector<int>>> empty_vec27;
    int v27 = (std::vector<std::shared_ptr<std::vector<int>>>(std::move(vec27)).swap(empty_vec27),
               empty_vec27.clear(), p27.reset(), *it27); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v27);

    // Whole-object operator= on composite temporaries.
    auto p28 = std::make_shared<std::vector<int>>(1, 42);
    auto it28 = p28->begin();
    int v28 = ((std::pair<std::shared_ptr<std::vector<int>>, int>(p28, 0) = {}),
               p28.reset(), *it28); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v28);

    auto p29 = std::make_shared<std::vector<int>>(1, 42);
    auto it29 = p29->begin();
    int v29 = ((R42Resettable{p29} = {}),
               p29.reset(), *it29); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v29);

    // Non-const opaque method and mutable lambda call on composite temporaries.
    auto p30 = std::make_shared<std::vector<int>>(1, 42);
    auto it30 = p30->begin();
    int v30 = (R42Resettable{p30}.drop(),
               p30.reset(), *it30); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v30);

    auto p31 = std::make_shared<std::vector<int>>(1, 42);
    auto it31 = p31->begin();
    int v31 = ([p31]() mutable { p31.reset(); }(),
               p31.reset(), *it31); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v31);

    // Mutable lvalue/rvalue ref arguments rooted at temporary subobjects/elements.
    auto p32 = std::make_shared<std::vector<int>>(1, 42);
    auto it32 = p32->begin();
    int v32 = (r42_opaque_lref(std::array<std::shared_ptr<std::vector<int>>, 1>{p32}[0]),
               p32.reset(), *it32); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v32);

    auto p33 = std::make_shared<std::vector<int>>(1, 42);
    auto it33 = p33->begin();
    int v33 = (r42_opaque_rref(std::move(std::array<std::shared_ptr<std::vector<int>>, 1>{p33}[0])),
               p33.reset(), *it33); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v33);
}

// ===========================================================================
// Round 43 (IC_kwDOWaTJHM8AAAAB6nG8hg):
//   Update captured/member smart-pointer ownership when invoking named
//   mutable lambdas, deducing-this lambdas/methods, std::function/
//   move_only_function/copyable_function, std::invoke/invoke_r, PMFs, and
//   non-const user wrapper methods.
// ===========================================================================

struct R43MutFunctor {
    std::shared_ptr<std::vector<int>> sp;
    void operator()();
};

struct R43ConstFunctor {
    std::shared_ptr<std::vector<int>> sp;
    int operator()() const;
};

struct R43MutableFieldBox {
    mutable std::shared_ptr<std::vector<int>> sp;
    void drop() const;
};

struct R43ExplicitThisBox {
    std::shared_ptr<std::vector<int>> sp;
    void drop_this(this R43ExplicitThisBox& self);
    int peek_this(this const R43ExplicitThisBox& self);
};

void r43_opaque_drop_ref(R42Resettable&);
void r43_opaque_drop_ptr(R42Resettable*);
void r43_opaque_peek_cref(const R42Resettable&);
void r43_opaque_peek_cptr(const R42Resettable*);

int ok_r43_named_callable_and_wrapper_ownership_safe() {
    int acc = 0;

    // Named const (non-mutable) lambda invoked directly, via operator(), std::invoke, std::cref.
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = p1->begin();
    auto keep1 = [p1] { return p1->size(); };
    p1.reset();
    (void)keep1();
    (void)keep1.operator()();
    (void)std::invoke(keep1);
    (void)std::invoke_r<std::size_t>(keep1);
    (void)std::cref(keep1)();
    acc += *it1;

    // Uninvoked named mutable lambda still owns p2.
    auto p2 = std::make_shared<std::vector<int>>(1, 42);
    auto it2 = p2->begin();
    auto keep2 = [p2]() mutable { p2.reset(); };
    p2.reset();
    acc += *it2;
    (void)keep2;

    // Invoked named mutable lambda while another live shared_ptr q3 still owns the pointee.
    auto p3 = std::make_shared<std::vector<int>>(1, 42);
    auto q3 = p3;
    auto it3 = p3->begin();
    auto keep3 = [p3]() mutable { p3.reset(); };
    p3.reset();
    keep3();
    acc += *it3;
    (void)q3;

    // Named struct with const method called directly, via std::invoke, and via PMF.
    auto p4 = std::make_shared<std::vector<int>>(1, 42);
    auto it4 = p4->begin();
    R42Resettable r4{p4};
    p4.reset();
    (void)r4.peek();
    (void)std::invoke(&R42Resettable::peek, r4);
    (void)(r4.*(&R42Resettable::peek))();
    acc += *it4;

    // Named const functor struct.
    auto p5 = std::make_shared<std::vector<int>>(1, 42);
    auto it5 = p5->begin();
    R43ConstFunctor cf5{p5};
    p5.reset();
    (void)cf5();
    acc += *it5;

    // std::function / move_only_function / copyable_function wrapping a const lambda.
    auto p6 = std::make_shared<std::vector<int>>(1, 42);
    auto it6 = p6->begin();
    std::function<int()> fn6 = [p6] { return static_cast<int>(p6->size()); };
    p6.reset();
    (void)fn6();
    (void)fn6.operator()();
    (void)std::invoke(fn6);
    acc += *it6;

    auto p7 = std::make_shared<std::vector<int>>(1, 42);
    auto it7 = p7->begin();
    std::move_only_function<int()> mfn7 = [p7] { return static_cast<int>(p7->size()); };
    p7.reset();
    (void)mfn7();
    (void)std::invoke(mfn7);
    acc += *it7;

    auto p8 = std::make_shared<std::vector<int>>(1, 42);
    auto it8 = p8->begin();
    std::copyable_function<int()> cfn8 = [p8] { return static_cast<int>(p8->size()); };
    p8.reset();
    (void)cfn8();
    acc += *it8;

    // Uninvoked std::function wrapping a mutable lambda still keeps allocation alive.
    auto p9 = std::make_shared<std::vector<int>>(1, 42);
    auto it9 = p9->begin();
    std::function<void()> fn9 = [p9]() mutable { p9.reset(); };
    p9.reset();
    acc += *it9;
    (void)fn9;

    // std::function reassigned from mutable lambda to const lambda stays valid when invoked.
    auto p10 = std::make_shared<std::vector<int>>(1, 42);
    auto it10 = p10->begin();
    std::function<void()> fn10 = [p10]() mutable { p10.reset(); };
    fn10 = [p10] { (void)p10->size(); };
    p10.reset();
    fn10();
    acc += *it10;

    // C++23 deducing-this const lambda and by-value self lambda called on lvalue.
    auto p11 = std::make_shared<std::vector<int>>(1, 42);
    auto it11 = p11->begin();
    auto keep11 = [p11](this const auto& self) {
        (void)self;
        return p11->size();
    };
    p11.reset();
    (void)keep11();
    (void)keep11.operator()();
    (void)std::invoke(keep11);
    acc += *it11;

    auto p12 = std::make_shared<std::vector<int>>(1, 42);
    auto it12 = p12->begin();
    auto keep12 = [p12](this auto self) {
        (void)self;
        p12.reset();
    };
    p12.reset();
    keep12();
    std::invoke(keep12);
    acc += *it12;

    // C++23 explicit-this const struct method.
    auto p13 = std::make_shared<std::vector<int>>(1, 42);
    auto it13 = p13->begin();
    R43ExplicitThisBox box13{p13};
    p13.reset();
    (void)box13.peek_this();
    acc += *it13;

    // Const lambda capturing unique_ptr by move, invoked directly.
    auto u14 = std::make_unique<std::vector<int>>(1, 42);
    auto it14 = u14->begin();
    auto keep14 = [u14 = std::move(u14)] { return u14->size(); };
    (void)keep14();
    acc += *it14;

    // Temporary const lambda invoked via std::invoke inside comma expression.
    auto p15 = std::make_shared<std::vector<int>>(1, 42);
    auto it15 = p15->begin();
    acc += ((void)std::invoke([p15] { return p15->size(); }), (p15.reset(), *it15));

    // Const lambda capturing both a mutable std::function (for p16a) and a separate shared_ptr
    // p16b: invoking outer does NOT downgrade p16b.
    auto p16a = std::make_shared<std::vector<int>>(1, 10);
    auto p16b = std::make_shared<std::vector<int>>(1, 42);
    auto it16b = p16b->begin();
    std::function<void()> inner16 = [p16a]() mutable { p16a.reset(); };
    auto outer16 = [inner16 = std::move(inner16), p16b] {
        inner16();
        return p16b->size();
    };
    p16a.reset();
    p16b.reset();
    (void)outer16();
    acc += *it16b;

    // Different constant map key insert_or_assign preserves existing key's shared_ptr.
    auto p17 = std::make_shared<std::vector<int>>(1, 42);
    auto it17 = p17->begin();
    std::map<int, std::shared_ptr<std::vector<int>>> m17;
    m17.try_emplace(1, p17);
    p17.reset();
    m17.insert_or_assign(2, nullptr);
    acc += *it17;

    // In-place const lambda in std::optional<std::function> and std::vector<std::function>.
    auto p18 = std::make_shared<std::vector<int>>(1, 42);
    auto it18 = p18->begin();
    std::optional<std::function<int()>> ofn18([p18] { return static_cast<int>(p18->size()); });
    p18.reset();
    (void)(*ofn18)();
    acc += *it18;

    auto p19 = std::make_shared<std::vector<int>>(1, 42);
    auto it19 = p19->begin();
    std::vector<std::function<int()>> vfn19;
    vfn19.emplace_back([p19] { return static_cast<int>(p19->size()); });
    p19.reset();
    (void)vfn19[0]();
    acc += *it19;

    // std::ref into std::function: uninvoked mutable lambda or invoked const lambda stay clean.
    auto p20 = std::make_shared<std::vector<int>>(1, 42);
    auto it20 = p20->begin();
    auto keep20 = [p20]() mutable { p20.reset(); };
    std::function<void()> fn20 = std::ref(keep20);
    p20.reset();
    acc += *it20;
    (void)fn20;

    auto p21 = std::make_shared<std::vector<int>>(1, 42);
    auto it21 = p21->begin();
    auto keep21 = [p21] { return static_cast<int>(p21->size()); };
    std::function<int()> fn21 = std::ref(keep21);
    p21.reset();
    (void)fn21();
    acc += *it21;

    // Const reference / const pointer observers do not downgrade named wrapper ownership.
    auto p22 = std::make_shared<std::vector<int>>(1, 42);
    auto it22 = p22->begin();
    R42Resettable r22{p22};
    p22.reset();
    r43_opaque_peek_cref(r22);
    r43_opaque_peek_cptr(&r22);
    std::invoke(r43_opaque_peek_cref, r22);
    acc += *it22;

    return acc;
}

void bad_r43_named_callable_and_wrapper_ownership(bool cond, R42Resettable& param_r) {
    // 1. Direct Codex P2 repro: named mutable lambda resets captured shared_ptr.
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = p1->begin();
    auto keep1 = [p1]() mutable { p1.reset(); };
    p1.reset();
    keep1();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 2. Reversed order: keep2() invoked before p2.reset().
    auto p2 = std::make_shared<std::vector<int>>(1, 42);
    auto it2 = p2->begin();
    auto keep2 = [p2]() mutable { p2.reset(); };
    keep2();
    p2.reset();
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 3. Explicit member call keep.operator()().
    auto p3 = std::make_shared<std::vector<int>>(1, 42);
    auto it3 = p3->begin();
    auto keep3 = [p3]() mutable { p3.reset(); };
    p3.reset();
    keep3.operator()();
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 4. std::invoke(keep) and std::invoke_r<void>(keep).
    auto p4 = std::make_shared<std::vector<int>>(1, 42);
    auto it4 = p4->begin();
    auto keep4 = [p4]() mutable { p4.reset(); };
    p4.reset();
    std::invoke(keep4);
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p5 = std::make_shared<std::vector<int>>(1, 42);
    auto it5 = p5->begin();
    auto keep5 = [p5]() mutable { p5.reset(); };
    p5.reset();
    std::invoke_r<void>(keep5);
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 5. Reference alias, pointer alias, and std::ref wrapper to named mutable lambda.
    auto p6 = std::make_shared<std::vector<int>>(1, 42);
    auto it6 = p6->begin();
    auto keep6 = [p6]() mutable { p6.reset(); };
    auto& ref6 = keep6;
    p6.reset();
    ref6();
    use_int(*it6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p7 = std::make_shared<std::vector<int>>(1, 42);
    auto it7 = p7->begin();
    auto keep7 = [p7]() mutable { p7.reset(); };
    auto* ptr7 = &keep7;
    p7.reset();
    ptr7->operator()();
    use_int(*it7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p8 = std::make_shared<std::vector<int>>(1, 42);
    auto it8 = p8->begin();
    auto keep8 = [p8]() mutable { p8.reset(); };
    p8.reset();
    std::ref(keep8)();
    use_int(*it8); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 6. Named mutable lambda moving unique_ptr.
    auto u9 = std::make_unique<std::vector<int>>(1, 42);
    auto it9 = u9->begin();
    auto keep9 = [u9 = std::move(u9)]() mutable { u9.reset(); };
    keep9();
    use_int(*it9); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 7. C++23 deducing-this mutable lambdas: this auto&, this auto&&, explicit operator(),
    //    std::invoke, and by-value self with std::move(keep).
    auto p10 = std::make_shared<std::vector<int>>(1, 42);
    auto it10 = p10->begin();
    auto keep10 = [p10](this auto& self) {
        (void)self;
        p10.reset();
    };
    p10.reset();
    keep10();
    use_int(*it10); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p11 = std::make_shared<std::vector<int>>(1, 42);
    auto it11 = p11->begin();
    auto keep11 = [p11](this auto&& self) {
        (void)self;
        p11.reset();
    };
    p11.reset();
    keep11.operator()();
    use_int(*it11); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p12 = std::make_shared<std::vector<int>>(1, 42);
    auto it12 = p12->begin();
    auto keep12 = [p12](this auto& self) {
        (void)self;
        p12.reset();
    };
    p12.reset();
    std::invoke(keep12);
    use_int(*it12); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p13 = std::make_shared<std::vector<int>>(1, 42);
    auto it13 = p13->begin();
    auto keep13 = [p13](this auto self) {
        (void)self;
        p13.reset();
    };
    p13.reset();
    std::move(keep13)();
    use_int(*it13); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p14 = std::make_shared<std::vector<int>>(1, 42);
    auto it14 = p14->begin();
    auto keep14 = [p14](this auto self) {
        (void)self;
        p14.reset();
    };
    p14.reset();
    std::invoke(std::move(keep14));
    use_int(*it14); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 8. Named std::function / move_only_function / copyable_function wrapping mutable lambdas.
    auto p15 = std::make_shared<std::vector<int>>(1, 42);
    auto it15 = p15->begin();
    std::function<void()> fn15 = [p15]() mutable { p15.reset(); };
    p15.reset();
    fn15();
    use_int(*it15); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p16 = std::make_shared<std::vector<int>>(1, 42);
    auto it16 = p16->begin();
    std::function<void()> fn16;
    fn16 = [p16]() mutable { p16.reset(); };
    p16.reset();
    std::invoke(fn16);
    use_int(*it16); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p17 = std::make_shared<std::vector<int>>(1, 42);
    auto it17 = p17->begin();
    std::function<void()> fn17 =
        cond ? std::function<void()>([p17]() mutable { p17.reset(); })
             : std::function<void()>([p17] { (void)p17->size(); });
    p17.reset();
    fn17();
    use_int(*it17); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p18 = std::make_shared<std::vector<int>>(1, 42);
    auto it18 = p18->begin();
    std::move_only_function<void()> mfn18 = [p18]() mutable { p18.reset(); };
    p18.reset();
    mfn18();
    use_int(*it18); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p19 = std::make_shared<std::vector<int>>(1, 42);
    auto it19 = p19->begin();
    std::copyable_function<void()> cfn19 = [p19]() mutable { p19.reset(); };
    p19.reset();
    cfn19();
    use_int(*it19); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Const lambda capturing moved mutable std::function still invalidates when invoked.
    auto p20 = std::make_shared<std::vector<int>>(1, 42);
    auto it20 = p20->begin();
    std::function<void()> inner20 = [p20]() mutable { p20.reset(); };
    auto outer20 = [inner20 = std::move(inner20)] { inner20(); };
    p20.reset();
    outer20();
    use_int(*it20); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Vector of std::function wrapping mutable lambda.
    auto p21 = std::make_shared<std::vector<int>>(1, 42);
    auto it21 = p21->begin();
    std::vector<std::function<void()>> cbs21;
    cbs21.push_back([p21]() mutable { p21.reset(); });
    p21.reset();
    cbs21[0]();
    use_int(*it21); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Temporary std::function wrapping mutable lambda inside comma expression.
    auto p22 = std::make_shared<std::vector<int>>(1, 42);
    auto it22 = p22->begin();
    int v22 = (std::function<void()>([p22]() mutable { p22.reset(); })(),
               p22.reset(), *it22); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v22);

    // 9. Named structs / wrappers / functors with non-const methods or mutable smart-ptr fields.
    auto p23 = std::make_shared<std::vector<int>>(1, 42);
    auto it23 = p23->begin();
    R42Resettable r23{p23};
    p23.reset();
    r23.drop();
    use_int(*it23); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p24 = std::make_shared<std::vector<int>>(1, 42);
    auto it24 = p24->begin();
    R42Resettable r24{p24};
    R42Resettable* rp24 = &r24;
    p24.reset();
    rp24->drop();
    use_int(*it24); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p25 = std::make_shared<std::vector<int>>(1, 42);
    auto it25 = p25->begin();
    R42Resettable r25{p25};
    p25.reset();
    std::invoke(&R42Resettable::drop, r25);
    use_int(*it25); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p26 = std::make_shared<std::vector<int>>(1, 42);
    auto it26 = p26->begin();
    R42Resettable r26{p26};
    p26.reset();
    (r26.*(&R42Resettable::drop))();
    use_int(*it26); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p27 = std::make_shared<std::vector<int>>(1, 42);
    auto it27 = p27->begin();
    R43ExplicitThisBox box27{p27};
    p27.reset();
    box27.drop_this();
    use_int(*it27); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p28 = std::make_shared<std::vector<int>>(1, 42);
    auto it28 = p28->begin();
    R43MutFunctor f28{p28};
    p28.reset();
    f28();
    use_int(*it28); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p29 = std::make_shared<std::vector<int>>(1, 42);
    auto it29 = p29->begin();
    std::function<void()> fn29 = R43MutFunctor{p29};
    p29.reset();
    fn29();
    use_int(*it29); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p30 = std::make_shared<std::vector<int>>(1, 42);
    auto it30 = p30->begin();
    R43MutableFieldBox mbox30{p30};
    p30.reset();
    mbox30.drop();
    use_int(*it30); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Parameter wrapper calling non-const drop() invalidates unmaterialized field pointee.
    auto it31 = param_r.a->begin();
    param_r.drop();
    use_int(*it31); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 10. Containers / optional / pair / structured binding holding a named mutable callable.
    auto p32 = std::make_shared<std::vector<int>>(1, 42);
    auto it32 = p32->begin();
    std::optional<R43MutFunctor> opt32(R43MutFunctor{p32});
    p32.reset();
    (*opt32)();
    use_int(*it32); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p32b = std::make_shared<std::vector<int>>(1, 42);
    auto it32b = p32b->begin();
    auto keep32b = [p32b]() mutable { p32b.reset(); };
    std::vector<decltype(keep32b)> vec32b;
    vec32b.push_back(std::move(keep32b));
    p32b.reset();
    vec32b[0]();
    use_int(*it32b); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p33 = std::make_shared<std::vector<int>>(1, 42);
    auto it33 = p33->begin();
    auto [k33, tag33] = std::make_pair([p33]() mutable { p33.reset(); }, 1);
    p33.reset();
    k33();
    use_int(*it33); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    (void)tag33;

    // 11. Temporary mutable lambda invoked via std::invoke inside comma expression.
    auto p34 = std::make_shared<std::vector<int>>(1, 42);
    auto it34 = p34->begin();
    int v34 = (std::invoke([p34]() mutable { p34.reset(); }),
               p34.reset(), *it34); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(v34);

    // 12. Map insert_or_assign overwriting an existing key destroys its shared_ptr.
    auto p35 = std::make_shared<std::vector<int>>(1, 42);
    auto it35 = p35->begin();
    std::map<int, std::shared_ptr<std::vector<int>>> m35;
    m35.emplace(0, p35);
    p35.reset();
    m35.insert_or_assign(0, nullptr);
    use_int(*it35); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 13. In-place std::function construction/emplace inside optional and vector.
    auto p36 = std::make_shared<std::vector<int>>(1, 42);
    auto it36 = p36->begin();
    std::optional<std::function<void()>> ofn36([p36]() mutable { p36.reset(); });
    p36.reset();
    (*ofn36)();
    use_int(*it36); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p37 = std::make_shared<std::vector<int>>(1, 42);
    auto it37 = p37->begin();
    std::optional<std::function<void()>> ofn37;
    ofn37.emplace([p37]() mutable { p37.reset(); });
    p37.reset();
    (*ofn37)();
    use_int(*it37); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p38 = std::make_shared<std::vector<int>>(1, 42);
    auto it38 = p38->begin();
    std::vector<std::function<void()>> vfn38;
    vfn38.emplace_back([p38]() mutable { p38.reset(); });
    p38.reset();
    vfn38[0]();
    use_int(*it38); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 14. Named callable/wrapper passed by non-const T& / T*, or std::ref into std::function.
    auto p39 = std::make_shared<std::vector<int>>(1, 42);
    auto it39 = p39->begin();
    auto keep39 = [p39]() mutable { p39.reset(); };
    auto invoke_ref39 = [](auto& f) { f(); };
    p39.reset();
    invoke_ref39(keep39);
    use_int(*it39); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p40 = std::make_shared<std::vector<int>>(1, 42);
    auto it40 = p40->begin();
    auto keep40 = [p40]() mutable { p40.reset(); };
    std::function<void()> fn40 = std::ref(keep40);
    p40.reset();
    fn40();
    use_int(*it40); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p41 = std::make_shared<std::vector<int>>(1, 42);
    auto it41 = p41->begin();
    auto keep41 = [p41]() mutable { p41.reset(); };
    auto rw41 = std::ref(keep41);
    p41.reset();
    rw41();
    use_int(*it41); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p42 = std::make_shared<std::vector<int>>(1, 42);
    auto it42 = p42->begin();
    R42Resettable r42{p42};
    p42.reset();
    r43_opaque_drop_ref(r42);
    use_int(*it42); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p43 = std::make_shared<std::vector<int>>(1, 42);
    auto it43 = p43->begin();
    R42Resettable r43{p43};
    p43.reset();
    r43_opaque_drop_ptr(&r43);
    use_int(*it43); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p44 = std::make_shared<std::vector<int>>(1, 42);
    auto it44 = p44->begin();
    R42Resettable r44{p44};
    p44.reset();
    std::invoke(r43_opaque_drop_ref, r44);
    use_int(*it44); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

// ============================================================================
// Round 44 regression tests:
//   1. Partial container destruction downgrades exact element smart-ptr owners
//      (while exact map::erase/extract of a distinct constant key preserves siblings)
//   2. std::enable_shared_from_this::shared_from_this() / weak_from_this()
//      preserve shared ownership and stored-pointer identity
// ============================================================================

struct R44SpBox {
    std::shared_ptr<std::vector<int>> sp;
};

struct R44Item : std::enable_shared_from_this<R44Item> {
    std::vector<int> values{42};

    int bad_member_self_clear() {
        auto self = shared_from_this();
        auto it = self->values.begin();
        values.clear();
        return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    int bad_member_self_mutates_this() {
        auto self = shared_from_this();
        auto it = values.begin();
        self->values.clear();
        return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
};

struct R44DerivedItem : R44Item {};

struct R44ItemWithSp : std::enable_shared_from_this<R44ItemWithSp> {
    std::shared_ptr<std::vector<int>> sp;
};

struct R44WrapperItem {
    R44Item item;
};

void ok_r44_partial_destruction_and_shared_from_this(
    std::map<int, std::shared_ptr<std::vector<int>>>& param_map) {
    // 1. Erasing/extracting a distinct constant key in std::map / std::unordered_map
    //    preserves definite ownership of other constant keys.
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    std::map<int, std::shared_ptr<std::vector<int>>> m1;
    m1[0] = p1;
    m1.erase(1);
    auto it1 = p1->begin();
    p1.reset();
    use_int(*it1);

    auto p2 = std::make_shared<std::vector<int>>(1, 42);
    std::unordered_map<int, std::shared_ptr<std::vector<int>>> um2;
    um2[0] = p2;
    um2.erase(1);
    auto it2 = p2->begin();
    p2.reset();
    use_int(*it2);

    auto p3 = std::make_shared<std::vector<int>>(1, 42);
    std::map<int, std::shared_ptr<std::vector<int>>> m3;
    m3[0] = p3;
    m3[1] = p3;
    m3.erase(0);
    auto it3 = p3->begin();
    p3.reset();
    use_int(*it3);

    auto p4 = std::make_shared<std::vector<int>>(1, 42);
    std::map<int, std::shared_ptr<std::vector<int>>> m4;
    m4[0] = p4;
    (void)m4.extract(1);
    auto it4 = p4->begin();
    p4.reset();
    use_int(*it4);

    // Parameter map: erasing distinct constant key 1 does not invalidate m[0]->begin().
    auto itp = param_map[0]->begin();
    param_map.erase(1);
    use_int(*itp);

    // Popping from vector when p itself is not reset keeps *p alive.
    auto p5 = std::make_shared<std::vector<int>>(1, 42);
    std::vector<std::shared_ptr<std::vector<int>>> owners5(1);
    owners5[0] = p5;
    owners5.pop_back();
    auto it5 = p5->begin();
    use_int(*it5);

    // 2. shared_from_this() genuinely shares ownership of the managed object.
    auto a1 = std::make_shared<R44Item>();
    auto b1 = a1->shared_from_this();
    auto ia1 = a1->values.begin();
    a1.reset();
    use_int(*ia1);
    (void)b1;

    auto a2 = std::make_shared<R44Item>();
    auto b2 = (*a2).shared_from_this();
    auto ia2 = a2->values.begin();
    a2.reset();
    use_int(*ia2);
    (void)b2;

    auto a3 = std::make_shared<R44Item>();
    auto b3 = a3.get()->shared_from_this();
    auto ia3 = a3->values.begin();
    a3.reset();
    use_int(*ia3);
    (void)b3;

    auto a4 = std::make_shared<R44Item>();
    R44Item* raw4 = a4.get();
    auto b4 = raw4->shared_from_this();
    auto ia4 = a4->values.begin();
    a4.reset();
    use_int(*ia4);
    (void)b4;

    auto a5 = std::make_shared<R44Item>();
    R44Item& ref5 = *a5;
    auto b5 = ref5.shared_from_this();
    auto ia5 = a5->values.begin();
    a5.reset();
    use_int(*ia5);
    (void)b5;

    auto a6 = std::make_shared<R44Item>();
    const R44Item& cref6 = *a6;
    auto b6 = cref6.shared_from_this();
    auto ia6 = a6->values.begin();
    a6.reset();
    use_int(*ia6);
    (void)b6;

    // Chained shared_from_this() keeps pointee alive until all owners reset.
    auto a7 = std::make_shared<R44Item>();
    auto b7 = a7->shared_from_this();
    auto c7 = b7->shared_from_this();
    auto ia7 = a7->values.begin();
    a7.reset();
    b7.reset();
    use_int(*ia7);
    (void)c7;

    // Aliasing shared_ptr pointing to another shared_ptr-managed Item:
    // alias->shared_from_this() shares real_item's control block.
    auto owner8 = std::make_shared<std::vector<int>>(1, 7);
    auto real8 = std::make_shared<R44Item>();
    std::shared_ptr<R44Item> alias8(owner8, real8.get());
    auto b8 = alias8->shared_from_this();
    auto ia8 = real8->values.begin();
    real8.reset();
    use_int(*ia8);
    (void)b8;

    // Calling non-const shared_from_this() does not downgrade smart_ptr fields of Item.
    auto v9 = std::make_shared<std::vector<int>>(1, 42);
    R44ItemWithSp local9;
    local9.sp = v9;
    auto b9 = local9.shared_from_this();
    auto iv9 = v9->begin();
    v9.reset();
    use_int(*iv9);
    (void)b9;
}

void bad_r44_partial_destruction_and_shared_from_this(int runtime_k) {
    // --- Finding 1: partial destruction downgrades exact element owners ---

    // 1. Direct Codex repro: vector exact key owners[0] + pop_back + p.reset().
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    std::vector<std::shared_ptr<std::vector<int>>> owners1(1);
    owners1[0] = p1;
    owners1.pop_back();
    auto it1 = p1->begin();
    p1.reset();
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 2. Iterator from owners[0]->begin() before pop_back() + p.reset().
    auto p2 = std::make_shared<std::vector<int>>(1, 42);
    std::vector<std::shared_ptr<std::vector<int>>> owners2(1);
    owners2[0] = p2;
    auto it2 = owners2[0]->begin();
    owners2.pop_back();
    p2.reset();
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 3. Nested subobject owners[0].sp + pop_back + p.reset().
    auto p3 = std::make_shared<std::vector<int>>(1, 42);
    std::vector<R44SpBox> owners3(1);
    owners3[0].sp = p3;
    owners3.pop_back();
    auto it3 = p3->begin();
    p3.reset();
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 4. vector::erase(it) / vector::resize(1) / std::erase / std::erase_if on exact owners[0].
    auto p4 = std::make_shared<std::vector<int>>(1, 42);
    std::vector<std::shared_ptr<std::vector<int>>> owners4(1);
    owners4[0] = p4;
    owners4.erase(owners4.begin());
    auto it4 = p4->begin();
    p4.reset();
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p5 = std::make_shared<std::vector<int>>(1, 42);
    std::vector<std::shared_ptr<std::vector<int>>> owners5(1);
    owners5[0] = p5;
    owners5.resize(1);
    auto it5 = p5->begin();
    p5.reset();
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p6 = std::make_shared<std::vector<int>>(1, 42);
    std::vector<std::shared_ptr<std::vector<int>>> owners6(1);
    owners6[0] = p6;
    std::erase(owners6, p6);
    auto it6 = p6->begin();
    p6.reset();
    use_int(*it6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p7 = std::make_shared<std::vector<int>>(1, 42);
    std::vector<std::shared_ptr<std::vector<int>>> owners7(1);
    owners7[0] = p7;
    std::erase_if(owners7, [](const auto&) { return true; });
    auto it7 = p7->begin();
    p7.reset();
    use_int(*it7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 5. deque exact dq[0] + pop_front() / pop_back() + p.reset().
    auto p8 = std::make_shared<std::vector<int>>(1, 42);
    std::deque<std::shared_ptr<std::vector<int>>> dq8;
    dq8[0] = p8;
    dq8.pop_front();
    auto it8 = p8->begin();
    p8.reset();
    use_int(*it8); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 6. map::erase(0) / map::erase(runtime_k) / map::erase(it) / map::extract(0) /
    //    unordered_map::erase(0) on exact m[0].
    auto p9 = std::make_shared<std::vector<int>>(1, 42);
    std::map<int, std::shared_ptr<std::vector<int>>> m9;
    m9[0] = p9;
    m9.erase(0);
    auto it9 = p9->begin();
    p9.reset();
    use_int(*it9); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p10 = std::make_shared<std::vector<int>>(1, 42);
    std::map<int, std::shared_ptr<std::vector<int>>> m10;
    m10[0] = p10;
    m10.erase(runtime_k);
    auto it10 = p10->begin();
    p10.reset();
    use_int(*it10); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p11 = std::make_shared<std::vector<int>>(1, 42);
    std::map<int, std::shared_ptr<std::vector<int>>> m11;
    m11[0] = p11;
    m11.erase(m11.begin());
    auto it11 = p11->begin();
    p11.reset();
    use_int(*it11); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p12 = std::make_shared<std::vector<int>>(1, 42);
    std::map<int, std::shared_ptr<std::vector<int>>> m12;
    m12[0] = p12;
    (void)m12.extract(0);
    auto it12 = p12->begin();
    p12.reset();
    use_int(*it12); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p13 = std::make_shared<std::vector<int>>(1, 42);
    std::unordered_map<int, std::shared_ptr<std::vector<int>>> um13;
    um13[0] = p13;
    um13.erase(0);
    auto it13 = p13->begin();
    p13.reset();
    use_int(*it13); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 7. list::pop_front() and partial splice/merge moving out elements.
    auto p14 = std::make_shared<std::vector<int>>(1, 42);
    std::list<std::shared_ptr<std::vector<int>>> lst14;
    lst14.push_back(p14);
    lst14.pop_front();
    auto it14 = p14->begin();
    p14.reset();
    use_int(*it14); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p15 = std::make_shared<std::vector<int>>(1, 42);
    std::map<int, std::shared_ptr<std::vector<int>>> m15a, m15b;
    m15b[0] = p15;
    m15a.merge(m15b);
    m15a.clear();
    auto it15 = p15->begin();
    p15.reset();
    use_int(*it15); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto p16 = std::make_shared<std::vector<int>>(1, 42);
    std::list<std::shared_ptr<std::vector<int>>> l16a, l16b;
    l16b.push_back(p16);
    l16a.splice(l16a.end(), l16b, l16b.begin());
    l16a.clear();
    auto it16 = p16->begin();
    p16.reset();
    use_int(*it16); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 8. Full destruction (clear / empty assign) still invalidates cleanly.
    auto p17 = std::make_shared<std::vector<int>>(1, 42);
    std::vector<std::shared_ptr<std::vector<int>>> owners17(1);
    owners17[0] = p17;
    owners17.clear();
    auto it17 = p17->begin();
    p17.reset();
    use_int(*it17); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // --- Finding 2: enable_shared_from_this::shared_from_this / weak_from_this ---

    // 9. Direct Codex repro: b = a->shared_from_this(); it = b->values.begin(); a->values.clear().
    auto a1 = std::make_shared<R44Item>();
    auto b1 = a1->shared_from_this();
    auto ia1 = b1->values.begin();
    a1->values.clear();
    use_int(*ia1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 10. Reverse direction: it = a->values.begin(); b->values.clear().
    auto a2 = std::make_shared<R44Item>();
    auto b2 = a2->shared_from_this();
    auto ia2 = a2->values.begin();
    b2->values.clear();
    use_int(*ia2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 11. Both owners reset invalidates pointee.
    auto a3 = std::make_shared<R44Item>();
    auto b3 = a3->shared_from_this();
    auto ia3 = a3->values.begin();
    a3.reset();
    b3.reset();
    use_int(*ia3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 12. (*a).shared_from_this(), a.get()->shared_from_this(), raw ptr, ref, const ref.
    auto a4 = std::make_shared<R44Item>();
    auto b4 = (*a4).shared_from_this();
    auto ia4 = b4->values.begin();
    a4->values.clear();
    use_int(*ia4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a5 = std::make_shared<R44Item>();
    auto b5 = a5.get()->shared_from_this();
    auto ia5 = b5->values.begin();
    a5->values.clear();
    use_int(*ia5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a6 = std::make_shared<R44Item>();
    R44Item* raw6 = a6.get();
    auto b6 = raw6->shared_from_this();
    auto ia6 = b6->values.begin();
    a6->values.clear();
    use_int(*ia6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a7 = std::make_shared<R44Item>();
    R44Item& ref7 = *a7;
    auto b7 = ref7.shared_from_this();
    auto ia7 = b7->values.begin();
    a7->values.clear();
    use_int(*ia7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a8 = std::make_shared<R44Item>();
    const R44Item& cref8 = *a8;
    auto b8 = cref8.shared_from_this();
    auto ia8 = b8->values.begin();
    a8->values.clear();
    use_int(*ia8); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 13. weak_from_this() + lock() preserves identity, and weak_from_this() does not own.
    auto a9 = std::make_shared<R44Item>();
    auto w9 = a9->weak_from_this();
    auto b9 = w9.lock();
    auto ia9 = b9->values.begin();
    a9->values.clear();
    use_int(*ia9); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a10 = std::make_shared<R44Item>();
    auto b10 = a10->weak_from_this().lock();
    auto ia10 = b10->values.begin();
    a10->values.clear();
    use_int(*ia10); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a11 = std::make_shared<R44Item>();
    auto w11 = a11->weak_from_this();
    auto ia11 = a11->values.begin();
    a11.reset();
    use_int(*ia11); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    (void)w11;

    // 14. Derived class & direct temporary dereference.
    auto a12 = std::make_shared<R44DerivedItem>();
    auto b12 = a12->shared_from_this();
    auto ia12 = b12->values.begin();
    a12->values.clear();
    use_int(*ia12); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto a13 = std::make_shared<R44Item>();
    auto ia13 = a13->shared_from_this()->values.begin();
    a13->values.clear();
    use_int(*ia13); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 15. Aliasing shared_ptr: b owns real_item's control block, NOT owner's control block.
    auto owner14 = std::make_shared<std::vector<int>>(1, 7);
    auto real14 = std::make_shared<R44Item>();
    std::shared_ptr<R44Item> alias14(owner14, real14.get());
    auto b14 = alias14->shared_from_this();
    auto ia14 = b14->values.begin();
    real14->values.clear();
    use_int(*ia14); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto owner15 = std::make_shared<std::vector<int>>(1, 7);
    auto real15 = std::make_shared<R44Item>();
    std::shared_ptr<R44Item> alias15(owner15, real15.get());
    auto b15 = alias15->shared_from_this();
    auto io15 = owner15->begin();
    alias15.reset();
    owner15.reset();
    use_int(*io15); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    (void)b15;

    // 16. Subobject aliasing shared_ptr: preserves stored alias without claiming box ownership.
    auto box16 = std::make_shared<R44WrapperItem>();
    std::shared_ptr<R44Item> alias16(box16, &box16->item);
    auto b16 = alias16->shared_from_this();
    auto ia16 = b16->values.begin();
    box16->item.values.clear();
    use_int(*ia16); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    auto box17 = std::make_shared<R44WrapperItem>();
    std::shared_ptr<R44Item> alias17(box17, &box17->item);
    auto b17 = alias17->shared_from_this();
    auto ia17 = box17->item.values.begin();
    alias17.reset();
    box17.reset();
    use_int(*ia17); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    (void)b17;
}

// ============================================================================
// Round 45: insert_or_assign invalidates overwritten mapped-container storage
// ============================================================================

struct R45NestedVec {
    std::vector<int> v;
};

enum class R45Key { A = 0, B = 1 };

void bad_r45_insert_or_assign_overwritten_mapped_storage(int runtime_k, int runtime_j) {
    // 1. Exact Codex reproducer: std::map<int, std::vector<int>>.
    std::map<int, std::vector<int>> m1;
    m1[0] = std::vector<int>(1, 42);
    auto it1 = m1[0].begin();
    m1.insert_or_assign(0, std::vector<int>{});
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 2. std::unordered_map<int, std::vector<int>>: begin() and data().
    std::unordered_map<int, std::vector<int>> um2;
    um2[0] = std::vector<int>(1, 42);
    auto it2 = um2[0].begin();
    int* p2 = um2[0].data();
    um2.insert_or_assign(0, std::vector<int>{});
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*p2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 3. Hint overload (3-arg) on std::map and std::unordered_map.
    std::map<int, std::vector<int>> m3;
    m3[0] = std::vector<int>(1, 42);
    auto it3 = m3[0].begin();
    (void)m3.insert_or_assign(m3.begin(), 0, std::vector<int>{});
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::unordered_map<int, std::vector<int>> um3;
    um3[0] = std::vector<int>(1, 42);
    int* p3 = um3[0].data();
    (void)um3.insert_or_assign(um3.begin(), 0, std::vector<int>{});
    use_int(*p3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 4. std::map<int, std::string> -> std::string_view.
    std::map<int, std::string> m4;
    m4[0] = std::string("hello");
    std::string_view sv4 = m4[0];
    m4.insert_or_assign(0, std::string("new"));
    use_sv(sv4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 5. Nested struct member: m[0].v.begin().
    std::map<int, R45NestedVec> m5;
    auto it5 = m5[0].v.begin();
    m5.insert_or_assign(0, R45NestedVec{});
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 6. m.at(0).begin() and m.find(0)->begin().
    std::map<int, std::vector<int>> m6;
    auto it6a = m6.at(0).begin();
    auto it6b = m6.find(0)->begin();
    m6.insert_or_assign(0, std::vector<int>{});
    use_int(*it6a); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it6b); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 7. Element ref, span, and iterator derived from local ref to m[0].
    std::map<int, std::vector<int>> m7;
    int& elem7 = m7[0][0];
    std::span<int> sp7(m7[0]);
    std::vector<int>& ref7 = m7[0];
    auto it7 = ref7.begin();
    m7.insert_or_assign(0, std::vector<int>{});
    use_int(elem7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(sp7[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 8. Runtime key invalidates both constant-key and runtime-key mapped storage.
    std::map<int, std::vector<int>> m8;
    auto it8a = m8[0].begin();
    auto it8b = m8[runtime_j].begin();
    m8.insert_or_assign(runtime_k, std::vector<int>{});
    use_int(*it8a); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it8b); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 9. String key and enum constant key.
    std::map<std::string, std::vector<int>> m9;
    auto it9 = m9[std::string("a")].begin();
    m9.insert_or_assign(std::string("a"), std::vector<int>{});
    use_int(*it9); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::map<R45Key, std::vector<int>> m10;
    auto it10 = m10[R45Key::A].begin();
    m10.insert_or_assign(R45Key::A, std::vector<int>{});
    use_int(*it10); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 10. Nested std::array<std::vector<int>, 2> inner vector storage.
    std::map<int, std::array<std::vector<int>, 2>> m11;
    auto it11 = m11[0][0].begin();
    m11.insert_or_assign(0, std::array<std::vector<int>, 2>{});
    use_int(*it11); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 11. std::flat_map<int, std::vector<int>> also invalidates nested storage.
    std::flat_map<int, std::vector<int>> fm12;
    auto it12 = fm12[0].begin();
    fm12.insert_or_assign(0, std::vector<int>{});
    use_int(*it12); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void ok_r45_insert_or_assign_preserves_unaffected_aliases(int runtime_k) {
    // 1. Distinct constant key on std::map and std::unordered_map.
    std::map<int, std::vector<int>> m1;
    m1[0] = std::vector<int>(1, 42);
    auto it1a = m1[0].begin();
    int* p1a = m1[0].data();
    auto it1b = m1.at(0).begin();
    auto it1c = m1.find(0)->begin();
    m1.insert_or_assign(1, std::vector<int>{});
    (void)m1.insert_or_assign(m1.begin(), 2, std::vector<int>{});
    use_int(*it1a);
    use_int(*p1a);
    use_int(*it1b);
    use_int(*it1c);

    std::unordered_map<int, std::vector<int>> um2;
    um2[0] = std::vector<int>(1, 42);
    auto it2a = um2[0].begin();
    int* p2a = um2[0].data();
    um2.insert_or_assign(1, std::vector<int>{});
    (void)um2.insert_or_assign(um2.begin(), 2, std::vector<int>{});
    use_int(*it2a);
    use_int(*p2a);

    // 2. Distinct enum constant key and nested struct / string.
    std::map<R45Key, std::vector<int>> m3;
    auto it3 = m3[R45Key::A].begin();
    m3.insert_or_assign(R45Key::B, std::vector<int>{});
    use_int(*it3);

    std::map<int, std::string> m4;
    std::string_view sv4 = m4[0];
    m4.insert_or_assign(1, std::string("other"));
    use_sv(sv4);

    std::map<int, R45NestedVec> m5;
    auto it5 = m5[0].v.begin();
    m5.insert_or_assign(1, R45NestedVec{});
    use_int(*it5);

    // 3. try_emplace does NOT overwrite an existing key.
    std::map<int, std::vector<int>> m6;
    auto it6 = m6[0].begin();
    m6.try_emplace(0, std::vector<int>{});
    use_int(*it6);

    std::unordered_map<int, std::vector<int>> um6;
    auto it6u = um6[0].begin();
    int* p6u = um6[0].data();
    um6.try_emplace(0, std::vector<int>{});
    use_int(*it6u);
    use_int(*p6u);

    // 4. Reference/pointer to the mapped vector object itself and outer std::map iter survive.
    std::map<int, std::vector<int>> m7;
    auto outer_it7 = m7.begin();
    std::vector<int>& ref7 = m7[0];
    std::vector<int>* ptr7 = &m7[0];
    m7.insert_or_assign(0, std::vector<int>(1, 1));
    m7.insert_or_assign(runtime_k, std::vector<int>(1, 2));
    use_int(static_cast<int>(ref7.size()));
    use_int(static_cast<int>(ptr7->size()));
    use_int(static_cast<int>(outer_it7->size()));

    std::unordered_map<int, std::vector<int>> um7;
    std::vector<int>& uref7 = um7[0];
    std::vector<int>* uptr7 = &um7[0];
    um7.insert_or_assign(0, std::vector<int>(1, 1));
    use_int(static_cast<int>(uref7.size()));
    use_int(static_cast<int>(uptr7->size()));

    // 5. Non-owning mapped types and inline std::array buffers.
    std::vector<int> ext_vec(1, 7);
    std::map<int, std::vector<int>*> m8;
    m8[0] = &ext_vec;
    auto it8 = m8[0]->begin();
    m8.insert_or_assign(0, nullptr);
    use_int(*it8);

    std::string ext_str("hello");
    std::map<int, std::string_view> m9;
    m9[0] = std::string_view(ext_str);
    auto it9 = m9[0].begin();
    m9.insert_or_assign(0, std::string_view{});
    use_int(*it9);

    std::map<int, std::array<int, 2>> m10;
    int* p10 = m10[0].data();
    m10.insert_or_assign(0, std::array<int, 2>{3, 4});
    use_int(*p10);

    std::map<int, std::array<std::vector<int>, 2>> m11;
    auto mid_it11 = m11[0].begin();
    m11.insert_or_assign(0, std::array<std::vector<int>, 2>{});
    use_int(static_cast<int>(mid_it11->size()));
}

// ============================================================================
// Round 46: Assigning algorithms invalidate overwritten elements' owned storage
// ============================================================================

struct R46NestedVec {
    std::vector<int> v;
};

struct R46UniqueHolder {
    std::unique_ptr<int> p;
};

void bad_r46_assigning_algorithms_nested_storage(std::vector<std::unique_ptr<int>>& param_ups,
                                                 std::vector<std::vector<int>>& param_vv) {
    // 1. Exact Codex reproducer: std::fill_n on vector<vector<int>>.
    std::vector<std::vector<int>> v1(1, std::vector<int>(1, 42));
    auto it1 = v1[0].begin();
    std::fill_n(v1.begin(), 1, std::vector<int>(2, 0));
    use_int(*it1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 2. Execution policy overload: std::fill_n(std::execution::par, ...).
    std::vector<std::vector<int>> v2(1, std::vector<int>(1, 42));
    auto it2 = v2[0].begin();
    std::fill_n(std::execution::par, v2.begin(), 1, std::vector<int>{});
    use_int(*it2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 3. std::fill, std::generate, std::generate_n, std::replace, std::replace_if.
    std::vector<std::vector<int>> v3(1, std::vector<int>(1, 42));
    auto it3 = v3[0].begin();
    std::fill(v3.begin(), v3.end(), std::vector<int>{});
    use_int(*it3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<int>> v4(1, std::vector<int>(1, 42));
    auto it4 = v4[0].begin();
    std::generate(v4.begin(), v4.end(), []() { return std::vector<int>{}; });
    use_int(*it4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<int>> v5(1, std::vector<int>(1, 42));
    auto it5 = v5[0].begin();
    std::generate_n(v5.begin(), 1, []() { return std::vector<int>{}; });
    use_int(*it5); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<int>> v6(1, std::vector<int>(1, 42));
    auto it6 = v6[0].begin();
    std::replace(v6.begin(), v6.end(), std::vector<int>{}, std::vector<int>{});
    use_int(*it6); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<int>> v7(1, std::vector<int>(1, 42));
    auto it7 = v7[0].begin();
    std::replace_if(v7.begin(), v7.end(), [](const std::vector<int>&) { return true; },
                    std::vector<int>{});
    use_int(*it7); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 4. Compacting / shifting algorithms: remove, remove_if, unique, shift_left, shift_right.
    std::vector<std::vector<int>> v8(2, std::vector<int>(1, 42));
    auto it8 = v8[0].begin();
    (void)std::remove(v8.begin(), v8.end(), std::vector<int>{});
    use_int(*it8); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<int>> v9(2, std::vector<int>(1, 42));
    auto it9 = v9[0].begin();
    (void)std::remove_if(v9.begin(), v9.end(), [](const std::vector<int>&) { return true; });
    use_int(*it9); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<int>> v10(2, std::vector<int>(1, 42));
    auto it10 = v10[0].begin();
    (void)std::unique(v10.begin(), v10.end());
    use_int(*it10); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<int>> v11(2, std::vector<int>(1, 42));
    auto it11 = v11[0].begin();
    (void)std::shift_left(v11.begin(), v11.end(), 1);
    use_int(*it11); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 5. Copy / transform / partition_copy / move algorithms overwrite destination elements.
    std::vector<std::vector<int>> src12(1, std::vector<int>(1, 7));
    std::vector<std::vector<int>> dst12(1, std::vector<int>(1, 42));
    auto it12 = dst12[0].begin();
    (void)std::copy(src12.begin(), src12.end(), dst12.begin());
    use_int(*it12); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<int>> dst13(1, std::vector<int>(1, 42));
    auto it13 = dst13[0].begin();
    (void)std::copy_n(src12.begin(), 1, dst13.begin());
    use_int(*it13); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<int>> dst14(1, std::vector<int>(1, 42));
    auto it14 = dst14[0].begin();
    (void)std::transform(src12.begin(), src12.end(), dst14.begin(),
                         [](const std::vector<int>& x) { return x; });
    use_int(*it14); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<int>> dst15(1, std::vector<int>(1, 42));
    auto it15 = dst15[0].begin();
    (void)std::transform(src12.begin(), src12.end(), src12.begin(), dst15.begin(),
                         [](const std::vector<int>& a, const std::vector<int>&) { return a; });
    use_int(*it15); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<int>> dst16a(1, std::vector<int>(1, 42));
    std::vector<std::vector<int>> dst16b(1, std::vector<int>(1, 99));
    auto it16a = dst16a[0].begin();
    auto it16b = dst16b[0].begin();
    (void)std::partition_copy(src12.begin(), src12.end(), dst16a.begin(), dst16b.begin(),
                              [](const std::vector<int>&) { return true; });
    use_int(*it16a); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*it16b); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 6. std::move overwrites destination AND moves-from source elements.
    std::vector<std::vector<int>> msrc(1, std::vector<int>(1, 7));
    std::vector<std::vector<int>> mdst(1, std::vector<int>(1, 42));
    auto mit_src = msrc[0].begin();
    auto mit_dst = mdst[0].begin();
    (void)std::move(msrc.begin(), msrc.end(), mdst.begin());
    use_int(*mit_src); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    use_int(*mit_dst); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 7. std::ranges::* algorithms (range & iterator overloads, span, stored iterator).
    std::vector<std::vector<int>> rv1(1, std::vector<int>(1, 42));
    auto rit1 = rv1[0].begin();
    (void)std::ranges::fill(rv1, std::vector<int>{});
    use_int(*rit1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<int>> rv2(1, std::vector<int>(1, 42));
    auto rit2 = rv2[0].begin();
    std::span<std::vector<int>> rsp2(rv2);
    (void)std::ranges::fill(rsp2, std::vector<int>{});
    use_int(*rit2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<int>> rv3(1, std::vector<int>(1, 42));
    auto rit3 = rv3[0].begin();
    auto rout3 = rv3.begin();
    (void)std::ranges::fill_n(rout3, 1, std::vector<int>{});
    use_int(*rit3); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<int>> rv4(1, std::vector<int>(1, 42));
    auto rit4 = rv4[0].begin();
    (void)std::ranges::copy(src12, rv4.begin());
    use_int(*rit4); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 8. Stored iterator variable, data() pointer, deque, list, array, string_view, nested struct.
    std::vector<std::vector<int>> sv1(1, std::vector<int>(1, 42));
    auto sit1 = sv1[0].begin();
    auto out_it1 = sv1.begin();
    std::fill_n(out_it1, 1, std::vector<int>{});
    use_int(*sit1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<int>> sv2(1, std::vector<int>(1, 42));
    auto sit2 = sv2[0].begin();
    std::fill_n(sv2.data(), 1, std::vector<int>{});
    use_int(*sit2); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::deque<std::vector<int>> dq1;
    auto dit1 = dq1[0].begin();
    std::fill_n(dq1.begin(), 1, std::vector<int>{});
    use_int(*dit1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::list<std::vector<int>> ls1;
    ls1.push_back(std::vector<int>(1, 42));
    auto lit1 = ls1.front().begin();
    std::fill(ls1.begin(), ls1.end(), std::vector<int>{});
    use_int(*lit1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::array<std::vector<int>, 2> arr1;
    auto ait1 = arr1[0].begin();
    std::fill_n(arr1.begin(), 1, std::vector<int>{});
    use_int(*ait1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::string> vs1;
    std::string_view view1 = vs1[0];
    std::fill_n(vs1.begin(), 1, std::string("new"));
    use_sv(view1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<R46NestedVec> vn1;
    auto nit1 = vn1[0].v.begin();
    std::fill_n(vn1.begin(), 1, R46NestedVec{});
    use_int(*nit1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::array<std::vector<int>, 2>> va1;
    auto vait1 = va1[0][0].begin();
    std::fill_n(va1.begin(), 1, std::array<std::vector<int>, 2>{});
    use_int(*vait1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 9. Smart-pointer elements: local unique_ptr, param unique_ptr, local shared_ptr, holder.
    std::vector<std::unique_ptr<int>> ups1;
    ups1.push_back(std::make_unique<int>(42));
    int* up_p1 = ups1[0].get();
    std::fill_n(ups1.begin(), 1, std::unique_ptr<int>{});
    use_int(*up_p1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    int* up_param_p = param_ups[0].get();
    std::generate_n(param_ups.begin(), 1, []() { return std::make_unique<int>(1); });
    use_int(*up_param_p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::shared_ptr<int>> sps1;
    sps1.push_back(std::make_shared<int>(42));
    int* sp_p1 = sps1[0].get();
    std::fill_n(sps1.begin(), 1, std::shared_ptr<int>{});
    use_int(*sp_p1); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 10. std::back_inserter invalidates outer vector iterators.
    std::vector<int> bi_vec;
    auto bi_it = bi_vec.begin();
    std::fill_n(std::back_inserter(bi_vec), 1, 99);
    use_int(*bi_it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // 11. Parameter vector<vector<int>> & destroy_at on single element.
    auto pvit = param_vv[0].begin();
    std::fill_n(param_vv.begin(), 1, std::vector<int>{});
    use_int(*pvit); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<int>> dv1(2, std::vector<int>(1, 42));
    auto dvit0 = dv1[0].begin();
    std::destroy_at(&dv1[0]);
    use_int(*dvit0); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

void ok_r46_assigning_algorithms_preserve_unaffected_aliases(
    std::vector<std::vector<int>>& param_vv,
    std::vector<std::shared_ptr<int>>& param_sps) {
    // 1. Primitive elements: fill_n / fill / copy / remove / ranges::fill do NOT invalidate outer iterators.
    std::vector<int> vi(2, 1);
    auto it_vi = vi.begin();
    int& ref_vi = vi[0];
    std::fill_n(vi.begin(), 1, 9);
    std::fill(vi.begin(), vi.end(), 8);
    (void)std::ranges::fill(vi, 7);
    (void)std::remove(vi.begin(), vi.end(), 7);
    use_int(*it_vi);
    use_int(ref_vi);

    // 2. Outer container iterator & element reference/pointer survive inner overwrite.
    std::vector<std::vector<int>> vv(1, std::vector<int>(1, 42));
    auto outer_it = vv.begin();
    std::vector<int>& elem_ref = vv[0];
    std::vector<int>* elem_ptr = &vv[0];
    std::fill_n(vv.begin(), 1, std::vector<int>(2, 0));
    (void)std::ranges::fill(vv, std::vector<int>(3, 0));
    use_int(static_cast<int>(outer_it->size()));
    use_int(static_cast<int>(elem_ref.size()));
    use_int(static_cast<int>(elem_ptr->size()));

    // 3. Outer iterator on vector<unique_ptr<int>> survives fill_n / generate_n.
    std::vector<std::unique_ptr<int>> ups;
    ups.push_back(std::make_unique<int>(42));
    auto up_outer = ups.begin();
    std::generate_n(ups.begin(), 1, []() { return std::make_unique<int>(7); });
    (void)up_outer->get();

    // 4. shared_ptr element kept alive by external owner survives overwrite.
    std::vector<std::shared_ptr<int>> sps;
    sps.push_back(std::make_shared<int>(42));
    auto keep1 = sps[0];
    int* sp_p1 = sps[0].get();
    std::fill_n(sps.begin(), 1, std::shared_ptr<int>{});
    use_int(*sp_p1);
    (void)keep1;

    auto keep2 = param_sps[0];
    int* sp_p2 = param_sps[0].get();
    std::fill_n(param_sps.begin(), 1, std::shared_ptr<int>{});
    use_int(*sp_p2);
    (void)keep2;

    // 5. Read-only algorithms & std::copy source range do NOT invalidate nested storage.
    std::vector<std::vector<int>> src(1, std::vector<int>(1, 42));
    std::vector<std::vector<int>> dst(1, std::vector<int>(1, 99));
    auto src_inner = src[0].begin();
    (void)std::find(src.begin(), src.end(), std::vector<int>{});
    (void)std::copy(src.begin(), src.end(), dst.begin());
    (void)std::ranges::copy(src, dst.begin());
    (void)std::transform(src.begin(), src.end(), dst.begin(),
                         [](const std::vector<int>& x) { return x; });
    use_int(*src_inner);

    // 6. Non-owning element types (pointers, string_view) & inline std::array buffers survive.
    std::vector<int> ext_v(1, 7);
    std::vector<std::vector<int>*> ptrs(1, &ext_v);
    auto ptr_inner = ptrs[0]->begin();
    std::fill_n(ptrs.begin(), 1, nullptr);
    use_int(*ptr_inner);

    std::string ext_s("hello");
    std::vector<std::string_view> svs(1, std::string_view(ext_s));
    auto sv_it = svs[0].begin();
    std::fill_n(svs.begin(), 1, std::string_view{});
    use_int(*sv_it);

    std::vector<std::array<int, 2>> arrs(1);
    int* arr_p = arrs[0].data();
    std::fill_n(arrs.begin(), 1, std::array<int, 2>{1, 2});
    use_int(*arr_p);

    std::vector<std::array<std::vector<int>, 2>> arr_vv(1);
    auto mid_it = arr_vv[0].begin();
    std::fill_n(arr_vv.begin(), 1, std::array<std::vector<int>, 2>{});
    use_int(static_cast<int>(mid_it->size()));

    // 7. std::back_inserter on std::list preserves existing iterators.
    std::list<int> li;
    auto li_it = li.begin();
    std::fill_n(std::back_inserter(li), 1, 5);
    use_int(*li_it);

    // 8. std::destroy_at(&v[0]) preserves unrelated index v[1].
    auto pv1 = param_vv[1].begin();
    std::destroy_at(&param_vv[0]);
    use_int(*pv1);
}

// ============================================================================
// Round 47: Callback capture & local-borrow state propagation through
// assigning, copying, moving, generating, and transforming algorithms.
// ============================================================================

struct R47CbBox {
    std::function<int()> cb;
    int tag = 0;
    bool operator==(const R47CbBox& o) const { return tag == o.tag; }
};

struct R47TwoCbBox {
    std::function<int()> bad;
    std::function<int()> good;
};

struct R47MemberHolder {
    std::array<std::function<int()>, 2> member_arr;
    std::vector<std::function<int()>> member_vec;

    void bad_member_algos() {
        int x = 42;
        std::fill(member_arr.begin(), member_arr.end(), [&x] { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
        std::fill(member_arr.begin(), member_arr.end(), [this] { return 1; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
        std::fill_n(std::back_inserter(member_vec), 1, [&x] { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
};

std::array<std::function<int()>, 2> g_r47_cbs;
std::vector<std::function<int()>> g_r47_vec;

// 1. Exact Codex reproducer: std::fill into std::array<std::function<int()>, 1>.
std::function<int()> bad_r47_codex_fill_array() {
    int x = 42;
    std::array<std::function<int()>, 1> callbacks;
    std::fill(callbacks.begin(), callbacks.end(), [&x] { return x; });
    return callbacks[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// 2. Value-assigning algorithms: fill_n, execution policy, ranges::fill, ranges::fill_n,
//    replace, replace_if, replace_copy, replace_copy_if, uninitialized_fill*, std::array::fill.
std::function<int()> bad_r47_fill_n_array() {
    int x = 42;
    std::array<std::function<int()>, 2> callbacks;
    std::fill_n(callbacks.begin(), 1, [&x] { return x; });
    return callbacks[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_fill_exec_policy() {
    int x = 42;
    std::array<std::function<int()>, 1> callbacks;
    std::fill(std::execution::seq, callbacks.begin(), callbacks.end(), [&x] { return x; });
    return callbacks[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_ranges_fill_and_fill_n() {
    int x = 42;
    std::array<std::function<int()>, 1> a1;
    (void)std::ranges::fill(a1, [&x] { return x; });
    std::array<std::function<int()>, 1> a2;
    (void)std::ranges::fill_n(a2.begin(), 1, [&x] { return x; });
    (void)a2;
    return a1[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_ranges_fill_n_return() {
    int x = 42;
    std::array<std::function<int()>, 1> a;
    (void)std::ranges::fill_n(a.begin(), 1, [&x] { return x; });
    return a.front(); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_replace_and_replace_if() {
    int x = 42;
    R47CbBox old_b{{}, 0};
    R47CbBox new_b;
    new_b.cb = [&x] { return x; };
    new_b.tag = 1;
    std::array<R47CbBox, 2> boxes;
    std::replace(boxes.begin(), boxes.end(), old_b, new_b);
    return boxes[1].cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_replace_if_ranges() {
    int x = 42;
    std::array<std::function<int()>, 1> cbs;
    (void)std::ranges::replace_if(cbs, [](const std::function<int()>&) { return true; },
                                  [&x] { return x; });
    return cbs[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_replace_copy_if_value() {
    int x = 42;
    std::array<std::function<int()>, 1> src;
    std::array<std::function<int()>, 1> dst;
    (void)std::replace_copy_if(src.begin(), src.end(), dst.begin(),
                               [](const std::function<int()>&) { return true; },
                               [&x] { return x; });
    return dst[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_uninitialized_fill_and_n() {
    int x = 42;
    std::array<std::function<int()>, 1> a;
    std::uninitialized_fill(a.begin(), a.end(), [&x] { return x; });
    return a[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_uninitialized_fill_n() {
    int x = 42;
    std::array<std::function<int()>, 1> a;
    (void)std::uninitialized_fill_n(a.begin(), 1, [&x] { return x; });
    return a[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_array_member_fill_var() {
    int x = 42;
    std::function<int()> cb;
    cb = [&x] { return x; };
    std::array<std::function<int()>, 1> a;
    a.fill(cb);
    return a[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function_ref<int()> bad_r47_function_ref_array_fill() {
    int x = 42;
    auto fn = [&x] { return x; };
    std::array<std::function_ref<int()>, 1> refs;
    std::fill(refs.begin(), refs.end(), fn);
    return refs[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// 3. Container types: vector, deque, list, C array, back_inserter, span, *begin().
std::function<int()> bad_r47_vector_fill() {
    int x = 42;
    std::vector<std::function<int()>> cbs(1);
    std::fill(cbs.begin(), cbs.end(), [&x] { return x; });
    return cbs[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_vector_back_inserter() {
    int x = 42;
    std::vector<std::function<int()>> cbs;
    (void)std::fill_n(std::back_inserter(cbs), 1, [&x] { return x; });
    return cbs.front(); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_deque_fill() {
    int x = 42;
    std::deque<std::function<int()>> dq;
    dq.push_back(std::function<int()>{});
    std::fill(dq.begin(), dq.end(), [&x] { return x; });
    return dq.back(); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_list_fill_iter_deref() {
    int x = 42;
    std::list<std::function<int()>> li;
    (void)std::fill_n(std::back_inserter(li), 1, [&x] { return x; });
    return *li.begin(); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_c_array_fill() {
    int x = 42;
    std::function<int()> cbs[2];
    std::fill(cbs, cbs + 2, [&x] { return x; });
    return cbs[1]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_span_ranges_fill() {
    int x = 42;
    std::array<std::function<int()>, 1> cbs;
    std::span<std::function<int()>> sp(cbs);
    (void)std::ranges::fill(sp, [&x] { return x; });
    return sp[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// 4. Copy / move algorithms (copy, copy_n, copy_if, copy_backward, move, move_backward,
//    rotate_copy, partition_copy, uninitialized_copy, uninitialized_move, move_iterator,
//    ranges::copy, ranges::move).
std::function<int()> bad_r47_copy_between_locals() {
    int x = 42;
    std::array<std::function<int()>, 1> src;
    std::fill(src.begin(), src.end(), [&x] { return x; });
    std::array<std::function<int()>, 1> dst;
    (void)std::copy(src.begin(), src.end(), dst.begin());
    return dst[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_move_back_inserter() {
    int x = 42;
    std::array<std::function<int()>, 1> src;
    src[0] = [&x] { return x; };
    std::vector<std::function<int()>> dst;
    (void)std::move(src.begin(), src.end(), std::back_inserter(dst));
    return dst[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_copy_move_iterator() {
    int x = 42;
    std::array<std::function<int()>, 1> src;
    src[0] = [&x] { return x; };
    std::array<std::function<int()>, 1> dst;
    (void)std::copy(std::make_move_iterator(src.begin()),
                    std::make_move_iterator(src.end()), dst.begin());
    return dst[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_partition_copy_both_outputs() {
    int x = 42;
    std::array<std::function<int()>, 1> src;
    src[0] = [&x] { return x; };
    std::array<std::function<int()>, 1> dst_t;
    std::array<std::function<int()>, 1> dst_f;
    (void)std::partition_copy(src.begin(), src.end(), dst_t.begin(), dst_f.begin(),
                              [](const std::function<int()>&) { return true; });
    (void)dst_t;
    return dst_f[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_ranges_copy_and_move() {
    int x = 42;
    std::array<std::function<int()>, 1> src;
    src[0] = [&x] { return x; };
    std::array<std::function<int()>, 1> mid;
    std::array<std::function<int()>, 1> dst;
    (void)std::ranges::copy(src, mid.begin());
    (void)std::ranges::move(mid, dst.begin());
    return dst[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::move_only_function<int()> bad_r47_move_only_function_move() {
    int x = 42;
    std::array<std::move_only_function<int()>, 1> src;
    src[0] = [&x] { return x; };
    std::array<std::move_only_function<int()>, 1> dst;
    (void)std::move(src.begin(), src.end(), dst.begin());
    return std::move(dst[0]); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_uninitialized_copy_and_move() {
    int x = 42;
    std::array<std::function<int()>, 1> src;
    src[0] = [&x] { return x; };
    std::array<std::function<int()>, 1> dst;
    (void)std::uninitialized_copy(src.begin(), src.end(), dst.begin());
    return dst[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// 5. Generator & transform algorithms (generate, generate_n, ranges::generate, transform,
//    ranges::transform, binary transform, member projection, std::identity).
std::function<int()> bad_r47_generate_captured_cb() {
    int x = 42;
    std::function<int()> cb;
    cb = [&x] { return x; };
    std::array<std::function<int()>, 1> cbs;
    std::generate(cbs.begin(), cbs.end(), [&cb] { return cb; });
    return cbs[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_ranges_generate_n_init_capture() {
    int x = 42;
    auto fn = [&x] { return x; };
    std::array<std::function<int()>, 1> cbs;
    (void)std::ranges::generate_n(cbs.begin(), 1, [c = fn] { return c; });
    return cbs[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_transform_passthrough() {
    int x = 42;
    std::array<std::function<int()>, 1> src;
    src[0] = [&x] { return x; };
    std::array<std::function<int()>, 1> dst;
    (void)std::transform(src.begin(), src.end(), dst.begin(),
                         [](const std::function<int()>& f) { return f; });
    return dst[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_transform_member_extract() {
    int x = 42;
    std::array<R47CbBox, 1> src;
    src[0].cb = [&x] { return x; };
    std::array<std::function<int()>, 1> dst;
    (void)std::transform(src.begin(), src.end(), dst.begin(),
                         [](const R47CbBox& b) { return b.cb; });
    return dst[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_transform_binary_second_src() {
    int x = 42;
    std::array<int, 1> ints;
    std::array<std::function<int()>, 1> src;
    src[0] = [&x] { return x; };
    std::array<std::function<int()>, 1> dst;
    (void)std::transform(ints.begin(), ints.end(), src.begin(), dst.begin(),
                         [](int k, const std::function<int()>& f) {
                             return [f, k] { return f() + k; };
                         });
    return dst[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r47_ranges_transform_identity() {
    int x = 42;
    std::array<std::function<int()>, 1> src;
    src[0] = [&x] { return x; };
    std::array<std::function<int()>, 1> dst;
    (void)std::ranges::transform(src, dst.begin(), std::identity{});
    return dst[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// 6. Direct escaping destinations (global, static, out-param, back_inserter(out), span param).
void bad_r47_direct_escaping_destinations(std::vector<std::function<int()>>& out_vec,
                                          std::span<std::function<int()>> out_span,
                                          std::function<int()>* out_ptr) {
    int x = 42;
    static std::array<std::function<int()>, 1> s_arr;
    std::fill(g_r47_cbs.begin(), g_r47_cbs.end(), [&x] { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
    std::fill(s_arr.begin(), s_arr.end(), [&x] { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
    (void)std::fill_n(std::back_inserter(out_vec), 1, [&x] { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
    (void)std::ranges::fill(out_span, [&x] { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
    (void)std::fill_n(out_ptr, 1, [&x] { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}

    std::array<std::function<int()>, 1> local_cbs;
    std::fill(local_cbs.begin(), local_cbs.end(), [&x] { return x; });
    (void)std::copy(local_cbs.begin(), local_cbs.end(), std::back_inserter(g_r47_vec)); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// 7. Inner-scope lifetime expiry: invoking callback after captured local dies.
int bad_r47_inner_scope_fill_then_call() {
    std::array<std::function<int()>, 1> callbacks;
    {
        int x = 42;
        std::fill(callbacks.begin(), callbacks.end(), [&x] { return x; });
    }
    return callbacks[0](); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

int bad_r47_inner_scope_copy_then_call() {
    std::array<std::function<int()>, 1> callbacks;
    {
        int x = 42;
        std::array<std::function<int()>, 1> tmp;
        std::fill(tmp.begin(), tmp.end(), [&x] { return x; });
        (void)std::copy(tmp.begin(), tmp.end(), callbacks.begin());
    }
    return callbacks[0](); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// 8. Local pointer / string_view propagation through fill into escaping lambda capture.
auto bad_r47_local_ptr_and_view_fill() {
    int x = 42;
    std::array<int*, 1> ptrs;
    std::fill(ptrs.begin(), ptrs.end(), &x);
    return [p = ptrs[0]] { return *p; }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r47_local_sv_fill() {
    std::string s("hello");
    std::vector<std::string_view> views(1);
    std::fill(views.begin(), views.end(), std::string_view(s));
    return [sv = views[0]] { return static_cast<int>(sv.size()); }; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// 9. Clean negative controls (ZERO warnings expected).
std::function<int()> ok_r47_safe_callbacks_and_non_escaping(int param,
                                                            int* ext_ptr,
                                                            std::vector<std::function<int()>>& out_vec) {
    int x = 42;

    // Value-capturing & non-capturing lambdas into local and escaping destinations.
    std::array<std::function<int()>, 2> a1;
    std::fill(a1.begin(), a1.end(), [x, param, ext_ptr] { return x + param + *ext_ptr; });
    std::fill(out_vec.begin(), out_vec.end(), [x] { return x; });
    (void)std::fill_n(std::back_inserter(out_vec), 1, [] { return 7; });

    // Local callback container with [&x] that never escapes and is called while x is alive.
    std::array<std::function<int()>, 2> local_cbs;
    std::fill(local_cbs.begin(), local_cbs.end(), [&x] { return x; });
    std::vector<std::function<int()>> local_vec(1);
    (void)std::copy_n(local_cbs.begin(), 1, local_vec.begin());
    use_int(local_cbs[0]());
    use_int(local_vec[0]());

    // Full-range overwrite with a safe callback clears previous dangling state.
    std::array<std::function<int()>, 2> overwritten;
    std::fill(overwritten.begin(), overwritten.end(), [&x] { return x; });
    std::fill(overwritten.begin(), overwritten.end(), [] { return 7; });

    std::array<std::function<int()>, 2> ranges_overwritten;
    (void)std::ranges::fill(ranges_overwritten, [&x] { return x; });
    (void)std::ranges::fill(ranges_overwritten, [] { return 9; });

    // Partial fill_n into index 0 leaves untouched safe sibling at index 1 clean.
    std::array<std::function<int()>, 2> partial;
    partial[1] = [] { return 3; };
    (void)std::fill_n(partial.begin(), 1, [&x] { return x; });

    // Struct with bad + good callback fields: returning good field is clean.
    R47TwoCbBox proto;
    proto.bad = [&x] { return x; };
    proto.good = [] { return 5; };
    std::array<R47TwoCbBox, 2> boxes;
    std::fill(boxes.begin(), boxes.end(), proto);

    // Inner-scope dangling callback overwritten before invocation is clean.
    std::array<std::function<int()>, 1> refilled;
    {
        int inner = 10;
        std::fill(refilled.begin(), refilled.end(), [&inner] { return inner; });
    }
    std::fill(refilled.begin(), refilled.end(), [] { return 11; });
    use_int(refilled[0]());

    // Loop refill of local callback array before calling is clean.
    std::array<std::function<int()>, 1> looped;
    for (int i = 0; i < 2; ++i) {
        int lv = i;
        std::fill(looped.begin(), looped.end(), [&lv] { return lv; });
        use_int(looped[0]());
    }

    // Synchronous [&x] generator / transform returning a value-capturing lambda is clean.
    std::array<std::function<int()>, 1> gen_safe;
    std::generate(gen_safe.begin(), gen_safe.end(), [&x] {
        int v = x;
        return [v] { return v; };
    });
    std::array<std::function<int()>, 1> tx_safe;
    (void)std::transform(local_cbs.begin(), local_cbs.begin() + 1, tx_safe.begin(),
                         [](const std::function<int()>& f) {
                             int v = f();
                             return [v] { return v; };
                         });

    // Transform extracting non-callback int field from CbBox is clean.
    std::array<R47CbBox, 1> box_src;
    box_src[0].cb = [&x] { return x; };
    std::array<int, 1> tag_dst;
    (void)std::transform(box_src.begin(), box_src.end(), tag_dst.begin(),
                         [](const R47CbBox& b) { return b.tag; });
    use_int(tag_dst[0]);

    (void)a1;
    (void)overwritten;
    (void)ranges_overwritten;
    (void)partial;
    (void)boxes;
    (void)gen_safe;
    return tx_safe[0];
}

// ============================================================================
// Round 48: Shared-pointer ownership propagation through non-moving assigning,
// copying, generating, and transforming algorithms with provable non-emptiness.
// ============================================================================

struct R48SpBox {
    std::shared_ptr<std::vector<int>> sp;
    bool operator==(const R48SpBox& o) const { return sp.get() == o.sp.get(); }
};

void opaque_mutate_sp_vec(std::vector<std::shared_ptr<std::vector<int>>>& v);

// 1. Exact Codex reproducer + valid value-writing, copying, generating, and transforming cases
//    (ZERO warnings expected).
int ok_r48_codex_fill_shared_ptr_repro() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    std::vector<std::shared_ptr<std::vector<int>>> owners(1);
    std::fill(owners.begin(), owners.end(), p);
    p.reset();
    return *it;
}

int ok_r48_valid_shared_ptr_non_moving_algorithms(bool cond,
                                                  std::shared_ptr<std::vector<int>> param_p) {
    int acc = 0;

    // 1. fill_n with constant count >= 1 (regular iterator & back_inserter on empty vector).
    {
        auto p = std::make_shared<std::vector<int>>(1, 1);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        (void)std::fill_n(owners.begin(), 1, p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 2);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners;
        (void)std::fill_n(std::back_inserter(owners), 1, p);
        p.reset();
        acc += *it;
    }

    // 2. Execution policy fill, ranges::fill, ranges::fill_n, uninitialized_fill*.
    {
        auto p = std::make_shared<std::vector<int>>(1, 3);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::fill(std::execution::seq, owners.begin(), owners.end(), p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 4);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        (void)std::ranges::fill(owners, p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 5);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        (void)std::ranges::fill_n(owners.begin(), 1, p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 6);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::uninitialized_fill(owners.begin(), owners.end(), p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 7);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        (void)std::uninitialized_fill_n(owners.begin(), 1, p);
        p.reset();
        acc += *it;
    }

    // 3. std::array & C array: std::fill, member .fill(), and partial element reset on size-2.
    {
        auto p = std::make_shared<std::vector<int>>(1, 8);
        auto it = p->begin();
        std::array<std::shared_ptr<std::vector<int>>, 1> owners;
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 9);
        auto it = p->begin();
        std::array<std::shared_ptr<std::vector<int>>, 1> owners;
        owners.fill(p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 10);
        auto it = p->begin();
        std::array<std::shared_ptr<std::vector<int>>, 2> owners;
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        owners[0].reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 11);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(2);
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        owners[0].reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 12);
        auto it = p->begin();
        std::shared_ptr<std::vector<int>> owners[1];
        std::fill(owners, owners + 1, p);
        p.reset();
        acc += *it;
    }

    // 4. Container made provably nonempty via push_back, emplace_back, resize(1), assign(1, ...),
    //    or both arms of a branch.
    {
        auto p = std::make_shared<std::vector<int>>(1, 13);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners;
        owners.push_back(std::shared_ptr<std::vector<int>>{});
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 14);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners;
        (void)owners.emplace_back();
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 15);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners;
        owners.resize(1);
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 16);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners;
        owners.assign(1, std::shared_ptr<std::vector<int>>{});
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 17);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners;
        if (cond) {
            owners.push_back(std::shared_ptr<std::vector<int>>{});
        } else {
            owners.resize(2);
        }
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        acc += *it;
    }

    // 5. Composite struct holding shared_ptr filled into provably nonempty vector.
    {
        auto p = std::make_shared<std::vector<int>>(1, 18);
        auto it = p->begin();
        std::vector<R48SpBox> owners(1);
        std::fill(owners.begin(), owners.end(), R48SpBox{p});
        p.reset();
        acc += *it;
    }

    // 6. Copying algorithms: copy (begin/end, cbegin/cend, back_inserter), copy_backward,
    //    copy_n, uninitialized_copy, ranges::copy, ranges::copy_n.
    {
        auto p = std::make_shared<std::vector<int>>(1, 19);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src;
        src.push_back(p);
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        (void)std::copy(src.begin(), src.end(), dst.begin());
        src.clear();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 20);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src;
        src.push_back(p);
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        (void)std::copy(src.cbegin(), src.cend(), dst.begin());
        src.clear();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 21);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src;
        src.push_back(p);
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst;
        (void)std::copy(src.begin(), src.end(), std::back_inserter(dst));
        src.clear();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 22);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src;
        src.push_back(p);
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        (void)std::copy_backward(src.begin(), src.end(), dst.end());
        src.clear();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 23);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src;
        src.push_back(p);
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        (void)std::copy_n(src.begin(), 1, dst.begin());
        src.clear();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 24);
        auto it = p->begin();
        std::array<std::shared_ptr<std::vector<int>>, 2> src{p, {}};
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        (void)std::copy_n(src.begin(), 1, dst.begin());
        src[0].reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 25);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src(2, p);
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        (void)std::copy_n(src.begin(), 1, dst.begin());
        src.clear();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 26);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src;
        src.push_back(p);
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        (void)std::uninitialized_copy(src.begin(), src.end(), dst.begin());
        src.clear();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 27);
        auto it = p->begin();
        std::array<std::shared_ptr<std::vector<int>>, 1> src{p};
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst;
        (void)std::ranges::copy(src, std::back_inserter(dst));
        src[0].reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 28);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src;
        src.push_back(p);
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        (void)std::ranges::copy_n(src.begin(), 1, dst.begin());
        src.clear();
        acc += *it;
    }

    // 7. generate, generate_n, ranges::generate, transform, ranges::transform(std::identity{}).
    {
        auto p = std::make_shared<std::vector<int>>(1, 29);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::generate(owners.begin(), owners.end(), [&p] { return p; });
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 30);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        (void)std::generate_n(owners.begin(), 1, [p] { return p; });
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 31);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        (void)std::ranges::generate(owners, [c = p] { return c; });
        p.reset();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 32);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src;
        src.push_back(p);
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        (void)std::transform(src.begin(), src.end(), dst.begin(),
                             [](const std::shared_ptr<std::vector<int>>& sp) { return sp; });
        src.clear();
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 33);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src;
        src.push_back(p);
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        (void)std::ranges::transform(src, dst.begin(), std::identity{});
        src.clear();
        acc += *it;
    }

    // 8. Parameter shared_ptr copied into provably nonempty local container via std::fill.
    {
        auto it = param_p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::fill(owners.begin(), owners.end(), param_p);
        param_p.reset();
        acc += *it;
    }

    // 9. Full-container self-copy preserves existing sole shared owner.
    {
        auto p = std::make_shared<std::vector<int>>(1, 34);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        owners[0] = p;
        p.reset();
        (void)std::copy(owners.begin(), owners.end(), owners.begin());
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 35);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners;
        owners.push_back(p);
        p.reset();
        (void)std::ranges::copy(owners, owners.begin());
        acc += *it;
    }

    return acc;
}

// 2. Must-diagnose soundness cases (0 FN): possibly-empty destination, count 0/runtime,
//    co-owner subsequently cleared/overwritten/reset/out-of-scope, conditional algorithms,
//    one-arm branch, partial copy_n missing element, and opaque mutation clearing non-emptiness.
void bad_r48_shared_ptr_non_moving_algorithms_soundness(bool cond, std::size_t runtime_n) {
    // Empty default-constructed destination.
    {
        auto p = std::make_shared<std::vector<int>>(1, 1);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners;
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Explicitly zero-sized destination.
    {
        auto p = std::make_shared<std::vector<int>>(1, 2);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(0);
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Runtime-sized destination (may be empty).
    {
        auto p = std::make_shared<std::vector<int>>(1, 3);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(runtime_n);
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // fill_n with count 0.
    {
        auto p = std::make_shared<std::vector<int>>(1, 4);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        (void)std::fill_n(owners.begin(), 0, p);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // fill_n with runtime count (may be 0).
    {
        auto p = std::make_shared<std::vector<int>>(1, 5);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        (void)std::fill_n(owners.begin(), runtime_n, p);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // fill with empty subrange [begin, begin + 0).
    {
        auto p = std::make_shared<std::vector<int>>(1, 6);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::fill(owners.begin(), owners.begin() + 0, p);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Co-owner cleared after p.reset().
    {
        auto p = std::make_shared<std::vector<int>>(1, 7);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        owners.clear();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Co-owner resized to 0 after p.reset().
    {
        auto p = std::make_shared<std::vector<int>>(1, 8);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        owners.resize(0);
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Co-owner overwritten by fill(..., nullptr) after p.reset().
    {
        auto p = std::make_shared<std::vector<int>>(1, 9);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        std::fill(owners.begin(), owners.end(), std::shared_ptr<std::vector<int>>{});
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Single-element co-owner's only slot reset via owners[0].reset().
    {
        auto p = std::make_shared<std::vector<int>>(1, 10);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        owners[0].reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Size-2 co-owner: both slots reset.
    {
        auto p = std::make_shared<std::vector<int>>(1, 11);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(2);
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        owners[0].reset();
        owners[1].reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Co-owner dies at inner scope exit before *it is used.
    {
        auto p = std::make_shared<std::vector<int>>(1, 12);
        auto it = p->begin();
        {
            std::vector<std::shared_ptr<std::vector<int>>> owners(1);
            std::fill(owners.begin(), owners.end(), p);
            p.reset();
        }
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Mutation through installed co-owner invalidates *it even while p is alive.
    {
        auto p = std::make_shared<std::vector<int>>(1, 13);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::fill(owners.begin(), owners.end(), p);
        owners[0]->clear();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Conditional algorithms (replace / replace_if / copy_if / replace_copy_if) cannot guarantee.
    {
        auto p = std::make_shared<std::vector<int>>(1, 14);
        auto it = p->begin();
        std::vector<R48SpBox> owners(1);
        std::replace(owners.begin(), owners.end(), R48SpBox{}, R48SpBox{p});
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 15);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::replace_if(owners.begin(), owners.end(),
                        [](const std::shared_ptr<std::vector<int>>&) { return true; }, p);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 16);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src;
        src.push_back(p);
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        (void)std::copy_if(src.begin(), src.end(), dst.begin(),
                           [](const std::shared_ptr<std::vector<int>>&) { return true; });
        src.clear();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 17);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src;
        src.push_back(p);
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        (void)std::replace_copy_if(src.begin(), src.end(), dst.begin(),
                                   [](const std::shared_ptr<std::vector<int>>&) { return false; },
                                   std::shared_ptr<std::vector<int>>{});
        src.clear();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Branch where owners is populated on only one arm (CFG join must intersect non-emptiness).
    {
        auto p = std::make_shared<std::vector<int>>(1, 18);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners;
        if (cond) {
            owners.push_back(std::shared_ptr<std::vector<int>>{});
        }
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Non-emptiness cleared by clear(), pop_back(), or opaque non-const call before fill.
    {
        auto p = std::make_shared<std::vector<int>>(1, 19);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        owners.clear();
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 20);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        owners.pop_back();
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 21);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        opaque_mutate_sp_vec(owners);
        std::fill(owners.begin(), owners.end(), p);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Copy destination cleared or dies at scope exit after src is cleared.
    {
        auto p = std::make_shared<std::vector<int>>(1, 22);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src;
        src.push_back(p);
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst;
        (void)std::copy(src.begin(), src.end(), std::back_inserter(dst));
        src.clear();
        dst.clear();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 23);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src;
        src.push_back(p);
        p.reset();
        {
            std::vector<std::shared_ptr<std::vector<int>>> dst(1);
            (void)std::copy(src.begin(), src.end(), dst.begin());
            src.clear();
        }
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // copy_n with count 0, or count 1 missing element at index >= 1.
    {
        auto p = std::make_shared<std::vector<int>>(1, 24);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src;
        src.push_back(p);
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        (void)std::copy_n(src.begin(), 0, dst.begin());
        src.clear();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 25);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src(2);
        src.push_back(p);
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        (void)std::copy_n(src.begin(), 1, dst.begin());
        src.clear();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 26);
        auto it = p->begin();
        std::array<std::shared_ptr<std::vector<int>>, 2> src{std::shared_ptr<std::vector<int>>{}, p};
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        (void)std::copy_n(src.begin(), 1, dst.begin());
        src[1].reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Conditional generator cannot guarantee shared ownership.
    {
        auto p = std::make_shared<std::vector<int>>(1, 27);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::generate(owners.begin(), owners.end(), [&p, cond] {
            if (cond) return p;
            return std::shared_ptr<std::vector<int>>{};
        });
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Zero-sized std::array::fill cannot guarantee ownership.
    {
        auto p = std::make_shared<std::vector<int>>(1, 28);
        auto it = p->begin();
        std::array<std::shared_ptr<std::vector<int>>, 0> owners;
        owners.fill(p);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Named closure capturing an earlier empty shared_ptr by value does not observe later
    // reassignment of the source variable.
    {
        auto p = std::make_shared<std::vector<int>>(1, 29);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(1);
        std::shared_ptr<std::vector<int>> q;
        auto gen = [c = q] { return c; };
        q = p;
        std::generate(owners.begin(), owners.end(), gen);
        p.reset();
        q.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Partial self-copy overwriting the sole surviving shared_ptr element with an earlier slot.
    {
        auto p = std::make_shared<std::vector<int>>(1, 30);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(2);
        owners[1] = p;
        (void)std::copy(owners.begin(), owners.begin() + 1, owners.begin() + 1);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 31);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> owners(2);
        owners[1] = p;
        (void)std::copy_n(owners.begin(), 1, owners.begin() + 1);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 32);
        auto it = p->begin();
        std::array<std::shared_ptr<std::vector<int>>, 2> owners{
            std::shared_ptr<std::vector<int>>{}, p};
        (void)std::copy(owners.begin(), owners.begin() + 1, owners.begin() + 1);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 33);
        auto it = p->begin();
        std::array<std::shared_ptr<std::vector<int>>, 2> owners{
            std::shared_ptr<std::vector<int>>{}, p};
        (void)std::copy_n(owners.begin(), 1, owners.begin() + 1);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Partial subrange copy [begin, begin+1) from wildcard container of size >= 2 missing p.
    {
        auto p = std::make_shared<std::vector<int>>(1, 34);
        auto it = p->begin();
        std::vector<std::shared_ptr<std::vector<int>>> src(1);
        src.push_back(p);
        p.reset();
        std::vector<std::shared_ptr<std::vector<int>>> dst(1);
        (void)std::copy(src.begin(), src.begin() + 1, dst.begin());
        src.clear();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
}

// ============================================================================
// Round 49:
// 1. CFG join of ContainerSizeInfo preserves member/element ContainerKey steps
//    when all entries are retained across incoming paths.
// 2. Self-referential shared-pointer fills/copies/assigns preserve pointees
//    provably retained by the incoming value/slice (while still diagnosing
//    null/other-pointee overwrites and subsequent owner clears/resets).
// 3. Provably empty iterator/range operations skip storage invalidation,
//    smart-pointer destruction, and callback-capture propagation.
// ============================================================================

struct R49Holder {
    std::vector<std::shared_ptr<std::vector<int>>> owners;
};

struct R49DualHolder {
    std::vector<std::shared_ptr<std::vector<int>>> a;
    std::vector<std::shared_ptr<std::vector<int>>> b;
};

extern std::size_t r49_get_idx();

// --- Finding 1: member/element ContainerSizeInfo across CFG join ---

void ok_r49_member_container_size_join_preserved(bool cond) {
    // Member container nonempty on both arms of an if/else join (same retained entry count).
    {
        R49Holder h;
        if (cond) {
            h.owners.push_back(std::shared_ptr<std::vector<int>>{});
        } else {
            h.owners.push_back(std::shared_ptr<std::vector<int>>{});
            h.owners.push_back(std::shared_ptr<std::vector<int>>{});
        }
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::fill(h.owners.begin(), h.owners.end(), p);
        p.reset();
        use_int(*it);
    }
    // Member container already nonempty before a no-op if/else join (exact same size entries).
    {
        R49Holder h;
        h.owners.resize(2);
        int dummy = 0;
        if (cond) {
            dummy = 1;
        } else {
            dummy = 2;
        }
        use_int(dummy);
        auto p = std::make_shared<std::vector<int>>(1, 43);
        auto it = p->begin();
        std::fill(h.owners.begin(), h.owners.end(), p);
        p.reset();
        use_int(*it);
    }
    // Two distinct member containers both retained across CFG join.
    {
        R49DualHolder h;
        h.a.resize(1);
        h.b.resize(2);
        if (cond) {
            h.a.push_back(std::shared_ptr<std::vector<int>>{});
        } else {
            h.b.push_back(std::shared_ptr<std::vector<int>>{});
        }
        auto p1 = std::make_shared<std::vector<int>>(1, 1);
        auto p2 = std::make_shared<std::vector<int>>(1, 2);
        auto it1 = p1->begin();
        auto it2 = p2->begin();
        std::fill(h.a.begin(), h.a.end(), p1);
        std::fill(h.b.begin(), h.b.end(), p2);
        p1.reset();
        p2.reset();
        use_int(*it1);
        use_int(*it2);
    }
    // Element container (std::array of vectors) nonempty on both arms of an if/else join.
    {
        std::array<std::vector<std::shared_ptr<std::vector<int>>>, 2> buckets;
        if (cond) {
            buckets[0].resize(1);
        } else {
            buckets[0].resize(2);
        }
        auto p = std::make_shared<std::vector<int>>(1, 44);
        auto it = p->begin();
        std::fill(buckets[0].begin(), buckets[0].end(), p);
        p.reset();
        use_int(*it);
    }
}

void bad_r49_member_container_size_join_controls(bool cond) {
    // Member container nonempty on only one arm -> must still diagnose.
    {
        R49Holder h;
        if (cond) {
            h.owners.push_back(std::shared_ptr<std::vector<int>>{});
        }
        auto p = std::make_shared<std::vector<int>>(1, 1);
        auto it = p->begin();
        std::fill(h.owners.begin(), h.owners.end(), p);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Sibling member `h.a` nonempty on both arms must NOT leak to `h.b` (empty on one arm).
    {
        R49DualHolder h;
        h.a.resize(1);
        if (cond) {
            h.b.resize(1);
        }
        auto p = std::make_shared<std::vector<int>>(1, 2);
        auto it = p->begin();
        std::fill(h.b.begin(), h.b.end(), p);
        p.reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Member container cleared after fill -> must diagnose.
    {
        R49Holder h;
        if (cond) {
            h.owners.resize(1);
        } else {
            h.owners.resize(2);
        }
        auto p = std::make_shared<std::vector<int>>(1, 3);
        auto it = p->begin();
        std::fill(h.owners.begin(), h.owners.end(), p);
        p.reset();
        h.owners.clear();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
}

// --- Finding 2: self-referential shared-pointer fills, copies, and assigns ---

void ok_r49_self_referential_shared_ptr_fills(
    std::array<std::shared_ptr<std::vector<int>>, 1>& param_arr,
    std::vector<std::shared_ptr<std::vector<int>>>& param_vec) {
    // Exact Codex repro: std::array<shared_ptr<vector<int>>, 1> + std::fill(..., owners[0]).
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners{
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        std::fill(owners.begin(), owners.end(), owners[0]);
        use_int(*it);
    }
    // std::fill_n, std::ranges::fill, std::ranges::fill_n, std::array::fill.
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners{
            std::make_shared<std::vector<int>>(1, 1)};
        auto it = owners[0]->begin();
        (void)std::fill_n(owners.begin(), 1, owners[0]);
        use_int(*it);
    }
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners{
            std::make_shared<std::vector<int>>(1, 2)};
        auto it = owners[0]->begin();
        (void)std::ranges::fill(owners, owners[0]);
        use_int(*it);
    }
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners{
            std::make_shared<std::vector<int>>(1, 3)};
        auto it = owners[0]->begin();
        (void)std::ranges::fill_n(owners.begin(), 1, owners[0]);
        use_int(*it);
    }
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners{
            std::make_shared<std::vector<int>>(1, 4)};
        auto it = owners[0]->begin();
        owners.fill(owners[0]);
        use_int(*it);
    }
    // Parameter array & vector self-referential fills.
    {
        auto it = param_arr[0]->begin();
        param_arr.fill(param_arr[0]);
        use_int(*it);
    }
    {
        auto it = param_vec[0]->begin();
        std::fill(param_vec.begin(), param_vec.end(), param_vec[0]);
        use_int(*it);
    }
    // Vector sole owner + std::fill(..., owners[0] / *owners.begin() / front() / back()).
    {
        std::vector<std::shared_ptr<std::vector<int>>> owners(
            1, std::make_shared<std::vector<int>>(1, 5));
        auto it = owners[0]->begin();
        std::fill(owners.begin(), owners.end(), owners[0]);
        use_int(*it);
    }
    {
        std::vector<std::shared_ptr<std::vector<int>>> owners(
            1, std::make_shared<std::vector<int>>(1, 6));
        auto it = owners[0]->begin();
        std::fill(owners.begin(), owners.end(), *owners.begin());
        use_int(*it);
    }
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners{
            std::make_shared<std::vector<int>>(1, 7)};
        auto it = owners[0]->begin();
        std::fill(owners.begin(), owners.end(), *owners.begin());
        use_int(*it);
    }
    {
        std::vector<std::shared_ptr<std::vector<int>>> owners(
            1, std::make_shared<std::vector<int>>(1, 8));
        auto it = owners[0]->begin();
        std::fill(owners.begin(), owners.end(), owners.front());
        use_int(*it);
    }
    {
        std::vector<std::shared_ptr<std::vector<int>>> owners(
            1, std::make_shared<std::vector<int>>(1, 9));
        auto it = owners[0]->begin();
        std::fill(owners.begin(), owners.end(), owners.back());
        use_int(*it);
    }
    // Size-2 vector where owners[0] is sole live owner: fill spreads ownership to owners[1].
    {
        auto p = std::make_shared<std::vector<int>>(1, 10);
        std::vector<std::shared_ptr<std::vector<int>>> owners(2);
        owners[0] = p;
        p.reset();
        auto it = owners[0]->begin();
        std::fill(owners.begin(), owners.end(), owners[0]);
        owners[0].reset();
        use_int(*it);
    }
    // Size-2 array where owners[1] is sole live owner: fill with owners.back() preserves it.
    {
        auto p = std::make_shared<std::vector<int>>(1, 11);
        std::array<std::shared_ptr<std::vector<int>>, 2> owners{
            std::shared_ptr<std::vector<int>>{}, p};
        p.reset();
        auto it = owners[1]->begin();
        std::fill(owners.begin(), owners.end(), owners.back());
        owners[1].reset();
        use_int(*it);
    }
    // Self-referential vector::assign(count >= 1, owners[0]).
    {
        auto p = std::make_shared<std::vector<int>>(1, 12);
        std::vector<std::shared_ptr<std::vector<int>>> owners(1, p);
        p.reset();
        auto it = owners[0]->begin();
        owners.assign(1, owners[0]);
        use_int(*it);
    }
    // Partial same-container self-copy where owners[0] IS the sole owner and IS in the source slice.
    {
        auto p = std::make_shared<std::vector<int>>(1, 14);
        std::array<std::shared_ptr<std::vector<int>>, 2> owners{
            p, std::shared_ptr<std::vector<int>>{}};
        p.reset();
        auto it = owners[0]->begin();
        (void)std::copy(owners.begin(), owners.begin() + 1, owners.begin() + 1);
        use_int(*it);
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 15);
        std::array<std::shared_ptr<std::vector<int>>, 2> owners{
            p, std::shared_ptr<std::vector<int>>{}};
        p.reset();
        auto it = owners[0]->begin();
        (void)std::copy(owners.begin(), owners.begin() + 1, owners.begin());
        use_int(*it);
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 16);
        std::vector<std::shared_ptr<std::vector<int>>> owners(2);
        owners[0] = p;
        p.reset();
        auto it = owners[0]->begin();
        (void)std::copy_n(owners.begin(), 1, owners.begin() + 1);
        use_int(*it);
    }
}

void bad_r49_self_referential_shared_ptr_controls(
    std::vector<std::shared_ptr<std::vector<int>>>& param_vec,
    std::size_t runtime_n) {
    // Overwriting sole owner owners[1] with null owners[0] -> UAF.
    {
        auto p = std::make_shared<std::vector<int>>(1, 1);
        std::array<std::shared_ptr<std::vector<int>>, 2> owners{
            std::shared_ptr<std::vector<int>>{}, p};
        p.reset();
        auto it = owners[1]->begin();
        std::fill(owners.begin(), owners.end(), owners[0]);
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 2);
        std::vector<std::shared_ptr<std::vector<int>>> owners(2);
        owners[1] = p;
        owners[0] = std::shared_ptr<std::vector<int>>{};
        p.reset();
        auto it = owners[1]->begin();
        std::fill(owners.begin(), owners.end(), owners[0]);
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 3);
        std::array<std::shared_ptr<std::vector<int>>, 2> owners{
            std::shared_ptr<std::vector<int>>{}, p};
        p.reset();
        auto it = owners[1]->begin();
        owners.fill(owners[0]);
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Overwriting owners[1] (q) with owners[0] (p) destroys q -> UAF on q's iterator.
    {
        auto p = std::make_shared<std::vector<int>>(1, 4);
        auto q = std::make_shared<std::vector<int>>(1, 5);
        std::array<std::shared_ptr<std::vector<int>>, 2> owners{p, q};
        p.reset();
        q.reset();
        auto it_q = owners[1]->begin();
        std::fill(owners.begin(), owners.end(), owners[0]);
        use_int(*it_q); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Overwriting owners[0] (p) with owners.back() (owners[1] == null) -> UAF.
    {
        auto p = std::make_shared<std::vector<int>>(1, 6);
        std::array<std::shared_ptr<std::vector<int>>, 2> owners{
            p, std::shared_ptr<std::vector<int>>{}};
        p.reset();
        auto it = owners[0]->begin();
        std::fill(owners.begin(), owners.end(), owners.back());
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Self-fill followed by clear() or reset() of sole remaining owner -> UAF.
    {
        std::vector<std::shared_ptr<std::vector<int>>> owners(
            1, std::make_shared<std::vector<int>>(1, 7));
        auto it = owners[0]->begin();
        std::fill(owners.begin(), owners.end(), owners[0]);
        owners.clear();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners{
            std::make_shared<std::vector<int>>(1, 8)};
        auto it = owners[0]->begin();
        std::fill(owners.begin(), owners.end(), owners[0]);
        owners[0].reset();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto it = param_vec[0]->begin();
        std::fill(param_vec.begin(), param_vec.end(), param_vec[0]);
        param_vec.clear();
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // assign(0, owners[0]) and assign(runtime_n, owners[0]) can empty owners -> UAF.
    {
        auto p = std::make_shared<std::vector<int>>(1, 9);
        std::vector<std::shared_ptr<std::vector<int>>> owners(1, p);
        p.reset();
        auto it = owners[0]->begin();
        owners.assign(0, owners[0]);
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 10);
        std::vector<std::shared_ptr<std::vector<int>>> owners(1, p);
        p.reset();
        auto it = owners[0]->begin();
        owners.assign(runtime_n, owners[0]);
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Partial self-copy overwriting owners[1] (sole owner) with null owners[0] -> UAF.
    {
        auto p = std::make_shared<std::vector<int>>(1, 11);
        std::array<std::shared_ptr<std::vector<int>>, 2> owners{
            std::shared_ptr<std::vector<int>>{}, p};
        p.reset();
        auto it = owners[1]->begin();
        (void)std::copy(owners.begin(), owners.begin() + 1, owners.begin() + 1);
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
}

// --- Finding 3: provably empty iterator ranges and zero-length ranges ---

void ok_r49_provably_empty_ranges(std::vector<std::function<int()>>& escaping_cbs) {
    // Exact Codex repro: std::fill(v.begin(), v.begin(), ...).
    {
        std::vector<std::vector<int>> v(1, std::vector<int>(1, 42));
        auto it = v[0].begin();
        std::fill(v.begin(), v.begin(), std::vector<int>{});
        use_int(*it);
    }
    // Identical pure iterator endpoints: end/end, cbegin/cbegin, rbegin/rbegin, data/data,
    // same local iterator var, equal constant offsets, std::next, C array, &v[0].
    {
        std::vector<std::vector<int>> v(2, std::vector<int>(1, 1));
        auto it = v[0].begin();
        auto vit = v.begin();
        std::fill(v.end(), v.end(), std::vector<int>{});
        std::fill(v.rbegin(), v.rbegin(), std::vector<int>{});
        std::fill(v.data(), v.data(), std::vector<int>{});
        std::fill(vit, vit, std::vector<int>{});
        std::fill(v.begin() + 1, v.begin() + 1, std::vector<int>{});
        std::fill(std::next(v.begin(), 1), std::next(v.begin(), 1), std::vector<int>{});
        std::fill(v.begin(), v.begin() + 0, std::vector<int>{});
        std::fill(&v[0], &v[0], std::vector<int>{});
        (void)std::ranges::fill(v.begin(), v.begin(), std::vector<int>{});
        use_int(*it);
    }
    // C array identical pure endpoints.
    {
        std::vector<int> arr[2];
        arr[0].push_back(42);
        auto it = arr[0].begin();
        std::fill(arr, arr, std::vector<int>{});
        std::fill(arr + 1, &arr[1], std::vector<int>{});
        use_int(*it);
    }
    // Zero-length std::array<T, 0>, std::span<T, 0>, and empty local std::vector.
    {
        int x = 1;
        std::function<int()> cb;
        cb = [&x] { return x; };
        std::array<std::function<int()>, 0> a0;
        std::fill(a0.begin(), a0.end(), [&x] { return x; });
        (void)std::ranges::fill(a0, [&x] { return x; });
        a0.fill(cb);

        std::span<std::function<int()>, 0> sp0;
        std::fill(sp0.begin(), sp0.end(), [&x] { return x; });
        (void)std::ranges::fill(sp0, [&x] { return x; });

        std::vector<std::function<int()>> empty_v;
        std::fill(empty_v.begin(), empty_v.end(), [&x] { return x; });
        (void)std::ranges::fill(empty_v, [&x] { return x; });
    }
    // Empty destination ranges across generate, replace, remove, unique, shift, destroy.
    {
        std::vector<std::vector<int>> v(1, std::vector<int>(1, 7));
        auto it = v[0].begin();
        std::generate(v.begin(), v.begin(), [] { return std::vector<int>{}; });
        std::replace(v.begin(), v.begin(), std::vector<int>{}, std::vector<int>{});
        std::replace_if(v.begin(), v.begin(), [](const std::vector<int>&) { return true; },
                        std::vector<int>{});
        (void)std::remove(v.begin(), v.begin(), std::vector<int>{});
        (void)std::remove_if(v.begin(), v.begin(), [](const std::vector<int>&) { return true; });
        (void)std::unique(v.begin(), v.begin());
        (void)std::shift_left(v.begin(), v.begin(), 1);
        (void)std::shift_right(v.begin(), v.begin(), 1);
        std::destroy(v.begin(), v.begin());
        (void)std::destroy_n(v.begin(), 0);
        std::uninitialized_fill(v.begin(), v.begin(), std::vector<int>{});
        use_int(*it);
    }
    // Source-range algorithms with provably empty source range: dst & src stay valid,
    // including back_inserter!
    {
        std::vector<std::vector<int>> src(1, std::vector<int>(1, 1));
        std::vector<std::vector<int>> dst(1, std::vector<int>(1, 2));
        auto src_it = src[0].begin();
        auto dst_it = dst[0].begin();
        auto dst_outer = dst.begin();
        (void)std::copy(src.begin(), src.begin(), dst.begin());
        (void)std::copy(src.cbegin(), src.cbegin(), std::back_inserter(dst));
        (void)std::copy_backward(src.begin(), src.begin(), dst.end());
        (void)std::move(src.begin(), src.begin(), dst.begin());
        (void)std::move_backward(src.begin(), src.begin(), dst.end());
        (void)std::transform(src.begin(), src.begin(), dst.begin(),
                             [](const std::vector<int>& x) { return x; });
        (void)std::replace_copy(src.begin(), src.begin(), dst.begin(), std::vector<int>{},
                                std::vector<int>{});
        (void)std::remove_copy(src.begin(), src.begin(), dst.begin(), std::vector<int>{});
        (void)std::unique_copy(src.begin(), src.begin(), dst.begin());
        (void)std::reverse_copy(src.begin(), src.begin(), dst.begin());
        (void)std::rotate_copy(src.begin(), src.begin(), src.begin(), dst.begin());
        (void)std::uninitialized_copy(src.begin(), src.begin(), dst.begin());
        (void)std::uninitialized_move(src.begin(), src.begin(), dst.begin());

        std::vector<std::vector<int>> empty_src;
        (void)std::copy(empty_src.begin(), empty_src.end(), std::back_inserter(dst));
        std::array<std::vector<int>, 0> empty_arr;
        (void)std::ranges::copy(empty_arr, std::back_inserter(dst));
        std::span<std::vector<int>, 0> empty_span;
        (void)std::ranges::copy(empty_span, std::back_inserter(dst));

        use_int(*src_it);
        use_int(*dst_it);
        use_int((*dst_outer)[0]);
    }
    // Escaping destination with provably empty range does not store any callback.
    {
        int x = 42;
        std::fill(escaping_cbs.begin(), escaping_cbs.begin(), [&x] { return x; });
        std::vector<std::function<int()>> local_cbs(1);
        std::fill(local_cbs.begin(), local_cbs.end(), [&x] { return x; });
        (void)std::copy(local_cbs.begin(), local_cbs.begin(), escaping_cbs.begin());
    }
}

void bad_r49_provably_empty_range_controls(std::vector<std::function<int()>>& escaping_cbs) {
    // Two distinct iterator variables (it1, it2) must NEVER be treated as provably empty.
    {
        std::vector<std::vector<int>> v(1, std::vector<int>(1, 1));
        auto it = v[0].begin();
        auto it1 = v.begin();
        auto it2 = v.begin();
        std::fill(it1, it2, std::vector<int>{});
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Nonempty [begin, end) must still invalidate.
    {
        std::vector<std::vector<int>> v(1, std::vector<int>(1, 2));
        auto it = v[0].begin();
        std::fill(v.begin(), v.end(), std::vector<int>{});
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Distinct constant offsets [begin, begin + 1) must still invalidate.
    {
        std::vector<std::vector<int>> v(1, std::vector<int>(1, 3));
        auto it = v[0].begin();
        std::fill(v.begin(), v.begin() + 1, std::vector<int>{});
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Function-call endpoints with potential side effects must NEVER be treated as provably empty.
    {
        std::vector<std::vector<int>> v(2, std::vector<int>(1, 4));
        auto it = v[0].begin();
        std::fill(v.begin() + r49_get_idx(), v.begin() + r49_get_idx(), std::vector<int>{});
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Side-effecting increment endpoint must NEVER be treated as provably empty.
    {
        std::vector<std::vector<int>> v(2, std::vector<int>(1, 5));
        auto it = v[0].begin();
        auto vit = v.begin();
        std::fill(vit, ++vit, std::vector<int>{});
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Escaping destination with non-empty/unknown [begin, end) must still diagnose escaping lambda.
    {
        int x = 42;
        std::fill(escaping_cbs.begin(), escaping_cbs.end(),
                  [&x] { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
    // Nonempty source into back_inserter must still invalidate dst iterators.
    {
        std::vector<int> src(1, 1);
        std::vector<int> dst(1, 2);
        auto dst_it = dst.begin();
        (void)std::copy(src.begin(), src.end(), std::back_inserter(dst));
        use_int(*dst_it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Two-range merge where only one range is empty still writes the second range.
    {
        std::vector<int> empty_src;
        std::vector<int> nonempty_src(1, 1);
        std::vector<int> dst(1, 2);
        auto dst_it = dst.begin();
        (void)std::merge(empty_src.begin(), empty_src.end(), nonempty_src.begin(),
                         nonempty_src.end(), std::back_inserter(dst));
        use_int(*dst_it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
}

// ---- Round 50: lifetime-extended temporary storage invalidation at scope exit ----

struct R50Holder {
    std::vector<int> v;
    int x = 0;
};
R50Holder r50_make_holder();

struct R50Inner {
    std::vector<int> v;
    int x = 0;
};
struct R50Outer {
    R50Inner inner;
};
R50Outer r50_make_outer();

struct R50Base {
    std::vector<int> v;
};
struct R50Derived : R50Base {};
R50Derived r50_make_derived();

struct R50ArrHolder {
    std::vector<int> arr[2];
};
R50ArrHolder r50_make_arr_holder();

struct R50SpHolder {
    std::unique_ptr<int> up;
    std::shared_ptr<int> sp;
};
R50SpHolder r50_make_sp_holder();

struct R50PairHolder {
    std::pair<std::vector<int>, int> p;
};
R50PairHolder r50_make_pair_holder();

struct R50SpPairHolder {
    std::pair<std::unique_ptr<int>, int> p;
};
R50SpPairHolder r50_make_sp_pair_holder();

struct [[clang::annotate("safecpp.allow_view_field")]] R50RefHolder {
    std::vector<int>& ref;
};
R50RefHolder r50_make_ref_holder(std::vector<int>& o);

extern std::vector<int> r50_global_vec;
void r50_side_effect();

void bad_r50_lifetime_extended_temp_storage(std::vector<int>& outer,
                                            std::string& outer_str,
                                            std::pair<std::vector<int>, int>& outer_pair,
                                            R50Inner& outer_inner,
                                            bool cond) {
    // Direct lvalue reference lifetime-extending a vector temporary (data/begin/subscript/span).
    {
        const int* p = nullptr;
        {
            const auto& v = std::vector<int>(1, 42);
            p = v.data();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        std::vector<int>::const_iterator it;
        {
            const auto& v = std::vector<int>(1, 42);
            it = v.begin();
        }
        use_int(*it); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        const int* p = nullptr;
        {
            const auto& v = std::vector<int>(1, 42);
            p = &v[0];
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        std::span<const int> sp;
        {
            const auto& v = std::vector<int>(1, 42);
            sp = std::span<const int>(v);
        }
        use_int(sp[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Rvalue reference lifetime extension.
    {
        const int* p = nullptr;
        {
            auto&& v = std::vector<int>(1, 42);
            p = v.data();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // String temporary extended by reference (string_view, c_str, data).
    {
        std::string_view sv;
        {
            const auto& s = std::string("hello world long string");
            sv = s;
        }
        use_int(sv[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        const char* p = nullptr;
        {
            const auto& s = std::string("hello world long string");
            p = s.c_str();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // std::array and C-array lifetime-extended temporaries.
    {
        const int* p = nullptr;
        {
            const auto& arr = std::array<int, 2>{1, 2};
            p = arr.data();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        const int* p = nullptr;
        {
            const int (&arr)[2] = {1, 2};
            p = std::data(arr);
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Struct-with-vector, member subobject, derived-to-base, array-element, comma, and conditional
    // lifetime extension.
    {
        const int* p = nullptr;
        {
            const auto& obj = R50Holder{std::vector<int>(1, 42), 1};
            p = obj.v.data();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        const int* p = nullptr;
        {
            const auto& sub = r50_make_holder().v;
            p = sub.data();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        const int* p = nullptr;
        {
            const R50Base& b = r50_make_derived();
            p = b.v.data();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        const int* p = nullptr;
        {
            const auto& elem = r50_make_arr_holder().arr[0];
            p = elem.data();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        const int* p = nullptr;
        {
            const auto& sub = (r50_side_effect(), r50_make_holder().v);
            p = sub.data();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        const int* p = nullptr;
        {
            const auto& sub = cond ? r50_make_holder().v : r50_make_holder().v;
            p = sub.data();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        const int* p = nullptr;
        {
            auto&& v = cond ? std::move(outer) : r50_make_holder().v;
            p = v.data();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Reference chained to lifetime-extended temporary.
    {
        const int* p = nullptr;
        {
            const auto& v = std::vector<int>(1, 42);
            const auto& v2 = v;
            p = v2.data();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Smart-pointer temporary & subobject smart-pointer temporary.
    {
        const int* p = nullptr;
        {
            const auto& sp = std::make_unique<int>(42);
            p = sp.get();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        const int* p = nullptr;
        {
            const auto& sp = std::make_shared<int>(42);
            p = sp.get();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        const int* p = nullptr;
        {
            const auto& up = r50_make_sp_holder().up;
            p = up.get();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Structured binding lifetime-extending pair, struct, and member subobject temporaries.
    {
        const int* p = nullptr;
        {
            const auto& [a, b] = std::pair<std::vector<int>, int>{std::vector<int>(1, 42), 1};
            p = a.data();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        const int* p = nullptr;
        {
            const auto& [a, b] = r50_make_outer().inner;
            p = a.data();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    // Partial conditional lifetime-extended structured bindings (pair and aggregate struct + callbacks).
    {
        const int* p = nullptr;
        {
            auto&& [a, b] = cond ? std::move(outer_pair) : r50_make_pair_holder().p;
            p = a.data();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        const int* p = nullptr;
        {
            auto&& [v, x] = cond ? std::move(outer_inner) : r50_make_outer().inner;
            p = v.data();
        }
        use_int(*p); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        std::function<int()> cb;
        {
            auto&& [a, b] = cond ? std::move(outer_pair) : r50_make_pair_holder().p;
            cb = [&a]() { return a[0]; };
        }
        use_int(cb()); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
    {
        std::function<int()> cb;
        {
            auto&& [a, b] = cond ? std::move(outer_pair) : r50_make_pair_holder().p;
            cb = [p = a.data()]() { return *p; };
        }
        use_int(cb()); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
    // Callbacks capturing lifetime-extended temporaries (by-ref, init-capture, scalar ref).
    {
        std::function<int()> cb;
        {
            const auto& v = std::vector<int>(1, 42);
            cb = [&]() { return v[0]; };
        }
        use_int(cb()); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
    {
        std::function<int()> cb;
        {
            const auto& v = std::vector<int>(1, 42);
            cb = [p = v.data()]() { return *p; };
        }
        use_int(cb()); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
    {
        std::function<int()> cb;
        {
            const int& r = 42;
            cb = [&r]() { return r; };
        }
        use_int(cb()); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
    // Non-owning view temporary still tracks outer string mutation, and pair-of-iterator temporary
    // still tracks outer vector mutation.
    {
        const auto& sv = std::string_view(outer_str);
        outer_str.push_back('x');
        use_int(sv[0]); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        const auto& pr = std::pair<std::vector<int>::iterator, int>{outer.begin(), 1};
        outer.push_back(99);
        use_int(*pr.first); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
}

void ok_r50_lifetime_extended_temp_negative_controls(std::vector<int>& outer,
                                                     const std::string& outer_str,
                                                     const R50Holder& outer_holder,
                                                     const R50Outer& outer_nested,
                                                     std::pair<std::vector<int>, int>& outer_pair,
                                                     R50Inner& outer_inner,
                                                     std::pair<std::unique_ptr<int>, int>& outer_sp_pair,
                                                     std::unique_ptr<int>& outer_up,
                                                     bool cond) {
    // Reference to existing local, parameter, rvalue-ref to existing, and global.
    {
        std::vector<int> local_outer(1, 42);
        const int* p = nullptr;
        {
            const auto& ref = local_outer;
            p = ref.data();
        }
        use_int(*p);
    }
    {
        const int* p = nullptr;
        {
            const auto& ref = outer;
            p = ref.data();
        }
        use_int(*p);
    }
    {
        const int* p = nullptr;
        {
            auto&& ref = std::move(outer);
            p = ref.data();
        }
        use_int(*p);
    }
    {
        const int* p = nullptr;
        {
            const auto& ref = r50_global_vec;
            p = ref.data();
        }
        use_int(*p);
    }
    {
        const int* p = nullptr;
        {
            const auto& ref = outer_holder.v;
            p = ref.data();
        }
        use_int(*p);
    }
    // Using pointer inside the same scope while lifetime-extended temporary is still alive.
    {
        const auto& v = std::vector<int>(1, 42);
        const int* p = v.data();
        use_int(*p);
    }
    // Lifetime-extended non-owning view / span / iterator / pointer to outer object.
    {
        const char* p = nullptr;
        {
            const auto& sv = std::string_view(outer_str);
            p = sv.data();
        }
        use_int(*p);
    }
    {
        const int* p = nullptr;
        {
            const auto& sp = std::span<const int>(outer);
            p = sp.data();
        }
        use_int(*p);
    }
    {
        std::vector<int>::iterator q;
        {
            const auto& it = outer.begin();
            q = it;
        }
        use_int(*q);
    }
    // Reference member inside extended temporary or reference field on temporary does not
    // invalidate the referenced outer container.
    {
        const int* p = nullptr;
        {
            const auto& h = R50RefHolder{outer};
            p = h.ref.data();
        }
        use_int(*p);
    }
    {
        const int* p = nullptr;
        {
            const auto& hr = r50_make_ref_holder(outer).ref;
            p = hr.data();
        }
        use_int(*p);
    }
    // Reference structured bindings to existing object or pair holding reference element.
    {
        const int* p = nullptr;
        {
            const auto& [a, b] = outer_nested.inner;
            p = a.data();
        }
        use_int(*p);
    }
    {
        const int* p = nullptr;
        {
            const auto& [a, b] = std::pair<std::vector<int>&, int>{outer, 1};
            p = a.data();
        }
        use_int(*p);
    }
    {
        const char* p = nullptr;
        {
            const auto& [sv, n] = std::pair<std::string_view, int>{outer_str, 1};
            p = sv.data();
        }
        use_int(*p);
    }
    // Shared_ptr temporary with surviving co-owner.
    {
        std::shared_ptr<int> keep;
        const int* p = nullptr;
        {
            const auto& sp = std::make_shared<int>(42);
            keep = sp;
            p = sp.get();
        }
        use_int(*p);
    }
    // Partial conditional extension must not invalidate unrelated aliases of outer objects.
    {
        const int* q = outer.data();
        {
            auto&& v = cond ? std::move(outer) : r50_make_holder().v;
            (void)v;
        }
        use_int(*q);
    }
    {
        const int* q = outer_up.get();
        {
            auto&& up = cond ? std::move(outer_up) : r50_make_sp_holder().up;
            (void)up;
        }
        use_int(*q);
    }
    {
        const int* q = outer_pair.first.data();
        {
            auto&& [a, b] = cond ? std::move(outer_pair) : r50_make_pair_holder().p;
            (void)a;
        }
        use_int(*q);
    }
    {
        const int* q = outer_inner.v.data();
        {
            auto&& [v, x] = cond ? std::move(outer_inner) : r50_make_outer().inner;
            (void)v;
        }
        use_int(*q);
    }
    {
        const int* q = outer_sp_pair.first.get();
        {
            auto&& [sp, n] = cond ? std::move(outer_sp_pair) : r50_make_sp_pair_holder().p;
            (void)sp;
        }
        use_int(*q);
    }
    {
        std::function<int()> cb;
        {
            auto& [a, b] = outer_pair;
            cb = [&a]() { return a[0]; };
        }
        use_int(cb());
    }
    // Reassigned pointer after scope exit.
    {
        const int* p = nullptr;
        {
            const auto& v = std::vector<int>(1, 42);
            p = v.data();
        }
        p = outer.data();
        use_int(*p);
    }
    // Callback capturing reference to outer parameter.
    {
        std::function<int()> cb;
        {
            const auto& ref = outer;
            cb = [&]() { return ref[0]; };
        }
        use_int(cb());
    }
}

// =========================================================================
// Round-51 tests: permutation, reordering, and swap_ranges element origins
// =========================================================================

struct R51Box {
    std::vector<int> inner;
    std::vector<int> other;
};

struct R51StrAndVec {
    std::vector<int> vec;
    std::string str;
};

struct R51Holder {
    std::vector<std::vector<int>> v;
};

struct R51DummyRng {};

// --- Positive (MUST warn) ---

int bad_r51_codex_reverse_repro() {
    std::vector<std::vector<int>> v;
    v.push_back(std::vector<int>(1, 42));
    v.push_back(std::vector<int>(1, 7));
    auto it = v[0].begin();
    std::reverse(v.begin(), v.end());
    v[1].reserve(64);
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r51_sort_and_stable_sort() {
    std::vector<std::vector<int>> v1;
    v1.push_back(std::vector<int>(1, 42));
    v1.push_back(std::vector<int>(1, 7));
    auto it1 = v1[0].begin();
    std::sort(v1.begin(), v1.end());
    v1[1].reserve(64);

    std::vector<std::vector<int>> v2;
    v2.push_back(std::vector<int>(1, 42));
    v2.push_back(std::vector<int>(1, 7));
    auto it2 = v2[0].begin();
    std::stable_sort(v2.begin(), v2.end());
    v2[1].clear();
    return *it1 + *it2; // expected-warning 2 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r51_rotate_partial_sort_nth_inplace_merge() {
    std::vector<std::vector<int>> v1;
    v1.push_back(std::vector<int>(1, 1));
    v1.push_back(std::vector<int>(1, 2));
    auto it1 = v1[0].begin();
    std::rotate(v1.begin(), v1.begin() + 1, v1.end());
    v1[1].reserve(64);

    std::vector<std::vector<int>> v2;
    v2.push_back(std::vector<int>(1, 1));
    v2.push_back(std::vector<int>(1, 2));
    auto it2 = v2[0].begin();
    std::partial_sort(v2.begin(), v2.begin() + 1, v2.end());
    v2[1].reserve(64);

    std::vector<std::vector<int>> v3;
    v3.push_back(std::vector<int>(1, 1));
    v3.push_back(std::vector<int>(1, 2));
    auto it3 = v3[0].begin();
    std::nth_element(v3.begin(), v3.begin() + 1, v3.end());
    v3[1].reserve(64);

    std::vector<std::vector<int>> v4;
    v4.push_back(std::vector<int>(1, 1));
    v4.push_back(std::vector<int>(1, 2));
    auto it4 = v4[0].begin();
    std::inplace_merge(v4.begin(), v4.begin() + 1, v4.end());
    v4[1].reserve(64);

    return *it1 + *it2 + *it3 + *it4; // expected-warning 4 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r51_partition_shuffle_heap_next_prev_perm() {
    auto pred = [](const std::vector<int>& x) { return !x.empty(); };
    R51DummyRng rng;

    std::vector<std::vector<int>> v1;
    v1.push_back(std::vector<int>(1, 1));
    v1.push_back(std::vector<int>(1, 2));
    auto it1 = v1[0].begin();
    (void)std::partition(v1.begin(), v1.end(), pred);
    v1[1].reserve(64);

    std::vector<std::vector<int>> v2;
    v2.push_back(std::vector<int>(1, 1));
    v2.push_back(std::vector<int>(1, 2));
    auto it2 = v2[0].begin();
    (void)std::stable_partition(v2.begin(), v2.end(), pred);
    v2[1].reserve(64);

    std::vector<std::vector<int>> v3;
    v3.push_back(std::vector<int>(1, 1));
    v3.push_back(std::vector<int>(1, 2));
    auto it3 = v3[0].begin();
    std::shuffle(v3.begin(), v3.end(), rng);
    v3[1].reserve(64);

    std::vector<std::vector<int>> v4;
    v4.push_back(std::vector<int>(1, 1));
    v4.push_back(std::vector<int>(1, 2));
    auto it4 = v4[0].begin();
    std::make_heap(v4.begin(), v4.end());
    v4[1].reserve(64);

    std::vector<std::vector<int>> v5;
    v5.push_back(std::vector<int>(1, 1));
    v5.push_back(std::vector<int>(1, 2));
    auto it5 = v5[0].begin();
    std::pop_heap(v5.begin(), v5.end());
    v5[1].reserve(64);

    std::vector<std::vector<int>> v6;
    v6.push_back(std::vector<int>(1, 1));
    v6.push_back(std::vector<int>(1, 2));
    auto it6 = v6[0].begin();
    (void)std::next_permutation(v6.begin(), v6.end());
    v6[1].reserve(64);

    std::vector<std::vector<int>> v7;
    v7.push_back(std::vector<int>(1, 1));
    v7.push_back(std::vector<int>(1, 2));
    auto it7 = v7[0].begin();
    (void)std::prev_permutation(v7.begin(), v7.end());
    v7[1].reserve(64);

    return *it1 + *it2 + *it3 + *it4 + *it5 + *it6 + *it7; // expected-warning 7 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r51_ranges_and_execution_policy() {
    std::vector<std::vector<int>> v1;
    v1.push_back(std::vector<int>(1, 1));
    v1.push_back(std::vector<int>(1, 2));
    auto it1 = v1[0].begin();
    std::ranges::reverse(v1);
    v1[1].reserve(64);

    std::vector<std::vector<int>> v2;
    v2.push_back(std::vector<int>(1, 1));
    v2.push_back(std::vector<int>(1, 2));
    auto it2 = v2[0].begin();
    std::ranges::sort(v2);
    v2[1].reserve(64);

    std::vector<std::vector<int>> v3;
    v3.push_back(std::vector<int>(1, 1));
    v3.push_back(std::vector<int>(1, 2));
    auto it3 = v3[0].begin();
    std::ranges::rotate(v3, v3.begin() + 1);
    v3[1].reserve(64);

    std::vector<std::vector<int>> v4;
    v4.push_back(std::vector<int>(1, 1));
    v4.push_back(std::vector<int>(1, 2));
    auto it4 = v4[0].begin();
    std::reverse(std::execution::seq, v4.begin(), v4.end());
    v4[1].reserve(64);

    std::vector<std::vector<int>> v5;
    v5.push_back(std::vector<int>(1, 1));
    v5.push_back(std::vector<int>(1, 2));
    auto it5 = v5[0].begin();
    std::sort(std::execution::seq, v5.begin(), v5.end());
    v5[1].reserve(64);

    return *it1 + *it2 + *it3 + *it4 + *it5; // expected-warning 5 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r51_swap_ranges_same_and_distinct_and_scope_exit() {
    std::vector<std::vector<int>> same;
    same.push_back(std::vector<int>(1, 1));
    same.push_back(std::vector<int>(1, 2));
    auto it_same = same[0].begin();
    (void)std::swap_ranges(same.begin(), same.begin() + 1, same.begin() + 1);
    same[1].reserve(64);

    std::vector<std::vector<int>> a;
    std::vector<std::vector<int>> b;
    a.push_back(std::vector<int>(1, 1));
    b.push_back(std::vector<int>(1, 2));
    auto it_a = a[0].begin();
    (void)std::swap_ranges(a.begin(), a.end(), b.begin());
    b[0].reserve(64);

    std::vector<std::vector<int>> c;
    std::vector<std::vector<int>> d;
    c.push_back(std::vector<int>(1, 1));
    d.push_back(std::vector<int>(1, 2));
    auto it_c = c[0].begin();
    (void)std::ranges::swap_ranges(c, d);
    d[0].clear();

    std::vector<std::vector<int>> outer;
    outer.push_back(std::vector<int>(1, 42));
    auto it_scope = outer[0].begin();
    {
        std::vector<std::vector<int>> inner;
        inner.push_back(std::vector<int>(1, 7));
        (void)std::swap_ranges(outer.begin(), outer.end(), inner.begin());
    }
    return *it_same + *it_a + *it_c + *it_scope; // expected-warning 4 {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r51_nested_box_member_and_std_array() {
    std::vector<R51Box> boxes;
    boxes.push_back(R51Box{std::vector<int>(1, 1), std::vector<int>(1, 2)});
    boxes.push_back(R51Box{std::vector<int>(1, 3), std::vector<int>(1, 4)});
    auto it_box = boxes[0].inner.begin();
    std::reverse(boxes.begin(), boxes.end());
    boxes[1].inner.reserve(64);

    R51Holder h;
    h.v.push_back(std::vector<int>(1, 1));
    h.v.push_back(std::vector<int>(1, 2));
    auto it_mem = h.v[0].begin();
    std::reverse(h.v.begin(), h.v.end());
    h.v[1].reserve(64);

    std::array<std::vector<int>, 2> arr{std::vector<int>(1, 1), std::vector<int>(1, 2)};
    auto it_arr = arr[0].begin();
    std::reverse(arr.begin(), arr.end());
    arr[1].reserve(64);

    return *it_box + *it_mem + *it_arr; // expected-warning 3 {{use of iterator, pointer, or view invalidated by container mutation}}
}

void bad_r51_string_sso_reverse_and_sibling_struct() {
    std::vector<std::string> vs;
    vs.push_back(std::string("hi"));
    vs.push_back(std::string("yo"));
    std::string_view sv = vs[0];
    std::reverse(vs.begin(), vs.end());
    use_sv(sv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<R51StrAndVec> mixed;
    mixed.push_back(R51StrAndVec{std::vector<int>(1, 1), std::string("a")});
    mixed.push_back(R51StrAndVec{std::vector<int>(1, 2), std::string("b")});
    std::string_view msv = mixed[0].str;
    std::reverse(mixed.begin(), mixed.end());
    use_sv(msv); // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r51_shared_ptr_and_unique_ptr_permutations(std::vector<std::unique_ptr<int>>& param_ups) {
    std::vector<std::shared_ptr<std::vector<int>>> owners;
    auto p = std::make_shared<std::vector<int>>(1, 42);
    owners.push_back(p);
    owners.push_back(std::make_shared<std::vector<int>>(1, 7));
    auto it1 = p->begin();
    p.reset();
    std::reverse(owners.begin(), owners.end());
    owners[1].reset();

    std::vector<std::shared_ptr<std::vector<int>>> owners2;
    auto p2 = std::make_shared<std::vector<int>>(1, 42);
    owners2.push_back(p2);
    owners2.push_back(std::make_shared<std::vector<int>>(1, 7));
    auto it2 = p2->begin();
    std::reverse(owners2.begin(), owners2.end());
    p2.reset();
    owners2[1].reset();

    std::vector<std::shared_ptr<std::vector<int>>> s1;
    std::vector<std::shared_ptr<std::vector<int>>> s2;
    auto p3 = std::make_shared<std::vector<int>>(1, 42);
    s1.push_back(p3);
    s2.push_back(std::make_shared<std::vector<int>>(1, 7));
    auto it3 = p3->begin();
    p3.reset();
    (void)std::swap_ranges(s1.begin(), s1.end(), s2.begin());
    s2[0].reset();

    std::vector<std::shared_ptr<std::vector<int>>> i1;
    std::vector<std::shared_ptr<std::vector<int>>> i2;
    auto p4 = std::make_shared<std::vector<int>>(1, 42);
    i1.push_back(p4);
    i2.push_back(std::make_shared<std::vector<int>>(1, 7));
    auto it4 = p4->begin();
    p4.reset();
    std::iter_swap(i1.begin(), i2.begin());
    i2[0].reset();

    int* up_p = param_ups[0].get();
    std::reverse(param_ups.begin(), param_ups.end());
    param_ups[1].reset();

    return *it1 + *it2 + *it3 + *it4 + *up_p; // expected-warning 5 {{use of iterator, pointer, or view invalidated by container mutation}}
}

std::function<int()> bad_r51_reverse_array_callbacks() {
    int x = 1;
    std::array<std::function<int()>, 2> cbs;
    cbs[0] = [&x] { return x; };
    cbs[1] = [] { return 1; };
    std::reverse(cbs.begin(), cbs.end());
    return cbs[1]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r51_swap_ranges_array_callbacks() {
    int x = 1;
    std::array<std::function<int()>, 2> a;
    a[0] = [&x] { return x; };
    a[1] = [] { return 1; };
    std::array<std::function<int()>, 2> b;
    b[0] = [] { return 2; };
    b[1] = [] { return 3; };
    (void)std::swap_ranges(a.begin(), a.end(), b.begin());
    return b[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r51_iter_swap_array_callbacks() {
    int x = 1;
    std::array<std::function<int()>, 2> cbs;
    cbs[0] = [&x] { return x; };
    cbs[1] = [] { return 1; };
    std::iter_swap(cbs.begin(), cbs.begin() + 1);
    return cbs[1]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

void bad_r51_swap_ranges_callbacks_escape_to_param(std::vector<std::function<int()>>& out_cbs) {
    int x = 1;
    std::array<std::function<int()>, 2> cbs;
    cbs[0] = [&x] { return x; };
    cbs[1] = [] { return 1; };
    (void)std::swap_ranges(cbs.begin(), cbs.end(), out_cbs.begin()); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

int bad_r51_reverse_array_expired_local_callback() {
    std::array<std::function<int()>, 2> cbs;
    cbs[0] = [] { return 1; };
    cbs[1] = [] { return 2; };
    {
        int local = 42;
        cbs[0] = [&local] { return local; };
        std::reverse(cbs.begin(), cbs.end());
    }
    return cbs[1](); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

int bad_r51_list_reverse_and_sort() {
    std::list<std::vector<int>> l;
    l.push_back(std::vector<int>(1, 42));
    l.push_back(std::vector<int>(1, 7));
    auto it1 = l.front().begin();
    l.reverse();
    l.back().reserve(64);

    std::list<std::vector<int>> l2;
    l2.push_back(std::vector<int>(1, 42));
    l2.push_back(std::vector<int>(1, 7));
    auto& r = l2.front();
    l2.sort();
    auto it2 = r.begin();
    l2.back().reserve(64);

    return *it1 + *it2; // expected-warning 2 {{use of iterator, pointer, or view invalidated by container mutation}}
}

// --- Negative (must NOT warn) ---

int ok_r51_permutations_without_mutation() {
    std::vector<std::vector<int>> v;
    v.push_back(std::vector<int>(1, 42));
    v.push_back(std::vector<int>(1, 7));
    auto it = v[0].begin();
    auto outer = v.begin();
    std::reverse(v.begin(), v.end());
    std::sort(v.begin(), v.end());
    std::rotate(v.begin(), v.begin() + 1, v.end());
    std::ranges::reverse(v);
    std::ranges::sort(v);
    int acc = *it + static_cast<int>(outer->size());

    std::vector<int> prim;
    prim.push_back(2);
    prim.push_back(1);
    auto pit = prim.begin();
    std::sort(prim.begin(), prim.end());
    std::reverse(prim.begin(), prim.end());
    acc += *pit;

    std::vector<std::vector<int>> a;
    std::vector<std::vector<int>> b;
    a.push_back(std::vector<int>(1, 1));
    b.push_back(std::vector<int>(1, 2));
    auto it_a = a[0].begin();
    auto outer_a = a.begin();
    (void)std::swap_ranges(a.begin(), a.end(), b.begin());
    acc += *it_a + static_cast<int>(outer_a->size());

    // Outer iterator / primitive element survives clearing the OTHER swapped container.
    std::vector<int> p1;
    std::vector<int> p2;
    p1.push_back(1);
    p2.push_back(2);
    auto pit1 = p1.begin();
    (void)std::swap_ranges(p1.begin(), p1.end(), p2.begin());
    p2.clear();
    acc += *pit1;

    // Slot reference `r` stays bound to `v1[0]`, not destroyed when `v2` exits scope.
    std::vector<std::vector<int>> s1;
    s1.push_back(std::vector<int>(1, 1));
    auto& slot_ref = s1[0];
    {
        std::vector<std::vector<int>> s2;
        s2.push_back(std::vector<int>(1, 2));
        (void)std::swap_ranges(s1.begin(), s1.end(), s2.begin());
    }
    acc += slot_ref[0];

    // Distinct field of Box is not invalidated.
    std::vector<R51Box> boxes;
    boxes.push_back(R51Box{std::vector<int>(1, 1), std::vector<int>(1, 2)});
    boxes.push_back(R51Box{std::vector<int>(1, 3), std::vector<int>(1, 4)});
    auto it_inner = boxes[0].inner.begin();
    std::reverse(boxes.begin(), boxes.end());
    boxes[1].other.reserve(64);
    acc += *it_inner;

    // Sibling vector inside struct with std::string is not invalidated by string SSO swap.
    std::vector<R51StrAndVec> mixed;
    mixed.push_back(R51StrAndVec{std::vector<int>(1, 1), std::string("a")});
    mixed.push_back(R51StrAndVec{std::vector<int>(1, 2), std::string("b")});
    auto it_mvec = mixed[0].vec.begin();
    std::reverse(mixed.begin(), mixed.end());
    acc += *it_mvec;

    // Provably empty / singleton no-op ranges keep exact element origins.
    std::vector<std::vector<int>> emp;
    emp.push_back(std::vector<int>(1, 1));
    emp.push_back(std::vector<int>(1, 2));
    auto it_emp = emp[0].begin();
    std::reverse(emp.begin(), emp.begin());
    std::reverse(emp.begin(), emp.begin() + 1);
    std::rotate(emp.begin(), emp.begin(), emp.end());
    std::rotate(emp.begin(), emp.end(), emp.end());
    emp[1].reserve(64);
    acc += *it_emp;

    std::vector<std::vector<int>> sw_emp1;
    sw_emp1.push_back(std::vector<int>(1, 1));
    auto it_sw = sw_emp1[0].begin();
    {
        std::vector<std::vector<int>> sw_emp2;
        sw_emp2.push_back(std::vector<int>(1, 2));
        (void)std::swap_ranges(sw_emp1.begin(), sw_emp1.begin(), sw_emp2.begin());
    }
    acc += *it_sw;

    // Shared_ptr co-ownership survives permutation and p.reset() when owners are untouched.
    std::vector<std::shared_ptr<std::vector<int>>> owners;
    auto sp = std::make_shared<std::vector<int>>(1, 42);
    owners.push_back(sp);
    owners.push_back(std::make_shared<std::vector<int>>(1, 7));
    auto it_sp = sp->begin();
    std::reverse(owners.begin(), owners.end());
    sp.reset();
    acc += *it_sp;

    std::vector<std::shared_ptr<std::vector<int>>> owners_isw;
    auto sp2 = std::make_shared<std::vector<int>>(1, 42);
    owners_isw.push_back(sp2);
    owners_isw.push_back(std::make_shared<std::vector<int>>(1, 7));
    auto it_sp2 = sp2->begin();
    std::iter_swap(owners_isw.begin(), owners_isw.begin() + 1);
    sp2.reset();
    acc += *it_sp2;

    // std::list::reverse relinks nodes without invalidating std::string SSO or untouched vectors.
    std::list<std::vector<int>> lv;
    lv.push_back(std::vector<int>(1, 1));
    lv.push_back(std::vector<int>(1, 2));
    auto it_lv = lv.front().begin();
    lv.reverse();
    acc += *it_lv;

    std::list<std::string> ls;
    ls.push_back(std::string("hi"));
    ls.push_back(std::string("yo"));
    std::string_view sv_ls = ls.front();
    ls.reverse();
    use_sv(sv_ls);

    return acc;
}

std::function<int()> ok_r51_reverse_safe_callbacks() {
    int x = 1;
    std::array<std::function<int()>, 2> cbs{std::function<int()>([x] { return x; }),
                                            std::function<int()>([] { return 1; })};
    std::reverse(cbs.begin(), cbs.end());
    std::iter_swap(cbs.begin(), cbs.begin() + 1);
    return cbs[1];
}

// =========================================================================
// Round-52 tests: descendant container_sizes invalidation and element
// subobject_move_states propagation through permutations, swaps, and writes
// =========================================================================

// Finding 1: Exact Codex reproducer — reversing outer vector must clear
// descendant `v[0]` size=0 so `std::fill(v[0].begin(), v[0].end(), ...)` is
// NOT skipped by the provably-empty-range guard.
int bad_r52_codex_reverse_descendant_size() {
    std::vector<std::vector<std::vector<int>>> v(2);
    v[0].clear();
    v[1].push_back(std::vector<int>(1, 42));
    std::reverse(v.begin(), v.end());
    auto it = v[0][0].begin();
    std::fill(v[0].begin(), v[0].end(), std::vector<int>{});
    return *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
}

int bad_r52_sort_swap_ranges_iter_swap_fill_descendant_sizes(int idx) {
    int acc = 0;

    // std::sort clears descendant size facts.
    std::vector<std::vector<std::vector<int>>> vs(2);
    vs[0].clear();
    vs[1].push_back(std::vector<int>(1, 10));
    std::sort(vs.begin(), vs.end());
    auto it_s = vs[0][0].begin();
    std::fill(vs[0].begin(), vs[0].end(), std::vector<int>{});
    acc += *it_s; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // std::ranges::reverse clears descendant size facts.
    std::vector<std::vector<std::vector<int>>> vr(2);
    vr[0].clear();
    vr[1].push_back(std::vector<int>(1, 20));
    std::ranges::reverse(vr);
    auto it_r = vr[0][0].begin();
    std::fill(vr[0].begin(), vr[0].end(), std::vector<int>{});
    acc += *it_r; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // std::swap_ranges clears descendant size facts on both containers.
    std::vector<std::vector<std::vector<int>>> sa(1);
    std::vector<std::vector<std::vector<int>>> sb(1);
    sa[0].clear();
    sb[0].push_back(std::vector<int>(1, 30));
    (void)std::swap_ranges(sa.begin(), sa.end(), sb.begin());
    auto it_sw = sa[0][0].begin();
    std::fill(sa[0].begin(), sa[0].end(), std::vector<int>{});
    acc += *it_sw; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // std::iter_swap (exact offset and runtime offset) updates/clears descendant sizes.
    std::vector<std::vector<std::vector<int>>> vi(2);
    vi[0].clear();
    vi[1].push_back(std::vector<int>(1, 40));
    std::iter_swap(vi.begin(), vi.begin() + 1);
    auto it_i1 = vi[0][0].begin();
    std::fill(vi[0].begin(), vi[0].end(), std::vector<int>{});
    acc += *it_i1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<std::vector<int>>> vi2(2);
    vi2[0].clear();
    vi2[1].push_back(std::vector<int>(1, 41));
    std::iter_swap(vi2.begin(), vi2.begin() + idx);
    auto it_i2 = vi2[0][0].begin();
    std::fill(vi2[0].begin(), vi2[0].end(), std::vector<int>{});
    acc += *it_i2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // std::fill overwriting outer elements clears descendant size=0 facts.
    std::vector<std::vector<std::vector<int>>> vf(1);
    vf[0].clear();
    std::vector<std::vector<int>> nonempty_mid(1, std::vector<int>(1, 50));
    std::fill(vf.begin(), vf.end(), nonempty_mid);
    auto it_f = vf[0][0].begin();
    std::fill(vf[0].begin(), vf[0].end(), std::vector<int>{});
    acc += *it_f; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // std::array::fill clears descendant size=0 facts.
    std::array<std::vector<std::vector<int>>, 1> af;
    af[0].clear();
    af.fill(nonempty_mid);
    auto it_af = af[0][0].begin();
    std::fill(af[0].begin(), af[0].end(), std::vector<int>{});
    acc += *it_af; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    return acc;
}

// Finding 1 negative control: outer container's own size is retained across
// permutation/fill so `std::fill(owners.begin(), owners.end(), sp)` still
// knows `owners` is provably non-empty and preserves `sp`'s shared ownership.
int ok_r52_outer_container_size_retained_after_reverse() {
    auto sp = std::make_shared<std::vector<int>>(1, 42);
    std::vector<std::shared_ptr<std::vector<int>>> owners(2);
    std::reverse(owners.begin(), owners.end());
    std::fill(owners.begin(), owners.end(), sp);
    auto it = sp->begin();
    sp.reset();
    return *it;
}

// Finding 2: Exact Codex reproducer — moved element at a[0] moves to a[1]
// after std::reverse(a.begin(), a.end()).
int bad_r52_codex_reverse_moved_unique_ptr() {
    std::array<std::unique_ptr<int>, 2> a = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto taken = std::move(a[0]);
    std::reverse(a.begin(), a.end());
    return *a[1]; // expected-warning {{use of object after std::move}}
}

// Finding 2 exact-remap negative control: a[0] now holds the valid element!
int ok_r52_codex_reverse_valid_slot_clean() {
    std::array<std::unique_ptr<int>, 2> a = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto taken = std::move(a[0]);
    std::reverse(a.begin(), a.end());
    return *a[0];
}

int bad_r52_exact_remaps_reverse_rotate_iter_swap_swap_ranges() {
    int acc = 0;

    // std::ranges::reverse on std::array.
    std::array<std::unique_ptr<int>, 2> a1 = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto t1 = std::move(a1[0]);
    std::ranges::reverse(a1);
    acc += *a1[0];
    acc += *a1[1]; // expected-warning {{use of object after std::move}}

    // Subrange std::reverse on [1, 3) of 4-element std::array: a[1] <-> a[2], a[0]/a[3] untouched.
    std::array<std::unique_ptr<int>, 4> a2 = {std::make_unique<int>(1), std::make_unique<int>(2),
                                              std::make_unique<int>(3), std::make_unique<int>(4)};
    auto t2 = std::move(a2[1]);
    std::reverse(a2.begin() + 1, a2.begin() + 3);
    acc += *a2[0] + *a2[1] + *a2[3];
    acc += *a2[2]; // expected-warning {{use of object after std::move}}

    // C array std::reverse(arr, arr + 2).
    std::unique_ptr<int> ca[2] = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto t3 = std::move(ca[0]);
    std::reverse(ca, ca + 2);
    acc += *ca[0];
    acc += *ca[1]; // expected-warning {{use of object after std::move}}

    // Exact std::rotate([0, 3), mid=1): old index 0 -> new index 2.
    std::array<std::unique_ptr<int>, 3> rot = {std::make_unique<int>(1), std::make_unique<int>(2),
                                               std::make_unique<int>(3)};
    auto t4 = std::move(rot[0]);
    std::rotate(rot.begin(), rot.begin() + 1, rot.end());
    acc += *rot[0] + *rot[1];
    acc += *rot[2]; // expected-warning {{use of object after std::move}}

    // Exact std::iter_swap(a.begin(), a.begin() + 1) and std::ranges::iter_swap.
    std::array<std::unique_ptr<int>, 2> isw = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto t5 = std::move(isw[0]);
    std::iter_swap(isw.begin(), isw.begin() + 1);
    acc += *isw[0];
    acc += *isw[1]; // expected-warning {{use of object after std::move}}

    std::array<std::unique_ptr<int>, 2> risw = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto t6 = std::move(risw[0]);
    std::ranges::iter_swap(risw.begin(), risw.begin() + 1);
    acc += *risw[0];
    acc += *risw[1]; // expected-warning {{use of object after std::move}}

    // Exact std::swap_ranges across distinct arrays and non-overlapping same array.
    std::array<std::unique_ptr<int>, 2> sw_a = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> sw_b = {std::make_unique<int>(3), std::make_unique<int>(4)};
    auto t7 = std::move(sw_a[0]);
    (void)std::swap_ranges(sw_a.begin(), sw_a.end(), sw_b.begin());
    acc += *sw_a[0] + *sw_a[1] + *sw_b[1];
    acc += *sw_b[0]; // expected-warning {{use of object after std::move}}

    std::array<std::unique_ptr<int>, 2> sw_same = {std::make_unique<int>(1),
                                                   std::make_unique<int>(2)};
    auto t8 = std::move(sw_same[0]);
    (void)std::swap_ranges(sw_same.begin(), sw_same.begin() + 1, sw_same.begin() + 1);
    acc += *sw_same[0];
    acc += *sw_same[1]; // expected-warning {{use of object after std::move}}

    return acc;
}

struct R52PairHolder {
    std::unique_ptr<int> p;
    std::unique_ptr<int> q;
};

int bad_r52_conservative_widening_sort_partition_span_runtime_and_reinit(int n) {
    int acc = 0;

    // std::sort conservatively widens moved element state to all slots.
    std::array<std::unique_ptr<int>, 2> as = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto t1 = std::move(as[0]);
    std::sort(as.begin(), as.end());
    acc += *as[1]; // expected-warning {{use of object after std::move}}
    // Re-initializing one slot overrides wildcard for that slot while leaving others MaybeMoved.
    as[1] = std::make_unique<int>(99);
    acc += *as[1];
    acc += *as[0]; // expected-warning {{use of object after std::move}}

    // std::partition conservatively widens moved element state.
    std::array<std::unique_ptr<int>, 2> ap = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto t2 = std::move(ap[0]);
    (void)std::partition(ap.begin(), ap.end(), [](const std::unique_ptr<int>& p) { return !!p; });
    acc += *ap[1]; // expected-warning {{use of object after std::move}}

    // Runtime-length subrange std::reverse conservatively widens moved element state.
    std::array<std::unique_ptr<int>, 3> ar = {std::make_unique<int>(1), std::make_unique<int>(2),
                                              std::make_unique<int>(3)};
    auto t3 = std::move(ar[0]);
    std::reverse(ar.begin(), ar.begin() + n);
    acc += *ar[1]; // expected-warning {{use of object after std::move}}

    // Dynamic-extent std::span reverse conservatively widens underlying array's move state.
    std::array<std::unique_ptr<int>, 2> asp = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto t4 = std::move(asp[0]);
    std::span<std::unique_ptr<int>> sp(asp);
    std::reverse(sp.begin(), sp.end());
    acc += *asp[1]; // expected-warning {{use of object after std::move}}

    // Runtime-offset std::iter_swap conservatively widens moved element state.
    std::array<std::unique_ptr<int>, 2> ais = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto t5 = std::move(ais[0]);
    std::iter_swap(ais.begin(), ais.begin() + n);
    acc += *ais[1]; // expected-warning {{use of object after std::move}}

    // Runtime-length std::swap_ranges conservatively widens both containers.
    std::array<std::unique_ptr<int>, 2> rsw_a = {std::make_unique<int>(1),
                                                 std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> rsw_b = {std::make_unique<int>(3),
                                                 std::make_unique<int>(4)};
    auto t6 = std::move(rsw_a[0]);
    (void)std::swap_ranges(rsw_a.begin(), rsw_a.begin() + n, rsw_b.begin());
    acc += *rsw_b[1]; // expected-warning {{use of object after std::move}}

    // Nested field move widened on sort: sibling field `q` stays clean; re-assigning `h[1]`
    // clears `h[1].p` while `h[0].p` remains MaybeMoved.
    std::array<R52PairHolder, 2> hs = {
        R52PairHolder{std::make_unique<int>(1), std::make_unique<int>(2)},
        R52PairHolder{std::make_unique<int>(3), std::make_unique<int>(4)},
    };
    auto t7 = std::move(hs[0].p);
    std::sort(hs.begin(), hs.end());
    acc += *hs[1].q;
    acc += *hs[1].p; // expected-warning {{use of object after std::move}}
    hs[1] = R52PairHolder{std::make_unique<int>(5), std::make_unique<int>(6)};
    acc += *hs[1].p;
    acc += *hs[0].p; // expected-warning {{use of object after std::move}}

    return acc;
}

int bad_r52_assign_and_move_algorithms_subobject_move_states() {
    int acc = 0;

    // Partial std::fill leaves untouched moved-from element a[0] moved.
    std::array<std::shared_ptr<int>, 2> pf = {std::make_shared<int>(1), std::make_shared<int>(2)};
    auto t1 = std::move(pf[0]);
    std::fill(pf.begin() + 1, pf.end(), std::make_shared<int>(3));
    acc += *pf[1];
    acc += *pf[0]; // expected-warning {{use of object after std::move}}

    // std::move marks moved-from source elements as Moved and transfers Valid to dst.
    std::array<std::unique_ptr<int>, 2> ms = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> md = {std::make_unique<int>(3), std::make_unique<int>(4)};
    auto t2 = std::move(md[0]);
    (void)std::move(ms.begin(), ms.end(), md.begin());
    acc += *md[0] + *md[1];
    acc += *ms[0]; // expected-warning {{use of object after std::move}}

    // std::move_backward overlapping shift on same array: a[0] becomes Moved, a[1] becomes Valid.
    std::array<std::unique_ptr<int>, 2> mb = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto t3 = std::move(mb[1]);
    (void)std::move_backward(mb.begin(), mb.begin() + 1, mb.end());
    acc += *mb[1];
    acc += *mb[0]; // expected-warning {{use of object after std::move}}

    return acc;
}

// Runtime-sized source parameter may be empty: std::copy / std::move MUST NOT
// clear moved-from destination elements without a proven lower bound on writes.
int bad_r52_runtime_src_copy_and_move_moved_dst(const std::vector<std::string>& csrc,
                                                std::vector<std::unique_ptr<int>>& msrc) {
    int acc = 0;

    std::array<std::string, 2> dst_s = {std::string("hello"), std::string("world")};
    auto t1 = std::move(dst_s[0]);
    (void)std::copy(csrc.begin(), csrc.end(), dst_s.begin());
    acc += static_cast<int>(dst_s[0].size()); // expected-warning {{use of object after std::move}}

    std::array<std::unique_ptr<int>, 2> dst_u = {std::make_unique<int>(1),
                                                 std::make_unique<int>(2)};
    auto t2 = std::move(dst_u[0]);
    (void)std::move(msrc.begin(), msrc.end(), dst_u.begin());
    acc += *dst_u[0]; // expected-warning {{use of object after std::move}}

    // std::copy_n with constant count 1 proves dst[0] is written while dst[1] stays moved.
    std::array<std::string, 2> dst_n = {std::string("a"), std::string("b")};
    auto t3 = std::move(dst_n[0]);
    auto t4 = std::move(dst_n[1]);
    (void)std::copy_n(csrc.begin(), 1, dst_n.begin());
    acc += static_cast<int>(dst_n[0].size());
    acc += static_cast<int>(dst_n[1].size()); // expected-warning {{use of object after std::move}}

    return acc;
}

int ok_r52_clean_permutations_and_reinit() {
    int acc = 0;

    // No element moved before permutations/swaps -> 0 warnings.
    std::array<std::unique_ptr<int>, 2> a = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> b = {std::make_unique<int>(3), std::make_unique<int>(4)};
    std::reverse(a.begin(), a.end());
    std::sort(a.begin(), a.end());
    std::iter_swap(a.begin(), a.begin() + 1);
    (void)std::swap_ranges(a.begin(), a.end(), b.begin());
    acc += *a[0] + *a[1] + *b[0] + *b[1];

    // Moved element re-initialized by assignment / reset after reverse.
    std::array<std::unique_ptr<int>, 2> r = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto t1 = std::move(r[0]);
    std::reverse(r.begin(), r.end());
    r[1] = std::make_unique<int>(7);
    acc += *r[0] + *r[1];

    // Moved element re-initialized by full std::fill / std::generate / std::copy.
    std::array<std::shared_ptr<int>, 2> f = {std::make_shared<int>(1), std::make_shared<int>(2)};
    auto t2 = std::move(f[0]);
    std::fill(f.begin(), f.end(), std::make_shared<int>(9));
    acc += *f[0] + *f[1];

    std::array<std::unique_ptr<int>, 2> g = {std::make_unique<int>(1), std::make_unique<int>(2)};
    auto t3 = std::move(g[0]);
    std::generate(g.begin(), g.end(), [] { return std::make_unique<int>(10); });
    acc += *g[0] + *g[1];

    std::array<std::shared_ptr<int>, 2> src = {std::make_shared<int>(1), std::make_shared<int>(2)};
    std::array<std::shared_ptr<int>, 2> dst = {std::make_shared<int>(3), std::make_shared<int>(4)};
    auto t4 = std::move(dst[0]);
    (void)std::copy(src.begin(), src.end(), dst.begin());
    acc += *dst[0] + *dst[1];

    return acc;
}

// ============================================================================
// Round-53 tests: Reverse-iterator move/copy/swap_ranges exact mapping &
// sound conservative fallback for non-exact moving sources
// ============================================================================

// Exact Codex reproducer (IC_kwDOWaTJHM8AAAAB6yQ02A):
// std::move(src.rbegin(), src.rend(), dst.begin()) moves src[1] -> dst[0], src[0] -> dst[1].
int bad_r53_codex_reverse_move_src0() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    (void)std::move(src.rbegin(), src.rend(), dst.begin());
    return *src[0]; // expected-warning {{use of object after std::move}}
}

int bad_r53_codex_reverse_move_src1() {
    std::array<std::unique_ptr<int>, 2> src = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> dst;
    (void)std::move(src.rbegin(), src.rend(), dst.begin());
    return *src[1]; // expected-warning {{use of object after std::move}}
}

int bad_r53_reverse_move_partial_and_variants() {
    int acc = 0;

    // Partial reverse move [rbegin(), rbegin() + 1) moves ONLY src[1] -> dst[0]; src[0] stays valid.
    std::array<std::unique_ptr<int>, 2> psrc = {std::make_unique<int>(1),
                                                std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> pdst = {std::make_unique<int>(3),
                                                std::make_unique<int>(4)};
    (void)std::move(psrc.rbegin(), psrc.rbegin() + 1, pdst.begin());
    acc += *psrc[0] + *pdst[0] + *pdst[1];
    acc += *psrc[1]; // expected-warning {{use of object after std::move}}

    // std::move(src.rbegin(), src.rend(), dst.rbegin()) transfers src[0] -> dst[0], src[1] -> dst[1].
    std::array<std::unique_ptr<int>, 2> rdst_src = {std::make_unique<int>(1),
                                                    std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> rdst = {std::make_unique<int>(3),
                                                std::make_unique<int>(4)};
    auto t_r0 = std::move(rdst_src[0]);
    (void)std::move(rdst_src.rbegin(), rdst_src.rend(), rdst.rbegin());
    acc += *rdst[1];
    acc += *rdst[0]; // expected-warning {{use of object after std::move}}
    acc += *rdst_src[1]; // expected-warning {{use of object after std::move}}

    // Forward src -> reverse dst: src[0] (moved) -> dst[1], src[1] (valid) -> dst[0].
    std::array<std::unique_ptr<int>, 2> f2r_src = {std::make_unique<int>(1),
                                                   std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> f2r_dst = {std::make_unique<int>(3),
                                                   std::make_unique<int>(4)};
    auto t_f0 = std::move(f2r_src[0]);
    (void)std::move(f2r_src.begin(), f2r_src.end(), f2r_dst.rbegin());
    acc += *f2r_dst[0];
    acc += *f2r_dst[1]; // expected-warning {{use of object after std::move}}

    // Propagating pre-moved src[0] through reverse move into dst[1] (dst[0] stays valid!).
    std::array<std::unique_ptr<int>, 2> prop_src = {std::make_unique<int>(1),
                                                    std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> prop_dst = {std::make_unique<int>(3),
                                                    std::make_unique<int>(4)};
    auto t_p0 = std::move(prop_src[0]);
    (void)std::move(prop_src.rbegin(), prop_src.rend(), prop_dst.begin());
    acc += *prop_dst[0];
    acc += *prop_dst[1]; // expected-warning {{use of object after std::move}}

    // std::move_backward(src.rbegin(), src.rend(), dst.end()): src[1] -> dst[0], src[0] -> dst[1].
    std::array<std::unique_ptr<int>, 2> mb_src = {std::make_unique<int>(1),
                                                  std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> mb_dst = {std::make_unique<int>(3),
                                                  std::make_unique<int>(4)};
    auto t_mb0 = std::move(mb_src[0]);
    (void)std::move_backward(mb_src.rbegin(), mb_src.rend(), mb_dst.end());
    acc += *mb_dst[0];
    acc += *mb_dst[1]; // expected-warning {{use of object after std::move}}
    acc += *mb_src[1]; // expected-warning {{use of object after std::move}}

    // std::move_backward(src.rbegin(), src.rend(), dst.rend()): src[1] -> dst[1], src[0] -> dst[0].
    std::array<std::unique_ptr<int>, 2> mbr_src = {std::make_unique<int>(1),
                                                   std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> mbr_dst = {std::make_unique<int>(3),
                                                   std::make_unique<int>(4)};
    auto t_mbr0 = std::move(mbr_src[0]);
    (void)std::move_backward(mbr_src.rbegin(), mbr_src.rend(), mbr_dst.rend());
    acc += *mbr_dst[1];
    acc += *mbr_dst[0]; // expected-warning {{use of object after std::move}}

    // std::copy with std::make_move_iterator(src.rbegin()), partial [rbegin, rbegin+1).
    std::array<std::unique_ptr<int>, 2> mi_src = {std::make_unique<int>(1),
                                                  std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> mi_dst = {std::make_unique<int>(3),
                                                  std::make_unique<int>(4)};
    (void)std::copy(std::make_move_iterator(mi_src.rbegin()),
                    std::make_move_iterator(mi_src.rbegin() + 1), mi_dst.begin());
    acc += *mi_src[0] + *mi_dst[0];
    acc += *mi_src[1]; // expected-warning {{use of object after std::move}}

    // std::make_reverse_iterator(src.end()), std::make_reverse_iterator(src.begin()).
    std::array<std::unique_ptr<int>, 2> mri_src = {std::make_unique<int>(1),
                                                   std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> mri_dst;
    (void)std::move(std::make_reverse_iterator(mri_src.end()),
                    std::make_reverse_iterator(mri_src.begin()), mri_dst.begin());
    acc += *mri_dst[0] + *mri_dst[1];
    acc += *mri_src[0]; // expected-warning {{use of object after std::move}}

    // std::ranges::move(src.rbegin(), src.rend(), dst.begin()).
    std::array<std::unique_ptr<int>, 2> rm_src = {std::make_unique<int>(1),
                                                  std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> rm_dst;
    (void)std::ranges::move(rm_src.rbegin(), rm_src.rend(), rm_dst.begin());
    acc += *rm_dst[0] + *rm_dst[1];
    acc += *rm_src[0]; // expected-warning {{use of object after std::move}}

    // std::ranges::move_backward(src.rbegin(), src.rend(), dst.end()).
    std::array<std::unique_ptr<int>, 2> rmb_src = {std::make_unique<int>(1),
                                                   std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> rmb_dst;
    (void)std::ranges::move_backward(rmb_src.rbegin(), rmb_src.rend(), rmb_dst.end());
    acc += *rmb_dst[0] + *rmb_dst[1];
    acc += *rmb_src[0]; // expected-warning {{use of object after std::move}}

    // std::ranges::uninitialized_move & uninitialized_move_n with reverse iterators.
    std::array<std::unique_ptr<int>, 2> rum_src = {std::make_unique<int>(1),
                                                   std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> rum_dst;
    (void)std::ranges::uninitialized_move(rum_src.rbegin(), rum_src.rend(), rum_dst.begin(),
                                          rum_dst.end());
    acc += *rum_dst[0] + *rum_dst[1];
    acc += *rum_src[0]; // expected-warning {{use of object after std::move}}

    std::array<std::unique_ptr<int>, 2> rumn_src = {std::make_unique<int>(1),
                                                    std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> rumn_dst;
    (void)std::ranges::uninitialized_move_n(rumn_src.rbegin(), 1, rumn_dst.begin(), rumn_dst.end());
    acc += *rumn_src[0] + *rumn_dst[0];
    acc += *rumn_src[1]; // expected-warning {{use of object after std::move}}

    // std::uninitialized_move_n(src.rbegin(), 1, dst.begin()): only src[1] moved.
    std::array<std::unique_ptr<int>, 2> umn_src = {std::make_unique<int>(1),
                                                   std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> umn_dst;
    (void)std::uninitialized_move_n(umn_src.rbegin(), 1, umn_dst.begin());
    acc += *umn_src[0] + *umn_dst[0];
    acc += *umn_src[1]; // expected-warning {{use of object after std::move}}

    // Exact-size local vector partial reverse move: v[1] moved, v[0] stays valid.
    std::vector<std::unique_ptr<int>> ev_src;
    ev_src.push_back(std::make_unique<int>(1));
    ev_src.push_back(std::make_unique<int>(2));
    std::vector<std::unique_ptr<int>> ev_dst(2);
    (void)std::move(ev_src.rbegin(), ev_src.rbegin() + 1, ev_dst.begin());
    acc += *ev_src[0];
    acc += *ev_src[1]; // expected-warning {{use of object after std::move}}

    // Moving a whole vector and subscript-assigning still warns on the moved vector itself.
    std::vector<std::unique_ptr<int>> wmv;
    wmv.push_back(std::make_unique<int>(1));
    auto wmv2 = std::move(wmv);
    wmv[0] = std::make_unique<int>(2); // expected-warning {{use of object after std::move}}
    (void)wmv2;

    // std::swap_ranges(a.rbegin(), a.rend(), b.begin()): a[1] <-> b[0], a[0] <-> b[1].
    std::array<std::unique_ptr<int>, 2> swa = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> swb = {std::make_unique<int>(3), std::make_unique<int>(4)};
    auto t_sw0 = std::move(swa[0]);
    (void)std::swap_ranges(swa.rbegin(), swa.rend(), swb.begin());
    acc += *swa[0] + *swa[1] + *swb[0];
    acc += *swb[1]; // expected-warning {{use of object after std::move}}

    return acc;
}

int bad_r53_non_exact_fallback_vector_and_dynamic_offset(int n, int i) {
    int acc = 0;

    // Runtime-sized std::vector<std::unique_ptr<int>> with rbegin()/rend(): fallback marks MaybeMoved.
    std::vector<std::unique_ptr<int>> vsrc(static_cast<std::size_t>(n));
    std::vector<std::unique_ptr<int>> vdst(static_cast<std::size_t>(n));
    (void)std::move(vsrc.rbegin(), vsrc.rend(), vdst.begin());
    acc += *vsrc[0]; // expected-warning {{use of object after std::move}}

    // Dynamic offset on std::array: fallback marks MaybeMoved.
    std::array<std::unique_ptr<int>, 2> dsrc = {std::make_unique<int>(1),
                                                std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> ddst;
    (void)std::move(dsrc.begin() + i, dsrc.end(), ddst.begin());
    acc += *dsrc[0]; // expected-warning {{use of object after std::move}}

    // Stored reverse iterator on std::array: fallback marks MaybeMoved.
    std::array<std::unique_ptr<int>, 2> ssrc = {std::make_unique<int>(1),
                                                std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> sdst;
    auto rit = ssrc.rbegin();
    (void)std::move(rit, ssrc.rend(), sdst.begin());
    acc += *ssrc[0]; // expected-warning {{use of object after std::move}}

    // Dynamic offset on std::vector: fallback marks MaybeMoved.
    std::vector<std::unique_ptr<int>> vdyn;
    vdyn.push_back(std::make_unique<int>(1));
    vdyn.push_back(std::make_unique<int>(2));
    std::vector<std::unique_ptr<int>> vdyn_dst(2);
    (void)std::move(vdyn.begin() + i, vdyn.end(), vdyn_dst.begin());
    acc += *vdyn[0]; // expected-warning {{use of object after std::move}}

    return acc;
}

int ok_r53_reverse_move_clean_controls(int n, int i) {
    int acc = 0;

    // Non-moving std::copy(rbegin, rend, dst.begin()) leaves src valid.
    std::array<std::shared_ptr<int>, 2> csrc = {std::make_shared<int>(1),
                                                std::make_shared<int>(2)};
    std::array<std::shared_ptr<int>, 2> cdst;
    (void)std::copy(csrc.rbegin(), csrc.rend(), cdst.begin());
    acc += *csrc[0] + *csrc[1] + *cdst[0] + *cdst[1];

    // Provably empty reverse ranges leave src valid.
    std::array<std::unique_ptr<int>, 2> esrc = {std::make_unique<int>(1),
                                                std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> edst;
    (void)std::move(esrc.rbegin(), esrc.rbegin(), edst.begin());
    (void)std::move(esrc.rend(), esrc.rend(), edst.begin());
    (void)std::uninitialized_move_n(esrc.rbegin(), 0, edst.begin());
    acc += *esrc[0] + *esrc[1];

    // Destination overwritten by valid moved-in elements is clean.
    std::array<std::unique_ptr<int>, 2> msrc = {std::make_unique<int>(1),
                                                std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> mdst = {std::make_unique<int>(3),
                                                std::make_unique<int>(4)};
    auto t0 = std::move(mdst[0]);
    (void)std::move(msrc.rbegin(), msrc.rend(), mdst.begin());
    acc += *mdst[0] + *mdst[1];

    // Re-initializing moved-from element after reverse move is clean.
    msrc[0] = std::make_unique<int>(9);
    acc += *msrc[0];

    // Runtime-sized vector: re-init single element, clear(), or erase() after move is clean.
    std::vector<std::unique_ptr<int>> v1(static_cast<std::size_t>(n));
    std::vector<std::unique_ptr<int>> vdst(static_cast<std::size_t>(n));
    (void)std::move(v1.rbegin(), v1.rend(), vdst.begin());
    v1[0] = std::make_unique<int>(7);
    acc += *v1[0];
    v1.clear();
    v1.push_back(std::make_unique<int>(8));
    acc += *v1[0];

    std::vector<std::unique_ptr<int>> v2(static_cast<std::size_t>(n));
    (void)std::move(v2.begin() + i, v2.end(), vdst.begin());
    v2.erase(v2.begin() + i, v2.end());
    acc += *v2[0];

    return acc;
}

// --- Round 54: Finding A (standard bind/callable wrapper capture propagation & escape) ---

int r54_add_val(int a, int b) { return a + b; }
int r54_add_ref(int& a, int b) { return a + b; }
int r54_read_cref(const int& a, int b) { return a + b; }
int r54_add_ptr(int* p) { return *p; }
int r54_use_sv(std::string_view sv) { return static_cast<int>(sv.size()); }
int r54_use_arr(int* p) { return p[0]; }
bool r54_pred_ref(int& a) { return a > 0; }
int r54_g_val = 7;

struct R54Obj {
    int v = 1;
    int method(int y) const { return v + y; }
    auto bad_escape_this_bind_front() {
        return std::bind_front(&R54Obj::method, this); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
};

struct [[clang::annotate("safecpp.allow_view_field")]] R54PtrHolder {
    int* p;
};
int r54_use_holder(R54PtrHolder h) { return *h.p; }

auto bad_r54_codex_bind_front_direct() {
    int x = 42;
    return std::bind_front([&x] { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_front_local_then_return() {
    int x = 42;
    auto f = std::bind_front([&x] { return x; });
    return f; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_front_moved() {
    int x = 42;
    auto f = std::bind_front([&x] { return x; });
    return std::move(f); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_back_direct() {
    int x = 42;
    return std::bind_back([&x](int y) { return x + y; }, 1); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_direct_and_explicit_ret() {
    int x = 42;
    return std::bind([&x] { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_explicit_ret_local() {
    int x = 42;
    auto f = std::bind<int>([&x] { return x; });
    return f; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_not_fn_direct() {
    int x = 42;
    return std::not_fn([&x] { return x > 0; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_not_fn_local() {
    int x = 42;
    auto f = std::not_fn([&x] { return x > 0; });
    return f; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_nested_bind_wrappers() {
    int x = 42;
    auto f = std::bind_front([&x](int a, int b) { return x + a + b; }, 1);
    auto g = std::bind_back(f, 2);
    return g; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_front_bound_std_ref() {
    int x = 42;
    return std::bind_front(r54_add_ref, std::ref(x)); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_front_bound_std_cref_local() {
    int x = 42;
    auto f = std::bind_front(r54_read_cref, std::cref(x));
    return f; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_front_bound_ptr() {
    int x = 42;
    return std::bind_front(r54_add_ptr, &x); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_front_bound_ptr_var() {
    int x = 42;
    int* p = &x;
    auto f = std::bind_front(r54_add_ptr, p);
    return f; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_front_bound_sv() {
    std::string s = "hi";
    return std::bind_front(r54_use_sv, std::string_view(s)); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_front_member_local_ptr() {
    R54Obj obj{10};
    return std::bind_front(&R54Obj::method, &obj); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_front_mem_fn_local_ref() {
    R54Obj obj{10};
    auto f = std::bind_front(std::mem_fn(&R54Obj::method), std::ref(obj));
    return f; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_front_local_array_decay() {
    int arr[4] = {1, 2, 3, 4};
    return std::bind_front(r54_use_arr, arr); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_bound_std_ref_placeholder() {
    int x = 42;
    return std::bind(r54_add_ref, std::ref(x), std::placeholders::_1); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_front_nttp_local_ref() {
    int x = 42;
    return std::bind_front<r54_add_ref>(std::ref(x)); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_back_nttp_local_ptr() {
    int x = 42;
    auto f = std::bind_back<r54_add_ptr>(&x);
    return f; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_front_struct_with_local_ptr() {
    int x = 42;
    R54PtrHolder h{&x};
    return std::bind_front(r54_use_holder, h); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_not_fn_ref_local_callable() {
    int x = 42;
    auto pred = [x] { return x > 0; };
    return std::not_fn(std::ref(pred)); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> bad_r54_bind_front_into_std_function() {
    int x = 42;
    auto f = std::bind_front([&x] { return x; });
    return std::function<int()>(f); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_front_reassign_to_dangling() {
    auto f = std::bind_front(r54_add_ptr, &r54_g_val);
    int x = 42;
    f = std::bind_front(r54_add_ptr, &x);
    return f; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

int bad_r54_bind_front_expired_inner_scope_call() {
    auto f = std::bind_front(r54_add_ptr, &r54_g_val);
    {
        int x = 42;
        f = std::bind_front(r54_add_ptr, &x);
    }
    return f(); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_front_in_pair_second() {
    int x = 42;
    auto p = std::make_pair(1, std::bind_front(r54_add_ref, std::ref(x)));
    return p.second; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r54_bind_front_byval_param_ref(int x) {
    return std::bind_front(r54_add_ref, std::ref(x)); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// 0-FP controls for Finding A
auto ok_r54_bind_front_byval_lambda() {
    int x = 42;
    return std::bind_front([x] { return x; });
}

auto ok_r54_bind_front_byval_bound_arg() {
    int x = 42;
    return std::bind_front(r54_add_val, x);
}

auto ok_r54_bind_front_ref_param(int& p) {
    return std::bind_front(r54_add_ref, std::ref(p));
}

auto ok_r54_bind_front_ref_wrapper_of_param(int& p) {
    auto rw = std::ref(p);
    return std::bind_front(r54_add_ref, std::ref(rw));
}

auto ok_r54_bind_front_ptr_param(int* p) {
    return std::bind_front(r54_add_ptr, p);
}

auto ok_r54_bind_front_sv_param(std::string_view sv) {
    return std::bind_front(r54_use_sv, sv);
}

auto ok_r54_bind_front_static_and_global() {
    static int s = 10;
    auto f1 = std::bind_front(r54_add_ref, std::ref(s));
    auto f2 = std::bind_front(r54_add_ptr, &r54_g_val);
    return std::make_pair(f1, f2);
}

auto ok_r54_bind_mem_fn_and_nttp(R54Obj& obj) {
    auto f1 = std::mem_fn(&R54Obj::method);
    auto f2 = std::bind_front(f1, std::ref(obj));
    auto f3 = std::bind_front<r54_add_val>(1);
    auto f4 = std::not_fn<r54_pred_ref>();
    return std::make_tuple(f1, f2, f3, f4);
}

int ok_r54_local_only_non_escaping_bind_wrappers() {
    int x = 42;
    auto f1 = std::bind_front([&x] { return x; });
    auto f2 = std::bind_front(r54_add_ref, std::ref(x));
    auto f3 = std::bind_back([&x](int y) { return x + y; }, 1);
    auto f4 = std::not_fn([&x] { return x > 0; });
    return f1() + f2(1) + f3() + (f4() ? 1 : 0);
}

auto ok_r54_bind_front_reassigned_to_safe() {
    int x = 42;
    auto f = std::bind_front(r54_add_ptr, &x);
    f = std::bind_front(r54_add_ptr, &r54_g_val);
    return f;
}

// --- Round 54: Finding B (negative signed counts as no-op in *_n / shift algorithms) ---

int ok_r54_codex_fill_n_negative_count() {
    std::vector<std::vector<int>> v(1);
    auto it = v[0].begin();
    (void)std::fill_n(v.begin(), -1, std::vector<int>{});
    return *it;
}

int ok_r54_all_n_algos_negative_and_zero_counts() {
    constexpr int neg_n = -3;
    std::vector<std::vector<int>> v(2);
    auto it = v[0].begin();
    (void)std::fill_n(v.begin(), neg_n, std::vector<int>{});
    (void)std::fill_n(std::execution::seq, v.begin(), -2, std::vector<int>{});
    (void)std::ranges::fill_n(v.begin(), -1, std::vector<int>{});
    (void)std::generate_n(v.begin(), -1, [] { return std::vector<int>{}; });
    (void)std::ranges::generate_n(v.begin(), -5, [] { return std::vector<int>{}; });
    (void)std::uninitialized_fill_n(v.begin(), -1, std::vector<int>{});
    (void)std::ranges::uninitialized_fill_n(v.begin(), -1, std::vector<int>{});
    (void)std::destroy_n(v.begin(), -1);
    (void)std::ranges::destroy_n(v.begin(), -2);
    (void)std::uninitialized_default_construct_n(v.begin(), -1);
    (void)std::ranges::uninitialized_default_construct_n(v.begin(), -1);
    (void)std::uninitialized_value_construct_n(v.begin(), -1);
    (void)std::ranges::uninitialized_value_construct_n(v.begin(), -1);
    (void)std::shift_left(v.begin(), v.end(), -1);
    (void)std::shift_right(v.begin(), v.end(), -1);
    (void)std::ranges::shift_left(v, -1);
    (void)std::ranges::shift_right(v, -1);

    std::vector<std::vector<int>> src(2);
    (void)std::copy_n(src.begin(), -1, v.begin());
    (void)std::ranges::copy_n(src.begin(), -1, v.begin());
    (void)std::uninitialized_copy_n(src.begin(), -1, v.begin());
    (void)std::ranges::uninitialized_copy_n(src.begin(), -1, v.begin(), v.end());

    // Negative count on uninitialized_move_n must neither invalidate dst nor mark src moved-from.
    std::array<std::unique_ptr<int>, 2> msrc = {std::make_unique<int>(1),
                                                std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> mdst = {std::make_unique<int>(3),
                                                std::make_unique<int>(4)};
    (void)std::uninitialized_move_n(msrc.begin(), -1, mdst.begin());
    (void)std::ranges::uninitialized_move_n(msrc.begin(), -2, mdst.begin(), mdst.end());

    return *it + *msrc[0] + *msrc[1] + *mdst[0];
}

int bad_r54_positive_runtime_and_unsigned_counts(int runtime_n) {
    int acc = 0;

    // Positive count still invalidates.
    std::vector<std::vector<int>> v1(1);
    auto it1 = v1[0].begin();
    (void)std::fill_n(v1.begin(), 1, std::vector<int>{});
    acc += *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Unknown runtime signed count conservatively invalidates.
    std::vector<std::vector<int>> v2(1);
    auto it2 = v2[0].begin();
    (void)std::fill_n(v2.begin(), runtime_n, std::vector<int>{});
    acc += *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Explicit unsigned cast of -1 (SIZE_MAX) is NOT negative -> still invalidates!
    std::vector<std::vector<int>> v3(1);
    auto it3 = v3[0].begin();
    (void)std::fill_n(v3.begin(), static_cast<std::size_t>(-1), std::vector<int>{});
    acc += *it3; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Unsigned literal -1u (UINT_MAX) is NOT negative -> still invalidates!
    std::vector<std::vector<int>> v4(1);
    auto it4 = v4[0].begin();
    (void)std::fill_n(v4.begin(), -1u, std::vector<int>{});
    acc += *it4; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Explicit unsigned template parameter Size=size_t converts -1 to SIZE_MAX -> still invalidates!
    std::vector<std::vector<int>> v5(1);
    auto it5 = v5[0].begin();
    (void)std::fill_n<decltype(v5.begin()), std::size_t>(v5.begin(), -1, std::vector<int>{});
    acc += *it5; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Positive count on uninitialized_default_construct_n / uninitialized_value_construct_n invalidates.
    std::vector<std::vector<int>> v6(1);
    auto it6 = v6[0].begin();
    (void)std::uninitialized_default_construct_n(v6.begin(), 1);
    acc += *it6; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    std::vector<std::vector<int>> v7(1);
    auto it7 = v7[0].begin();
    (void)std::uninitialized_value_construct_n(v7.begin(), 1);
    acc += *it7; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Positive and runtime counts on uninitialized_move_n still mark src moved-from.
    std::array<std::unique_ptr<int>, 2> m1 = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> d1;
    (void)std::uninitialized_move_n(m1.begin(), 1, d1.begin());
    acc += *m1[0]; // expected-warning {{use of object after std::move}}

    std::array<std::unique_ptr<int>, 2> m2 = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> d2;
    (void)std::uninitialized_move_n(m2.begin(), runtime_n, d2.begin());
    acc += *m2[0]; // expected-warning {{use of object after std::move}}

    std::array<std::unique_ptr<int>, 2> m3 = {std::make_unique<int>(1), std::make_unique<int>(2)};
    std::array<std::unique_ptr<int>, 2> d3;
    (void)std::uninitialized_move_n(m3.begin(), static_cast<std::size_t>(-1), d3.begin());
    acc += *m3[0]; // expected-warning {{use of object after std::move}}

    return acc;
}

std::function<int()> bad_r54_fill_n_negative_does_not_clear_ref_lambda() {
    int x = 42;
    std::array<std::function<int()>, 1> cbs;
    cbs[0] = [&x] { return x; };
    (void)std::fill_n(cbs.begin(), -1, std::function<int()>([] { return 1; }));
    return cbs[0]; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int()> ok_r54_fill_n_negative_does_not_inject_ref_lambda() {
    int x = 42;
    std::array<std::function<int()>, 1> cbs;
    cbs[0] = [] { return 1; };
    (void)std::fill_n(cbs.begin(), -1, [&x] { return x; });
    return cbs[0];
}

// =============================================================================
// Round 55: Standard bind/callable wrapper smart-pointer ownership preservation
// =============================================================================

struct R55SharedHolder {
    std::shared_ptr<std::vector<int>> sp;
};

struct R55UniqueHolder {
    std::unique_ptr<std::vector<int>> up;
};

int ok_r55_codex_bind_front_shared_ptr_copy() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it = p->begin();
    auto keep = std::bind_front([](const auto& owner) { return owner->size(); }, p);
    p.reset();
    (void)keep;
    return *it;
}

int ok_r55_bind_back_and_bind_shared_ptr_copy() {
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = p1->begin();
    auto keep1 = std::bind_back([](int, const auto& owner) { return owner->size(); }, p1);
    p1.reset();

    auto p2 = std::make_shared<std::vector<int>>(1, 43);
    auto it2 = p2->begin();
    auto keep2 = std::bind([](const auto& owner) { return owner->size(); }, p2);
    p2.reset();

    auto p3 = std::make_shared<std::vector<int>>(1, 44);
    auto it3 = p3->begin();
    auto keep3 = std::bind([](int, const auto& owner) { return owner->size(); },
                           std::placeholders::_1, p3);
    p3.reset();

    (void)keep1;
    (void)keep2;
    (void)keep3;
    return *it1 + *it2 + *it3;
}

int ok_r55_bind_and_not_fn_lambda_by_value_capture() {
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = p1->begin();
    auto keep1 = std::bind_front([p1]() { return p1->size(); });
    p1.reset();

    auto p2 = std::make_shared<std::vector<int>>(1, 43);
    auto it2 = p2->begin();
    auto keep2 = std::not_fn([p2]() { return p2->empty(); });
    p2.reset();

    auto p3 = std::make_shared<std::vector<int>>(1, 44);
    auto it3 = p3->begin();
    auto lam = [p3]() { return p3->empty(); };
    auto keep3 = std::not_fn(std::move(lam));
    p3.reset();

    auto p4 = std::make_shared<std::vector<int>>(1, 45);
    auto it4 = p4->begin();
    auto keep4 = std::bind_back([p4](int) { return p4->size(); }, 1);
    p4.reset();

    (void)keep1;
    (void)keep2;
    (void)keep3;
    (void)keep4;
    return *it1 + *it2 + *it3 + *it4;
}

int ok_r55_bind_move_shared_and_unique_ptr() {
    auto p = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = p->begin();
    auto keep1 = std::bind_front([](const auto& owner) { return owner->size(); }, std::move(p));

    auto up = std::make_unique<std::vector<int>>(1, 43);
    auto it2 = up->begin();
    auto keep2 = std::bind_front([](const auto& owner) { return owner->size(); }, std::move(up));

    auto up2 = std::make_unique<std::vector<int>>(1, 44);
    auto it3 = up2->begin();
    auto keep3 = std::bind_back([](int, const auto& owner) { return owner->size(); },
                                std::move(up2));

    auto up3 = std::make_unique<std::vector<int>>(1, 45);
    auto it4 = up3->begin();
    auto keep4 = std::not_fn([u = std::move(up3)]() { return u->empty(); });

    (void)keep1;
    (void)keep2;
    (void)keep3;
    (void)keep4;
    return *it1 + *it2 + *it3 + *it4;
}

int ok_r55_nested_copy_move_std_function_and_pair() {
    auto fn = [](const auto& owner) { return owner->size(); };

    // Nested bind wrappers (copy and move).
    auto p1 = std::make_shared<std::vector<int>>(1, 1);
    auto it1 = p1->begin();
    auto nested1 = std::bind_front(std::bind_front(fn, p1));
    p1.reset();

    auto p2 = std::make_shared<std::vector<int>>(1, 2);
    auto it2 = p2->begin();
    auto nested2 = std::bind_front(std::bind_front(fn, std::move(p2)));

    // Copy and move of bind wrapper variable.
    auto p3 = std::make_shared<std::vector<int>>(1, 3);
    auto it3 = p3->begin();
    auto keep3 = std::bind_front(fn, p3);
    auto keep3_copy = keep3;
    p3.reset();
    {
        auto inner_copy = keep3_copy;
        (void)inner_copy;
    }

    auto p4 = std::make_shared<std::vector<int>>(1, 4);
    auto it4 = p4->begin();
    auto keep4_outer = std::bind_front(fn, p4);
    {
        auto keep4_src = std::bind_front(fn, p4);
        keep4_outer = std::move(keep4_src);
        p4.reset();
    }

    // Stored in std::function (direct init and assignment) and std::move_only_function.
    auto p5 = std::make_shared<std::vector<int>>(1, 5);
    auto it5 = p5->begin();
    std::function<int()> f5 = std::bind_front(fn, p5);
    p5.reset();

    auto p6 = std::make_shared<std::vector<int>>(1, 6);
    auto it6 = p6->begin();
    std::function<int()> f6;
    f6 = std::bind_front(fn, std::move(p6));

    auto up7 = std::make_unique<std::vector<int>>(1, 7);
    auto it7 = up7->begin();
    std::move_only_function<int()> f7 = std::bind_front(fn, std::move(up7));

    // Stored in make_pair, structured binding, and aggregate holder.
    auto p8 = std::make_shared<std::vector<int>>(1, 8);
    auto it8 = p8->begin();
    auto pr8 = std::make_pair(std::bind_front(fn, p8), 1);
    p8.reset();

    auto p9 = std::make_shared<std::vector<int>>(1, 9);
    auto it9 = p9->begin();
    auto [b9, tag9] = std::make_pair(std::bind_front(fn, std::move(p9)), 1);
    (void)tag9;

    auto p10 = std::make_shared<std::vector<int>>(1, 10);
    auto it10 = p10->begin();
    R55SharedHolder h10{p10};
    auto keep10 = std::bind_front([](const R55SharedHolder& h) { return h.sp->size(); },
                                  std::move(h10));
    p10.reset();

    auto p11 = std::make_shared<std::vector<int>>(1, 11);
    auto it11 = p11->begin();
    auto keep11 = std::bind_front(fn, p11);
    auto p12 = std::make_shared<std::vector<int>>(1, 12);
    auto it12 = p12->begin();
    keep11 = std::bind_front(fn, p12);
    p12.reset();
    (void)it11;

    (void)nested1;
    (void)nested2;
    (void)keep3;
    (void)keep3_copy;
    (void)keep4_outer;
    (void)f5;
    (void)f6;
    (void)f7;
    (void)pr8;
    (void)b9;
    (void)keep10;
    (void)keep11;
    return *it1 + *it2 + *it3 + *it4 + *it5 + *it6 + *it7 + *it8 + *it9 + *it10 + *it12;
}

int bad_r55_bind_non_owning_ref_cref_ptr_ref_capture_and_weak_ptr() {
    int acc = 0;

    // std::ref(p) does NOT own p.
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = p1->begin();
    auto keep1 = std::bind_front([](const auto& owner) { return owner->size(); }, std::ref(p1));
    p1.reset();
    (void)keep1;
    acc += *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // std::cref(p) does NOT own p.
    auto p2 = std::make_shared<std::vector<int>>(1, 42);
    auto it2 = p2->begin();
    auto keep2 = std::bind_front([](const auto& owner) { return owner->size(); }, std::cref(p2));
    p2.reset();
    (void)keep2;
    acc += *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Raw pointer &p does NOT own p.
    auto p3 = std::make_shared<std::vector<int>>(1, 42);
    auto it3 = p3->begin();
    auto keep3 = std::bind_front([](const auto* owner) { return (*owner)->size(); }, &p3);
    p3.reset();
    (void)keep3;
    acc += *it3; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Lambda capturing [&p] by reference does NOT own p.
    auto p4 = std::make_shared<std::vector<int>>(1, 42);
    auto it4 = p4->begin();
    auto keep4 = std::bind_front([&p4]() { return p4->size(); });
    p4.reset();
    (void)keep4;
    acc += *it4; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // not_fn wrapping [&p] does NOT own p.
    auto p5 = std::make_shared<std::vector<int>>(1, 42);
    auto it5 = p5->begin();
    auto keep5 = std::not_fn([&p5]() { return p5->empty(); });
    p5.reset();
    (void)keep5;
    acc += *it5; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // std::weak_ptr bound by value does NOT keep object alive.
    auto p6 = std::make_shared<std::vector<int>>(1, 42);
    auto it6 = p6->begin();
    std::weak_ptr<std::vector<int>> wp6 = p6;
    auto keep6 = std::bind_front([](const auto&) { return 0; }, wp6);
    p6.reset();
    (void)keep6;
    acc += *it6; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    return acc;
}

int bad_r55_bind_scope_exit_reassignment_discard_and_move() {
    int acc = 0;
    auto fn = [](const auto& owner) { return owner->size(); };

    // Scope exit of keep (shared_ptr).
    auto p1 = std::make_shared<std::vector<int>>(1, 42);
    auto it1 = p1->begin();
    {
        auto keep1 = std::bind_front(fn, p1);
        p1.reset();
        (void)keep1;
    }
    acc += *it1; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Scope exit of keep (unique_ptr).
    auto up2 = std::make_unique<std::vector<int>>(1, 42);
    auto it2 = up2->begin();
    {
        auto keep2 = std::bind_front(fn, std::move(up2));
        (void)keep2;
    }
    acc += *it2; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Reassignment of keep drops old owner.
    auto p3 = std::make_shared<std::vector<int>>(1, 42);
    auto other3 = std::make_shared<std::vector<int>>(1, 99);
    auto it3 = p3->begin();
    auto keep3 = std::bind_front(fn, p3);
    p3.reset();
    keep3 = std::bind_front(fn, other3);
    (void)keep3;
    acc += *it3; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Reset of std::function drops old owner.
    auto p4 = std::make_shared<std::vector<int>>(1, 42);
    auto it4 = p4->begin();
    std::function<int()> f4 = std::bind_front(fn, p4);
    p4.reset();
    f4 = nullptr;
    acc += *it4; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Reset of std::move_only_function drops unique_ptr owner.
    auto up5 = std::make_unique<std::vector<int>>(1, 42);
    auto it5 = up5->begin();
    std::move_only_function<int()> f5 = std::bind_front(fn, std::move(up5));
    f5 = nullptr;
    acc += *it5; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Discarded temporary bind wrapper (lvalue p + p.reset()).
    auto p6 = std::make_shared<std::vector<int>>(1, 42);
    auto it6 = p6->begin();
    (void)std::bind_front(fn, p6);
    p6.reset();
    acc += *it6; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Discarded temporary bind wrapper (std::move(p) without p.reset()).
    auto p7 = std::make_shared<std::vector<int>>(1, 42);
    auto it7 = p7->begin();
    (void)std::bind_front(fn, std::move(p7));
    acc += *it7; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Discarded temporary bind wrapper (std::move(up)).
    auto up8 = std::make_unique<std::vector<int>>(1, 42);
    auto it8 = up8->begin();
    (void)std::bind_front(fn, std::move(up8));
    acc += *it8; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // keep moved into inner keep2 which dies while moved-from keep survives.
    auto p9 = std::make_shared<std::vector<int>>(1, 42);
    auto it9 = p9->begin();
    auto keep9 = std::bind_front(fn, p9);
    {
        auto keep9_inner = std::move(keep9);
        p9.reset();
        (void)keep9_inner;
    }
    acc += *it9; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Moving keep into nested bind wrapper inside inner scope.
    auto p10 = std::make_shared<std::vector<int>>(1, 42);
    auto it10 = p10->begin();
    auto keep10 = std::bind_front(fn, p10);
    {
        auto keep10_nested = std::bind_front(std::move(keep10));
        p10.reset();
        (void)keep10_nested;
    }
    acc += *it10; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Calling std::function wrapping bind_front that may reset its bound shared_ptr.
    auto p11 = std::make_shared<std::vector<int>>(1, 42);
    auto it11 = p11->begin();
    std::function<int()> f11 = std::bind_front([](auto& owner) { owner.reset(); return 0; }, p11);
    p11.reset();
    (void)f11();
    acc += *it11; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}

    // Use-after-move on p after binding via std::move(p).
    auto p12 = std::make_shared<std::vector<int>>(1, 42);
    auto keep12 = std::bind_front(fn, std::move(p12));
    (void)keep12;
    acc += static_cast<int>(p12->size()); // expected-warning {{use of object after std::move}}

    return acc;
}

// Round 56: built-in array arguments decay to raw pointers in forwarding wrappers
// (`std::bind_front`, `std::bind`, `std::bind_back`, `std::make_pair`, `std::make_tuple`,
// `std::any`), whereas `std::array`, by-value struct copies, and by-value lambda array captures
// still copy and retain ownership.
struct R56ArrayBox {
    std::shared_ptr<std::vector<int>> owners[1];
};

int ok_r56_std_array_and_non_decayed_bind_wrappers() {
    int acc = 0;

    // 1. std::array is a class type copied by value into bind_front/bind/bind_back/pair/tuple/any.
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto keep = std::bind_front([](const auto&) {}, owners);
        owners[0].reset();
        (void)keep;
        acc += *it;
    }
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto keep = std::bind([](const auto&) {}, owners);
        owners[0].reset();
        (void)keep;
        acc += *it;
    }
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto keep = std::bind_back([](const auto&) {}, owners);
        owners[0].reset();
        (void)keep;
        acc += *it;
    }
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto pr = std::make_pair(owners, 1);
        owners[0].reset();
        (void)pr;
        acc += *it;
    }
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto tup = std::make_tuple(owners);
        owners[0].reset();
        (void)tup;
        acc += *it;
    }
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        std::any a = owners;
        owners[0].reset();
        (void)a;
        acc += *it;
    }

    // 2. Struct containing built-in array copied by value into bind_front retains ownership.
    {
        R56ArrayBox box{{std::make_shared<std::vector<int>>(1, 42)}};
        auto it = box.owners[0]->begin();
        auto keep = std::bind_front([](const auto&) {}, box);
        box.owners[0].reset();
        (void)keep;
        acc += *it;
    }

    // 3. Lambda capturing built-in array by value (ArrayInitLoopExpr) retains ownership.
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto keep = std::bind_front([owners]() { return owners[0]->size(); });
        owners[0].reset();
        (void)keep;
        acc += *it;
    }

    // 4. Passing std::move(owners) on a built-in array decays to a pointer and does NOT move or
    //    invalidate owners[0], even when the wrapper is kept or discarded.
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto keep = std::bind_front([](auto*) {}, std::move(owners));
        (void)keep;
        acc += *it;
    }
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        (void)std::bind_front([](auto*) {}, std::move(owners));
        acc += *it;
    }
    {
        std::unique_ptr<std::vector<int>> uowners[1] = {
            std::make_unique<std::vector<int>>(1, 42)};
        auto it = uowners[0]->begin();
        auto keep = std::bind_front([](auto*) {}, std::move(uowners));
        (void)keep;
        acc += *it;
    }

    // 5. Multidimensional array scalar element owners[0][0] is copied by value.
    {
        std::shared_ptr<std::vector<int>> owners[1][1] = {
            {std::make_shared<std::vector<int>>(1, 42)}};
        auto it = owners[0][0]->begin();
        auto keep = std::bind_front([](const auto&) {}, owners[0][0]);
        owners[0][0].reset();
        (void)keep;
        acc += *it;
    }

    return acc;
}

int bad_r56_decayed_array_bound_arguments() {
    int acc = 0;

    // 1. Exact Codex reproducer: built-in array passed to std::bind_front decays to pointer.
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto keep = std::bind_front([](auto*) {}, owners);
        owners[0].reset();
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 2. std::bind with built-in array.
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto keep = std::bind([](auto*) {}, owners);
        owners[0].reset();
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 3. std::bind_back with built-in array.
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto keep = std::bind_back([](auto*) {}, owners);
        owners[0].reset();
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 4. std::make_pair and std::make_tuple with built-in array.
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto pr = std::make_pair(owners, 1);
        owners[0].reset();
        (void)pr;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto tup = std::make_tuple(owners);
        owners[0].reset();
        (void)tup;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 5. std::move(owners) on built-in array still decays to pointer.
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto keep = std::bind_front([](auto*) {}, std::move(owners));
        owners[0].reset();
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto pr = std::make_pair(std::move(owners), 1);
        owners[0].reset();
        (void)pr;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto tup = std::make_tuple(std::move(owners));
        owners[0].reset();
        (void)tup;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 6. Nested bind_front and temporary bind_front into std::function / std::make_pair.
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto keep = std::bind_front(std::bind_front([](auto*) {}, owners));
        owners[0].reset();
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        std::function<int()> f = std::bind_front([](auto*) { return 0; }, owners); // expected-warning {{escaping lambda captures local variable or this by reference}}
        owners[0].reset();
        (void)f;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto pr = std::make_pair(std::bind_front([](auto*) {}, owners), 1);
        owners[0].reset();
        (void)pr;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        auto keep = std::bind_front([](const auto&) {}, std::make_pair(owners, 1));
        owners[0].reset();
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 7. unique_ptr built-in array with bind_front (both lvalue and std::move).
    {
        std::unique_ptr<std::vector<int>> uowners[1] = {
            std::make_unique<std::vector<int>>(1, 42)};
        auto it = uowners[0]->begin();
        auto keep = std::bind_front([](auto*) {}, uowners);
        uowners[0].reset();
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        std::unique_ptr<std::vector<int>> uowners[1] = {
            std::make_unique<std::vector<int>>(1, 42)};
        auto it = uowners[0]->begin();
        auto keep = std::bind_front([](auto*) {}, std::move(uowners));
        uowners[0].reset();
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 8. std::any constructor and assignment decay built-in array to raw pointer.
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        std::any a = owners;
        owners[0].reset();
        (void)a;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        std::shared_ptr<std::vector<int>> owners[1] = {
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        std::any a;
        a = owners;
        owners[0].reset();
        (void)a;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 9. Multidimensional built-in array and member built-in array decay to pointers.
    {
        std::shared_ptr<std::vector<int>> owners[1][1] = {
            {std::make_shared<std::vector<int>>(1, 42)}};
        auto it = owners[0][0]->begin();
        auto keep = std::bind_front([](auto*) {}, owners);
        owners[0][0].reset();
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        std::shared_ptr<std::vector<int>> owners[1][1] = {
            {std::make_shared<std::vector<int>>(1, 42)}};
        auto it = owners[0][0]->begin();
        auto keep = std::bind_front([](auto*) {}, owners[0]);
        owners[0][0].reset();
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        R56ArrayBox box{{std::make_shared<std::vector<int>>(1, 42)}};
        auto it = box.owners[0]->begin();
        auto keep = std::bind_front([](auto*) {}, box.owners);
        box.owners[0].reset();
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    return acc;
}

// --- Round 57: Preserve capture state & smart-pointer ownership in std::for_each / ranges::for_each / ranges::for_each_n ---

int r57_g_val = 7;

int r57_add_ref(int& a, int b) { return a + b; }
int r57_add_val(int a, int b) { return a + b; }

template <typename F>
struct R57FnWrap {
    F f;
    int operator()(int i) const { return f(i); }
};

struct [[clang::annotate("safecpp.allow_view_field")]] R57PtrFn {
    int* p;
    int operator()(int) const { return *p; }
};

struct [[clang::annotate("safecpp.allow_view_field")]] R57RefFn {
    int& r;
    int operator()(int) const { return r; }
};

template <typename F1, typename F2>
struct R57TwoCallbacks {
    F1 bad_cb;
    F2 good_cb;
    int operator()(int i) const { return bad_cb(i) + good_cb(i); }
};

struct R57CtorForEachHolder {
    std::function<int(int)> cb;
    template <typename F>
    R57CtorForEachHolder(std::vector<int>& v, F f) : cb(std::for_each(v.begin(), v.end(), f)) {}
};

struct R57MemberThis {
    int val = 5;
    auto bad_for_each_this() {
        std::vector<int> v{1};
        return std::for_each(v.begin(), v.end(), [this](int) { return val; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
    auto bad_ranges_for_each_this() {
        std::vector<int> v{1};
        return std::ranges::for_each(v, [this](int) { return val; }).fun; // expected-warning {{escaping lambda captures local variable or this by reference}}
    }
};

// Exact Codex reproducer: direct return of std::for_each with ref-capturing lambda.
auto bad_r57_codex_for_each_direct() {
    int x = 42;
    std::vector<int> v{1};
    return std::for_each(v.begin(), v.end(), [&x](int) { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// Local-assigned std::for_each result returned.
auto bad_r57_for_each_local_var() {
    int x = 42;
    std::vector<int> v{1};
    auto fn = std::for_each(v.begin(), v.end(), [&x](int) { return x; });
    return fn; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// Pre-existing local lambda variable passed into std::for_each.
auto bad_r57_for_each_existing_lambda_var() {
    int x = 42;
    std::vector<int> v{1};
    auto orig = [&x](int) { return x; };
    return std::for_each(v.begin(), v.end(), orig); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// Nested std::for_each returning ref-capturing lambda.
auto bad_r57_nested_for_each() {
    int x = 42;
    std::vector<int> v{1};
    return std::for_each(v.begin(), v.end(), std::for_each(v.begin(), v.end(), [&x](int) { return x; })); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// std::for_each with std::bind_front / std::bind capturing local reference.
auto bad_r57_for_each_bind_front() {
    int x = 42;
    std::vector<int> v{1};
    return std::for_each(v.begin(), v.end(), std::bind_front(r57_add_ref, std::ref(x))); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r57_for_each_bind_local() {
    int x = 42;
    std::vector<int> v{1};
    auto fn = std::for_each(v.begin(), v.end(), std::bind(r57_add_ref, std::ref(x), std::placeholders::_1));
    return fn; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// std::for_each with std::function, pair/tuple, and struct holding lambda/pointer/reference.
std::function<int(int)> bad_r57_for_each_std_function() {
    int x = 42;
    std::vector<int> v{1};
    std::function<int(int)> out;
    out = std::for_each(v.begin(), v.end(), [&x](int) { return x; });
    return out; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r57_for_each_in_pair() {
    int x = 42;
    std::vector<int> v{1};
    auto pr = std::make_pair(1, std::for_each(v.begin(), v.end(), [&x](int) { return x; }));
    return pr.second; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r57_for_each_wrapped_struct_lambda() {
    int x = 42;
    std::vector<int> v{1};
    auto w = std::for_each(v.begin(), v.end(), R57FnWrap{[&x](int) { return x; }});
    return w; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r57_for_each_ptr_and_ref_struct_in_lambda() {
    int x = 42;
    std::vector<int> v{1};
    auto pfn = std::for_each(v.begin(), v.end(), R57PtrFn{&x});
    auto rfn = std::for_each(v.begin(), v.end(), R57RefFn{x});
    auto c1 = [pfn](int i) { return pfn(i); };
    auto c2 = [rfn](int i) { return rfn(i); };
    return std::make_pair(c1, c2); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::function<int(int)> bad_r57_for_each_ctor_member() {
    int x = 42;
    std::vector<int> v{1};
    R57CtorForEachHolder h(v, [&x](int) { return x; });
    return h.cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// Expired inner-scope call via std::for_each and std::ranges::for_each.
int bad_r57_for_each_expired_scope_call() {
    std::vector<int> v{1};
    std::function<int(int)> cb;
    {
        int x = 42;
        cb = std::for_each(v.begin(), v.end(), [&x](int) { return x; });
    }
    return cb(1); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

int bad_r57_ranges_for_each_sb_expired_scope_call() {
    std::vector<int> v{1};
    std::function<int(int)> cb;
    {
        int x = 42;
        auto [it, fn] = std::ranges::for_each(v, [&x](int) { return x; });
        (void)it;
        cb = fn;
    }
    return cb(1); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// std::for_each with by-value parameter captured by reference still warns.
auto bad_r57_for_each_byval_param(int x) {
    std::vector<int> v{1};
    return std::for_each(v.begin(), v.end(), [&x](int) { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// std::ranges::for_each and std::ranges::for_each_n escaping paths.
auto bad_r57_ranges_for_each_direct(std::vector<int>& v) {
    int x = 42;
    return std::ranges::for_each(v, [&x](int) { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r57_ranges_for_each_dot_fun(std::vector<int>& v) {
    int x = 42;
    return std::ranges::for_each(v, [&x](int) { return x; }).fun; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r57_ranges_for_each_local_dot_fun(std::vector<int>& v) {
    int x = 42;
    auto r = std::ranges::for_each(v, [&x](int) { return x; });
    return r.fun; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r57_ranges_for_each_structured_binding(std::vector<int>& v) {
    int x = 42;
    auto [it, fn] = std::ranges::for_each(v, [&x](int) { return x; });
    (void)it;
    return fn; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r57_ranges_for_each_iter_pair(std::vector<int>& v) {
    int x = 42;
    return std::ranges::for_each(v.begin(), v.end(), [&x](int) { return x; }).fun; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r57_ranges_for_each_with_proj(std::vector<int>& v) {
    int x = 42;
    return std::ranges::for_each(v, [&x](int) { return x; }, [](int i) { return i; }).fun; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r57_ranges_for_each_n_direct(std::vector<int>& v) {
    int x = 42;
    return std::ranges::for_each_n(v.begin(), 1, [&x](int) { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

auto bad_r57_ranges_for_each_n_sb(std::vector<int>& v) {
    int x = 42;
    auto [it, fn] = std::ranges::for_each_n(v.begin(), 1, [&x](int) { return x; });
    (void)it;
    return fn; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

std::ranges::in_fun_result<std::vector<int>::iterator, std::function<int(int)>>
bad_r57_ranges_for_each_converted_result(std::vector<int>& v) {
    int x = 42;
    return std::ranges::for_each(v, [&x](int) { return x; }); // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// 0-FP controls for capture propagation.
auto ok_r57_for_each_by_value_capture() {
    int x = 42;
    std::vector<int> v{1};
    auto fn = std::for_each(v.begin(), v.end(), [x](int) { return x; });
    return fn;
}

auto ok_r57_for_each_ref_param_and_static_global(std::vector<int>& v, int& param) {
    static int s_val = 9;
    auto f1 = std::for_each(v.begin(), v.end(), [&param](int) { return param; });
    auto f2 = std::for_each(v.begin(), v.end(), [&](int) { return s_val + r57_g_val; });
    auto f3 = std::for_each(v.begin(), v.end(), [&r = param](int) { return r; });
    return std::make_tuple(f1, f2, f3);
}

int ok_r57_for_each_discarded_and_local_non_escaping() {
    int x = 1;
    std::vector<int> v{1, 2};
    std::for_each(v.begin(), v.end(), [&x](int i) { x += i; });
    std::for_each(std::execution::seq, v.begin(), v.end(), [&x](int i) { x += i; });
    auto fn = std::for_each(v.begin(), v.end(), [&x](int i) { x += i; return x; });
    auto [it, rfn] = std::ranges::for_each(v, [&x](int i) { x += i; return x; });
    (void)it;
    return fn(1) + rfn(2);
}

auto ok_r57_for_each_n_returns_iterator(std::vector<int>& param_v) {
    int x = 1;
    return std::for_each_n(param_v.begin(), 1, [&x](int i) { x += i; });
}

auto ok_r57_ranges_for_each_return_only_iterator(std::vector<int>& param_v) {
    int x = 1;
    auto [it1, fn1] = std::ranges::for_each(param_v, [](int) {});
    (void)fn1;
    auto [it2, fn2] = std::ranges::for_each(param_v, [&x](int i) { x += i; });
    (void)fn2;
    auto r = std::ranges::for_each(param_v, [&x](int i) { x += i; });
    auto it3 = std::ranges::for_each(param_v, [&x](int i) { x += i; }).in;
    return std::make_tuple(it1, it2, r.in, it3);
}

auto ok_r57_ranges_for_each_ref_capturing_projection_only(std::vector<int>& param_v) {
    int x = 1;
    return std::ranges::for_each(param_v, [](int) {}, [&x](int i) { return i + x; });
}

auto ok_r57_for_each_struct_clean_field(std::vector<int>& v) {
    int x = 42;
    auto r = std::for_each(v.begin(), v.end(),
                           R57TwoCallbacks{[&x](int) { return x; }, [](int i) { return i; }});
    return r.good_cb;
}

auto bad_r57_for_each_struct_bad_field(std::vector<int>& v) {
    int x = 42;
    auto r = std::for_each(v.begin(), v.end(),
                           R57TwoCallbacks{[&x](int) { return x; }, [](int i) { return i; }});
    return r.bad_cb; // expected-warning {{escaping lambda captures local variable or this by reference}}
}

// Smart-pointer ownership retention through std::for_each / ranges::for_each / ranges::for_each_n.
int ok_r57_for_each_smart_ptr_ownership() {
    std::vector<int> v{1};
    int acc = 0;

    // 1. std::for_each retaining shared_ptr by value.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(v.begin(), v.end(), [p](int) {});
        p.reset();
        (void)keep;
        acc += *it;
    }

    // 2. std::for_each retaining moved unique_ptr.
    {
        auto p = std::make_unique<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(v.begin(), v.end(), [u = std::move(p)](int) {});
        (void)keep;
        acc += *it;
    }

    // 3. std::for_each retaining moved local callable holding unique_ptr.
    {
        auto p = std::make_unique<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto fn = [u = std::move(p)](int) {};
        auto keep = std::for_each(v.begin(), v.end(), std::move(fn));
        (void)keep;
        acc += *it;
    }

    // 4. std::ranges::for_each result object, structured binding, and .fun member.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto r = std::ranges::for_each(v, [p](int) {});
        p.reset();
        (void)r;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto [vit, keep] = std::ranges::for_each(v, [p](int) {});
        (void)vit;
        p.reset();
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::ranges::for_each(v, [p](int) {}).fun;
        p.reset();
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_unique<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::ranges::for_each(v, [u = std::move(p)](int) {}).fun;
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto [vit, keep] = std::ranges::for_each_n(v.begin(), 1, [p](int) {});
        (void)vit;
        p.reset();
        (void)keep;
        acc += *it;
    }

    return acc;
}

int bad_r57_for_each_smart_ptr_dangling() {
    std::vector<int> v{1};
    int acc = 0;

    // 1. Discarded std::for_each destroys moved unique_ptr.
    {
        auto p = std::make_unique<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::for_each(v.begin(), v.end(), [u = std::move(p)](int) {});
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 2. Discarded std::ranges::for_each destroys moved unique_ptr.
    {
        auto p = std::make_unique<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::ranges::for_each(v, [u = std::move(p)](int) {});
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 3. Keeping only `.in` discards `.fun` and destroys moved unique_ptr.
    {
        auto p = std::make_unique<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto vit = std::ranges::for_each(v, [u = std::move(p)](int) {}).in;
        (void)vit;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 4. Mutable lambda invoked by std::for_each may reset its captured shared_ptr.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(v.begin(), v.end(), [p](int) mutable { p.reset(); });
        p.reset();
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 5. Mutable lambda invoked by std::ranges::for_each structured binding may reset shared_ptr.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto [vit, keep] = std::ranges::for_each(v, [p](int) mutable { p.reset(); });
        (void)vit;
        p.reset();
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 6. Scope exit of keep destroys last shared_ptr owner.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        {
            auto keep = std::for_each(v.begin(), v.end(), [p](int) {});
            p.reset();
            (void)keep;
        }
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 7. Moved local callable discarded by std::for_each destroys unique_ptr.
    {
        auto p = std::make_unique<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto fn = [u = std::move(p)](int) {};
        (void)std::for_each(v.begin(), v.end(), std::move(fn));
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    return acc;
}

// --- Round 58: Invalidate pointees potentially destroyed by for_each / algorithm callbacks ---

struct R58Resetter {
    std::shared_ptr<std::vector<int>> q;
    void operator()(int) { q.reset(); }
};

struct R58UniqueResetter {
    std::unique_ptr<std::vector<int>> q;
    void operator()(int) { q.reset(); }
};

struct R58ConstReader {
    std::shared_ptr<std::vector<int>> q;
    void operator()(int) const { (void)q->size(); }
};

int ok_r58_for_each_mutable_callback_safe() {
    std::vector<int> input{1};
    std::vector<int> empty;
    std::vector<int> out(1);
    int acc = 0;

    // 1. Copied shared_ptr into mutable lambda: original p stays live -> 0 FP.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(input.begin(), input.end(), [q = p](int) mutable { q.reset(); });
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto [vit, keep] = std::ranges::for_each(input, [q = p](int) mutable { q.reset(); });
        (void)vit;
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto [vit, keep] =
            std::ranges::for_each_n(input.begin(), 1, [q = p](int) mutable { q.reset(); });
        (void)vit;
        (void)keep;
        acc += *it;
    }

    // 2. Moved shared_ptr/unique_ptr into NON-mutating lambda / const functor -> 0 FP.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep =
            std::for_each(input.begin(), input.end(), [q = std::move(p)](int) { (void)q->size(); });
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(input.begin(), input.end(), R58ConstReader{std::move(p)});
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::function<void(int)> fn = [q = std::move(p)](int) { (void)q->size(); };
        auto keep = std::for_each(input.begin(), input.end(), std::move(fn));
        (void)keep;
        acc += *it;
    }

    // 3. Provably empty ranges never invoke mutable callback -> keep still owns vector (0 FP).
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(empty.begin(), empty.end(),
                                  [q = std::move(p)](int) mutable { q.reset(); });
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(input.begin(), input.begin(),
                                  [q = std::move(p)](int) mutable { q.reset(); });
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(empty.begin(), empty.end(), [q = p](int) mutable { q.reset(); });
        p.reset();
        (void)keep;
        acc += *it;
    }
    {
        auto up = std::make_unique<std::vector<int>>(1, 42);
        auto it = up->begin();
        auto keep = std::for_each(empty.begin(), empty.end(),
                                  [q = std::move(up)](int) mutable { q.reset(); });
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto [vit, keep] =
            std::ranges::for_each(empty, [q = std::move(p)](int) mutable { q.reset(); });
        (void)vit;
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep =
            std::ranges::for_each(empty, [q = std::move(p)](int) mutable { q.reset(); }).fun;
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto [vit, keep] = std::ranges::for_each_n(input.begin(), 0,
                                                   [q = std::move(p)](int) mutable { q.reset(); });
        (void)vit;
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto [vit, keep] = std::ranges::for_each_n(input.begin(), -1,
                                                   [q = std::move(p)](int) mutable { q.reset(); });
        (void)vit;
        (void)keep;
        acc += *it;
    }

    // 4. Named mutable lambda passed by copy (lvalue): original fn still owns vector -> 0 FP.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto fn = [q = std::move(p)](int) mutable { q.reset(); };
        auto keep = std::for_each(input.begin(), input.end(), fn);
        (void)keep;
        acc += *it;
    }

    // 5. std::ref(fn) on provably empty range or non-mutating const lambda -> 0 FP.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto fn = [q = std::move(p)](int) mutable { q.reset(); };
        auto keep = std::for_each(empty.begin(), empty.end(), std::ref(fn));
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto fn = [q = std::move(p)](int) mutable { q.reset(); };
        auto keep = std::ranges::for_each(empty, std::ref(fn));
        (void)keep;
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto fn = [q = std::move(p)](int) { (void)q->size(); };
        auto keep = std::ranges::for_each(input, std::ref(fn));
        (void)keep;
        acc += *it;
    }

    // 6. By-reference capture [&p] that only reads *p, or on empty range, or with another owner.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::for_each(input.begin(), input.end(), [&p](int) { (void)p->size(); });
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::ranges::for_each(input, [&p](int) { (void)p->size(); });
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::for_each(empty.begin(), empty.end(), [&p](int) { p.reset(); });
        acc += *it;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto p2 = p;
        auto it = p->begin();
        (void)std::for_each(input.begin(), input.end(), [&p](int) { p.reset(); });
        (void)p2;
        acc += *it;
    }

    // 7. Other algorithms with copied shared_ptr while p stays alive -> 0 FP.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::count_if(input.begin(), input.end(),
                            [q = p](int) mutable { q.reset(); return true; });
        (void)std::copy_if(input.begin(), input.end(), out.begin(),
                           [q = p](int) mutable { q.reset(); return true; });
        (void)std::transform(input.begin(), input.end(), out.begin(),
                             [q = p](int x) mutable { q.reset(); return x; });
        acc += *it;
    }

    return acc;
}

int bad_r58_for_each_mutable_callback_invalidation() {
    std::vector<int> input{1};
    std::vector<int> empty;
    std::vector<int> out(1);
    int acc = 0;

    // 1. Exact Codex reproducer: std::for_each mutable lambda moving last shared_ptr owner.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(input.begin(), input.end(),
                                  [q = std::move(p)](int) mutable { q.reset(); });
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 2. std::ranges::for_each result object, structured binding, .fun, iterator pair, for_each_n.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto r = std::ranges::for_each(input, [q = std::move(p)](int) mutable { q.reset(); });
        (void)r;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto [vit, keep] =
            std::ranges::for_each(input, [q = std::move(p)](int) mutable { q.reset(); });
        (void)vit;
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep =
            std::ranges::for_each(input, [q = std::move(p)](int) mutable { q.reset(); }).fun;
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::ranges::for_each(input.begin(), input.end(),
                                          [q = std::move(p)](int) mutable { q.reset(); })
                        .fun;
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto [vit, keep] = std::ranges::for_each_n(input.begin(), 1,
                                                   [q = std::move(p)](int) mutable { q.reset(); });
        (void)vit;
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 3. Moved local named mutable lambda.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto fn = [q = std::move(p)](int) mutable { q.reset(); };
        auto keep = std::for_each(input.begin(), input.end(), std::move(fn));
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 4. Mutable functor struct (temporary and moved local) across for_each and ranges::for_each.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(input.begin(), input.end(), R58Resetter{std::move(p)});
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto [vit, keep] = std::ranges::for_each(input, R58Resetter{std::move(p)});
        (void)vit;
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        R58Resetter r{std::move(p)};
        auto keep = std::for_each(input.begin(), input.end(), std::move(r));
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 5. std::unique_ptr moved into mutable lambda / functor.
    {
        auto up = std::make_unique<std::vector<int>>(1, 42);
        auto it = up->begin();
        auto keep = std::for_each(input.begin(), input.end(),
                                  [q = std::move(up)](int) mutable { q.reset(); });
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto up = std::make_unique<std::vector<int>>(1, 42);
        auto it = up->begin();
        auto [vit, keep] =
            std::ranges::for_each(input, [q = std::move(up)](int) mutable { q.reset(); });
        (void)vit;
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto up = std::make_unique<std::vector<int>>(1, 42);
        auto it = up->begin();
        auto keep = std::for_each(input.begin(), input.end(), R58UniqueResetter{std::move(up)});
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 6. Copied shared_ptr survives for_each, then p.reset() invalidates because keep was downgraded.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(input.begin(), input.end(), [q = p](int) mutable { q.reset(); });
        acc += *it;
        p.reset();
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 7. Copied local mutable functor survives while fn is alive, then fn scope exit invalidates.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        R58Resetter keep{};
        {
            R58Resetter fn{std::move(p)};
            keep = std::for_each(input.begin(), input.end(), fn);
            acc += *it;
        }
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 8. Empty range keeps ownership until keep(1) is explicitly called; discarded empty destroys.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto keep = std::for_each(empty.begin(), empty.end(),
                                  [q = std::move(p)](int) mutable { q.reset(); });
        acc += *it;
        keep(1);
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::for_each(empty.begin(), empty.end(),
                            [q = std::move(p)](int) mutable { q.reset(); });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 9. Execution-policy std::for_each and non-ranges std::for_each_n destroy moved owner.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::for_each(std::execution::seq, input.begin(), input.end(),
                      [q = std::move(p)](int) mutable { q.reset(); });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::for_each_n(input.begin(), 1, [q = std::move(p)](int) mutable { q.reset(); });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::for_each_n(input.begin(), 0, [q = std::move(p)](int) {});
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 10. std::function wrapping mutable lambda moved into std::for_each.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::function<void(int)> fn = [q = std::move(p)](int) mutable { q.reset(); };
        auto keep = std::for_each(input.begin(), input.end(), std::move(fn));
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 11. std::ref(fn) with mutable lambda in std::for_each and std::ranges::for_each.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto fn = [q = std::move(p)](int) mutable { q.reset(); };
        auto keep = std::ranges::for_each(input, std::ref(fn));
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 12. By-reference capture [&p] resetting p inside for_each / ranges::for_each.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::for_each(input.begin(), input.end(), [&p](int) { p.reset(); });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto up = std::make_unique<std::vector<int>>(1, 42);
        auto it = up->begin();
        (void)std::ranges::for_each(input, [&up](int) { up.reset(); });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto p2 = p;
        auto it = p->begin();
        (void)std::for_each(input.begin(), input.end(), [&p](int) { p.reset(); });
        acc += *it;
        p2.reset();
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 13. Other algorithms (count_if, copy_if, transform, ranges::count_if) destroying last owner.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::count_if(input.begin(), input.end(),
                            [q = std::move(p)](int) mutable { q.reset(); return true; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::copy_if(input.begin(), input.end(), out.begin(),
                           [q = std::move(p)](int) mutable { q.reset(); return true; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::transform(input.begin(), input.end(), out.begin(),
                             [q = std::move(p)](int x) mutable { q.reset(); return x; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::ranges::count_if(input,
                                    [q = std::move(p)](int) mutable { q.reset(); return true; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    return acc;
}

// =========================================================================
// Round 59: By-reference smart-pointer & container capture mutation effects
// across all invoked standard algorithms, std::ranges::* CPOs (including
// projections), std::erase_if, std::invoke / std::invoke_r / std::apply,
// and direct callable invocations (with provably-empty and read-only 0-FP).
// =========================================================================

struct R59PlainBox {
    int val;
    R59PlainBox& operator=(const R59PlainBox& o) {
        val = o.val;
        return *this;
    }
};

int ok_r59_algorithm_by_ref_capture_safe(std::shared_ptr<std::vector<int>>& param_p) {
    std::vector<int> input{1, 2};
    std::vector<int> empty;
    std::vector<int> out(2);
    int acc = 0;

    // 1. Read-only [&p] across algorithms, ranges CPOs (including proj), invoke, apply.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::count_if(input.begin(), input.end(), [&p](int) { return p->size() > 0; });
        (void)std::find_if(input.begin(), input.end(), [&p](int) { return p.get() != nullptr; });
        (void)std::any_of(input.begin(), input.end(), [&p](int) { return p->size() == 1; });
        (void)std::all_of(input.begin(), input.end(), [&p](int) { return p->size() > 0; });
        (void)std::none_of(input.begin(), input.end(), [&p](int) { return p->empty(); });
        (void)std::transform(input.begin(), input.end(), out.begin(),
                             [&p](int x) { return x + static_cast<int>(p->size()); });
        std::sort(input.begin(), input.end(),
                  [&p](int a, int b) { return a + static_cast<int>(p->size()) < b; });
        (void)std::accumulate(input.begin(), input.end(), 0,
                              [&p](int s, int x) { return s + x + static_cast<int>(p->size()); });
        (void)std::ranges::count_if(input, [&p](int) { return p->size() > 0; });
        (void)std::ranges::transform(input, out.begin(), [](int x) { return x; },
                                     [&p](int x) { return x + static_cast<int>(p->size()); });
        (void)std::erase_if(out, [&p](int) { return p->empty(); });
        (void)std::invoke([&p]() { return p->size(); });
        std::apply([&p](int) { (void)p->size(); }, std::make_tuple(1));
        acc += *it;
    }

    // 2. Surviving shared_ptr p2 keeps pointee alive when [&p] resets p.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto p2 = p;
        auto it = p->begin();
        (void)std::count_if(input.begin(), input.end(), [&p](int) { p.reset(); return true; });
        (void)std::ranges::count_if(input, [&p](int) { p.reset(); return true; });
        (void)std::invoke([&p]() { p.reset(); });
        (void)p2;
        acc += *it;
    }

    // 3. Provably empty ranges (empty container, begin..begin, generate_n 0/-1, erase_if empty).
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::count_if(empty.begin(), empty.end(), [&p](int) { p.reset(); return true; });
        (void)std::count_if(input.begin(), input.begin(), [&p](int) { p.reset(); return true; });
        (void)std::find_if(empty.begin(), empty.end(), [&p](int) { p.reset(); return true; });
        (void)std::transform(empty.begin(), empty.end(), out.begin(),
                             [&p](int x) { p.reset(); return x; });
        (void)std::transform(input.begin(), input.begin(), out.begin(),
                             [&p](int x) { p.reset(); return x; });
        std::generate(empty.begin(), empty.end(), [&p]() { p.reset(); return 1; });
        (void)std::generate_n(out.begin(), 0, [&p]() { p.reset(); return 1; });
        (void)std::generate_n(out.begin(), -1, [&p]() { p.reset(); return 1; });
        std::sort(empty.begin(), empty.end(), [&p](int a, int b) { p.reset(); return a < b; });
        (void)std::accumulate(empty.begin(), empty.end(), 0,
                              [&p](int s, int x) { p.reset(); return s + x; });
        (void)std::ranges::count_if(empty, [&p](int) { p.reset(); return true; });
        (void)std::ranges::count_if(input.begin(), input.begin(),
                                    [&p](int) { p.reset(); return true; });
        (void)std::ranges::transform(empty, out.begin(), [](int x) { return x; },
                                     [&p](int x) { p.reset(); return x; });
        (void)std::ranges::for_each(empty, [](int) {}, [&p](int x) { p.reset(); return x; });
        (void)std::erase_if(empty, [&p](int) { p.reset(); return true; });
        acc += *it;
    }

    // 4. std::ref(mut_fn) on provably empty range does not invoke mut_fn.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto fn = [q = std::move(p)](int) mutable { q.reset(); return true; };
        (void)std::count_if(empty.begin(), empty.end(), std::ref(fn));
        (void)std::ranges::count_if(empty, std::ref(fn));
        acc += *it;
    }

    // 5. Wrapper factory construction (bind_front, bind_back, not_fn, std::function) does NOT invoke.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto w1 = std::bind_front([&p](int) { p.reset(); return true; });
        auto w2 = std::bind_back([&p](int) { p.reset(); return true; });
        auto w3 = std::not_fn([&p](int) { p.reset(); return true; });
        (void)w1;
        (void)w2;
        (void)w3;
        acc += *it;
    }
    {
        auto pit = param_p->begin();
        std::function<bool(int)> w4 = [&param_p](int) { param_p.reset(); return true; };
        (void)w4;
        acc += *pit;
    }

    // 6. Algorithms storing a lambda as data (std::fill, std::replace_if new_val) do NOT invoke it.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<std::function<void()>> cbs(1);
        std::fill(cbs.begin(), cbs.end(), [&p]() { p.reset(); });
        std::replace_if(cbs.begin(), cbs.end(), [](const std::function<void()>&) { return true; },
                        [&p]() { p.reset(); });
        acc += *it;
    }

    // 7. Read-only [&v] container capture, list::push_back, and plain struct *p = S{...}.
    {
        std::vector<int> v{10, 20};
        auto vit = v.begin();
        (void)std::count_if(input.begin(), input.end(), [&v](int) { return !v.empty(); });
        acc += *vit;

        std::list<int> lst;
        lst.push_back(10);
        auto lit = lst.begin();
        (void)std::count_if(input.begin(), input.end(), [&lst](int x) { lst.push_back(x); return true; });
        acc += *lit;

        auto pb = std::make_shared<R59PlainBox>(R59PlainBox{7});
        int* pval = &pb->val;
        (void)std::count_if(input.begin(), input.end(),
                            [&pb](int x) { *pb = R59PlainBox{x}; return true; });
        acc += *pval;
    }

    return acc;
}

int bad_r59_algorithm_by_ref_capture_invalidation() {
    std::vector<int> input{1};
    std::vector<int> input2{1, 2};
    std::vector<int> out(2);
    int acc = 0;

    // 1. Exact Codex reproducer: std::count_if with [&p] resetting shared_ptr.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::count_if(input.begin(), input.end(), [&p](int) { p.reset(); return true; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 2. find_if, find_if_not, any_of, all_of, none_of with [&p], [&r = p], [&], unique_ptr.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::find_if(input.begin(), input.end(), [&p](int) { p.reset(); return true; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::find_if_not(input.begin(), input.end(), [&r = p](int) { r.reset(); return false; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::any_of(input.begin(), input.end(), [&](int) { p.reset(); return true; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto up = std::make_unique<std::vector<int>>(1, 42);
        auto it = up->begin();
        (void)std::all_of(input.begin(), input.end(), [&up](int) { up.reset(); return true; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::none_of(input.begin(), input.end(), [&p](int) { p.reset(); return false; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 3. transform, copy_if, remove_if, generate, generate_n, sort, accumulate, partition, erase_if.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::transform(input.begin(), input.end(), out.begin(),
                             [&p](int x) { p.reset(); return x; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::copy_if(input.begin(), input.end(), out.begin(),
                           [&p](int) { p.reset(); return true; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<int> work{1};
        (void)std::remove_if(work.begin(), work.end(), [&p](int) { p.reset(); return true; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::generate(out.begin(), out.end(), [&p]() { p.reset(); return 1; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::generate_n(out.begin(), 1, [&p]() { p.reset(); return 1; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::sort(input2.begin(), input2.end(),
                  [&p](int a, int b) { p.reset(); return a < b; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::accumulate(input.begin(), input.end(), 0,
                              [&p](int s, int x) { p.reset(); return s + x; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        // Single-element partition still invokes its predicate even though permutation is a no-op!
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<int> one{1};
        (void)std::partition(one.begin(), one.end(), [&p](int) { p.reset(); return true; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::vector<int> work{1};
        (void)std::erase_if(work, [&p](int) { p.reset(); return false; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 4. std::ranges::* CPOs (predicates, comparators, AND projections).
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::ranges::count_if(input, [&p](int) { p.reset(); return true; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::ranges::find_if(input, [&p](int) { p.reset(); return true; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::ranges::any_of(input, [&p](int) { p.reset(); return true; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::ranges::transform(input, out.begin(), [](int x) { return x; },
                                     [&p](int x) { p.reset(); return x; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::ranges::for_each(input, [](int) {}, [&p](int x) { p.reset(); return x; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::ranges::sort(input2, {}, [&p](int x) { p.reset(); return x; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 5. Named local lambda, std::ref(fn), std::not_fn(fn), std::bind_front(fn).
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto fn = [&p](int) { p.reset(); return true; };
        (void)std::count_if(input.begin(), input.end(), fn);
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto fn = [&p](int) { p.reset(); return true; };
        (void)std::count_if(input.begin(), input.end(), std::ref(fn));
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::count_if(input.begin(), input.end(),
                            std::not_fn([&p](int) { p.reset(); return false; }));
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        auto w = std::bind_front([&p](int) { p.reset(); return true; });
        (void)std::count_if(input.begin(), input.end(), w);
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 6. std::invoke, std::invoke_r, std::apply.
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::invoke([&p]() { p.reset(); });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::invoke_r<void>([&p]() { p.reset(); });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        std::apply([&p](int) { p.reset(); }, std::make_tuple(1));
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 7. Surviving shared_ptr p2 keeps pointee alive until p2.reset().
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto p2 = p;
        auto it = p->begin();
        (void)std::count_if(input.begin(), input.end(), [&p](int) { p.reset(); return true; });
        acc += *it;
        p2.reset();
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    // 8. Pointee container mutation (p->clear()) and direct container mutation ([&v] v.clear()).
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto p2 = p;
        auto it = p->begin();
        (void)std::count_if(input.begin(), input.end(), [&p](int) { p->clear(); return true; });
        (void)p2;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        std::vector<int> v{1, 2};
        auto it = v.begin();
        (void)std::count_if(input.begin(), input.end(), [&v](int) { v.clear(); return true; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }

    return acc;
}

int r60_captured_subobjects_and_nested_callbacks() {
    std::vector<int> input{1};
    int acc = 0;
    {
        std::array<std::shared_ptr<std::vector<int>>, 2> owners{
            std::make_shared<std::vector<int>>(1, 42),
            std::make_shared<std::vector<int>>(1, 43)};
        auto first = owners[0]->begin();
        auto second = owners[1]->begin();
        (void)std::count_if(input.begin(), input.end(),
                            [&owners](int) { owners[0].reset(); return true; });
        acc += *first; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
        acc += *second;
    }
    {
        R55SharedHolder holder{std::make_shared<std::vector<int>>(1, 42)};
        auto it = holder.sp->begin();
        (void)std::count_if(input.begin(), input.end(),
                            [&holder](int) { holder.sp.reset(); return true; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        std::array<std::vector<int>, 1> rows{std::vector<int>{1}};
        auto it = rows[0].begin();
        (void)std::count_if(input.begin(), input.end(),
                            [&rows](int) { rows[0].clear(); return true; });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto q = std::make_shared<std::vector<int>>(1, 43);
        std::vector<int> v{1};
        auto a = p->begin();
        auto b = q->begin();
        auto c = v.begin();
        (void)std::count_if(input.begin(), input.end(), [&](int) {
            auto deferred = [&] { p.reset(); q->clear(); v.clear(); };
            (void)deferred;
            return true;
        });
        acc += *a;
        acc += *b;
        acc += *c;
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::count_if(input.begin(), input.end(), [&p](int) {
            auto invoked = [&p] { p.reset(); };
            invoked();
            return true;
        });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::count_if(input.begin(), input.end(), [&p](int) {
            auto deferred = [x = (p.reset(), 1)] { return x; };
            (void)deferred;
            return true;
        });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        std::array<std::shared_ptr<std::vector<int>>, 1> owners{
            std::make_shared<std::vector<int>>(1, 42)};
        auto it = owners[0]->begin();
        (void)std::count_if(input.begin(), input.end(), [&slots = owners](int) {
            auto& owner = slots[0];
            owner.reset();
            return true;
        });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        R55SharedHolder holder{std::make_shared<std::vector<int>>(1, 42)};
        auto it = holder.sp->begin();
        (void)std::count_if(input.begin(), input.end(), [&holder](int) {
            auto deferred = [&holder] { holder.sp.reset(); };
            (void)deferred;
            return !holder.sp->empty();
        });
        acc += *it;
    }
    {
        R55SharedHolder holder{std::make_shared<std::vector<int>>(1, 42)};
        auto keep = holder.sp;
        auto it = holder.sp->begin();
        (void)std::count_if(input.begin(), input.end(), [&holder](int) {
            std::invoke([&holder] { holder.sp->clear(); });
            return true;
        });
        (void)keep;
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        std::vector<int> v{1};
        auto it = v.begin();
        (void)std::count_if(input.begin(), input.end(), [&v](int) {
            [&v] { v.clear(); }();
            return true;
        });
        acc += *it; // expected-warning {{use of iterator, pointer, or view invalidated by container mutation}}
    }
    {
        auto p = std::make_shared<std::vector<int>>(1, 42);
        auto it = p->begin();
        (void)std::count_if(input.begin(), input.end(), [p](int) mutable {
            [&p] { p.reset(); }(); // Only the enclosing closure's copy is reset.
            return true;
        });
        acc += *it;
    }
    return acc;
}

}  // namespace lifetime_ext_tests
