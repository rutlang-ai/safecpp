// Comprehensive -verify fixture for safecpp-concurrency-gate.
// Standalone minimal stubs avoid system header dependencies.

#include "safecpp/concurrency.h"

using size_t = decltype(sizeof(0));

namespace std {

enum class align_val_t : size_t {};

class type_info {
public:
    virtual ~type_info();
};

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

template <typename T>
constexpr const T& as_const(T& t) noexcept {
    return t;
}

template <typename T, typename U>
inline constexpr bool is_same_v = false;
template <typename T>
inline constexpr bool is_same_v<T, T> = true;

template <typename F, typename... Args>
decltype(auto) invoke(F&& f, Args&&... args);

template <typename T>
struct reference_wrapper {
    T* ptr;
    explicit reference_wrapper(T& t) noexcept : ptr(&t) {}
    T& get() const noexcept { return *ptr; }
    operator T&() const noexcept { return *ptr; }
    template <typename... Args>
    decltype(auto) operator()(Args&&... args) const {
        return invoke(*ptr, static_cast<Args&&>(args)...);
    }
};
template <typename T>
reference_wrapper(T&) -> reference_wrapper<T>;

template <typename T>
reference_wrapper<T> ref(T& t) noexcept {
    return reference_wrapper<T>(t);
}

template <typename T>
reference_wrapper<T> ref(reference_wrapper<T> t) noexcept {
    return t;
}

template <typename T>
reference_wrapper<const T> cref(const T& t) noexcept {
    return reference_wrapper<const T>(t);
}

template <typename T>
reference_wrapper<const T> cref(reference_wrapper<T> t) noexcept {
    return reference_wrapper<const T>(t.get());
}

template <typename T>
T* addressof(T& arg) noexcept {
    return __builtin_addressof(arg);
}

template <typename T>
struct default_delete {
    constexpr default_delete() noexcept = default;
    void operator()(T* p) const { delete p; }
};

template <typename T, typename Deleter = default_delete<T>>
struct unique_ptr {
    T* ptr = nullptr;
    Deleter del{};
    unique_ptr() = default;
    explicit unique_ptr(T* p) : ptr(p) {}
    unique_ptr(T* p, Deleter d) : ptr(p), del(std::move(d)) {}
    unique_ptr(unique_ptr&& o) noexcept : ptr(o.ptr), del(std::move(o.del)) { o.ptr = nullptr; }
    template <typename U>
    unique_ptr(unique_ptr<U>&& o) noexcept : ptr(o.ptr) {
        o.ptr = nullptr;
    }
    ~unique_ptr() {
        if (ptr) del(ptr);
    }
    T* operator->() const noexcept { return ptr; }
};

template <typename T>
struct shared_ptr {
    T* ptr = nullptr;
    shared_ptr() = default;
    explicit shared_ptr(T* p) : ptr(p) {}
    template <typename U>
    shared_ptr(const shared_ptr<U>& o) noexcept : ptr(o.ptr) {}
};

template <typename T>
struct weak_ptr {
    T* ptr = nullptr;
    weak_ptr() = default;
    weak_ptr(const shared_ptr<T>& sp) : ptr(sp.ptr) {}
};

template <typename T>
struct allocator {
    T* allocate(size_t);
    void deallocate(T*, size_t);
};

template <typename T>
struct less {};

template <typename T>
struct hash {};

template <typename T>
struct equal_to {};

template <typename CharT>
struct char_traits {};

template <typename T>
struct _Vector_impl_data {
    T* _M_start = nullptr;
    T* _M_finish = nullptr;
    T* _M_end_of_storage = nullptr;
};

template <typename T, typename Alloc = allocator<T>>
struct vector : _Vector_impl_data<T> {
    Alloc alloc{};
    void push_back(const T&);
    void push_back(T&&);
    void clear() noexcept;
    void reserve(size_t);
    size_t size() const noexcept { return 0; }
    bool empty() const noexcept { return true; }
    T& operator[](size_t i) noexcept { return this->_M_start[i]; }
    T* begin() noexcept { return this->_M_start; }
    T* end() noexcept { return this->_M_finish; }
};

template <typename T, typename Alloc = allocator<T>>
struct deque {
    T* _M_cur = nullptr;
    Alloc alloc{};
    void push_front(const T&);
};

template <typename T, typename Alloc = allocator<T>>
struct list {
    T* _M_node = nullptr;
    Alloc alloc{};
    void push_back(const T&);
};

template <typename T, typename Alloc = allocator<T>>
struct forward_list {
    T* _M_head = nullptr;
    Alloc alloc{};
};

template <typename K, typename Cmp = less<K>, typename Alloc = allocator<K>>
struct set {
    K* _M_root = nullptr;
    Cmp cmp{};
    Alloc alloc{};
    void insert(const K&);
};

template <typename K, typename Cmp = less<K>, typename Alloc = allocator<K>>
struct multiset {
    K* _M_root = nullptr;
};

template <typename K, typename H = hash<K>, typename Eq = equal_to<K>, typename Alloc = allocator<K>>
struct unordered_set {
    K* _M_buckets = nullptr;
};

template <typename K, typename H = hash<K>, typename Eq = equal_to<K>, typename Alloc = allocator<K>>
struct unordered_multiset {
    K* _M_buckets = nullptr;
};

template <typename K, typename V, typename Cmp = less<K>, typename Alloc = allocator<K>>
struct map {
    K* _M_k = nullptr;
    V* _M_v = nullptr;
    V& operator[](const K&);
    size_t size() const noexcept { return 0; }
    bool empty() const noexcept { return true; }
};

template <typename K, typename V, typename Cmp = less<K>, typename Alloc = allocator<K>>
struct multimap {
    K* _M_k = nullptr;
    V* _M_v = nullptr;
};

template <typename K, typename V, typename H = hash<K>, typename Eq = equal_to<K>,
          typename Alloc = allocator<K>>
struct unordered_map {
    K* _M_k = nullptr;
    V* _M_v = nullptr;
    V& operator[](const K&);
};

template <typename K, typename V, typename H = hash<K>, typename Eq = equal_to<K>,
          typename Alloc = allocator<K>>
struct unordered_multimap {
    K* _M_k = nullptr;
    V* _M_v = nullptr;
};

template <typename K, typename Cmp = less<K>, typename KeyContainer = vector<K>>
struct flat_set {
    KeyContainer _M_keys{};
};

template <typename K, typename Cmp = less<K>, typename KeyContainer = vector<K>>
struct flat_multiset {
    KeyContainer _M_keys{};
};

template <typename K, typename V, typename Cmp = less<K>, typename KeyContainer = vector<K>,
          typename MappedContainer = vector<V>>
struct flat_map {
    KeyContainer _M_keys{};
    MappedContainer _M_vals{};
};

template <typename K, typename V, typename Cmp = less<K>, typename KeyContainer = vector<K>,
          typename MappedContainer = vector<V>>
struct flat_multimap {
    KeyContainer _M_keys{};
    MappedContainer _M_vals{};
};

template <typename T, size_t N>
struct array {
    T _M_elems[N]{};
    T& operator[](size_t i) noexcept { return _M_elems[i]; }
    const T& operator[](size_t i) const noexcept { return _M_elems[i]; }
    T& at(size_t i) { return _M_elems[i]; }
    const T& at(size_t i) const { return _M_elems[i]; }
    T& front() noexcept { return _M_elems[0]; }
    const T& front() const noexcept { return _M_elems[0]; }
    T& back() noexcept { return _M_elems[N - 1]; }
    const T& back() const noexcept { return _M_elems[N - 1]; }
    T* data() noexcept { return _M_elems; }
    const T* data() const noexcept { return _M_elems; }
    T* begin() noexcept { return _M_elems; }
    const T* begin() const noexcept { return _M_elems; }
    T* end() noexcept { return _M_elems + N; }
    const T* end() const noexcept { return _M_elems + N; }
    const T* cbegin() const noexcept { return _M_elems; }
    const T* cend() const noexcept { return _M_elems + N; }
};

template <typename C>
constexpr auto data(C& c) noexcept -> decltype(c.data()) {
    return c.data();
}
template <typename C>
constexpr auto data(const C& c) noexcept -> decltype(c.data()) {
    return c.data();
}
template <typename T, size_t N>
constexpr T* data(T (&a)[N]) noexcept {
    return a;
}
template <typename C>
constexpr auto begin(C& c) noexcept -> decltype(c.begin()) {
    return c.begin();
}
template <typename C>
constexpr auto begin(const C& c) noexcept -> decltype(c.begin()) {
    return c.begin();
}
template <typename T, size_t N>
constexpr T* begin(T (&a)[N]) noexcept {
    return a;
}
template <typename C>
constexpr auto end(C& c) noexcept -> decltype(c.end()) {
    return c.end();
}
template <typename C>
constexpr auto end(const C& c) noexcept -> decltype(c.end()) {
    return c.end();
}
template <typename T, size_t N>
constexpr T* end(T (&a)[N]) noexcept {
    return a + N;
}
template <typename C>
constexpr auto cbegin(const C& c) noexcept -> decltype(c.begin()) {
    return c.begin();
}
template <typename C>
constexpr auto cend(const C& c) noexcept -> decltype(c.end()) {
    return c.end();
}

template <size_t I, typename T, size_t N>
T& get(array<T, N>& a) noexcept {
    return a._M_elems[I];
}
template <size_t I, typename T, size_t N>
const T& get(const array<T, N>& a) noexcept {
    return a._M_elems[I];
}

template <typename T, typename Container = deque<T>>
struct stack {
    Container c{};
};

template <typename T, typename Container = deque<T>>
struct queue {
    Container c{};
};

template <typename T, typename Container = vector<T>, typename Cmp = less<T>>
struct priority_queue {
    Container c{};
    Cmp cmp{};
};

template <typename T>
struct optional {
    T* _M_ptr = nullptr;
    bool engaged = false;
    template <typename... Args>
    T& emplace(Args&&...) noexcept {
        engaged = true;
        return *_M_ptr;
    }
    void reset() noexcept { engaged = false; }
};

template <typename T, typename E>
struct expected {
    T* _M_val = nullptr;
    E* _M_err = nullptr;
};

template <typename... Ts>
struct variant {
    void* _M_storage = nullptr;
};

template <typename T1, typename T2>
struct pair {
    T1 first;
    T2 second;
};

template <typename... Ts>
struct tuple {
    tuple() = default;
    template <typename... Us>
    explicit tuple(Us&&...) noexcept {}
};

template <typename T>
struct tuple_size;

template <typename T, size_t N>
struct tuple_size<array<T, N>> {
    static constexpr size_t value = N;
};
template <typename T1, typename T2>
struct tuple_size<pair<T1, T2>> {
    static constexpr size_t value = 2;
};
template <typename... Ts>
struct tuple_size<tuple<Ts...>> {
    static constexpr size_t value = sizeof...(Ts);
};

template <size_t I, typename T>
struct tuple_element;

template <size_t I, typename T, size_t N>
struct tuple_element<I, array<T, N>> {
    using type = T;
};
template <typename T1, typename T2>
struct tuple_element<0, pair<T1, T2>> {
    using type = T1;
};
template <typename T1, typename T2>
struct tuple_element<1, pair<T1, T2>> {
    using type = T2;
};
template <typename T0, typename... Rest>
struct tuple_element<0, tuple<T0, Rest...>> {
    using type = T0;
};
template <size_t I, typename T0, typename... Rest>
struct tuple_element<I, tuple<T0, Rest...>> : tuple_element<I - 1, tuple<Rest...>> {};

template <size_t I, typename T1, typename T2>
typename tuple_element<I, pair<T1, T2>>::type& get(pair<T1, T2>&) noexcept;
template <size_t I, typename T1, typename T2>
typename tuple_element<I, pair<T1, T2>>::type&& get(pair<T1, T2>&&) noexcept;

template <size_t I, typename... Ts>
typename tuple_element<I, tuple<Ts...>>::type& get(tuple<Ts...>&) noexcept;
template <size_t I, typename... Ts>
typename tuple_element<I, tuple<Ts...>>::type&& get(tuple<Ts...>&&) noexcept;

template <typename T1, typename T2>
pair<typename remove_reference<T1>::type, typename remove_reference<T2>::type> make_pair(
    T1&&,
    T2&&) noexcept;

template <typename... Ts>
tuple<Ts&...> tie(Ts&...) noexcept;

template <typename... Ts>
tuple<Ts&&...> forward_as_tuple(Ts&&...) noexcept;

template <typename CharT, typename Traits = char_traits<CharT>, typename Alloc = allocator<CharT>>
struct basic_string {
    CharT* _M_p = nullptr;
    basic_string& operator+=(const CharT*);
    basic_string& append(const CharT*);
    basic_string& assign(const CharT*);
    size_t size() const noexcept { return 0; }
    bool empty() const noexcept { return true; }
    const CharT* c_str() const noexcept { return _M_p; }
    CharT& operator[](size_t i) noexcept { return _M_p[i]; }
};
using string = basic_string<char>;
template <typename CharT, typename Traits, typename Alloc>
basic_string<CharT, Traits, Alloc> operator+(const basic_string<CharT, Traits, Alloc>&,
                                             const CharT*);

template <typename T, size_t Extent = static_cast<size_t>(-1)>
struct span {
    T* _M_ptr = nullptr;
    size_t _M_len = 0;
    T* data() const noexcept { return _M_ptr; }
    T* begin() const noexcept { return _M_ptr; }
    T* end() const noexcept { return _M_ptr + _M_len; }
    const T* cbegin() const noexcept { return _M_ptr; }
    const T* cend() const noexcept { return _M_ptr + _M_len; }
    T& operator[](size_t i) const noexcept { return _M_ptr[i]; }
    T& front() const noexcept { return _M_ptr[0]; }
    T& back() const noexcept { return _M_ptr[_M_len - 1]; }
};

template <typename CharT, typename Traits = char_traits<CharT>>
struct basic_string_view {
    const CharT* _M_str = nullptr;
    size_t _M_len = 0;
    const CharT* data() const noexcept { return _M_str; }
    const CharT* begin() const noexcept { return _M_str; }
    const CharT* end() const noexcept { return _M_str + _M_len; }
    const CharT* cbegin() const noexcept { return _M_str; }
    const CharT* cend() const noexcept { return _M_str + _M_len; }
    const CharT& operator[](size_t i) const noexcept { return _M_str[i]; }
    const CharT& front() const noexcept { return _M_str[0]; }
    const CharT& back() const noexcept { return _M_str[_M_len - 1]; }
};

template <typename T>
void swap(T&, T&) noexcept {}

template <typename T, typename U = T>
T exchange(T& obj, U&& new_value) {
    T old = static_cast<T&&>(obj);
    obj = static_cast<U&&>(new_value);
    return old;
}

template <typename Pmf, typename Obj, typename... Rest>
decltype(auto) __invoke_pmf(Pmf pmf, Obj&& obj, Rest&&... rest) {
    if constexpr (requires { (obj.get().*pmf)(static_cast<Rest&&>(rest)...); }) {
        return (obj.get().*pmf)(static_cast<Rest&&>(rest)...);
    } else if constexpr (requires {
                             (static_cast<Obj&&>(obj).*pmf)(static_cast<Rest&&>(rest)...);
                         }) {
        return (static_cast<Obj&&>(obj).*pmf)(static_cast<Rest&&>(rest)...);
    } else {
        return ((*static_cast<Obj&&>(obj)).*pmf)(static_cast<Rest&&>(rest)...);
    }
}

template <typename F, typename... Args>
decltype(auto) invoke(F&& f, Args&&... args) {
    if constexpr (requires { static_cast<F&&>(f)(static_cast<Args&&>(args)...); }) {
        return static_cast<F&&>(f)(static_cast<Args&&>(args)...);
    } else {
        return __invoke_pmf(static_cast<F&&>(f), static_cast<Args&&>(args)...);
    }
}

template <typename R, typename F, typename... Args>
R invoke_r(F&& f, Args&&... args) {
    if constexpr (is_same_v<R, void>) {
        (void)invoke(static_cast<F&&>(f), static_cast<Args&&>(args)...);
    } else {
        return static_cast<R>(invoke(static_cast<F&&>(f), static_cast<Args&&>(args)...));
    }
}

struct thread {
    thread() noexcept = default;
    thread(const thread&) = delete;
    thread(thread&&) noexcept = default;
    thread& operator=(thread&&) noexcept = default;
    template <typename F, typename... Args>
    explicit thread(F&&, Args&&...) {}
    bool joinable() const noexcept { return true; }
    void join() {}
    void detach() {}
    void swap(thread&) noexcept {}
};

struct jthread {
    jthread() noexcept = default;
    jthread(const jthread&) = delete;
    jthread(jthread&&) noexcept = default;
    jthread& operator=(jthread&&) noexcept = default;
    template <typename F, typename... Args>
    explicit jthread(F&&, Args&&...) {}
    ~jthread() {}
    bool joinable() const noexcept { return true; }
    void join() {}
    void detach() {}
    bool request_stop() noexcept;
    void swap(jthread&) noexcept {}
    friend void swap(jthread&, jthread&) noexcept {}
};

enum class launch { async = 1, deferred = 2 };

constexpr launch operator|(launch a, launch b) noexcept {
    return static_cast<launch>(static_cast<int>(a) | static_cast<int>(b));
}

template <typename T>
struct shared_future {
    shared_future() noexcept = default;
    shared_future(const shared_future&) = default;
    shared_future(shared_future&&) noexcept = default;
    shared_future& operator=(const shared_future&) = default;
    shared_future& operator=(shared_future&&) noexcept = default;
    ~shared_future();
    const T& get() const;
    void wait() const;
    bool valid() const noexcept { return true; }
    template <typename D>
    int wait_for(const D&) const;
    template <typename TP>
    int wait_until(const TP&) const;
};
template <>
struct shared_future<void> {
    shared_future() noexcept = default;
    shared_future(const shared_future&) = default;
    shared_future(shared_future&&) noexcept = default;
    shared_future& operator=(const shared_future&) = default;
    shared_future& operator=(shared_future&&) noexcept = default;
    ~shared_future();
    void get() const {}
    void wait() const;
    bool valid() const noexcept { return true; }
    template <typename D>
    int wait_for(const D&) const;
    template <typename TP>
    int wait_until(const TP&) const;
};

template <typename T>
struct future {
    future() noexcept = default;
    future(const future&) = delete;
    future(future&&) noexcept = default;
    future& operator=(const future&) = delete;
    future& operator=(future&&) noexcept = default;
    ~future();
    T get() { return T{}; }
    void wait() const;
    bool valid() const noexcept { return true; }
    template <typename D>
    int wait_for(const D&) const;
    template <typename TP>
    int wait_until(const TP&) const;
    shared_future<T> share() noexcept;
};
template <>
struct future<void> {
    future() noexcept = default;
    future(const future&) = delete;
    future(future&&) noexcept = default;
    future& operator=(const future&) = delete;
    future& operator=(future&&) noexcept = default;
    ~future();
    void get() {}
    void wait() const;
    bool valid() const noexcept { return true; }
    template <typename D>
    int wait_for(const D&) const;
    template <typename TP>
    int wait_until(const TP&) const;
    shared_future<void> share() noexcept;
};

template <typename T>
struct promise {
    promise();
    promise(promise&&) noexcept = default;
    ~promise();
    void set_value(const T&);
    void set_exception(void*);
    void set_value_at_thread_exit(const T&);
    void set_exception_at_thread_exit(void*);
    future<T> get_future();
};

template <typename Sig>
struct packaged_task;
template <typename R, typename... Args>
struct packaged_task<R(Args...)> {
    packaged_task() noexcept = default;
    template <typename F>
    explicit packaged_task(F&&);
    ~packaged_task();
    void operator()(Args...);
    void make_ready_at_thread_exit(Args...);
    void reset();
    future<R> get_future();
};

struct any {
    any() noexcept = default;
    template <typename T>
    any(T&&) {}
};

template <typename Sig>
struct function;
template <typename R, typename... Args>
struct function<R(Args...)> {
    function() noexcept = default;
    template <typename F>
    function(F&&) {}
    R operator()(Args...) const {
        if constexpr (!is_same_v<R, void>) return R{};
    }
};

template <typename F, typename... Args>
future<void> async(F&&, Args&&...) {
    return {};
}

template <typename F, typename... Args>
future<void> async(launch, F&&, Args&&...) {
    return {};
}

template <typename Sig>
struct move_only_function;

template <typename R, typename... Args>
struct move_only_function<R(Args...)> {
    move_only_function() noexcept = default;
    move_only_function(decltype(nullptr)) noexcept {}
    move_only_function(const move_only_function&) = delete;
    move_only_function(move_only_function&&) noexcept = default;
    move_only_function& operator=(move_only_function&&) noexcept = default;
    move_only_function& operator=(decltype(nullptr)) noexcept { return *this; }
    template <typename F>
    move_only_function(F&&) {}
    template <typename F>
    move_only_function& operator=(F&&) {
        return *this;
    }
    ~move_only_function() {}
    R operator()(Args...) {
        if constexpr (!is_same_v<R, void>) return R{};
    }
};

enum class memory_order : int {
    relaxed = 0,
    consume = 1,
    acquire = 2,
    release = 3,
    acq_rel = 4,
    seq_cst = 5,
};

inline constexpr memory_order memory_order_relaxed = memory_order::relaxed;
inline constexpr memory_order memory_order_consume = memory_order::consume;
inline constexpr memory_order memory_order_acquire = memory_order::acquire;
inline constexpr memory_order memory_order_release = memory_order::release;
inline constexpr memory_order memory_order_acq_rel = memory_order::acq_rel;
inline constexpr memory_order memory_order_seq_cst = memory_order::seq_cst;

template <typename T>
struct atomic {
    T val{};
    atomic() noexcept = default;
    constexpr atomic(T v) noexcept : val(v) {}
    bool is_lock_free() const noexcept { return sizeof(T) <= sizeof(void*); }
    T load(memory_order = memory_order::seq_cst) const noexcept { return val; }
    void store(T v, memory_order = memory_order::seq_cst) noexcept { val = v; }
    T exchange(T v, memory_order = memory_order::seq_cst) noexcept {
        T old = val;
        val = v;
        return old;
    }
    T operator=(T v) noexcept {
        store(v);
        return v;
    }
    operator T() const noexcept { return load(); }
    T fetch_add(T v, memory_order = memory_order::seq_cst) noexcept {
        T old = val;
        val += v;
        return old;
    }
    bool compare_exchange_weak(T&, T, memory_order = memory_order::seq_cst) noexcept {
        return true;
    }
    bool compare_exchange_weak(T&, T, memory_order, memory_order) noexcept { return true; }
    bool compare_exchange_strong(T&, T, memory_order = memory_order::seq_cst) noexcept {
        return true;
    }
    bool compare_exchange_strong(T&, T, memory_order, memory_order) noexcept { return true; }
    void wait(T, memory_order = memory_order::seq_cst) const noexcept {}
    void notify_one() noexcept {}
    void notify_all() noexcept {}
};

struct atomic_flag {
    bool v = false;
    bool test(memory_order = memory_order::seq_cst) const noexcept { return v; }
    bool test_and_set(memory_order = memory_order::seq_cst) noexcept {
        bool old = v;
        v = true;
        return old;
    }
    void clear(memory_order = memory_order::seq_cst) noexcept { v = false; }
    void wait(bool, memory_order = memory_order::seq_cst) const noexcept {}
    void notify_one() noexcept {}
    void notify_all() noexcept {}
};

// Model libstdc++'s implementation base for std::atomic_ref<T>.
template <typename T>
struct __atomic_ref {
    T* ptr;
    explicit __atomic_ref(T& v) noexcept : ptr(&v) {}
    bool is_lock_free() const noexcept { return sizeof(T) <= sizeof(void*); }
    T load(memory_order = memory_order::seq_cst) const noexcept { return *ptr; }
    void store(T v, memory_order = memory_order::seq_cst) const noexcept { *ptr = v; }
    T exchange(T v, memory_order = memory_order::seq_cst) const noexcept {
        T old = *ptr;
        *ptr = v;
        return old;
    }
    T operator=(T v) const noexcept {
        store(v);
        return v;
    }
    operator T() const noexcept { return load(); }
    bool compare_exchange_weak(T&, T, memory_order, memory_order) const noexcept { return true; }
    bool compare_exchange_strong(T&, T, memory_order, memory_order) const noexcept { return true; }
    void wait(T, memory_order = memory_order::seq_cst) const noexcept {}
    void notify_one() const noexcept {}
    void notify_all() const noexcept {}
};

template <typename T>
struct atomic_ref : __atomic_ref<T> {
    using __atomic_ref<T>::__atomic_ref;
    using __atomic_ref<T>::operator=;
};

void atomic_thread_fence(memory_order) noexcept;
void atomic_signal_fence(memory_order) noexcept;

struct defer_lock_t {
    explicit defer_lock_t() = default;
};
struct adopt_lock_t {
    explicit adopt_lock_t() = default;
};
struct try_to_lock_t {
    explicit try_to_lock_t() = default;
};
inline constexpr defer_lock_t defer_lock{};
inline constexpr adopt_lock_t adopt_lock{};
inline constexpr try_to_lock_t try_to_lock{};

struct mutex {
    void lock() {}
    bool try_lock() { return true; }
    void unlock() {}
};

struct recursive_mutex {
    void lock() {}
    bool try_lock() { return true; }
    void unlock() {}
};

struct recursive_timed_mutex {
    void lock() {}
    bool try_lock() { return true; }
    void unlock() {}
};

struct timed_mutex {
    void lock() {}
    bool try_lock() { return true; }
    template <typename D>
    bool try_lock_for(const D&) { return true; }
    template <typename TP>
    bool try_lock_until(const TP&) { return true; }
    void unlock() {}
};

struct shared_mutex {
    void lock() {}
    bool try_lock() { return true; }
    void unlock() {}
    void lock_shared() {}
    bool try_lock_shared() { return true; }
    void unlock_shared() {}
};

struct shared_timed_mutex {
    void lock() {}
    bool try_lock() { return true; }
    template <typename D>
    bool try_lock_for(const D&) { return true; }
    template <typename TP>
    bool try_lock_until(const TP&) { return true; }
    void unlock() {}
    void lock_shared() {}
    bool try_lock_shared() { return true; }
    template <typename D>
    bool try_lock_shared_for(const D&) { return true; }
    template <typename TP>
    bool try_lock_shared_until(const TP&) { return true; }
    void unlock_shared() {}
};

template <typename Mutex>
struct lock_guard {
    Mutex& m;
    explicit lock_guard(Mutex& mtx) : m(mtx) { m.lock(); }
    lock_guard(Mutex& mtx, adopt_lock_t) : m(mtx) {}
    ~lock_guard() { m.unlock(); }
};
template <typename Mutex>
lock_guard(Mutex&) -> lock_guard<Mutex>;

template <typename Mutex>
struct unique_lock {
    Mutex* m = nullptr;
    bool owns = false;
    unique_lock() noexcept = default;
    explicit unique_lock(Mutex& mtx) : m(&mtx), owns(true) { m->lock(); }
    unique_lock(Mutex& mtx, defer_lock_t) noexcept : m(&mtx), owns(false) {}
    unique_lock(Mutex& mtx, adopt_lock_t) noexcept : m(&mtx), owns(true) {}
    unique_lock(Mutex& mtx, try_to_lock_t) : m(&mtx), owns(m->try_lock()) {}
    template <typename Timeout>
    unique_lock(Mutex& mtx, const Timeout& t) : m(&mtx), owns(m->try_lock_for(t)) {}
    unique_lock(unique_lock&& o) noexcept : m(o.m), owns(o.owns) {
        o.m = nullptr;
        o.owns = false;
    }
    unique_lock& operator=(unique_lock&& o) noexcept {
        if (this != &o) {
            if (m && owns) m->unlock();
            m = o.m;
            owns = o.owns;
            o.m = nullptr;
            o.owns = false;
        }
        return *this;
    }
    void lock() {
        m->lock();
        owns = true;
    }
    bool try_lock() {
        owns = m->try_lock();
        return owns;
    }
    template <typename D>
    bool try_lock_for(const D& d) {
        owns = m->try_lock_for(d);
        return owns;
    }
    template <typename TP>
    bool try_lock_until(const TP& tp) {
        owns = m->try_lock_until(tp);
        return owns;
    }
    void unlock() {
        m->unlock();
        owns = false;
    }
    void swap(unique_lock& o) noexcept {
        Mutex* tm = m;
        bool to = owns;
        m = o.m;
        owns = o.owns;
        o.m = tm;
        o.owns = to;
    }
    Mutex* release() noexcept {
        Mutex* ret = m;
        m = nullptr;
        owns = false;
        return ret;
    }
    Mutex* mutex() const noexcept { return m; }
    bool owns_lock() const noexcept { return owns; }
    explicit operator bool() const noexcept { return owns; }
    ~unique_lock() {
        if (m && owns) m->unlock();
    }
};
template <typename Mutex>
unique_lock(Mutex&) -> unique_lock<Mutex>;
template <typename Mutex>
void swap(unique_lock<Mutex>& a, unique_lock<Mutex>& b) noexcept {
    a.swap(b);
}

template <typename L1, typename L2, typename... Ln>
void lock(L1& l1, L2& l2, Ln&... ln) {
    l1.lock();
    l2.lock();
    (ln.lock(), ...);
}

template <typename L1, typename L2, typename... Ln>
int try_lock(L1& l1, L2& l2, Ln&... ln) {
    if (!l1.try_lock()) return 0;
    if (!l2.try_lock()) return 1;
    (void)(ln.try_lock() && ...);
    return -1;
}

template <typename... Mutexes>
struct scoped_lock {
    explicit scoped_lock(Mutexes&... ms) {
        if constexpr (sizeof...(Mutexes) == 1) {
            (ms.lock(), ...);
        } else if constexpr (sizeof...(Mutexes) > 1) {
            std::lock(ms...);
        }
    }
    explicit scoped_lock(adopt_lock_t, Mutexes&...) {}
    ~scoped_lock() {}
};
template <typename... Mutexes>
scoped_lock(Mutexes&...) -> scoped_lock<Mutexes...>;
template <typename... Mutexes>
scoped_lock(adopt_lock_t, Mutexes&...) -> scoped_lock<Mutexes...>;

template <typename Mutex>
struct shared_lock {
    Mutex* m = nullptr;
    bool owns = false;
    shared_lock() noexcept = default;
    explicit shared_lock(Mutex& mtx) : m(&mtx), owns(true) { m->lock_shared(); }
    shared_lock(Mutex& mtx, defer_lock_t) noexcept : m(&mtx), owns(false) {}
    shared_lock(Mutex& mtx, adopt_lock_t) noexcept : m(&mtx), owns(true) {}
    shared_lock(Mutex& mtx, try_to_lock_t) : m(&mtx), owns(m->try_lock_shared()) {}
    template <typename Timeout>
    shared_lock(Mutex& mtx, const Timeout& t) : m(&mtx), owns(m->try_lock_shared_for(t)) {}
    shared_lock(shared_lock&& o) noexcept : m(o.m), owns(o.owns) {
        o.m = nullptr;
        o.owns = false;
    }
    shared_lock& operator=(shared_lock&& o) noexcept {
        if (this != &o) {
            if (m && owns) m->unlock_shared();
            m = o.m;
            owns = o.owns;
            o.m = nullptr;
            o.owns = false;
        }
        return *this;
    }
    void lock() {
        m->lock_shared();
        owns = true;
    }
    bool try_lock() {
        owns = m->try_lock_shared();
        return owns;
    }
    template <typename D>
    bool try_lock_for(const D& d) {
        owns = m->try_lock_shared_for(d);
        return owns;
    }
    template <typename TP>
    bool try_lock_until(const TP& tp) {
        owns = m->try_lock_shared_until(tp);
        return owns;
    }
    void unlock() {
        m->unlock_shared();
        owns = false;
    }
    void swap(shared_lock& o) noexcept {
        Mutex* tm = m;
        bool to = owns;
        m = o.m;
        owns = o.owns;
        o.m = tm;
        o.owns = to;
    }
    Mutex* release() noexcept {
        Mutex* ret = m;
        m = nullptr;
        owns = false;
        return ret;
    }
    Mutex* mutex() const noexcept { return m; }
    bool owns_lock() const noexcept { return owns; }
    explicit operator bool() const noexcept { return owns; }
    ~shared_lock() {
        if (m && owns) m->unlock_shared();
    }
};
template <typename Mutex>
shared_lock(Mutex&) -> shared_lock<Mutex>;
template <typename Mutex>
void swap(shared_lock<Mutex>& a, shared_lock<Mutex>& b) noexcept {
    a.swap(b);
}

template <typename InputIt, typename OutputIt>
OutputIt move(InputIt first, InputIt last, OutputIt d_first) {
    for (; first != last; ++first, ++d_first) {
        *d_first = std::move(*first);
    }
    return d_first;
}

class condition_variable {
public:
    condition_variable() noexcept;
    ~condition_variable() noexcept;
    condition_variable(const condition_variable&) = delete;
    condition_variable& operator=(const condition_variable&) = delete;
    void notify_one() noexcept;
    void notify_all() noexcept;
    void wait(unique_lock<mutex>&);
    template <typename Pred>
    void wait(unique_lock<mutex>&, Pred);
    template <typename Dur>
    int wait_for(unique_lock<mutex>&, const Dur&);
    template <typename TP>
    int wait_until(unique_lock<mutex>&, const TP&);
};

void notify_all_at_thread_exit(condition_variable&, unique_lock<mutex>);

class condition_variable_any {
public:
    condition_variable_any();
    ~condition_variable_any() noexcept;
    condition_variable_any(const condition_variable_any&) = delete;
    condition_variable_any& operator=(const condition_variable_any&) = delete;
    void notify_one() noexcept;
    void notify_all() noexcept;
    template <typename Lock>
    void wait(Lock&);
    template <typename Lock, typename Dur>
    int wait_for(Lock&, const Dur&);
    template <typename Lock, typename TP>
    int wait_until(Lock&, const TP&);
};

template <long LeastMaxValue = 1>
class counting_semaphore {
public:
    constexpr explicit counting_semaphore(long) noexcept {}
    void release(long = 1) noexcept;
    void acquire() noexcept;
    bool try_acquire() noexcept;
    template <typename Dur>
    bool try_acquire_for(const Dur&);
    template <typename TP>
    bool try_acquire_until(const TP&);
};
using binary_semaphore = counting_semaphore<1>;

class latch {
public:
    constexpr explicit latch(long) noexcept {}
    void count_down(long = 1);
    bool try_wait() const noexcept { return true; }
    void wait() const;
    void arrive_and_wait(long = 1);
};

class barrier {
public:
    struct arrival_token {};
    constexpr explicit barrier(long) noexcept {}
    arrival_token arrive(long = 1);
    void wait(arrival_token&&) const;
    void arrive_and_wait();
    void arrive_and_drop();
};

struct once_flag {
    constexpr once_flag() noexcept = default;
};

template <typename Callable, typename... Args>
void call_once(once_flag&, Callable&&, Args&&...) {}

struct nostopstate_t {
    explicit nostopstate_t() = default;
};
inline constexpr nostopstate_t nostopstate{};

class stop_source {
public:
    stop_source();
    explicit stop_source(nostopstate_t) noexcept {}
    ~stop_source();
    bool request_stop() noexcept;
    bool stop_requested() const noexcept { return false; }
};

template <typename Callback>
class stop_callback {
public:
    template <typename C>
    stop_callback(const stop_source&, C&&);
    ~stop_callback();
};

}  // namespace std

extern "C" {

using pthread_t = unsigned long;
struct pthread_attr_t {
    int dummy;
};
struct pthread_mutex_t {
    int dummy;
};
struct pthread_rwlock_t {
    int dummy;
};
struct pthread_rwlockattr_t {
    int dummy;
};
struct pthread_cond_t {
    int dummy;
};
struct pthread_spinlock_t {
    int dummy;
};
struct pthread_barrier_t {
    int dummy;
};
using pthread_once_t = int;
struct timespec {
    long tv_sec;
    long tv_nsec;
};

int pthread_create(pthread_t* thread,
                   const pthread_attr_t* attr,
                   void* (*start_routine)(void*),
                   void* arg);
int pthread_mutex_lock(pthread_mutex_t* mutex);
int pthread_mutex_trylock(pthread_mutex_t* mutex);
int pthread_mutex_unlock(pthread_mutex_t* mutex);
int pthread_rwlock_init(pthread_rwlock_t* rwlock, const pthread_rwlockattr_t* attr);
int pthread_rwlock_destroy(pthread_rwlock_t* rwlock);
int pthread_rwlock_rdlock(pthread_rwlock_t* rwlock);
int pthread_rwlock_tryrdlock(pthread_rwlock_t* rwlock);
int pthread_rwlock_timedrdlock(pthread_rwlock_t* rwlock, const struct timespec* abstime);
int pthread_rwlock_wrlock(pthread_rwlock_t* rwlock);
int pthread_rwlock_trywrlock(pthread_rwlock_t* rwlock);
int pthread_rwlock_timedwrlock(pthread_rwlock_t* rwlock, const struct timespec* abstime);
int pthread_rwlock_unlock(pthread_rwlock_t* rwlock);
int pthread_cond_signal(pthread_cond_t* cond);
int pthread_cond_broadcast(pthread_cond_t* cond);
int pthread_spin_lock(pthread_spinlock_t* lock);
int pthread_spin_trylock(pthread_spinlock_t* lock);
int pthread_spin_unlock(pthread_spinlock_t* lock);
int pthread_barrier_wait(pthread_barrier_t* barrier);
int pthread_once(pthread_once_t* once_control, void (*init_routine)(void));

using sighandler_t = void (*)(int);
sighandler_t signal(int signum, sighandler_t handler);

struct siginfo_t {
    int si_signo;
};
struct sigaction {
    void (*sa_handler)(int);
    void (*sa_sigaction)(int, siginfo_t*, void*);
    int sa_flags;
};

void* malloc(size_t);
void* calloc(size_t, size_t);
void* realloc(void*, size_t);
void free(void*);
int printf(const char*, ...);
int fprintf(void*, const char*, ...);
int snprintf(char*, size_t, const char*, ...);
int puts(const char*);
void exit(int);
void _exit(int);
long write(int, const void*, size_t);
char* strerror(int);
void syslog(int, const char*, ...);

}  // extern "C"

[[noreturn]] void fatal_abort() noexcept;
void do_work() noexcept;

// ===========================================================================
// Check (a): Cross-thread Send/Sync & stack-pointer boundary checks
// ===========================================================================

struct SAFECPP_NOT_SEND ThreadLocalHandle {
    int id = 0;
};

struct WrapperOfNotSend {
    ThreadLocalHandle inner;
};

struct DeepNotSend {
    WrapperOfNotSend nested;
};

struct DirectNotSendField {
    SAFECPP_NOT_SEND int* owner_handle = nullptr;
};

struct SAFECPP_NOT_SYNC UnsafeCell {
    int value = 0;
};

struct WrapperOfNotSync {
    UnsafeCell cell;
};

struct DirectNotSyncField {
    SAFECPP_NOT_SYNC int counter = 0;
};

struct SafeData {
    int x = 0;
};

struct SAFECPP_NOT_SYNC NonSyncOwner {
    int v = 0;
    void spawn_bad_this() {
        std::thread t([this]() { (void)v; }); // expected-warning {{non-Sync type shared across thread boundary}}
        t.join();
    }
};

struct SAFECPP_NOT_SEND NonSendOwner {
    int v = 0;
    void spawn_bad_star_this() {
        std::thread t([*this]() { (void)v; }); // expected-warning {{non-Send type transferred across thread boundary}}
        t.join();
    }
};

template <typename F>
SAFECPP_SPAWN_THREAD void custom_spawn(F&&) {}

SAFECPP_SPAWN_THREAD void custom_spawn_ptr(void* p);
SAFECPP_SPAWN_THREAD void custom_spawn_ref(UnsafeCell& cell);
SAFECPP_SPAWN_THREAD void custom_spawn_int_ref(int& x);

void* pthread_worker(void* arg) {
    return arg;
}

void take_not_send(ThreadLocalHandle) {}
void take_deep_not_send(DeepNotSend) {}
void take_not_sync_ptr(UnsafeCell*) {}
void take_not_sync_ref(UnsafeCell&) {}
void take_not_sync_val(UnsafeCell) {}
void take_int_ptr(int*) {}
void take_int_ref(int&) {}
void take_safe(SafeData) {}

void test_send_sync_positive() {
    ThreadLocalHandle h{};
    DeepNotSend deep{};
    DirectNotSendField direct_ns{};

    // Non-Send passed by value/move to std::thread, std::jthread, std::async
    std::thread t1(take_not_send, h); // expected-warning {{non-Send type transferred across thread boundary}}
    t1.join();

    std::jthread t2(take_deep_not_send, std::move(deep)); // expected-warning {{non-Send type transferred across thread boundary}}

    auto f1 = std::async(std::launch::async, [direct_ns]() { (void)direct_ns; }); // expected-warning {{non-Send type transferred across thread boundary}}
    f1.get();

    // Combined async|deferred and runtime launch policies may still run on another thread.
    auto f1_both = std::async(std::launch::async | std::launch::deferred, [h]() { (void)h; }); // expected-warning {{non-Send type transferred across thread boundary}}
    f1_both.get();

    std::launch runtime_policy = std::launch::deferred;
    auto f1_rt = std::async(runtime_policy, [h]() { (void)h; }); // expected-warning {{non-Send type transferred across thread boundary}}
    f1_rt.get();

    // Named lambda capturing non-Send by value
    auto bad_lambda = [h]() { (void)h; };
    std::thread t3(bad_lambda); // expected-warning {{non-Send type transferred across thread boundary}}
    t3.join();

    // unique_ptr<NotSend> transferred
    std::unique_ptr<ThreadLocalHandle> up(new ThreadLocalHandle{});
    std::thread t4([p = std::move(up)]() { (void)p; }); // expected-warning {{non-Send type transferred across thread boundary}}
    t4.join();

    // Non-Sync shared via pointer, std::ref, std::cref, by-ref capture, shared_ptr
    UnsafeCell cell{};
    WrapperOfNotSync wrap_ns{};
    DirectNotSyncField direct_nsync{};

    std::thread t5(take_not_sync_ptr, &cell); // expected-warning {{non-Sync type shared across thread boundary}}
    t5.join();

    std::thread t6(take_not_sync_ref, std::ref(cell)); // expected-warning {{non-Sync type shared across thread boundary}}
    t6.join();

    std::jthread t7([&wrap_ns]() { (void)wrap_ns; }); // expected-warning {{non-Sync type shared across thread boundary}}

    auto f2 = std::async([&direct_nsync]() { (void)direct_nsync; }); // expected-warning {{non-Sync type shared across thread boundary}}
    f2.get();

    std::shared_ptr<UnsafeCell> sp(new UnsafeCell{});
    std::thread t8([sp]() { (void)sp; }); // expected-warning {{non-Sync type shared across thread boundary}}
    t8.join();

    auto cref_cell = std::cref(cell);
    std::thread t9([cref_cell]() { (void)cref_cell; }); // expected-warning {{non-Sync type shared across thread boundary}}
    t9.join();

    auto rw_cell = std::ref(cell);
    std::thread t9_rewrap(take_not_sync_ref, std::ref(rw_cell)); // expected-warning {{non-Sync type shared across thread boundary}}
    t9_rewrap.join();

    // Custom SAFECPP_SPAWN_THREAD taking explicit reference to non-Sync
    static UnsafeCell static_cell{};
    custom_spawn_ref(static_cell); // expected-warning {{non-Sync type shared across thread boundary}}

    // Implicit capture-default [&] and [=] with non-Sync / non-Send
    std::thread t10([&]() { (void)cell; }); // expected-warning {{non-Sync type shared across thread boundary}}
    t10.join();
    std::thread t11([=]() { (void)h; }); // expected-warning {{non-Send type transferred across thread boundary}}
    t11.join();

    // pthread_create with heap NotSend and static NotSync
    pthread_t tid = 0;
    ThreadLocalHandle* heap_ns = new ThreadLocalHandle{};
    pthread_create(&tid, nullptr, pthread_worker, heap_ns); // expected-warning {{non-Send type transferred across thread boundary}}
    pthread_create(&tid, nullptr, pthread_worker, &static_cell); // expected-warning {{non-Sync type shared across thread boundary}}
}

struct StackBox {
    int field = 0;
    int arr[4]{};
    int* ptr = nullptr;
};

void test_stack_boundary_positive() {
    int local_val = 42;
    char local_buf[16]{};
    int local_arr[8]{};
    StackBox local_box{};
    pthread_t tid = 0;

    // pthread_create with stack address, decayed local array, or local pointer to stack
    pthread_create(&tid, nullptr, pthread_worker, &local_val); // expected-warning {{stack address or local reference passed across thread boundary}}
    pthread_create(&tid, nullptr, pthread_worker, local_buf); // expected-warning {{stack address or local reference passed across thread boundary}}
    int* local_ptr = &local_val;
    pthread_create(&tid, nullptr, pthread_worker, local_ptr); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Subscripts and member accesses rooted in local stack storage
    pthread_create(&tid, nullptr, pthread_worker, &local_arr[0]); // expected-warning {{stack address or local reference passed across thread boundary}}
    pthread_create(&tid, nullptr, pthread_worker, &local_ptr[0]); // expected-warning {{stack address or local reference passed across thread boundary}}
    int* local_arr_ptr = local_arr;
    pthread_create(&tid, nullptr, pthread_worker, &local_arr_ptr[1]); // expected-warning {{stack address or local reference passed across thread boundary}}
    pthread_create(&tid, nullptr, pthread_worker, &local_box.field); // expected-warning {{stack address or local reference passed across thread boundary}}
    pthread_create(&tid, nullptr, pthread_worker, &local_box.arr[0]); // expected-warning {{stack address or local reference passed across thread boundary}}
    StackBox* local_box_ptr = &local_box;
    pthread_create(&tid, nullptr, pthread_worker, &local_box_ptr->field); // expected-warning {{stack address or local reference passed across thread boundary}}
    pthread_create(&tid, nullptr, pthread_worker, &local_box_ptr->arr[0]); // expected-warning {{stack address or local reference passed across thread boundary}}
    pthread_create(&tid, nullptr, pthread_worker, local_box_ptr->arr); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Detached temporary std::thread with &local, [&local], and stack subscripts
    std::thread(take_int_ptr, &local_val).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread(take_int_ptr, &local_arr[0]).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread(take_int_ptr, &local_ptr[0]).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([&local_val]() { (void)local_val; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Detached named std::thread with [&local]
    std::thread detached_t([&local_val]() { (void)local_val; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    detached_t.detach();

    // Ordinary by-value captured local pointer (explicit, default, chained, array-decayed)
    // and init-captured pointer on detached thread / SAFECPP_SPAWN_THREAD
    std::thread([local_ptr]() { (void)local_ptr; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([=]() { (void)local_ptr; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    int* alias_ptr = local_ptr;
    std::thread([alias_ptr]() { (void)alias_ptr; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    char* buf_ptr = local_buf;
    std::thread([buf_ptr]() { (void)buf_ptr; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto named_ptr_lambda = [local_ptr]() { (void)local_ptr; };
    std::thread(named_ptr_lambda).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([p = &local_val]() { (void)p; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    // SAFECPP_SPAWN_THREAD with &local, by-ref capture, by-value local pointer capture, and ref param
    custom_spawn([&local_val]() { (void)local_val; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    custom_spawn([local_ptr]() { (void)local_ptr; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    custom_spawn_ptr(&local_val); // expected-warning {{stack address or local reference passed across thread boundary}}
    custom_spawn_ptr(&local_box_ptr->field); // expected-warning {{stack address or local reference passed across thread boundary}}
    custom_spawn_int_ref(local_val); // expected-warning {{stack address or local reference passed across thread boundary}}
    custom_spawn_int_ref(local_arr[0]); // expected-warning {{stack address or local reference passed across thread boundary}}
    custom_spawn_int_ref(local_ptr[0]); // expected-warning {{stack address or local reference passed across thread boundary}}
    custom_spawn_int_ref(local_box_ptr->field); // expected-warning {{stack address or local reference passed across thread boundary}}
}

int g_ref_wrapper_target = 0;

void test_ref_wrapper_stack_positive(bool cond, int param_val) {
    int x = 0;
    static int static_x = 0;
    int local_arr[4]{};
    StackBox local_box{};
    int* local_ptr = &x;
    auto rw = std::ref(x);
    auto rw2 = rw;

    // Captured std::ref / std::cref / std::reference_wrapper init-captures on detached thread
    std::thread([r = std::ref(x)] { ++r.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([r = std::cref(x)] { (void)r.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([r = std::reference_wrapper<int>(x)] { ++r.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([r = std::reference_wrapper(x)] { ++r.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([r = std::reference_wrapper<int>{x}] { ++r.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([r = std::ref(param_val)] { ++r.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Ordinary by-value capture and re-wrapping of existing local reference_wrapper
    std::thread([rw] { ++rw.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([=] { ++rw.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([r = rw] { ++r.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([r = std::ref(rw)] { ++r.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([r = std::cref(rw)] { (void)r.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([r = std::move(rw)] { ++r.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([rw2] { ++rw2.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto named_rw_lambda = [r = std::ref(x)] { ++r.get(); };
    std::thread(named_rw_lambda).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Named detached std::thread and direct reference_wrapper args
    std::thread dt_rw([r = std::ref(x)] { ++r.get(); }); // expected-warning {{stack address or local reference passed across thread boundary}}
    dt_rw.detach();
    std::thread(take_int_ref, rw).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread(take_int_ref, std::ref(rw)).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread(take_int_ref, std::reference_wrapper<int>(x)).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Subobjects, dereferences, rw.get(), std::addressof, ref init-captures, conditional expr
    std::thread([r = std::ref(local_box.field)] { ++r.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([r = std::ref(local_arr[0])] { ++r.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([r = std::ref(*local_ptr)] { ++r.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([r = std::ref(rw.get())] { ++r.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([p = std::addressof(x)] { (void)p; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([p = &rw.get()] { (void)p; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([&r = x] { ++r; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    int& rx = x;
    std::thread([&rx] { ++rx; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([r = std::ref(rx)] { ++r.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([r = cond ? std::ref(x) : std::ref(static_x)] { ++r.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    // SAFECPP_SPAWN_THREAD with captured reference_wrapper
    custom_spawn([r = std::ref(x)] { ++r.get(); }); // expected-warning {{stack address or local reference passed across thread boundary}}
    custom_spawn([rw] { ++rw.get(); }); // expected-warning {{stack address or local reference passed across thread boundary}}
}

void test_ref_wrapper_stack_negative(int& param_ref, std::reference_wrapper<int> param_rw) {
    int x = 0;
    static int static_x = 0;
    int* heap_ptr = new int(1);
    auto rw_local = std::ref(x);
    auto rw_static = std::ref(static_x);
    auto rw_global = std::ref(g_ref_wrapper_target);
    auto rw_heap = std::ref(*heap_ptr);

    // Static, global, heap, and caller-owned parameter targets are safe on detached threads.
    std::thread([r = std::ref(static_x)] { ++r.get(); }).detach();
    std::thread([r = std::cref(g_ref_wrapper_target)] { (void)r.get(); }).detach();
    std::thread([r = std::reference_wrapper<int>(static_x)] { ++r.get(); }).detach();
    std::thread([r = std::reference_wrapper(g_ref_wrapper_target)] { ++r.get(); }).detach();
    std::thread([rw_static] { ++rw_static.get(); }).detach();
    std::thread([rw_global] { ++rw_global.get(); }).detach();
    std::thread([rw_heap] { ++rw_heap.get(); }).detach();
    std::thread([r = rw_static] { ++r.get(); }).detach();
    std::thread([r = std::ref(rw_static)] { ++r.get(); }).detach();
    std::thread(take_int_ref, rw_static).detach();
    std::thread(take_int_ref, std::ref(rw_static)).detach();
    std::thread([p = &static_x] { (void)p; }).detach();
    std::thread([p = std::addressof(static_x)] { (void)p; }).detach();
    std::thread([p = &rw_static.get()] { (void)p; }).detach();
    std::thread([&r = static_x] { ++r; }).detach();
    int& r_static = static_x;
    std::thread([&r_static] { ++r_static; }).detach();
    std::thread([r = std::ref(r_static)] { ++r.get(); }).detach();
    std::thread([r = std::ref(*heap_ptr)] { ++r.get(); }).detach();
    std::thread([r = std::ref(param_ref)] { ++r.get(); }).detach();
    std::thread([param_rw] { ++param_rw.get(); }).detach();
    std::thread([r = std::ref(param_rw)] { ++r.get(); }).detach();
    custom_spawn([r = std::ref(static_x)] { ++r.get(); });

    // Joined std::thread and std::jthread with local reference wrappers are safe.
    std::thread t_join([r = std::ref(x)] { ++r.get(); });
    t_join.join();
    std::thread t_join2([rw_local] { ++rw_local.get(); });
    t_join2.join();
    std::thread t_join3(take_int_ref, rw_local);
    t_join3.join();
    std::jthread jt_ref([r = std::ref(x)] { ++r.get(); });
}

void test_send_sync_stack_negative(int* param_ptr) {
    SafeData s{1};
    int local_ok = 7;
    static int static_val = 9;
    UnsafeCell movable_cell{3};
    ThreadLocalHandle local_handle{};

    // Explicitly deferred-only std::async runs synchronously on the caller's thread.
    auto f_def = std::async(std::launch::deferred, [local_handle, &movable_cell]() {
        (void)local_handle;
        (void)movable_cell;
    });
    f_def.get();
    constexpr std::launch deferred_only = std::launch::deferred;
    auto f_def_ce = std::async(deferred_only, [local_handle]() { (void)local_handle; });
    f_def_ce.get();

    // Moving/copying SafeData and moving a Send + !Sync value by value is allowed.
    std::thread t1(take_safe, s);
    t1.join();

    std::thread t2(take_not_sync_val, std::move(movable_cell));
    t2.join();

    // Joined std::thread and std::jthread with &local_ok / [&local_ok] / [p] are safe.
    std::thread t3(take_int_ptr, &local_ok);
    t3.join();

    std::thread t4([&local_ok]() { (void)local_ok; });
    t4.join();

    int* joined_local_ptr = &local_ok;
    std::thread t5([joined_local_ptr]() { (void)joined_local_ptr; });
    t5.join();

    std::jthread jt([&local_ok]() { (void)local_ok; });

    // Detached thread capturing by value or non-stack pointers is safe.
    std::thread([local_ok]() { (void)local_ok; }).detach();
    int* static_ptr = &static_val;
    int* heap_ptr = new int(5);
    std::thread([static_ptr, heap_ptr, param_ptr]() {
        (void)static_ptr;
        (void)heap_ptr;
        (void)param_ptr;
    }).detach();

    // pthread_create with static or heap storage is safe.
    pthread_t tid = 0;
    pthread_create(&tid, nullptr, pthread_worker, &static_val);
    int* heap_int = new int(5);
    pthread_create(&tid, nullptr, pthread_worker, heap_int);

    // Subscripts and arrow member accesses through heap/static/param pointers are safe.
    int* heap_arr = new int[8];
    static int static_arr[8]{};
    int* static_arr_ptr = static_arr;
    pthread_create(&tid, nullptr, pthread_worker, &heap_arr[0]);
    pthread_create(&tid, nullptr, pthread_worker, &param_ptr[0]);
    pthread_create(&tid, nullptr, pthread_worker, &static_arr[0]);
    pthread_create(&tid, nullptr, pthread_worker, &static_arr_ptr[0]);
    std::thread(take_int_ptr, &heap_arr[0]).detach();
    StackBox* heap_box = new StackBox{};
    pthread_create(&tid, nullptr, pthread_worker, &heap_box->field);
    pthread_create(&tid, nullptr, pthread_worker, &heap_box->arr[0]);
    pthread_create(&tid, nullptr, pthread_worker, heap_box->arr);
    StackBox local_box_with_heap{0, {}, heap_arr};
    pthread_create(&tid, nullptr, pthread_worker, &local_box_with_heap.ptr[0]);

    // SAFECPP_SPAWN_THREAD with value capture or non-stack storage is safe.
    custom_spawn([local_ok]() { (void)local_ok; });
    custom_spawn([static_ptr, heap_ptr, param_ptr]() {
        (void)static_ptr;
        (void)heap_ptr;
        (void)param_ptr;
    });
    custom_spawn_ptr(&static_val);
    custom_spawn_ptr(&heap_arr[0]);
    custom_spawn_int_ref(heap_arr[0]);
    custom_spawn_int_ref(param_ptr[0]);
    custom_spawn_int_ref(heap_box->field);
}

struct ThreadMemberHost {
    std::thread worker;

    void reuse_ok() {
        int local_x = 0;
        worker = std::thread([&local_x]() { (void)local_x; });
        worker.join();
        worker = std::thread([]() {});
        worker.detach();
    }

    void reuse_bad() {
        int local_x = 0;
        worker = std::thread([&local_x]() { (void)local_x; });
        worker.join();
        worker = std::thread([&local_x]() { (void)local_x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        worker.detach();
    }
};

void test_thread_detach_cfg_positive(bool cond) {
    int x = 0;

    // Reused thread: first joined (safe), second detached with stack capture (unsafe).
    std::thread t_reused([&x]() { (void)x; });
    t_reused.join();
    t_reused = std::thread([&x]() { (void)x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    t_reused.detach();

    // First detached (unsafe), then reassigned and joined (safe).
    std::thread t_detach_first([&x]() { (void)x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    t_detach_first.detach();
    t_detach_first = std::thread([&x]() { (void)x; });
    t_detach_first.join();

    // Move construction and move assignment propagate construction to the detached variable.
    std::thread t_src1([&x]() { (void)x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread t_dst1 = std::move(t_src1);
    t_dst1.detach();

    std::thread t_src2([&x]() { (void)x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread t_dst2;
    t_dst2 = std::move(t_src2);
    t_dst2.detach();

    // Branch where only one path joins+reassigns: original construction still reaches detach.
    std::thread t_partial([&x]() { (void)x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    if (cond) {
        t_partial.join();
        t_partial = std::thread([]() {});
    }
    t_partial.detach();

    // Merge of two branches assigning stack-capturing threads before detach.
    std::thread t_merge;
    if (cond) {
        t_merge = std::thread([&x]() { (void)x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    } else {
        t_merge = std::thread([&x]() { (void)x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    t_merge.detach();

    // Detached on only one branch.
    std::thread t_one_side([&x]() { (void)x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    if (cond) {
        t_one_side.join();
    } else {
        t_one_side.detach();
    }

    // Swapped thread reaches detach through the other variable.
    std::thread t_sw1([&x]() { (void)x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread t_sw2([]() {});
    t_sw1.swap(t_sw2);
    t_sw1.join();
    t_sw2.detach();

    // Chained assignment directly detached.
    std::thread t_chain;
    (t_chain = std::thread([&x]() { (void)x; })).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Conditional operator producing a detached thread.
    std::thread t_tern = cond ? std::thread([&x]() { (void)x; }) : std::thread([]() {}); // expected-warning {{stack address or local reference passed across thread boundary}}
    t_tern.detach();

    // Local reference alias to std::thread detached.
    std::thread t_ref_bad([&x]() { (void)x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread& r_bad = t_ref_bad;
    r_bad.detach();
}

void test_thread_detach_cfg_negative(bool cond) {
    int x = 0;

    // Joined thread reused for a safe detached thread must NOT warn on the first lambda.
    std::thread t([&x]() { (void)x; });
    t.join();
    t = std::thread([]() {});
    t.detach();

    // Both branches join before reassigning and detaching.
    std::thread t_both([&x]() { (void)x; });
    if (cond) {
        t_both.join();
    } else {
        t_both.join();
    }
    t_both = std::thread([]() {});
    t_both.detach();

    // Moved-out thread joined via new owner; original variable reused for safe detached thread.
    std::thread t_orig([&x]() { (void)x; });
    std::thread t_owner = std::move(t_orig);
    t_owner.join();
    t_orig = std::thread([]() {});
    t_orig.detach();

    // Swapped: stack-capturing thread is joined, safe thread is detached.
    std::thread t_sw_ok1([&x]() { (void)x; });
    std::thread t_sw_ok2([]() {});
    std::swap(t_sw_ok1, t_sw_ok2);
    t_sw_ok2.join();
    t_sw_ok1.detach();

    // Loop reusing a thread variable: stack-capturing iteration joins, other detaches safely.
    std::thread t_loop;
    for (int i = 0; i < 2; ++i) {
        if (i == 0) {
            t_loop = std::thread([&x]() { (void)x; });
            t_loop.join();
        } else {
            t_loop = std::thread([]() {});
            t_loop.detach();
        }
    }

    // Joined before conditional detach guard.
    std::thread t_guard([&x]() { (void)x; });
    t_guard.join();
    if (t_guard.joinable()) {
        t_guard.detach();
    }

    // Joined and reassigned through a local reference alias before detach.
    std::thread t_ref_ok([&x]() { (void)x; });
    std::thread& r_ok = t_ref_ok;
    r_ok.join();
    r_ok = std::thread([]() {});
    r_ok.detach();
}

struct SAFECPP_NOT_SEND NotSendDeleter {
    void operator()(int* p) const { delete p; }
};

struct UniquePtrHolder {
    std::unique_ptr<UnsafeCell> owned;
};

struct UniquePtrSharingWrapper {
    UnsafeCell* shared = nullptr;
};

void take_unique_not_sync(std::unique_ptr<UnsafeCell>) {}
void take_unique_not_sync_ptr(std::unique_ptr<UnsafeCell>*) {}

void test_unique_ptr_send_sync_cases() {
    // Exclusive ownership of Send + !Sync via std::unique_ptr is allowed across threads.
    std::unique_ptr<UnsafeCell> up_ok(new UnsafeCell{});
    std::thread t_ok1([p = std::move(up_ok)]() { ++p->value; });
    t_ok1.join();

    std::unique_ptr<UnsafeCell> up_ok2(new UnsafeCell{});
    std::thread t_ok2(take_unique_not_sync, std::move(up_ok2));
    t_ok2.join();

    UniquePtrHolder holder{std::unique_ptr<UnsafeCell>(new UnsafeCell{})};
    std::thread t_ok3([h = std::move(holder)]() { ++h.owned->value; });
    t_ok3.join();

    // Sharing a unique_ptr<NotSync> by reference or pointer IS rejected as non-Sync.
    std::unique_ptr<UnsafeCell> up_ref(new UnsafeCell{});
    std::thread t_bad_ref([&up_ref]() { ++up_ref->value; }); // expected-warning {{non-Sync type shared across thread boundary}}
    t_bad_ref.join();

    std::thread t_bad_ptr(take_unique_not_sync_ptr, &up_ref); // expected-warning {{non-Sync type shared across thread boundary}}
    t_bad_ptr.join();

    // Moving a unique_ptr whose deleter is non-Send IS rejected as non-Send.
    std::unique_ptr<int, NotSendDeleter> up_bad_del(new int(1));
    std::thread t_bad_del([p = std::move(up_bad_del)]() { (void)p; }); // expected-warning {{non-Send type transferred across thread boundary}}
    t_bad_del.join();

    // Moving a unique_ptr whose pointee embeds a raw pointer to non-Sync IS rejected.
    std::unique_ptr<UniquePtrSharingWrapper> up_bad_wrap(new UniquePtrSharingWrapper{});
    std::thread t_bad_wrap([p = std::move(up_bad_wrap)]() { (void)p; }); // expected-warning {{non-Sync type shared across thread boundary}}
    t_bad_wrap.join();
}

// ===========================================================================
// Check (b): std::atomic memory_order misuse
// ===========================================================================

template <std::memory_order Order>
int template_load(std::atomic<int>& a) {
    return a.load(Order); // expected-warning {{invalid memory_order for atomic load}}
}

void test_atomic_memory_order_positive(std::atomic<int>& a) {
    int expected = 0;

    // Invalid load orders (both scoped enum and memory_order_* constants)
    (void)a.load(std::memory_order::release); // expected-warning {{invalid memory_order for atomic load}}
    (void)a.load(std::memory_order::acq_rel); // expected-warning {{invalid memory_order for atomic load}}
    (void)a.load(std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    (void)a.load(std::memory_order_acq_rel); // expected-warning {{invalid memory_order for atomic load}}
    (void)template_load<std::memory_order::release>(a);

    // Invalid store orders
    a.store(1, std::memory_order::consume); // expected-warning {{invalid memory_order for atomic store}}
    a.store(1, std::memory_order::acquire); // expected-warning {{invalid memory_order for atomic store}}
    a.store(1, std::memory_order::acq_rel); // expected-warning {{invalid memory_order for atomic store}}
    a.store(1, std::memory_order_acquire); // expected-warning {{invalid memory_order for atomic store}}

    // Invalid compare_exchange failure orders (release / acq_rel illegal in all C++ standards)
    (void)a.compare_exchange_weak(expected, 1, std::memory_order::acq_rel, std::memory_order::release); // expected-warning {{invalid failure memory_order for atomic compare_exchange}}
    (void)a.compare_exchange_strong(expected, 1, std::memory_order::seq_cst, std::memory_order::acq_rel); // expected-warning {{invalid failure memory_order for atomic compare_exchange}}
    (void)a.compare_exchange_weak(expected, 1, std::memory_order_relaxed, std::memory_order_release); // expected-warning {{invalid failure memory_order for atomic compare_exchange}}

    // std::atomic_ref inheriting methods from std::__atomic_ref
    int ref_target = 0;
    std::atomic_ref<int> aref(ref_target);
    (void)aref.load(std::memory_order::release); // expected-warning {{invalid memory_order for atomic load}}
    aref.store(1, std::memory_order::acquire); // expected-warning {{invalid memory_order for atomic store}}
    (void)aref.compare_exchange_weak(expected, 1, std::memory_order::acq_rel, std::memory_order::release); // expected-warning {{invalid failure memory_order for atomic compare_exchange}}

    // Relaxed atomic_thread_fence
    std::atomic_thread_fence(std::memory_order::relaxed); // expected-warning {{relaxed atomic_thread_fence has no synchronization effect}}
    std::atomic_thread_fence(std::memory_order_relaxed); // expected-warning {{relaxed atomic_thread_fence has no synchronization effect}}
}

void test_atomic_memory_order_negative(std::atomic<int>& a, std::memory_order runtime_ord) {
    int expected = 0;

    // Valid load orders
    (void)a.load();
    (void)a.load(std::memory_order::relaxed);
    (void)a.load(std::memory_order::consume);
    (void)a.load(std::memory_order::acquire);
    (void)a.load(std::memory_order::seq_cst);
    (void)a.load(runtime_ord);

    // Valid store orders
    a.store(1);
    a.store(1, std::memory_order::relaxed);
    a.store(1, std::memory_order::release);
    a.store(1, std::memory_order::seq_cst);

    // Valid compare_exchange orders (including C++17+ P0418R2 stronger failure orders)
    (void)a.compare_exchange_weak(expected, 1, std::memory_order::acq_rel);
    (void)a.compare_exchange_weak(expected, 1, std::memory_order::acq_rel, std::memory_order::acquire);
    (void)a.compare_exchange_strong(expected, 1, std::memory_order::seq_cst, std::memory_order::relaxed);
    (void)a.compare_exchange_strong(expected, 1, std::memory_order::release, std::memory_order::relaxed);
    (void)a.compare_exchange_weak(expected, 1, std::memory_order::relaxed, std::memory_order::relaxed);
    (void)a.compare_exchange_weak(expected, 1, std::memory_order::relaxed, std::memory_order::acquire);
    (void)a.compare_exchange_strong(expected, 1, std::memory_order::acquire, std::memory_order::seq_cst);
    (void)a.compare_exchange_weak(expected, 1, std::memory_order_release, std::memory_order_seq_cst);

    // Valid atomic_ref orders
    int ref_target = 0;
    std::atomic_ref<int> aref(ref_target);
    (void)aref.load(std::memory_order::acquire);
    aref.store(1, std::memory_order::release);
    (void)aref.compare_exchange_weak(expected, 1, std::memory_order::relaxed, std::memory_order::acquire);

    // Valid fences
    std::atomic_thread_fence(std::memory_order::acquire);
    std::atomic_thread_fence(std::memory_order::release);
    std::atomic_thread_fence(std::memory_order::acq_rel);
    std::atomic_thread_fence(std::memory_order::seq_cst);
}

// ===========================================================================
// Check (c): Signal handler async-signal-safety (CWE-479)
// ===========================================================================

std::mutex g_sig_mtx;
pthread_mutex_t g_pmtx;
volatile int g_sig_flag = 0;

void depth4_leaf() {
    free(nullptr);
}
void depth3_mid() { depth4_leaf(); }
void depth2_mid() { depth3_mid(); }
void depth1_mid() { depth2_mid(); }

void depth5_leaf() {
    puts("too deep");
}
void depth4_safe_limit() { depth5_leaf(); }
void depth3_safe_limit() { depth4_safe_limit(); }
void depth2_safe_limit() { depth3_safe_limit(); }
void depth1_safe_limit() { depth2_safe_limit(); }

SAFECPP_SIGNAL_HANDLER void annotated_bad_handler(int) {
    printf("signal!\n"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    void* p = malloc(16); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    free(p); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    int* q = new int(1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    delete q; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_sig_mtx.lock(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_sig_mtx.unlock(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    pthread_mutex_lock(&g_pmtx); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    depth1_mid(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    depth1_safe_limit(); // depth 5 exceeds max depth 4: no warning
}

void registered_via_signal_bad(int);
void registered_via_sa_handler_bad(int) {
    syslog(1, "boom"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    exit(1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void registered_via_sa_sigaction_bad(int, siginfo_t*, void*) {
    std::lock_guard<std::mutex> g(g_sig_mtx); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void registered_via_init_list_bad(int) {
    puts("init list handler"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void recursive_safe_helper(int n) {
    if (n > 0) recursive_safe_helper(n - 1);
}

SAFECPP_SIGNAL_HANDLER void safe_signal_handler(int) {
    g_sig_flag = 1;
    recursive_safe_helper(3);
    const char msg[] = "sig\n";
    (void)write(2, msg, sizeof(msg) - 1);
    _exit(1);
}

void register_signals() {
    signal(2, registered_via_signal_bad);
    struct sigaction sa{};
    sa.sa_handler = registered_via_sa_handler_bad;
    struct sigaction sa2{};
    sa2.sa_sigaction = registered_via_sa_sigaction_bad;
    struct sigaction sa3 = { .sa_handler = registered_via_init_list_bad, .sa_sigaction = nullptr, .sa_flags = 0 };
    (void)sa;
    (void)sa2;
    (void)sa3;
}

// Forward-declared signal handler defined after registration
void registered_via_signal_bad(int) {
    (void)strerror(1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

struct UnsafeCleanup {
    ~UnsafeCleanup() { puts("unsafe"); }
};

struct CtorUnsafeCleanup {
    CtorUnsafeCleanup() noexcept {}
    ~CtorUnsafeCleanup() { puts("unsafe"); }
};

struct DerivedUnsafeCleanup : UnsafeCleanup {};

struct MemberUnsafeCleanup {
    UnsafeCleanup inner;
};

struct SafeOuterWithUnsafeMember {
    UnsafeCleanup inner;
    ~SafeOuterWithUnsafeMember() { g_sig_flag = 1; }
};

struct SafeCleanup {
    ~SafeCleanup() { g_sig_flag = 1; }
};

struct CtorSafeCleanup {
    CtorSafeCleanup() noexcept {}
    ~CtorSafeCleanup() { g_sig_flag = 1; }
};

struct SafeOuterCleanup {
    SafeCleanup inner;
};

void helper_with_unsafe_dtor() {
    UnsafeCleanup c;
}

void helper_with_safe_dtor() {
    SafeCleanup c;
}

SAFECPP_SIGNAL_HANDLER void signal_handler_implicit_dtor_bad(int) {
    UnsafeCleanup c; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    UnsafeCleanup c_elided = UnsafeCleanup{}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)UnsafeCleanup{}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    CtorUnsafeCleanup{}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    const UnsafeCleanup& cr = UnsafeCleanup{}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)cr;
    UnsafeCleanup arr[2]; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    DerivedUnsafeCleanup dc; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    MemberUnsafeCleanup mc; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)MemberUnsafeCleanup{}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    SafeOuterWithUnsafeMember sm; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    helper_with_unsafe_dtor(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::unique_ptr<int> up; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

SAFECPP_SIGNAL_HANDLER void signal_handler_implicit_dtor_ok(int) {
    SafeCleanup sc;
    SafeCleanup sc_elided = SafeCleanup{};
    (void)SafeCleanup{};
    CtorSafeCleanup{};
    const SafeCleanup& scr = SafeCleanup{};
    (void)scr;
    SafeCleanup sarr[2];
    SafeOuterCleanup soc;
    (void)SafeOuterCleanup{};
    helper_with_safe_dtor();
}

struct CtorMemberInitUnsafe {
    int n;
    CtorMemberInitUnsafe() : n(puts("unsafe")) {}
};

struct CtorOutOfLineUnsafe {
    int n;
    CtorOutOfLineUnsafe();
};

struct SafeBaseInit {
    int v;
    SafeBaseInit(int x) : v(x) {}
};

struct CtorBaseArgUnsafe : SafeBaseInit {
    CtorBaseArgUnsafe() : SafeBaseInit(puts("unsafe")) {}
};

struct DerivedExplicitBaseUnsafe : CtorMemberInitUnsafe {
    DerivedExplicitBaseUnsafe() : CtorMemberInitUnsafe() {}
};

struct DerivedImplicitBaseUnsafe : CtorMemberInitUnsafe {};

struct OuterMemberCtorUnsafe {
    CtorMemberInitUnsafe inner;
};

struct DelegTargetUnsafe {
    DelegTargetUnsafe(int) { puts("unsafe"); }
    DelegTargetUnsafe() : DelegTargetUnsafe(1) {}
};

struct DelegArgUnsafe {
    int n;
    DelegArgUnsafe(int x) : n(x) {}
    DelegArgUnsafe() : DelegArgUnsafe(puts("unsafe")) {}
};

struct InheritedBaseUnsafe {
    int n;
    InheritedBaseUnsafe(int x) : n(x + puts("unsafe")) {}
};

struct InheritedCtorUnsafe : InheritedBaseUnsafe {
    using InheritedBaseUnsafe::InheritedBaseUnsafe;
};

struct DefaultInitImplicitUnsafe {
    int n = puts("unsafe");
};

struct DefaultInitUserCtorUnsafe {
    int n = puts("unsafe");
    DefaultInitUserCtorUnsafe() {}
};

struct DefaultInitDefaultedUnsafe {
    int n = puts("unsafe");
    DefaultInitDefaultedUnsafe() = default;
};

struct AggDefaultInitUnsafe {
    int a = puts("unsafe");
    int b;
};

struct CtorInitTempDtorUnsafe {
    int n;
    CtorInitTempDtorUnsafe() : n(((void)UnsafeCleanup{}, 1)) {}
};

void helper_ctor_init_unsafe() {
    CtorMemberInitUnsafe i;
    (void)i;
}

void helper_unsafe_default_arg(int n = puts("unsafe")) {
    (void)n;
}

struct CtorMemberInitSafe {
    int n;
    CtorMemberInitSafe() : n(1) {}
};

struct DerivedSafeInit : CtorMemberInitSafe {
    DerivedSafeInit() : CtorMemberInitSafe() {}
};

struct DelegSafe {
    int n;
    DelegSafe(int x) : n(x) {}
    DelegSafe() : DelegSafe(1) {}
};

struct DefaultInitSafe {
    int n = 42;
};

struct DefaultInitUserCtorSafe {
    int n = 42;
    DefaultInitUserCtorSafe() {}
};

struct OverrideDefaultInitSafe {
    int n = puts("unsafe");
    OverrideDefaultInitSafe() : n(1) {}
};

struct AggDefaultInitSafe {
    int a = 1;
    int b;
};

void helper_safe_default_arg(int n = 7) {
    (void)n;
}

SAFECPP_SIGNAL_HANDLER void signal_handler_ctor_init_bad(int) {
    CtorMemberInitUnsafe c1; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)CtorMemberInitUnsafe{}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    CtorOutOfLineUnsafe c2; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    CtorBaseArgUnsafe c3; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    DerivedExplicitBaseUnsafe c4; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    DerivedImplicitBaseUnsafe c5; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    OuterMemberCtorUnsafe c6; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    DelegTargetUnsafe c7; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    DelegArgUnsafe c8; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    InheritedCtorUnsafe c9(1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    DefaultInitImplicitUnsafe c10; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    DefaultInitUserCtorUnsafe c11; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    DefaultInitDefaultedUnsafe c12; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    AggDefaultInitUnsafe c13{.b = 1}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    AggDefaultInitUnsafe c14{}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    CtorMemberInitUnsafe c15[2] = {}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    CtorInitTempDtorUnsafe c16; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    helper_ctor_init_unsafe(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    helper_unsafe_default_arg(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)c1; (void)c2; (void)c3; (void)c4; (void)c5; (void)c6; (void)c7; (void)c8;
    (void)c9; (void)c10; (void)c11; (void)c12; (void)c13; (void)c14; (void)c15; (void)c16;
}

// Out-of-line constructor defined after the signal handler.
CtorOutOfLineUnsafe::CtorOutOfLineUnsafe() : n(puts("unsafe")) {}

SAFECPP_SIGNAL_HANDLER void signal_handler_ctor_init_ok(int) {
    CtorMemberInitSafe s1;
    DerivedSafeInit s2;
    DelegSafe s3;
    DefaultInitSafe s4;
    DefaultInitUserCtorSafe s5;
    OverrideDefaultInitSafe s6;
    AggDefaultInitSafe s7{.b = 2};
    AggDefaultInitUnsafe s8{1, 2};
    helper_safe_default_arg();
    helper_unsafe_default_arg(1);
    (void)s1; (void)s2; (void)s3; (void)s4; (void)s5; (void)s6; (void)s7; (void)s8;
}

struct UnsafeCopyCtor {
    UnsafeCopyCtor() noexcept = default;
    UnsafeCopyCtor(const UnsafeCopyCtor&) { puts("unsafe copy"); }
    void capture_star_this_bad() {
        auto task = [*this] {};
        (void)task;
    }
    void capture_this_ok() {
        auto task = [this] { (void)this; };
        (void)task;
    }
};

struct UnsafeMoveCtor {
    UnsafeMoveCtor() noexcept = default;
    UnsafeMoveCtor(UnsafeMoveCtor&&) { puts("unsafe move"); }
};

struct SafeCopyCtor {
    SafeCopyCtor() noexcept = default;
    SafeCopyCtor(const SafeCopyCtor&) noexcept { g_sig_flag = 1; }
};

void helper_lambda_capture_init_unsafe() {
    auto task = [n = puts("unsafe")] {};
    (void)task;
}

void helper_lambda_capture_init_safe() {
    auto task = [n = 1] { puts("never called"); (void)n; };
    (void)task;
}

SAFECPP_SIGNAL_HANDLER void signal_handler_lambda_capture_init_bad(int) {
    UnsafeCopyCtor uc;
    UnsafeMoveCtor um;
    auto l1 = [n = puts("unsafe")] {}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto l2 = [n = (depth1_mid(), 1)] {}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto l3 = [uc] {}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto l4 = [=] { (void)uc; }; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto l5 = [m = std::move(um)] {}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    uc.capture_star_this_bad(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto l6 = [c = CtorMemberInitUnsafe{}] {}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto l7 = [n = ((void)UnsafeCleanup{}, 1)] {}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto l8 = [c = UnsafeCleanup{}] {}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)[c = UnsafeCleanup{}] {}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto l9 = [inner = [n = puts("unsafe")] {}] {}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto l10 = [n = [] { return puts("unsafe"); }()] {}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto l11 = [n = ((void)[c = UnsafeCleanup{}] {}, 1)] {}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    helper_lambda_capture_init_unsafe(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto l12 = [] { auto inner = [n = puts("unsafe")] {}; (void)inner; };
    l12(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)l1; (void)l2; (void)l3; (void)l4; (void)l5; (void)l6;
    (void)l7; (void)l8; (void)l9; (void)l10; (void)l11;
}

SAFECPP_SIGNAL_HANDLER void signal_handler_lambda_capture_init_ok(int) {
    UnsafeCopyCtor uc;
    UnsafeMoveCtor um;
    SafeCopyCtor sc;
    auto ok1 = [] { puts("never called"); };
    auto ok2 = [n = 42] { puts("never called"); (void)n; };
    auto ok3 = [&uc, &um] { (void)uc; (void)um; };
    uc.capture_this_ok();
    auto ok4 = [sc] {};
    auto ok5 = [c = SafeCleanup{}] {};
    auto ok6 = [inner = [] { puts("uninvoked inner"); }] {};
    auto ok7 = [] { auto inner = [n = puts("uninvoked outer")] {}; (void)inner; };
    helper_lambda_capture_init_safe();
    (void)ok1; (void)ok2; (void)ok3; (void)ok4; (void)ok5; (void)ok6; (void)ok7;
}

// ===========================================================================
// Check (d): Mutex / Lock misuse
// ===========================================================================

struct MutexHolder {
    std::mutex mu;
    std::shared_mutex smu;

    void temp_locks_bad(bool cond, std::mutex& other) {
        std::lock_guard<std::mutex>{mu}; // expected-warning {{unnamed temporary lock guard is immediately destroyed}}
        std::lock_guard{mu}; // expected-warning {{unnamed temporary lock guard is immediately destroyed}}
        std::lock_guard<std::mutex>(this->mu); // expected-warning {{unnamed temporary lock guard is immediately destroyed}}
        std::unique_lock<std::mutex>{mu}; // expected-warning {{unnamed temporary lock guard is immediately destroyed}}
        std::scoped_lock<std::mutex>{mu}; // expected-warning {{unnamed temporary lock guard is immediately destroyed}}
        std::scoped_lock(mu, other); // expected-warning {{unnamed temporary lock guard is immediately destroyed}}
        std::shared_lock<std::shared_mutex>{smu}; // expected-warning {{unnamed temporary lock guard is immediately destroyed}}
        if (cond)
            std::lock_guard<std::mutex>{mu}; // expected-warning {{unnamed temporary lock guard is immediately destroyed}}
    }

    void member_mutex_double_lock_bad() {
        mu.lock();
        this->mu.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        mu.unlock();
    }

    void named_locks_ok() {
        std::lock_guard<std::mutex> g1(mu);
        do_work();
        {
            std::shared_lock<std::shared_mutex> g2(smu);
            do_work();
        }
    }
};

std::unique_lock<std::mutex> return_lock_ok(std::mutex& m) {
    return std::unique_lock<std::mutex>(m);
}

void consume_lock(std::unique_lock<std::mutex>) {}

void pass_temp_lock_ok(std::mutex& m) {
    consume_lock(std::unique_lock<std::mutex>(m));
}

void cfg_leak_fallthrough_bad(std::mutex& m) {
    m.lock();
    do_work();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_leak_early_return_bad(std::mutex& m, bool err) {
    m.lock();
    if (err) {
        return; // expected-warning {{mutex locked without matching unlock on exit path}}
    }
    do_work();
    m.unlock();
}

void cfg_double_lock_bad(std::mutex& m) {
    m.lock();
    do_work();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void cfg_conditional_double_lock_bad(std::mutex& m, bool c) {
    if (c) {
        m.lock();
    }
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void cfg_try_lock_leak_bad(std::mutex& m) {
    if (m.try_lock()) {
        do_work();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_noreturn_ok(std::mutex& m, bool bad) {
    m.lock();
    if (bad) {
        fatal_abort();
    }
    do_work();
    m.unlock();
}

void cfg_balanced_ok(std::mutex& m, std::mutex& m2) {
    m.lock();
    m2.lock();
    do_work();
    m2.unlock();
    m.unlock();

    m.lock();
    do_work();
    m.unlock();
}

void cfg_loop_balanced_ok(std::mutex& m, int n) {
    for (int i = 0; i < n; ++i) {
        m.lock();
        do_work();
        m.unlock();
    }
}

void cfg_try_lock_ok(std::mutex& m) {
    if (m.try_lock()) {
        do_work();
        m.unlock();
    }
    bool acquired = m.try_lock();
    if (acquired) {
        do_work();
        m.unlock();
    }
    if (!m.try_lock()) {
        return;
    }
    do_work();
    m.unlock();
}

void cfg_try_lock_single_if_ok(std::mutex& m) {
    if (m.try_lock()) {
        m.unlock();
    }
}

void cfg_try_lock_while_ok(std::mutex& m) {
    while (!m.try_lock()) {
        do_work();
    }
    m.unlock();
}

void cfg_try_lock_discarded_bad(std::mutex& m) {
    (void)m.try_lock();
    do_work();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_try_lock_untested_bool_bad(std::mutex& m) {
    bool ok = m.try_lock();
    (void)ok;
    do_work();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_try_lock_discarded_return_bad(std::mutex& m) {
    (void)m.try_lock();
    return; // expected-warning {{mutex locked without matching unlock on exit path}}
}

void cfg_try_lock_negated_fallthrough_bad(std::mutex& m) {
    if (!m.try_lock()) {
        return;
    }
    do_work();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_try_lock_then_lock_bad(std::mutex& m) {
    (void)m.try_lock();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void cfg_adopt_lock_ok(std::mutex& m) {
    m.lock();
    std::lock_guard<std::mutex> guard(m, std::adopt_lock);
    do_work();
}

void cfg_adopt_lock_early_return_ok(std::mutex& m, bool err) {
    m.lock();
    std::lock_guard<std::mutex> guard(m, std::adopt_lock);
    if (err) {
        return;
    }
    do_work();
}

void cfg_adopt_lock_after_scope_ok(std::mutex& m) {
    m.lock();
    {
        std::lock_guard<std::mutex> guard(m, std::adopt_lock);
        do_work();
    }
    m.lock();
    do_work();
    m.unlock();
}

void cfg_adopt_lock_double_lock_bad(std::mutex& m) {
    m.lock();
    std::lock_guard<std::mutex> guard(m, std::adopt_lock);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void cfg_adopt_unique_lock_double_lock_bad(std::mutex& m) {
    m.lock();
    std::unique_lock<std::mutex> guard(m, std::adopt_lock);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void cfg_adopt_unique_lock_method_double_lock_bad(std::mutex& m) {
    m.lock();
    std::unique_lock<std::mutex> guard(m, std::adopt_lock);
    guard.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void cfg_adopt_unique_lock_unlock_then_relock_ok(std::mutex& m) {
    m.lock();
    std::unique_lock<std::mutex> guard(m, std::adopt_lock);
    guard.unlock();
    m.lock();
    do_work();
    m.unlock();
}

void cfg_adopt_unique_lock_conditional_unlock_ok(std::mutex& m, bool cond) {
    m.lock();
    std::unique_lock<std::mutex> guard(m, std::adopt_lock);
    if (cond) {
        guard.unlock();
    }
    do_work();
}

void cfg_adopt_unique_lock_unlock_then_leak_bad(std::mutex& m) {
    m.lock();
    std::unique_lock<std::mutex> guard(m, std::adopt_lock);
    guard.unlock();
    m.lock();
    do_work();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_adopt_unique_lock_release_leak_bad(std::mutex& m) {
    m.lock();
    std::unique_lock<std::mutex> guard(m, std::adopt_lock);
    (void)guard.release();
    do_work();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_adopt_unique_lock_conditional_release_leak_bad(std::mutex& m, bool cond) {
    m.lock();
    std::unique_lock<std::mutex> guard(m, std::adopt_lock);
    if (cond) {
        (void)guard.release();
    }
    do_work();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_adopt_unique_lock_release_manual_unlock_ok(std::mutex& m) {
    m.lock();
    std::unique_lock<std::mutex> guard(m, std::adopt_lock);
    (void)guard.release();
    do_work();
    m.unlock();
}

void cfg_adopt_unique_lock_release_double_lock_bad(std::mutex& m) {
    m.lock();
    std::unique_lock<std::mutex> guard(m, std::adopt_lock);
    (void)guard.release();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

std::unique_lock<std::mutex> cfg_adopt_unique_lock_return_ok(std::mutex& m) {
    m.lock();
    std::unique_lock<std::mutex> guard(m, std::adopt_lock);
    return guard;
}

void cfg_recursive_mutex_ok(std::recursive_mutex& rm) {
    rm.lock();
    rm.lock();
    do_work();
    rm.unlock();
    rm.unlock();
}

void cfg_recursive_mutex_depth3_ok(std::recursive_mutex& rm) {
    rm.lock();
    rm.lock();
    rm.lock();
    do_work();
    rm.unlock();
    rm.unlock();
    rm.unlock();
}

void cfg_recursive_mutex_conditional_balanced_ok(std::recursive_mutex& rm, bool cond) {
    rm.lock();
    if (cond) {
        rm.lock();
        do_work();
        rm.unlock();
    }
    rm.unlock();
}

void cfg_recursive_mutex_try_lock_nested_ok(std::recursive_mutex& rm) {
    rm.lock();
    if (rm.try_lock()) {
        do_work();
        rm.unlock();
    }
    rm.unlock();
}

void cfg_recursive_mutex_loop_balanced_ok(std::recursive_mutex& rm, int n) {
    for (int i = 0; i < n; ++i) {
        rm.lock();
        do_work();
        rm.unlock();
    }
}

void cfg_recursive_timed_mutex_ok(std::recursive_timed_mutex& rtm) {
    rtm.lock();
    rtm.lock();
    do_work();
    rtm.unlock();
    rtm.unlock();
}

void cfg_recursive_mutex_leak_bad(std::recursive_mutex& rm) {
    rm.lock();
    do_work();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_recursive_mutex_single_unlock_bad(std::recursive_mutex& rm) {
    rm.lock();
    rm.lock();
    do_work();
    rm.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_recursive_timed_mutex_single_unlock_bad(std::recursive_timed_mutex& rtm) {
    rtm.lock();
    rtm.lock();
    rtm.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_recursive_mutex_triple_lock_double_unlock_bad(std::recursive_mutex& rm) {
    rm.lock();
    rm.lock();
    rm.lock();
    rm.unlock();
    rm.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_recursive_mutex_early_return_partial_unlock_bad(std::recursive_mutex& rm, bool err) {
    rm.lock();
    rm.lock();
    if (err) {
        rm.unlock();
        return; // expected-warning {{mutex locked without matching unlock on exit path}}
    }
    rm.unlock();
    rm.unlock();
}

void cfg_recursive_mutex_conditional_nested_leak_bad(std::recursive_mutex& rm, bool cond) {
    rm.lock();
    if (cond) {
        rm.lock();
    }
    rm.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_recursive_mutex_adopt_partial_bad(std::recursive_mutex& rm) {
    rm.lock();
    rm.lock();
    std::lock_guard<std::recursive_mutex> guard(rm, std::adopt_lock);
    do_work();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_recursive_mutex_try_lock_nested_leak_bad(std::recursive_mutex& rm) {
    rm.lock();
    if (rm.try_lock()) {
        do_work();
    }
    rm.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_generic_lambda(std::atomic<int>& a, std::mutex& m) {
    auto glam = [](auto& atom, auto& mtx) {
        (void)atom.load(std::memory_order::release); // expected-warning {{invalid memory_order for atomic load}}
        std::lock_guard<std::mutex>{mtx}; // expected-warning {{unnamed temporary lock guard is immediately destroyed}}
        mtx.lock();
        do_work();
    }; // expected-warning {{mutex locked without matching unlock on exit path}}
    glam(a, m);
}

// ===========================================================================
// Round 6 regressions:
// 1. Recursive lambda-valued captures (stack escapes, NotSend, NotSync)
// 2. Local reference/pointer mutex aliases and RAII lock guards
// 3. Unevaluated operands in signal-safety scanning
// ===========================================================================

void test_nested_lambda_capture_positive() {
    int x = 0;
    int* local_ptr = &x;
    auto task = [&x] { ++x; };
    auto task2 = [task] { task(); };
    auto copy_task = task;
    auto ptr_task = [local_ptr] { (void)local_ptr; };
    auto rw_task = [r = std::ref(x)] { ++r.get(); };

    // Detached thread capturing a stack-capturing lambda by value, copy/move, or init-capture.
    std::thread([task] { task(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([=] { task(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread(task2).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread(std::move(task2)).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([t = [&x] { ++x; }] { t(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([t = task] { t(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([t = std::move(copy_task)] { t(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([ptr_task] { ptr_task(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([rw_task] { rw_task(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    custom_spawn([task2] { task2(); }); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Functor struct or shared_ptr wrapping a stack-capturing lambda on a detached thread.
    struct LambdaWrap {
        decltype(task) fn;
        void operator()() const { fn(); }
    };
    LambdaWrap wrap{task};
    std::thread(wrap).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([wrap] { wrap(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::shared_ptr<decltype(task)> sp_task(new decltype(task)(task));
    std::thread([sp_task] { (*sp_task.ptr)(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Nested lambda capturing NotSend or NotSync (even on joined threads).
    ThreadLocalHandle h{};
    UnsafeCell cell{};
    std::shared_ptr<UnsafeCell> sp_cell(new UnsafeCell{});
    auto ns_task = [h] { (void)h; };
    auto nsync_ref_task = [&cell] { ++cell.value; };
    auto nsync_ptr_task = [p = &cell] { ++p->value; };
    auto nsync_rw_task = [r = std::ref(cell)] { ++r.get().value; };
    auto nsync_sp_task = [sp_cell] { (void)sp_cell; };

    std::thread tj1([ns_task] { ns_task(); }); // expected-warning {{non-Send type transferred across thread boundary}}
    tj1.join();
    std::thread tj2([nsync_ref_task] { nsync_ref_task(); }); // expected-warning {{non-Sync type shared across thread boundary}}
    tj2.join();
    std::thread tj3([nsync_ptr_task] { nsync_ptr_task(); }); // expected-warning {{non-Sync type shared across thread boundary}}
    tj3.join();
    std::thread tj4([nsync_rw_task] { nsync_rw_task(); }); // expected-warning {{non-Sync type shared across thread boundary}}
    tj4.join();
    std::thread tj5([nsync_sp_task] { nsync_sp_task(); }); // expected-warning {{non-Sync type shared across thread boundary}}
    tj5.join();
    std::thread tj6([&nsync_ref_task] { nsync_ref_task(); }); // expected-warning {{non-Sync type shared across thread boundary}}
    tj6.join();
}

void test_nested_lambda_capture_negative(int& param_ref) {
    int x = 0;
    static int static_x = 0;
    auto local_ref_task = [&x] { ++x; };
    auto local_ref_task2 = [local_ref_task] { local_ref_task(); };
    auto val_task = [x] { (void)x; };
    auto val_task2 = [val_task] { val_task(); };
    auto static_task = [&sr = static_x] { ++sr; };
    auto static_ptr_task = [sp = &static_x] { ++(*sp); };
    auto global_task = [&gr = g_ref_wrapper_target] { ++gr; };
    auto global_rw_task = [r = std::ref(g_ref_wrapper_target)] { ++r.get(); };
    auto param_task = [&param_ref] { ++param_ref; };

    // Joined std::thread and std::jthread with nested stack-capturing lambdas are safe.
    std::thread t1([local_ref_task] { local_ref_task(); });
    t1.join();
    std::thread t2(local_ref_task2);
    t2.join();
    std::jthread jt([local_ref_task] { local_ref_task(); });

    // Detached threads with value/static/global/param-ref nested lambdas are safe.
    std::thread([val_task] { val_task(); }).detach();
    std::thread(val_task2).detach();
    std::thread([t = [x] { (void)x; }] { t(); }).detach();
    std::thread([static_task] { static_task(); }).detach();
    std::thread([static_ptr_task] { static_ptr_task(); }).detach();
    std::thread([global_task] { global_task(); }).detach();
    std::thread([global_rw_task] { global_rw_task(); }).detach();
    std::thread([param_task] { param_task(); }).detach();
}

struct AliasInner {
    std::mutex m;
};

struct AliasOuter {
    AliasInner inner;
    std::mutex m;
    mutable std::mutex mm;

    void member_alias_ok() {
        auto& alias = m;
        this->m.lock();
        alias.unlock();
    }

    void member_alias_double_lock_bad() {
        auto& alias = this->m;
        m.lock();
        alias.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }
};

std::mutex& get_external_mutex();

void cfg_mutex_alias_ok(std::mutex& m,
                        std::mutex& m2,
                        std::recursive_mutex& rm,
                        std::mutex* mptr,
                        AliasOuter& outer,
                        AliasOuter* outer_ptr) {
    // Balanced lock/unlock through local reference alias (both orders).
    auto& alias = m;
    m.lock();
    alias.unlock();
    alias.lock();
    m.unlock();

    // Chained references and const_cast on const reference.
    auto& r1 = m;
    auto& r2 = r1;
    const auto& r3 = r2;
    m.lock();
    const_cast<std::mutex&>(r3).unlock();

    // Member, nested member, const struct ref, pointer deref, and unmutated pointer aliases.
    auto& mem_alias = outer.m;
    outer.m.lock();
    mem_alias.unlock();

    auto& inner_alias = outer.inner;
    inner_alias.m.lock();
    outer.inner.m.unlock();

    const auto& const_outer = outer;
    outer.mm.lock();
    const_outer.mm.unlock();

    auto& ptr_ref = *mptr;
    mptr->lock();
    ptr_ref.unlock();

    auto& outer_ptr_mem = outer_ptr->m;
    (*outer_ptr).m.lock();
    outer_ptr_mem.unlock();

    std::mutex* p = &m;
    m.lock();
    p->unlock();

    std::mutex* const cp = std::addressof(m);
    (*cp).lock();
    m.unlock();

    // Mutated local pointer reassigned to a different mutex must not falsely alias m.
    std::mutex* mp = &m;
    mp = &m2;
    m.lock();
    mp->lock();
    mp->unlock();
    m.unlock();

    // Distinct reference parameters remain distinct keys.
    m.lock();
    m2.lock();
    m2.unlock();
    m.unlock();
    {
        std::scoped_lock sl_distinct(m, m2);
        (void)sl_distinct;
    }

    // Fallback when reference initializer is not a resolvable variable/member expression.
    auto& ext1 = get_external_mutex();
    auto& ext2 = ext1;
    ext1.lock();
    ext2.unlock();

    // RAII lock guards and try_lock through local reference aliases.
    {
        std::lock_guard<std::mutex> lk(alias);
        (void)lk;
    }
    {
        m.lock();
        std::lock_guard<std::mutex> lk(alias, std::adopt_lock);
        (void)lk;
    }
    {
        m.lock();
        std::unique_lock<std::mutex> ul(alias, std::adopt_lock);
        (void)ul;
    }
    {
        std::unique_lock<std::mutex> ul(alias);
        ul.unlock();
        m.lock();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> ul(alias);
        (void)ul.release();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> ul(alias, std::defer_lock);
        m.lock();
        m.unlock();
        (void)ul;
    }
    {
        std::unique_lock<std::mutex> ul(alias, std::defer_lock);
        if (ul.try_lock()) {
            do_work();
        }
    }
    {
        std::unique_lock<std::mutex> ul(alias, std::try_to_lock);
        (void)ul;
    }
    {
        m.lock();
        std::scoped_lock sl(std::adopt_lock, alias);
        (void)sl;
    }
    {
        auto& rm_alias = rm;
        std::scoped_lock sl_rec(rm, rm_alias);
        (void)sl_rec;
    }
    if (alias.try_lock()) {
        m.unlock();
    }
    bool ok = alias.try_lock();
    if (ok) {
        m.unlock();
    }
}

void cfg_mutex_alias_double_lock_bad(std::mutex& m) {
    auto& alias = m;
    m.lock();
    alias.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void cfg_mutex_chained_alias_double_lock_bad(std::mutex& m) {
    auto& r1 = m;
    auto& r2 = r1;
    m.lock();
    r2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    r2.unlock();
}

void cfg_mutex_member_alias_double_lock_bad(AliasOuter& outer) {
    auto& alias = outer.m;
    outer.m.lock();
    alias.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    outer.m.unlock();
}

void cfg_mutex_ptr_alias_double_lock_bad(std::mutex& m, std::mutex* mptr) {
    std::mutex* p = &m;
    m.lock();
    (*p).lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();

    auto& pref = *mptr;
    (*mptr).lock();
    pref.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    mptr->unlock();
}

void cfg_mutex_lock_guard_alias_double_lock_bad(std::mutex& m) {
    auto& alias = m;
    m.lock();
    std::lock_guard<std::mutex> lk(alias); // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)lk;
}

void cfg_mutex_lock_guard_then_raw_alias_bad(std::mutex& m) {
    auto& alias = m;
    std::lock_guard<std::mutex> lk(alias);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)lk;
}

void cfg_mutex_two_lock_guards_alias_bad(std::mutex& m) {
    auto& alias = m;
    std::lock_guard<std::mutex> lk1(m);
    std::lock_guard<std::mutex> lk2(alias); // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)lk1;
    (void)lk2;
}

void cfg_mutex_unique_lock_alias_double_lock_bad(std::mutex& m) {
    auto& alias = m;
    std::unique_lock<std::mutex> ul(alias);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)ul;
}

void cfg_mutex_unique_lock_defer_alias_double_lock_bad(std::mutex& m) {
    auto& alias = m;
    std::unique_lock<std::mutex> ul(alias, std::defer_lock);
    ul.lock();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void cfg_mutex_unique_lock_release_alias_leak_bad(std::mutex& m) {
    auto& alias = m;
    std::unique_lock<std::mutex> ul(alias);
    (void)ul.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_mutex_scoped_lock_alias_double_lock_bad(std::mutex& m) {
    auto& alias = m;
    std::scoped_lock sl(m, alias); // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)sl;
}

void cfg_mutex_try_lock_alias_double_lock_bad(std::mutex& m) {
    auto& alias = m;
    if (alias.try_lock()) {
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        alias.unlock();
    }
}

void cfg_mutex_try_lock_alias_leak_bad(std::mutex& m) {
    auto& alias = m;
    if (alias.try_lock()) {
        do_work();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_mutex_external_ref_leak_bad() {
    auto& ext = get_external_mutex();
    ext.lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

struct NonPolyType {
    int x = 0;
};

struct PolyType {
    virtual ~PolyType() = default;
    int x = 0;
};

NonPolyType g_non_poly;
PolyType g_poly;

NonPolyType* get_non_poly_ptr_unsafe() {
    puts("unsafe non-poly");
    return &g_non_poly;
}

PolyType* get_poly_ptr_unsafe() {
    puts("unsafe poly ptr");
    return &g_poly;
}

PolyType& get_poly_ref_unsafe() {
    puts("unsafe poly ref");
    return g_poly;
}

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wpotentially-evaluated-expression"
#pragma clang diagnostic ignored "-Wunevaluated-expression"

void helper_unevaluated_operands_safe() {
    (void)sizeof(puts("unused"));
    (void)sizeof(UnsafeCleanup{});
    (void)alignof(decltype(puts("unused")));
    (void)noexcept(puts("unused"));
    (void)noexcept(UnsafeCleanup{});
    (void)typeid(puts("unused"));
    (void)typeid(*get_non_poly_ptr_unsafe());
    (void)typeid(PolyType{});
    decltype(puts("unused")) v = 0;
    (void)v;
}

void helper_poly_typeid_unsafe() {
    (void)typeid(*get_poly_ptr_unsafe());
}

SAFECPP_SIGNAL_HANDLER void signal_handler_unevaluated_ok(int) {
    (void)sizeof(puts("unused"));
    (void)sizeof(UnsafeCleanup{});
    (void)sizeof(new int(1));
    (void)alignof(decltype(puts("unused")));
    (void)noexcept(puts("unused"));
    (void)noexcept(UnsafeCleanup{});
    (void)noexcept(depth1_mid());
    (void)typeid(puts("unused"));
    (void)typeid(NonPolyType{});
    (void)typeid(*get_non_poly_ptr_unsafe());
    (void)typeid(PolyType{});
    (void)typeid(PolyType);
    decltype(puts("unused")) x = 0;
    using UnusedAlias = decltype(puts("unused"));
    UnusedAlias ua = 0;
    decltype(UnsafeCleanup{})* uptr = nullptr;
    __typeof__(puts("unused")) ty = 0;
    bool req = requires { puts("unused"); };
    static_assert(sizeof(puts("unused")) > 0);
    helper_unevaluated_operands_safe();
    (void)x; (void)ua; (void)uptr; (void)ty; (void)req;
}

SAFECPP_SIGNAL_HANDLER void signal_handler_evaluated_typeid_and_decltype_bad(int) {
    (void)typeid(*get_poly_ptr_unsafe()); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)typeid(get_poly_ref_unsafe()); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)typeid(*(puts("evaluated"), &g_poly)); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    decltype(puts("unused")) z = puts("evaluated"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    decltype(UnsafeCleanup{}) uc; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    helper_poly_typeid_unsafe(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)z; (void)uc;
}

// ===========================================================================
// Round 7 regressions:
// 1. Transfer tracked guard ownership on unique_lock::swap / std::swap / ADL swap
// 2. Track possible ownership from try_to_lock / timed unique_lock constructors
// 3. Unwrap unary plus (and casts) when resolving signal-handler lambdas
// 4. Exclude unevaluated operands in outer ConcurrencyGateVisitor & detectors
// ===========================================================================

void cfg_unique_lock_swap_ok(std::mutex& m,
                             std::mutex& m2,
                             std::unique_lock<std::mutex>& out_param) {
    // Member a.swap(b) transfers ownership into inner-scope guard b, which unlocks m.
    {
        std::unique_lock<std::mutex> a(m);
        {
            std::unique_lock<std::mutex> b;
            a.swap(b);
        }
        m.lock();
        m.unlock();
    }
    // Reverse receiver order: empty b.swap(a).
    {
        std::unique_lock<std::mutex> a(m);
        {
            std::unique_lock<std::mutex> b;
            b.swap(a);
        }
        m.lock();
        m.unlock();
    }
    // Free std::swap(a, b) and unqualified ADL swap(a, b).
    {
        std::unique_lock<std::mutex> a(m);
        {
            std::unique_lock<std::mutex> b;
            std::swap(a, b);
        }
        m.lock();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> a(m);
        {
            std::unique_lock<std::mutex> b;
            swap(a, b);
        }
        m.lock();
        m.unlock();
    }
    // Local guard reference aliases.
    {
        std::unique_lock<std::mutex> a(m);
        auto& ra = a;
        {
            std::unique_lock<std::mutex> b;
            auto& rb = b;
            ra.swap(rb);
        }
        m.lock();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> a(m);
        auto& ra = a;
        {
            std::unique_lock<std::mutex> b;
            auto& rb = b;
            swap(ra, rb);
        }
        m.lock();
        m.unlock();
    }
    // Swapping two owning guards exchanges their tracked mutexes.
    {
        std::unique_lock<std::mutex> a(m);
        std::unique_lock<std::mutex> b(m2);
        a.swap(b);
        a.unlock();  // unlocks m2
        m2.lock();
        m2.unlock();
    }
    // Swapping out to a non-local reference parameter transfers ownership out.
    {
        std::unique_lock<std::mutex> a(m);
        a.swap(out_param);
    }
}

void cfg_unique_lock_swap_into_outer_double_lock_bad(std::mutex& m) {
    std::unique_lock<std::mutex> out;
    {
        std::unique_lock<std::mutex> in(m);
        in.swap(out);
    }
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void cfg_unique_lock_std_swap_into_outer_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> out;
    {
        std::unique_lock<std::mutex> in(m);
        std::swap(in, out);
    }
    (void)out.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_unique_lock_adl_swap_two_guards_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> a(m1);
    std::unique_lock<std::mutex> b(m2);
    swap(a, b);
    a.unlock();  // unlocks m2; b still owns m1
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void cfg_unique_lock_self_swap_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    auto& ref = a;
    a.swap(a);
    a.swap(ref);
    std::swap(a, ref);
    swap(ref, a);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void cfg_unique_lock_try_to_lock_ok(std::mutex& m,
                                    std::timed_mutex& tm,
                                    std::recursive_mutex& rm) {
    // Normal destructor cleanup unlocks any possibly-acquired mutex cleanly.
    {
        std::unique_lock<std::mutex> g(m, std::try_to_lock);
        (void)g;
    }
    // Timed try-lock constructor normal destructor cleanup.
    {
        std::unique_lock<std::timed_mutex> g(tm, 10);
        (void)g;
    }
    // Checked release + unlock via returned pointer or original mutex.
    {
        std::unique_lock<std::mutex> g(m, std::try_to_lock);
        if (g.owns_lock()) {
            auto* p = g.release();
            p->unlock();
        }
    }
    {
        std::unique_lock<std::mutex> g(m, std::try_to_lock);
        if (g) {
            (void)g.release();
            m.unlock();
        }
    }
    {
        std::unique_lock<std::mutex> g(m, std::try_to_lock);
        if (g.owns_lock()) {
            g.release()->unlock();
        }
    }
    // Calling g.lock() inside if (!g.owns_lock()) / if (!g) does not double-lock.
    {
        std::unique_lock<std::mutex> g(m, std::try_to_lock);
        if (!g.owns_lock()) {
            g.lock();
        }
    }
    {
        std::unique_lock<std::mutex> g(m, std::try_to_lock);
        if (!g) {
            g.lock();
        }
    }
    {
        std::unique_lock<std::timed_mutex> g(tm, 10);
        if (!g.owns_lock()) {
            g.lock();
        }
    }
    // Conditional raw lock/unlock on the non-owning branch.
    {
        std::unique_lock<std::mutex> g(m, std::try_to_lock);
        if (!g) {
            m.lock();
            m.unlock();
        }
    }
    // Releasing only when not owning is clean.
    {
        std::unique_lock<std::mutex> g(m, std::try_to_lock);
        if (!g.owns_lock()) {
            (void)g.release();
        }
    }
    // Saved owns_lock() bool before release().
    {
        std::unique_lock<std::mutex> g(m, std::try_to_lock);
        bool ok = g.owns_lock();
        (void)g.release();
        if (ok) {
            m.unlock();
        }
    }
    // Swapping a try_to_lock guard preserves branch refinement.
    {
        std::unique_lock<std::mutex> a(m, std::try_to_lock);
        std::unique_lock<std::mutex> b;
        a.swap(b);
        if (!b.owns_lock()) {
            b.lock();
        }
    }
    // Recursive mutex try_to_lock nested under an existing lock.
    {
        rm.lock();
        {
            std::unique_lock<std::recursive_mutex> g(rm, std::try_to_lock);
            if (g.owns_lock()) {
                (void)g.release();
                rm.unlock();
            }
        }
        rm.unlock();
    }
}

void cfg_unique_lock_try_to_lock_early_return_ok(std::mutex& m) {
    std::unique_lock<std::mutex> g(m, std::try_to_lock);
    if (!g.owns_lock()) {
        return;
    }
    auto* p = g.release();
    p->unlock();
}

void cfg_unique_lock_try_to_lock_release_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m, std::try_to_lock);
    (void)g.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_unique_lock_timed_release_leak_bad(std::timed_mutex& tm) {
    std::unique_lock<std::timed_mutex> g(tm, 10);
    (void)g.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_unique_lock_try_to_lock_move_assign_release_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g;
    g = std::unique_lock<std::mutex>(m, std::try_to_lock);
    (void)g.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_unique_lock_try_to_lock_owns_lock_double_lock_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m, std::try_to_lock);
    if (g.owns_lock()) {
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    }
}

void cfg_unique_lock_try_to_lock_bool_double_lock_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m, std::try_to_lock);
    if (g) {
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    }
}

void cfg_unique_lock_try_to_lock_unchecked_lock_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m, std::try_to_lock);
    g.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void cfg_unique_lock_try_to_lock_checked_release_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m, std::try_to_lock);
    if (g.owns_lock()) {
        (void)g.release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_unique_lock_try_to_lock_swapped_release_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m, std::try_to_lock);
    std::unique_lock<std::mutex> b;
    a.swap(b);
    (void)b.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void signal_unary_plus_lambda_bad() {
    signal(2, +[](int) {
        puts("unsafe unary plus"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    });
    signal(2, (+[](int) {
        puts("unsafe paren unary plus"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    }));
    signal(2, static_cast<sighandler_t>(+[](int) {
        puts("unsafe cast unary plus"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    }));
    auto named_lam = [](int) {
        puts("unsafe named unary plus"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    };
    signal(2, +named_lam);

    struct sigaction sa{};
    sa.sa_handler = +[](int) {
        puts("unsafe sigaction unary plus"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    };
    sa.sa_sigaction = +[](int, siginfo_t*, void*) {
        puts("unsafe sa_sigaction unary plus"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    };
    struct sigaction sa_init = {
        .sa_handler = +[](int) {
            puts("unsafe init unary plus"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        },
    };
    (void)sa;
    (void)sa_init;
}

void signal_unary_plus_lambda_ok() {
    signal(2, +[](int) { g_sig_flag = 1; });
    auto safe_lam = [](int) { g_sig_flag = 2; };
    signal(2, +safe_lam);
    struct sigaction sa{};
    sa.sa_handler = +[](int) { g_sig_flag = 3; };
    struct sigaction sa_init = { .sa_handler = +[](int) { g_sig_flag = 4; } };
    (void)sa;
    (void)sa_init;
}

void uneval_signal_not_registered(int) {
    puts("never registered as a signal handler");
}

void test_unevaluated_outer_visitor_ok(std::atomic<int>& a, std::mutex& m) noexcept(
    noexcept(a.load(std::memory_order_release))) {
    // Atomic memory_order checks in unevaluated operands must not fire.
    (void)noexcept(a.load(std::memory_order_release));
    (void)noexcept(a.store(1, std::memory_order_acquire));
    (void)noexcept(std::atomic_thread_fence(std::memory_order_relaxed));
    (void)sizeof(a.load(std::memory_order_release));
    (void)sizeof(a.load(std::memory_order::acq_rel));
    (void)alignof(decltype(a.load(std::memory_order_release)));
    (void)typeid(a.load(std::memory_order_release));
    (void)typeid(*(a.load(std::memory_order_release), &g_non_poly));
    decltype(a.load(std::memory_order_release)) v = 0;
    __typeof__(a.load(std::memory_order_release)) tv = 0;
    bool req = requires {
        a.load(std::memory_order_release);
        a.store(1, std::memory_order_acquire);
        std::atomic_thread_fence(std::memory_order_relaxed);
        std::lock_guard<std::mutex>{m};
        m.lock();
    };
    static_assert(noexcept(a.load(std::memory_order_release)));
    static_assert(sizeof(a.load(std::memory_order_release)) > 0);

    // Unevaluated thread spawn / detach / signal registration / mutex ops must not fire.
    ThreadLocalHandle h{};
    (void)noexcept(std::thread(h));
    (void)sizeof(std::thread(h));
    (void)sizeof(signal(2, uneval_signal_not_registered));
    (void)noexcept(signal(2, uneval_signal_not_registered));
    (void)noexcept(m.lock());
    (void)sizeof((m.lock(), 0));
    (void)typeid((m.lock(), 0));

    int local = 0;
    std::thread joined([&local] { ++local; });
    (void)noexcept(joined.detach());
    (void)sizeof((joined.detach(), 0));
    bool req_detach = requires { joined.detach(); };
    joined.join();

    (void)v;
    (void)tv;
    (void)req;
    (void)req_detach;
}

void test_evaluated_typeid_and_decltype_init_bad(std::atomic<int>& a, std::mutex& m) {
    (void)typeid(*(a.load(std::memory_order_release), &g_poly)); // expected-warning {{invalid memory_order for atomic load}}
    decltype(a.load(std::memory_order_release)) v =
        a.load(std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    (void)typeid(*(m.lock(), &g_poly));
    (void)v;
} // expected-warning {{mutex locked without matching unlock on exit path}}

// ===========================================================================
// Round 8 regressions:
// 1. Preserve alternative guard targets across CFG joins
// 2. Resolve constant function-pointer aliases for signal handlers
// ===========================================================================

void cfg_joined_guard_targets_ok(std::mutex& m1,
                                 std::mutex& m2,
                                 std::mutex& m3,
                                 std::recursive_mutex& rm,
                                 bool b,
                                 int mode,
                                 int n) {
    // 1. Two-branch acquisition of different mutexes released by ~g().
    {
        std::unique_lock<std::mutex> g;
        if (b) {
            g = std::unique_lock<std::mutex>(m1);
        } else {
            g = std::unique_lock<std::mutex>(m2);
        }
        do_work();
    }
    // 2. Single-branch acquisition released by ~g().
    {
        std::unique_lock<std::mutex> g;
        if (b) {
            g = std::unique_lock<std::mutex>(m1);
        }
        do_work();
    }
    // 3. Explicit g.unlock() after branch join unlocks whichever mutex was acquired.
    {
        std::unique_lock<std::mutex> g;
        if (b) {
            g = std::unique_lock<std::mutex>(m1);
        } else {
            g = std::unique_lock<std::mutex>(m2);
        }
        g.unlock();
        m1.lock();
        m1.unlock();
        m2.lock();
        m2.unlock();
    }
    // 4. Three-way branch join across three distinct mutexes.
    {
        std::unique_lock<std::mutex> g;
        if (mode == 0) {
            g = std::unique_lock<std::mutex>(m1);
        } else if (mode == 1) {
            g = std::unique_lock<std::mutex>(m2);
        } else {
            g = std::unique_lock<std::mutex>(m3);
        }
        do_work();
    }
    // 5. Move-assigning g to m3 after a join releases prior targets m1/m2 first.
    {
        std::unique_lock<std::mutex> g;
        if (b) {
            g = std::unique_lock<std::mutex>(m1);
        } else {
            g = std::unique_lock<std::mutex>(m2);
        }
        g = std::unique_lock<std::mutex>(m3);
        m1.lock();
        m1.unlock();
        m2.lock();
        m2.unlock();
    }
    // 6. Swapping a joined guard into an inner guard releases both prior targets.
    {
        std::unique_lock<std::mutex> a;
        if (b) {
            a = std::unique_lock<std::mutex>(m1);
        } else {
            a = std::unique_lock<std::mutex>(m2);
        }
        {
            std::unique_lock<std::mutex> inner;
            a.swap(inner);
        }
        m1.lock();
        m1.unlock();
        m2.lock();
        m2.unlock();
    }
    // 7. Single-branch acquisition with owns_lock()-guarded release + unlock.
    {
        std::unique_lock<std::mutex> g;
        if (b) {
            g = std::unique_lock<std::mutex>(m1);
        }
        if (g.owns_lock()) {
            auto* p = g.release();
            p->unlock();
        }
    }
    // 8. Branch releasing m1 and manually unlocking it while else owns m2.
    {
        std::unique_lock<std::mutex> g;
        if (b) {
            g = std::unique_lock<std::mutex>(m1);
            (void)g.release();
            m1.unlock();
        } else {
            g = std::unique_lock<std::mutex>(m2);
        }
    }
    // 9. Deferred lock on alternative mutexes followed by g.lock() / g.try_lock().
    {
        std::unique_lock<std::mutex> g;
        if (b) {
            g = std::unique_lock<std::mutex>(m1, std::defer_lock);
        } else {
            g = std::unique_lock<std::mutex>(m2, std::defer_lock);
        }
        g.lock();
    }
    {
        std::unique_lock<std::mutex> g;
        if (b) {
            g = std::unique_lock<std::mutex>(m1, std::defer_lock);
        } else {
            g = std::unique_lock<std::mutex>(m2, std::defer_lock);
        }
        if (g.try_lock()) {
            do_work();
        }
    }
    // 10. Conditional nested recursive_mutex guard under an outer lock.
    {
        rm.lock();
        {
            std::unique_lock<std::recursive_mutex> g;
            if (b) {
                g = std::unique_lock<std::recursive_mutex>(rm);
            }
        }
        rm.unlock();
    }
    // 11. Loop reassigning a single guard across branches.
    {
        std::unique_lock<std::mutex> g;
        for (int i = 0; i < n; ++i) {
            if (b) {
                g = std::unique_lock<std::mutex>(m1);
            } else {
                g = std::unique_lock<std::mutex>(m2);
            }
        }
    }
}

std::unique_lock<std::mutex> cfg_joined_guard_return_ok(std::mutex& m1,
                                                        std::mutex& m2,
                                                        bool b) {
    std::unique_lock<std::mutex> g;
    if (b) {
        g = std::unique_lock<std::mutex>(m1);
    } else {
        g = std::unique_lock<std::mutex>(m2);
    }
    return g;
}

void cfg_joined_guard_release_both_leak_bad(std::mutex& m1, std::mutex& m2, bool b) {
    std::unique_lock<std::mutex> g;
    if (b) {
        g = std::unique_lock<std::mutex>(m1);
    } else {
        g = std::unique_lock<std::mutex>(m2);
    }
    (void)g.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_joined_guard_release_partial_unlock_leak_bad(std::mutex& m1, std::mutex& m2, bool b) {
    std::unique_lock<std::mutex> g;
    if (b) {
        g = std::unique_lock<std::mutex>(m1);
    } else {
        g = std::unique_lock<std::mutex>(m2);
    }
    (void)g.release();
    m1.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_joined_guard_branch_release_leak_bad(std::mutex& m1, std::mutex& m2, bool b) {
    std::unique_lock<std::mutex> g;
    if (b) {
        g = std::unique_lock<std::mutex>(m1);
        (void)g.release();
    } else {
        g = std::unique_lock<std::mutex>(m2);
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_joined_guard_branch_release_then_unlock_leak_bad(std::mutex& m1,
                                                          std::mutex& m2,
                                                          bool b) {
    std::unique_lock<std::mutex> g;
    if (b) {
        g = std::unique_lock<std::mutex>(m1);
        (void)g.release();
    } else {
        g = std::unique_lock<std::mutex>(m2);
    }
    g.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_joined_guard_raw_vs_guard_leak_bad(std::mutex& m1, bool b) {
    std::unique_lock<std::mutex> g;
    if (b) {
        m1.lock();
    } else {
        g = std::unique_lock<std::mutex>(m1);
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_joined_guard_single_branch_release_leak_bad(std::mutex& m1, bool b) {
    std::unique_lock<std::mutex> g;
    if (b) {
        g = std::unique_lock<std::mutex>(m1);
    }
    (void)g.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_joined_guard_swap_then_release_leak_bad(std::mutex& m1, std::mutex& m2, bool b) {
    std::unique_lock<std::mutex> a;
    std::unique_lock<std::mutex> c;
    if (b) {
        a = std::unique_lock<std::mutex>(m1);
    } else {
        a = std::unique_lock<std::mutex>(m2);
    }
    a.swap(c);
    (void)c.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void cfg_joined_guard_double_lock_after_join_bad(std::mutex& m1, std::mutex& m2, bool b) {
    std::unique_lock<std::mutex> g;
    if (b) {
        g = std::unique_lock<std::mutex>(m1);
    } else {
        g = std::unique_lock<std::mutex>(m2);
    }
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();
}

void cfg_joined_guard_recursive_raw_vs_guard_leak_bad(std::recursive_mutex& rm, bool b) {
    rm.lock();
    {
        std::unique_lock<std::recursive_mutex> g;
        if (b) {
            g = std::unique_lock<std::recursive_mutex>(rm);
        } else {
            rm.lock();
        }
    }
    rm.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void sig_r8_unsafe_direct_alias(int) {
    puts("unsafe via constexpr alias"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void sig_r8_unsafe_chained_alias(int) {
    puts("unsafe via chained alias"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void sig_r8_unsafe_ref_alias(int) {
    puts("unsafe via const ref alias"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void sig_r8_unsafe_fn_ref_alias(int) {
    puts("unsafe via fn ref alias"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void sig_r8_unsafe_static_member(int) {
    puts("unsafe via static member"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void sig_r8_unsafe_ternary_a(int) {
    puts("unsafe via ternary a"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void sig_r8_unsafe_ternary_b(int) {
    puts("unsafe via ternary b"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void sig_r8_unsafe_sigaction_alias(int, siginfo_t*, void*) {
    puts("unsafe via sa_sigaction alias"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void sig_r8_unsafe_constexpr_helper(int) {
    puts("unsafe via constexpr helper"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void sig_r8_unsafe_extern_const(int) {
    puts("unsafe via extern const"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void sig_r8_safe_handler(int) {
    g_sig_flag = 1;
}

void sig_r8_unregistered_unsafe_1(int) {
    puts("not registered: constant ternary false branch");
}

void sig_r8_unregistered_unsafe_2(int) {
    puts("not registered: overwritten mutable fptr");
}

void sig_r8_unregistered_unsafe_3(int) {
    puts("not registered: default param");
}

struct SignalHandlerHolderR8 {
    static constexpr sighandler_t kUnsafe = sig_r8_unsafe_static_member;
    static constexpr sighandler_t kSafe = sig_r8_safe_handler;
};

constexpr sighandler_t get_r8_unsafe_handler() { return sig_r8_unsafe_constexpr_helper; }

extern void (*const g_r8_extern_handler)(int);

static constexpr auto g_r8_chain_1 = sig_r8_unsafe_chained_alias;
static constexpr auto g_r8_chain_2 = g_r8_chain_1;

void test_signal_const_alias_bad(bool cond) {
    constexpr auto h1 = sig_r8_unsafe_direct_alias;
    signal(2, h1);

    void (*const h_lam)(int) = +[](int) {
        puts("unsafe via const lambda fptr"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    };
    signal(2, h_lam);

    constexpr auto h_lam_constexpr = +[](int) {
        puts("unsafe via constexpr lambda fptr"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    };
    signal(2, *h_lam_constexpr);

    signal(2, g_r8_chain_2);

    const sighandler_t& ref_alias = sig_r8_unsafe_ref_alias;
    signal(2, ref_alias);

    void (&fn_ref)(int) = sig_r8_unsafe_fn_ref_alias;
    signal(2, fn_ref);

    SignalHandlerHolderR8 holder{};
    signal(2, holder.kUnsafe);

    constexpr auto h_ta = sig_r8_unsafe_ternary_a;
    constexpr auto h_tb = sig_r8_unsafe_ternary_b;
    signal(2, cond ? h_ta : h_tb);

    void (*const sa_fn)(int, siginfo_t*, void*) = sig_r8_unsafe_sigaction_alias;
    struct sigaction sa{};
    sa.sa_handler = h1;
    sa.sa_sigaction = sa_fn;
    struct sigaction sa_init = {
        .sa_handler = g_r8_extern_handler,
    };
    (void)sa;
    (void)sa_init;

    constexpr auto h_helper = get_r8_unsafe_handler();
    signal(2, h_helper);
}

void (*const g_r8_extern_handler)(int) = sig_r8_unsafe_extern_const;

void test_signal_const_alias_param_ok(sighandler_t const h = sig_r8_unregistered_unsafe_3) {
    signal(2, h);
}

void test_signal_const_alias_ok() {
    constexpr auto safe_h = sig_r8_safe_handler;
    signal(2, safe_h);

    void (*const safe_lam)(int) = +[](int) { g_sig_flag = 2; };
    signal(2, safe_lam);

    constexpr bool kUseSafe = true;
    signal(2, kUseSafe ? sig_r8_safe_handler : sig_r8_unregistered_unsafe_1);

    // Mutable function pointers (and const references to them) must not be
    // assumed constant.
    sighandler_t mut_h = sig_r8_unregistered_unsafe_2;
    const auto& mut_ref = mut_h;
    mut_h = sig_r8_safe_handler;
    signal(2, mut_h);
    signal(2, mut_ref);

    constexpr sighandler_t null_h = nullptr;
    signal(2, null_h);

    signal(2, SignalHandlerHolderR8::kSafe);
}

// ---------------------------------------------------------------------------
// Round-9 regressions: detached std::jthread stack escapes & discarded
// if constexpr / if consteval branches.
// ---------------------------------------------------------------------------

void r9_worker_ptr(int* p) { ++(*p); }
void r9_worker_ref(int& r) { ++r; }

void test_r9_detached_jthread_bad(bool cond) {
    int x = 0;

    // 1. Temporary detached jthread
    std::jthread([&x] { ++x; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    // 2. Named detached jthread
    std::jthread jt_named([&x] { ++x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    jt_named.detach();

    // 3. Detached jthread with pointer/std::ref argument
    std::jthread(r9_worker_ptr, &x).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::jthread jt_ref(r9_worker_ref, std::ref(x)); // expected-warning {{stack address or local reference passed across thread boundary}}
    jt_ref.detach();

    // 4. Move-constructor transfer then detach
    std::jthread jt_mv1([&x] { ++x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::jthread jt_mv2(std::move(jt_mv1));
    jt_mv2.detach();

    // 5. Move-assignment transfer then detach
    std::jthread jt_ma1([&x] { ++x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::jthread jt_ma2;
    jt_ma2 = std::move(jt_ma1);
    jt_ma2.detach();

    // 6. Member swap, std::swap, and ADL swap then detach
    std::jthread jt_sw1([&x] { ++x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::jthread jt_sw2;
    jt_sw1.swap(jt_sw2);
    jt_sw2.detach();

    std::jthread jt_stdsw1([&x] { ++x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::jthread jt_stdsw2;
    std::swap(jt_stdsw1, jt_stdsw2);
    jt_stdsw2.detach();

    std::jthread jt_adlsw1([&x] { ++x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::jthread jt_adlsw2;
    swap(jt_adlsw1, jt_adlsw2);
    jt_adlsw2.detach();

    // 7. Aggregate field jthread detached
    struct JHolder {
        std::jthread jt;
    };
    JHolder holder{std::jthread([&x] { ++x; })}; // expected-warning {{stack address or local reference passed across thread boundary}}
    holder.jt.detach();

    // 8. Conditional detach and reference alias detach
    std::jthread jt_cond([&x] { ++x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    if (cond) {
        jt_cond.detach();
    }

    std::jthread jt_alias([&x] { ++x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::jthread& jt_alias_ref = jt_alias;
    jt_alias_ref.detach();
}

void test_r9_joining_jthread_ok() {
    int x = 0;

    // 1. Ordinary scoped joining jthread
    std::jthread jt_ok([&x] { ++x; });

    // 2. Explicit join, reassign to safe task, then detach
    std::jthread jt_rejoin([&x] { ++x; });
    jt_rejoin.join();
    jt_rejoin = std::jthread([] {});
    jt_rejoin.detach();

    // 3. Reassignment (jthread implicitly stops+joins previous) then detach
    std::jthread jt_reassign([&x] { ++x; });
    jt_reassign = std::jthread([] {});
    jt_reassign.detach();

    // 4. Swap into another joining jthread; detaching empty slot is safe
    std::jthread jt_sw1([&x] { ++x; });
    std::jthread jt_sw2;
    jt_sw1.swap(jt_sw2);
    jt_sw1.detach();

    // 5. Move into another joining jthread; detaching moved-from slot is safe
    std::jthread jt_mv1([&x] { ++x; });
    std::jthread jt_mv2(std::move(jt_mv1));
    jt_mv1.detach();

    // 6. Detached jthread capturing only by value
    std::jthread([x] { (void)x; }).detach();

    // 7. Discarded if constexpr / if consteval / unevaluated detach does not taint joining jthread
    std::jthread jt_discard([&x] { ++x; });
    if constexpr (false) {
        jt_discard.detach();
    }
    if consteval {
        jt_discard.detach();
    }
    (void)noexcept(jt_discard.detach());
}

template <bool Unsafe>
void sig_r9_tmpl_helper() {
    if constexpr (Unsafe) {
        puts("unsafe in instantiated constexpr branch");
    } else {
        g_sig_flag = 1;
    }
}

constexpr bool sig_r9_cond_helper(bool compile_time) {
    if (!compile_time) {
        puts("never reached at compile time");
    }
    return true;
}

constexpr int sig_r9_consteval_ok_helper() {
    if consteval {
        int* p = new int(1);
        int v = *p;
        delete p;
        return v;
    } else {
        return 2;
    }
}

constexpr int sig_r9_not_consteval_ok_helper() {
    if !consteval {
        return 3;
    } else {
        int* p = new int(1);
        int v = *p;
        delete p;
        return v;
    }
}

constexpr int sig_r9_consteval_bad_helper() {
    if consteval {
        return 1;
    } else {
        puts("unsafe runtime else");
        return 2;
    }
}

constexpr int sig_r9_not_consteval_bad_helper() {
    if !consteval {
        puts("unsafe runtime then");
        return 2;
    } else {
        return 1;
    }
}

void sig_r9_discarded_ok(int) {
    if constexpr (false) {
        puts("discarded then");
    }
    if constexpr (true) {
        g_sig_flag = 1;
    } else {
        puts("discarded else");
    }
    if constexpr (false) {
        puts("discarded chain 1");
    } else if constexpr (false) {
        puts("discarded chain 2");
    } else {
        g_sig_flag = 2;
    }
    if constexpr (sig_r9_cond_helper(true)) {
        g_sig_flag = 3;
    }
    sig_r9_tmpl_helper<false>();
    if consteval {
        puts("compile-time only");
    }
    if consteval {
        int* p = new int(1);
        delete p;
    } else {
        g_sig_flag = 4;
    }
    if !consteval {
        g_sig_flag = 5;
    } else {
        int* p = new int(1);
        delete p;
    }
    g_sig_flag = sig_r9_consteval_ok_helper();
    g_sig_flag = sig_r9_not_consteval_ok_helper();
}

void sig_r9_taken_bad(int) {
    if constexpr (true) {
        puts("taken then"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    } else {
        g_sig_flag = 1;
    }
    if constexpr (false) {
        g_sig_flag = 1;
    } else {
        puts("taken else"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    }
    if constexpr (int init_r = puts("runtime init"); false) { // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        (void)init_r;
    }
    sig_r9_tmpl_helper<true>(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    if consteval {
        g_sig_flag = 1;
    } else {
        puts("taken consteval else"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    }
    if !consteval {
        puts("taken not-consteval then"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    } else {
        g_sig_flag = 1;
    }
    g_sig_flag = sig_r9_consteval_bad_helper(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_sig_flag = sig_r9_not_consteval_bad_helper(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void sig_r9_unregistered_unsafe(int) {
    puts("never registered");
}

void test_r9_constexpr_visitor_ok(std::atomic<int>& a, std::mutex& m) {
    signal(2, sig_r9_discarded_ok);
    signal(2, sig_r9_taken_bad);

    if constexpr (false) {
        (void)a.load(std::memory_order_release);
        int local = 0;
        std::jthread([&local] { ++local; }).detach();
        signal(2, sig_r9_unregistered_unsafe);
    }
    if constexpr (true) {
        (void)a.load(std::memory_order_acquire);
    } else {
        (void)a.load(std::memory_order_release);
    }
    if constexpr (false)
        std::lock_guard<std::mutex>{m};
    if constexpr (true)
        (void)0;
    else
        std::lock_guard<std::mutex>{m};
    if consteval {
        (void)a.load(std::memory_order_release);
    }
    if !consteval {
        (void)a.load(std::memory_order_acquire);
    } else {
        (void)a.load(std::memory_order_release);
    }
}

void test_r9_constexpr_visitor_bad(std::atomic<int>& a, std::mutex& m) {
    if constexpr (true) {
        (void)a.load(std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    }
    if constexpr (false) {
        (void)a.load(std::memory_order_acquire);
    } else {
        (void)a.load(std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    }
    if constexpr (true)
        std::lock_guard<std::mutex>{m}; // expected-warning {{unnamed temporary lock guard is immediately destroyed}}
    if constexpr (std::lock_guard<std::mutex>{m}; false) { // expected-warning {{unnamed temporary lock guard is immediately destroyed}}
    }
    if consteval {
        (void)0;
    } else {
        (void)a.load(std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    }
    if !consteval {
        (void)a.load(std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    }
}

template <bool Cond>
void test_r9_dependent_constexpr_fallback(std::atomic<int>& a) {
    if constexpr (Cond) {
        (void)a.load(std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    }
}

// ===========================================================================
// Round-10 regressions:
// 1. Check shared non-Sync members & lambda fields in [*this] / [this] / [self = *this]
// 2. Resolve constant function-pointer callees (and std::invoke) in signal handlers
// ===========================================================================

struct R10TaskPtrNotSync {
    UnsafeCell* cell = nullptr;

    void spawn_star_this_bad() {
        std::thread([*this] { ++cell->value; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
    }

    void spawn_default_star_this_bad() {
        std::thread([=, *this] { ++cell->value; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
    }

    void spawn_init_capture_star_this_bad() {
        std::thread([self = *this] { ++self.cell->value; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
    }

    void spawn_this_bad() {
        std::thread([this] { ++cell->value; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
    }

    void spawn_stored_star_this_bad() {
        auto task = [*this] { ++cell->value; };
        std::thread(task).join(); // expected-warning {{non-Sync type shared across thread boundary}}
        std::thread([task] { task(); }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
    }

    void spawn_nested_star_this_bad() {
        auto outer_copy = [*this] {
            std::thread([*this] { ++cell->value; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
        };
        outer_copy();
        auto outer_ptr = [this] {
            std::thread([*this] { ++cell->value; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
        };
        outer_ptr();
        auto outer_init = [*this] {
            std::thread([self = *this] { ++self.cell->value; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
        };
        outer_init();
    }
};

struct R10TaskRefNotSync {
    UnsafeCell& cell;
    void run_bad() {
        std::thread([*this] { ++cell.value; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
    }
};

struct R10TaskRefWrapperNotSync {
    std::reference_wrapper<UnsafeCell> cell;
    void run_bad() {
        std::thread([*this] { ++cell.get().value; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
    }
};

struct R10TaskSharedPtrNotSync {
    std::shared_ptr<UnsafeCell> cell;
    void run_bad() {
        std::thread([*this] { (void)cell; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
    }
};

struct R10TaskPtrArrayNotSync {
    UnsafeCell* cells[2]{};
    void run_bad() {
        std::thread([*this] { ++cells[0]->value; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
    }
};

struct R10TaskDerivedNotSync : R10TaskPtrNotSync {
    void run_derived_bad() {
        std::thread([*this] { ++cell->value; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
    }
};

struct R10TaskNestedNotSync {
    R10TaskPtrNotSync inner;
    void run_nested_bad() {
        std::thread([*this] { ++inner.cell->value; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
    }
};

struct R10TaskNotSendAndNotSync {
    ThreadLocalHandle h{};
    UnsafeCell* cell = nullptr;
    void run_both_bad() {
        std::thread([*this] { (void)h; ++cell->value; }).join(); // expected-warning {{non-Send type transferred across thread boundary}} expected-warning {{non-Sync type shared across thread boundary}}
    }
};

void test_r10_star_this_lambda_fields_bad() {
    int local_x = 0;
    auto stack_lam = [&local_x] { ++local_x; };
    struct LocalStackTask {
        decltype(stack_lam) fn;
        void run_detached_bad() {
            std::thread([*this] { fn(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
            std::thread([self = *this] { self.fn(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
    };
    LocalStackTask{stack_lam}.run_detached_bad();

    struct LocalSharedPtrStackTask {
        std::shared_ptr<decltype(stack_lam)> sp_fn;
        void run_detached_bad() {
            std::thread([*this] { (*sp_fn.ptr)(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
    };
    LocalSharedPtrStackTask{std::shared_ptr<decltype(stack_lam)>(new decltype(stack_lam)(stack_lam))}
        .run_detached_bad();

    UnsafeCell cell{};
    auto nsync_lam = [&cell] { ++cell.value; };
    struct LocalNotSyncLamTask {
        decltype(nsync_lam) fn;
        void run_bad() {
            std::thread([*this] { fn(); }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
        }
    };
    LocalNotSyncLamTask{nsync_lam}.run_bad();

    ThreadLocalHandle h{};
    auto nsend_lam = [h] { (void)h; };
    struct LocalNotSendLamTask {
        decltype(nsend_lam) fn;
        void run_bad() {
            std::thread([*this] { fn(); }).join(); // expected-warning {{non-Send type transferred across thread boundary}}
        }
    };
    LocalNotSendLamTask{nsend_lam}.run_bad();
}

struct R10SafeTask {
    SafeData* ptr = nullptr;
    int& ref;
    std::reference_wrapper<SafeData> rw;
    std::shared_ptr<SafeData> sp;

    void run_ok() {
        std::thread([*this] { (void)ptr; (void)ref; (void)rw; (void)sp; }).join();
        std::thread([self = *this] { (void)self.ptr; }).join();
        std::thread([this] { (void)ptr; }).join();
        auto outer = [*this] {
            std::thread([*this] { (void)ptr; }).join();
        };
        outer();
    }

    void run_this_with_other_bad_ptr(UnsafeCell* bad_cell) {
        // Only bad_cell should be diagnosed, not `this`.
        std::thread([this, bad_cell] { (void)ptr; ++bad_cell->value; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
    }
};

struct SAFECPP_NOT_SYNC R10NonSyncValueOnlyTask {
    int v = 0;
    void run_star_this_ok() {
        std::thread([*this] { (void)v; }).join();
        std::thread([self = *this] { (void)self.v; }).join();
    }
};

struct R10TaskWithOwnedNotSyncValue {
    UnsafeCell cell{};
    void run_star_this_ok() {
        std::thread([*this] { (void)cell.value; }).join();
        std::thread([self = *this] { (void)self.cell.value; }).join();
    }
};

void test_r10_star_this_lambda_fields_ok() {
    int local_x = 0;
    auto stack_lam = [&local_x] { ++local_x; };
    struct LocalJoinedStackTask {
        decltype(stack_lam) fn;
        void run_joined_ok() {
            std::thread([*this] { fn(); }).join();
            std::jthread jt([*this] { fn(); });
        }
    };
    LocalJoinedStackTask{stack_lam}.run_joined_ok();
}

std::mutex g_r10_mutex;
bool g_r10_cond = false;

int sig_r10_safe_puts(const char*) {
    g_sig_flag = 1;
    return 0;
}

void sig_r10_helper_calling_puts() {
    puts("unsafe via helper");
}

constexpr auto kR10UnsafePuts = &puts;
constexpr auto kR10UnsafePutsChain = kR10UnsafePuts;
constexpr auto kR10UnsafeHelper = &sig_r10_helper_calling_puts;
constexpr auto kR10SafePuts = &sig_r10_safe_puts;
constexpr auto kR10MutexLock = &std::mutex::lock;

struct R10SigOps {
    static constexpr int (*kStaticUnsafe)(const char*) = &puts;
    static constexpr int (*kStaticSafe)(const char*) = &sig_r10_safe_puts;
    int (*log)(const char*);
};

constexpr R10SigOps kR10ConstOps{&puts};
constexpr R10SigOps kR10ConstSafeOps{&sig_r10_safe_puts};

void sig_r10_helper_calls_const_fptr() {
    kR10UnsafePuts("unsafe in transitive helper");
}

void sig_r10_helper_calls_invoke() {
    std::invoke(kR10UnsafePuts, "unsafe via transitive invoke");
}

void sig_r10_helper_const_param_ok(int (*const fn)(const char*) = &puts) {
    fn("safe when called with safe_fn");
}

SAFECPP_SIGNAL_HANDLER void sig_r10_const_fptr_bad(int) {
    constexpr auto local_unsafe = &puts;
    local_unsafe("unsafe"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    int (*const const_fn)(const char*) = puts;
    const_fn("unsafe"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    (*local_unsafe)("unsafe"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (**local_unsafe)("unsafe"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    int (&fn_ref)(const char*) = puts;
    fn_ref("unsafe"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    kR10UnsafePutsChain("unsafe"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    kR10UnsafeHelper(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    sig_r10_helper_calls_const_fptr(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    (+[](const char* s) { puts(s); })("x"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    constexpr auto lam_fp = +[](const char* s) { puts(s); };
    lam_fp("x"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    (g_r10_cond ? kR10SafePuts : kR10UnsafePuts)("x"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (g_r10_cond ? kR10UnsafePuts : kR10SafePuts)("x"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    R10SigOps::kStaticUnsafe("x"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    kR10ConstOps.log("x"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (g_r10_mutex.*kR10MutexLock)(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    std::invoke(local_unsafe, "unsafe"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}} expected-warning {{mutex locked without matching unlock on exit path}}
    std::invoke(*local_unsafe, "unsafe"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}} expected-warning {{mutex locked without matching unlock on exit path}}
    std::invoke(kR10UnsafeHelper); // expected-warning {{call to non-async-signal-safe operation inside signal handler}} expected-warning {{mutex locked without matching unlock on exit path}}
    std::invoke(kR10MutexLock, g_r10_mutex); // expected-warning {{call to non-async-signal-safe operation inside signal handler}} expected-warning {{double lock of non-recursive mutex on same path}}
    (void)std::invoke_r<int>(local_unsafe, "unsafe"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}} expected-warning {{mutex locked without matching unlock on exit path}}
    sig_r10_helper_calls_invoke(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}} expected-warning {{mutex locked without matching unlock on exit path}}
} // expected-warning {{mutex locked without matching unlock on exit path}}

SAFECPP_SIGNAL_HANDLER void sig_r10_const_fptr_ok(int) {
    constexpr auto safe_fn = sig_r10_safe_puts;
    safe_fn("ok");
    (*safe_fn)("ok");

    int (*const safe_const_fn)(const char*) = &sig_r10_safe_puts;
    safe_const_fn("ok");

    (+[](const char*) { g_sig_flag = 2; })("ok");

    constexpr bool kUseSafe = true;
    (kUseSafe ? kR10SafePuts : kR10UnsafePuts)("ok");

    R10SigOps::kStaticSafe("ok");
    kR10ConstSafeOps.log("ok");

    // Mutable function pointers (and const references to them) must not false-positive.
    int (*mut_fn)(const char*) = &puts;
    int (*const& mut_ref)(const char*) = mut_fn;
    mut_fn = &sig_r10_safe_puts;
    mut_fn("ok");
    mut_ref("ok");

    R10SigOps mut_ops{&puts};
    mut_ops.log = &sig_r10_safe_puts;
    mut_ops.log("ok");

    constexpr int (*null_fn)(const char*) = nullptr;
    if (null_fn) {
        null_fn("ok");
    }

    std::invoke(safe_fn, "ok");
    std::invoke(mut_fn, "ok");
    sig_r10_helper_const_param_ok(safe_fn);
}

// ===========================================================================
// Round 11: Exclusive-ownership std:: containers/wrappers vs non-owning views
// ===========================================================================

struct R11CellPtrHolder {
    UnsafeCell* cell = nullptr;
};

struct R11OwnedVectorHolder {
    std::vector<UnsafeCell> cells{};
    void run_star_this_ok() {
        std::thread([*this] { (void)cells; }).join();
    }
    void run_this_bad() {
        std::thread([this] { (void)cells; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
    }
};

void test_r11_owning_containers_ok() {
    // Moving exclusive-ownership containers of NotSync-only elements transfers
    // ownership and must NOT trigger false positives on internal storage pointers.
    std::vector<UnsafeCell> vec{};
    std::thread([v = std::move(vec)] { (void)v; }).join();

    std::deque<UnsafeCell> dq{};
    std::thread([d = std::move(dq)] { (void)d; }).join();

    std::list<UnsafeCell> lst{};
    std::thread([l = std::move(lst)] { (void)l; }).join();

    std::forward_list<UnsafeCell> flst{};
    std::thread([fl = std::move(flst)] { (void)fl; }).join();

    std::set<UnsafeCell> st{};
    std::thread([s = std::move(st)] { (void)s; }).join();

    std::multiset<UnsafeCell> mst{};
    std::thread([s = std::move(mst)] { (void)s; }).join();

    std::unordered_set<UnsafeCell> ust{};
    std::thread([s = std::move(ust)] { (void)s; }).join();

    std::unordered_multiset<UnsafeCell> umst{};
    std::thread([s = std::move(umst)] { (void)s; }).join();

    std::map<int, UnsafeCell> mp{};
    std::thread([m = std::move(mp)] { (void)m; }).join();

    std::multimap<int, UnsafeCell> mmp{};
    std::thread([m = std::move(mmp)] { (void)m; }).join();

    std::unordered_map<int, UnsafeCell> ump{};
    std::thread([m = std::move(ump)] { (void)m; }).join();

    std::unordered_multimap<int, UnsafeCell> ummp{};
    std::thread([m = std::move(ummp)] { (void)m; }).join();

    std::flat_map<int, UnsafeCell> fmp{};
    std::thread([m = std::move(fmp)] { (void)m; }).join();

    std::flat_set<UnsafeCell> fst{};
    std::thread([s = std::move(fst)] { (void)s; }).join();

    std::array<UnsafeCell, 2> arr{};
    std::thread([a = std::move(arr)] { (void)a; }).join();

    std::stack<UnsafeCell> stk{};
    std::thread([s = std::move(stk)] { (void)s; }).join();

    std::queue<UnsafeCell> q{};
    std::thread([qu = std::move(q)] { (void)qu; }).join();

    std::priority_queue<UnsafeCell> pq{};
    std::thread([p = std::move(pq)] { (void)p; }).join();

    std::optional<UnsafeCell> opt{};
    std::thread([o = std::move(opt)] { (void)o; }).join();

    std::expected<UnsafeCell, int> exp{};
    std::thread([e = std::move(exp)] { (void)e; }).join();

    std::variant<int, UnsafeCell> var{};
    std::thread([v = std::move(var)] { (void)v; }).join();

    std::pair<int, UnsafeCell> pr{1, UnsafeCell{}};
    std::thread([p = std::move(pr)] { (void)p; }).join();

    std::tuple<int, UnsafeCell> tup{};
    std::thread([t = std::move(tup)] { (void)t; }).join();

    std::basic_string<UnsafeCell> bstr{};
    std::thread([s = std::move(bstr)] { (void)s; }).join();

    std::vector<std::vector<UnsafeCell>> nested{};
    std::thread([n = std::move(nested)] { (void)n; }).join();

    std::vector<std::unique_ptr<UnsafeCell>> up_vec{};
    std::thread([u = std::move(up_vec)] { (void)u; }).join();

    R11OwnedVectorHolder holder{};
    std::thread([h = std::move(holder)] { (void)h; }).join();

    // Non-owning views of safe types or Send-only (Sync) types remain clean.
    std::span<SafeData> safe_sp{};
    std::thread([safe_sp] { (void)safe_sp; }).join();

    std::span<ThreadLocalHandle> send_only_sp{};
    std::thread([send_only_sp] { (void)send_only_sp; }).join();

    std::weak_ptr<SafeData> safe_wp{};
    std::thread([safe_wp] { (void)safe_wp; }).join();

    std::basic_string_view<char> sv{};
    std::thread([sv] { (void)sv; }).join();
}

void test_r11_owning_containers_bad() {
    // 1. Containers of shared/non-owning handles to NotSync must be diagnosed.
    std::vector<UnsafeCell*> ptr_vec{};
    std::thread([v = std::move(ptr_vec)] { (void)v; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    std::vector<std::shared_ptr<UnsafeCell>> sp_vec{};
    std::thread([v = std::move(sp_vec)] { (void)v; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    std::vector<std::reference_wrapper<UnsafeCell>> rw_vec{};
    std::thread([v = std::move(rw_vec)] { (void)v; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    std::vector<std::span<UnsafeCell>> span_vec{};
    std::thread([v = std::move(span_vec)] { (void)v; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    std::vector<R11CellPtrHolder> holder_vec{};
    std::thread([v = std::move(holder_vec)] { (void)v; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    std::map<int, UnsafeCell*> ptr_map{};
    std::thread([m = std::move(ptr_map)] { (void)m; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    std::unordered_map<int, std::shared_ptr<UnsafeCell>> sp_umap{};
    std::thread([m = std::move(sp_umap)] { (void)m; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    std::optional<UnsafeCell*> ptr_opt{};
    std::thread([o = std::move(ptr_opt)] { (void)o; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    std::variant<int, UnsafeCell*> ptr_var{};
    std::thread([v = std::move(ptr_var)] { (void)v; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    UnsafeCell cell{};
    std::pair<int, UnsafeCell&> ref_pair{1, cell};
    std::thread([p = ref_pair] { (void)p; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    std::tuple<UnsafeCell&, int> ref_tup{};
    std::thread([t = ref_tup] { (void)t; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    std::expected<int, UnsafeCell*> ptr_exp{};
    std::thread([e = std::move(ptr_exp)] { (void)e; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    // 2. Containers of NotSend elements must still be diagnosed as non-Send.
    std::vector<ThreadLocalHandle> ns_vec{};
    std::thread([v = std::move(ns_vec)] { (void)v; }).join(); // expected-warning {{non-Send type transferred across thread boundary}}

    std::list<ThreadLocalHandle> ns_list{};
    std::thread([l = std::move(ns_list)] { (void)l; }).join(); // expected-warning {{non-Send type transferred across thread boundary}}

    std::map<int, ThreadLocalHandle> ns_map{};
    std::thread([m = std::move(ns_map)] { (void)m; }).join(); // expected-warning {{non-Send type transferred across thread boundary}}

    std::unordered_map<int, ThreadLocalHandle> ns_umap{};
    std::thread([m = std::move(ns_umap)] { (void)m; }).join(); // expected-warning {{non-Send type transferred across thread boundary}}

    std::optional<ThreadLocalHandle> ns_opt{};
    std::thread([o = std::move(ns_opt)] { (void)o; }).join(); // expected-warning {{non-Send type transferred across thread boundary}}

    std::variant<int, ThreadLocalHandle> ns_var{};
    std::thread([v = std::move(ns_var)] { (void)v; }).join(); // expected-warning {{non-Send type transferred across thread boundary}}

    std::tuple<int, ThreadLocalHandle> ns_tup{};
    std::thread([t = std::move(ns_tup)] { (void)t; }).join(); // expected-warning {{non-Send type transferred across thread boundary}}

    std::pair<int, ThreadLocalHandle> ns_pair{1, ThreadLocalHandle{}};
    std::thread([p = std::move(ns_pair)] { (void)p; }).join(); // expected-warning {{non-Send type transferred across thread boundary}}

    std::expected<ThreadLocalHandle, int> ns_exp{};
    std::thread([e = std::move(ns_exp)] { (void)e; }).join(); // expected-warning {{non-Send type transferred across thread boundary}}

    std::stack<ThreadLocalHandle> ns_stk{};
    std::thread([s = std::move(ns_stk)] { (void)s; }).join(); // expected-warning {{non-Send type transferred across thread boundary}}

    std::weak_ptr<ThreadLocalHandle> ns_wp{};
    std::thread([w = ns_wp] { (void)w; }).join(); // expected-warning {{non-Send type transferred across thread boundary}}

    // 3. Non-owning / shared views of NotSync must still be diagnosed.
    std::span<UnsafeCell> cell_span{};
    std::thread([cell_span] { (void)cell_span; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    std::span<const UnsafeCell> const_cell_span{};
    std::thread([const_cell_span] { (void)const_cell_span; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    std::weak_ptr<UnsafeCell> cell_wp{};
    std::thread([cell_wp] { (void)cell_wp; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    std::basic_string_view<UnsafeCell> cell_sv{};
    std::thread([cell_sv] { (void)cell_sv; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    // 4. Capturing an owning container of NotSync by reference / pointer / shared_ptr shares NotSync.
    std::vector<UnsafeCell> cells{};
    std::thread([&cells] { (void)cells; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
    std::thread([p = &cells] { (void)p; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
    std::thread([r = std::ref(cells)] { (void)r; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}
    std::shared_ptr<std::vector<UnsafeCell>> sp_cells{};
    std::thread([sp_cells] { (void)sp_cells; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    std::map<int, UnsafeCell> cell_map{};
    std::thread([&cell_map] { (void)cell_map; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    std::optional<UnsafeCell> opt_cell{};
    std::thread([&opt_cell] { (void)opt_cell; }).join(); // expected-warning {{non-Sync type shared across thread boundary}}

    // 5. Lambda closures inside owning containers still propagate to check_record_lambda_fields.
    int local_x = 0;
    auto stack_lam = [&local_x] { ++local_x; };
    std::vector<decltype(stack_lam)> lam_vec{};
    std::thread([v = std::move(lam_vec)] { (void)v; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    std::optional<decltype(stack_lam)> lam_opt{};
    std::thread([o = std::move(lam_opt)] { (void)o; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    std::tuple<decltype(stack_lam)> lam_tup{};
    std::thread([t = std::move(lam_tup)] { (void)t; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
}

// ===========================================================================
// Round 12: Explicit reference params to pointers/handles & pointer provenance
// ===========================================================================

SAFECPP_SPAWN_THREAD void r12_spawn_ptr_ref(int*& p);
SAFECPP_SPAWN_THREAD void r12_spawn_cptr_ref(const int*& p);
SAFECPP_SPAWN_THREAD void r12_spawn_ptr_cref(int* const& p);
SAFECPP_SPAWN_THREAD void r12_spawn_cptr_cref(const int* const& p);
SAFECPP_SPAWN_THREAD void r12_spawn_cell_ptr_ref(UnsafeCell*& p);
SAFECPP_SPAWN_THREAD void r12_spawn_sp_ref(std::shared_ptr<int>& sp);
SAFECPP_SPAWN_THREAD void r12_spawn_sp_cref(const std::shared_ptr<int>& sp);
SAFECPP_SPAWN_THREAD void r12_spawn_sp_cell_ref(std::shared_ptr<UnsafeCell>& sp);
SAFECPP_SPAWN_THREAD void r12_spawn_span_ref(std::span<int>& s);
SAFECPP_SPAWN_THREAD void r12_spawn_rw_ref(std::reference_wrapper<int>& rw);
template <typename F>
SAFECPP_SPAWN_THREAD void r12_spawn_fn_ref(F& fn) {}

void r12_alloc_out(int** out);
void r12_reset_ref(int*& out);
void r12_read_const_pp(int* const* pp);
void r12_store_ptr(int** out, int* src);
void r12_log_ptr(int* p);
void r12_touch_rw(std::reference_wrapper<int>& rw);
void r12_store_rw(std::reference_wrapper<int>& rw, int& target);

void test_r12_ref_param_bad() {
    static int shared = 0;
    int local = 0;

    // Local pointer / handle / lambda passed by explicit lvalue reference must
    // diagnose escaping the local variable itself, even when pointee is heap/static.
    int* heap_p = new int(1);
    r12_spawn_ptr_ref(heap_p); // expected-warning {{stack address or local reference passed across thread boundary}}
    r12_spawn_ptr_cref(heap_p); // expected-warning {{stack address or local reference passed across thread boundary}}
    r12_spawn_cptr_cref(heap_p); // expected-warning {{stack address or local reference passed across thread boundary}}

    const int* static_cp = &shared;
    r12_spawn_cptr_ref(static_cp); // expected-warning {{stack address or local reference passed across thread boundary}}

    std::shared_ptr<int> local_sp(new int(2));
    r12_spawn_sp_ref(local_sp); // expected-warning {{stack address or local reference passed across thread boundary}}
    r12_spawn_sp_cref(local_sp); // expected-warning {{stack address or local reference passed across thread boundary}}

    std::span<int> local_span{};
    r12_spawn_span_ref(local_span); // expected-warning {{stack address or local reference passed across thread boundary}}

    auto local_rw = std::ref(shared);
    r12_spawn_rw_ref(local_rw); // expected-warning {{stack address or local reference passed across thread boundary}}

    auto local_lam = [] {};
    r12_spawn_fn_ref(local_lam); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Static pointer/handle passed by reference still checks pointee provenance & Sync.
    static int* static_p = nullptr;
    static_p = &local;
    r12_spawn_ptr_ref(static_p); // expected-warning {{stack address or local reference passed across thread boundary}}

    static UnsafeCell* static_cell_p = nullptr;
    r12_spawn_cell_ptr_ref(static_cell_p); // expected-warning {{non-Sync type shared across thread boundary}}

    static std::shared_ptr<UnsafeCell> static_cell_sp{};
    r12_spawn_sp_cell_ref(static_cell_sp); // expected-warning {{non-Sync type shared across thread boundary}}
}

void test_r12_ref_param_ok() {
    static int shared = 0;
    static int* static_p = new int(1);
    static const int* static_cp = &shared;
    static std::shared_ptr<int> static_sp(new int(2));
    static std::span<int> static_span{};
    static auto static_rw = std::ref(shared);
    static auto static_lam = [] {};

    r12_spawn_ptr_ref(static_p);
    r12_spawn_ptr_cref(static_p);
    r12_spawn_cptr_ref(static_cp);
    r12_spawn_sp_ref(static_sp);
    r12_spawn_sp_cref(static_sp);
    r12_spawn_span_ref(static_span);
    r12_spawn_rw_ref(static_rw);
    r12_spawn_fn_ref(static_lam);

    // Passing a local pointer to heap/static by VALUE remains allowed.
    int* heap_p = new int(3);
    custom_spawn_ptr(heap_p);
}

void test_r12_ptr_reassignment_ok(bool cond) {
    static int shared = 0;
    int local = 0;

    // Unconditional overwrite kills local stack provenance.
    int* p1 = &local;
    p1 = &shared;
    custom_spawn_ptr(p1);
    std::thread([p1] { (void)p1; }).detach();

    // Overwrite on both branches kills local stack provenance.
    int* p2 = &local;
    if (cond) {
        p2 = &shared;
    } else {
        p2 = &shared;
    }
    custom_spawn_ptr(p2);

    // std::swap transfers provenance accurately.
    int* sw_a = &local;
    int* sw_b = &shared;
    std::swap(sw_a, sw_b);
    custom_spawn_ptr(sw_a);

    // std::exchange updates target and returns prior provenance.
    int* ex_a = &local;
    (void)std::exchange(ex_a, &shared);
    custom_spawn_ptr(ex_a);

    int* ex_b = &shared;
    int* ex_old_safe = std::exchange(ex_b, &local);
    custom_spawn_ptr(ex_old_safe);

    // Opaque may-write calls on already-safe pointers / reference_wrappers stay clean.
    int* out_p = &shared;
    r12_alloc_out(&out_p);
    custom_spawn_ptr(out_p);

    int* ref_p = &shared;
    r12_reset_ref(ref_p);
    custom_spawn_ptr(ref_p);

    int* lam_safe_p = &shared;
    auto lam_read_safe = [&lam_safe_p] { r12_log_ptr(lam_safe_p); };
    lam_read_safe();
    custom_spawn_ptr(lam_safe_p);

    auto rw_safe = std::ref(shared);
    r12_touch_rw(rw_safe);
    std::thread(take_int_ref, rw_safe).detach();

    // Indirect write through int** or int*& alias updates provenance.
    int* pp_target = &local;
    int** pp = &pp_target;
    *pp = &shared;
    custom_spawn_ptr(pp_target);

    int* rp_target = &local;
    int*& rp = rp_target;
    rp = &shared;
    custom_spawn_ptr(rp_target);

    // Named lambda captures provenance at closure construction time.
    int* cap_p = &shared;
    auto safe_lam = [cap_p] { (void)cap_p; };
    cap_p = &local;
    std::thread(safe_lam).detach();

    // Local reference binds target at initialization time.
    int* ref_src = &shared;
    int& bound_ref = *ref_src;
    ref_src = &local;
    custom_spawn_int_ref(bound_ref);

    // std::reference_wrapper unconditional rebinding kills local stack provenance.
    auto rw = std::ref(local);
    rw = std::ref(shared);
    std::thread(take_int_ref, rw).detach();
    std::thread([rw] { ++rw.get(); }).detach();
}

void test_r12_ptr_reassignment_bad(bool cond, int n) {
    static int shared = 0;
    int local = 0;

    // Reassigned from static to local.
    int* p1 = &shared;
    p1 = &local;
    custom_spawn_ptr(p1); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread([p1] { (void)p1; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Uninitialized pointer later assigned &local.
    int* p_uninit;
    p_uninit = &local;
    custom_spawn_ptr(p_uninit); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Conditional assignment to &local (may reach on true branch).
    int* p_cond1 = &shared;
    if (cond) {
        p_cond1 = &local;
    }
    custom_spawn_ptr(p_cond1); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Conditional overwrite to &shared (still reaches on false branch).
    int* p_cond2 = &local;
    if (cond) {
        p_cond2 = &shared;
    }
    custom_spawn_ptr(p_cond2); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Opaque may-write calls (&p, int*&, [&p] lambda, rw&) are weak updates:
    // they MUST preserve existing &local provenance because the callee may not overwrite.
    int* p_opaque_pp = &local;
    r12_alloc_out(&p_opaque_pp);
    custom_spawn_ptr(p_opaque_pp); // expected-warning {{stack address or local reference passed across thread boundary}}

    int* p_opaque_ref = &local;
    r12_reset_ref(p_opaque_ref);
    custom_spawn_ptr(p_opaque_ref); // expected-warning {{stack address or local reference passed across thread boundary}}

    int* p_lam_read = &local;
    auto lam_read_local = [&p_lam_read] { r12_log_ptr(p_lam_read); };
    lam_read_local();
    custom_spawn_ptr(p_lam_read); // expected-warning {{stack address or local reference passed across thread boundary}}

    int* p_lam_taint = &shared;
    auto lam_set_local = [&p_lam_taint, &local] { p_lam_taint = &local; };
    lam_set_local();
    custom_spawn_ptr(p_lam_taint); // expected-warning {{stack address or local reference passed across thread boundary}}

    auto rw_opaque = std::ref(local);
    r12_touch_rw(rw_opaque);
    std::thread(take_int_ref, rw_opaque).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    auto rw_lam_read = std::ref(local);
    auto lam_read_rw = [&rw_lam_read] { (void)rw_lam_read.get(); };
    lam_read_rw();
    std::thread(take_int_ref, rw_lam_read).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    auto rw_store = std::ref(shared);
    r12_store_rw(rw_store, local);
    std::thread(take_int_ref, rw_store).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Conditional unknown mutation still leaves &local reaching on false branch.
    int* p_cond_out = &local;
    if (cond) {
        r12_alloc_out(&p_cond_out);
    }
    custom_spawn_ptr(p_cond_out); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Passing &p as const pointer-to-pointer cannot mutate p.
    int* p_const_pp = &local;
    r12_read_const_pp(&p_const_pp);
    custom_spawn_ptr(p_const_pp); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Unknown call receiving both &p and &local can store &local into p.
    int* p_store = &shared;
    r12_store_ptr(&p_store, &local);
    custom_spawn_ptr(p_store); // expected-warning {{stack address or local reference passed across thread boundary}}

    // std::swap moves local provenance into the other variable.
    int* sw_a = &shared;
    int* sw_b = &local;
    std::swap(sw_a, sw_b);
    custom_spawn_ptr(sw_a); // expected-warning {{stack address or local reference passed across thread boundary}}

    // std::exchange returns prior local provenance or installs new local provenance.
    int* ex_a = &local;
    int* ex_old_bad = std::exchange(ex_a, &shared);
    custom_spawn_ptr(ex_old_bad); // expected-warning {{stack address or local reference passed across thread boundary}}

    int* ex_b = &shared;
    (void)std::exchange(ex_b, &local);
    custom_spawn_ptr(ex_b); // expected-warning {{stack address or local reference passed across thread boundary}}

    int* ex_c = &local;
    custom_spawn_ptr(std::exchange(ex_c, &shared)); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Loops: backedge carries &local into next iteration, and 0-trip loop preserves &local.
    int* loop_p1 = &shared;
    for (int i = 0; i < n; ++i) {
        custom_spawn_ptr(loop_p1); // expected-warning {{stack address or local reference passed across thread boundary}}
        loop_p1 = &local;
    }

    int* loop_p2 = &local;
    for (int i = 0; i < n; ++i) {
        loop_p2 = &shared;
    }
    custom_spawn_ptr(loop_p2); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Indirect write through int** or int*& alias installs &local.
    int* pp_target = &shared;
    int** pp = &pp_target;
    *pp = &local;
    custom_spawn_ptr(pp_target); // expected-warning {{stack address or local reference passed across thread boundary}}

    int* rp_target = &shared;
    int*& rp = rp_target;
    rp = &local;
    custom_spawn_ptr(rp_target); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Named lambda captures &local before later reassignment to &shared.
    int* cap_p = &local;
    auto bad_lam = [cap_p] { (void)cap_p; };
    cap_p = &shared;
    std::thread(bad_lam).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Local reference bound to *p before p is reassigned still refers to local.
    int* ref_src = &local;
    int& bound_ref = *ref_src;
    ref_src = &shared;
    custom_spawn_int_ref(bound_ref); // expected-warning {{stack address or local reference passed across thread boundary}}

    // std::reference_wrapper reassignment (unconditional and conditional).
    auto rw1 = std::ref(shared);
    rw1 = std::ref(local);
    std::thread(take_int_ref, rw1).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    auto rw2 = std::ref(shared);
    if (cond) {
        rw2 = std::ref(local);
    }
    std::thread([rw2] { ++rw2.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}

    auto rw3 = std::ref(local);
    if (cond) {
        rw3 = std::ref(shared);
    }
    std::thread([rw3] { ++rw3.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
}

// ===========================================================================
// Round 13: Released / mutex() pointer resolution in guard constructors
// ===========================================================================

void test_r13_release_to_guard_ok(std::mutex& m,
                                  std::mutex& m2,
                                  std::recursive_mutex& rm,
                                  bool cond) {
    // Direct ownership transfer via *a.release() into lock_guard, unique_lock, scoped_lock.
    {
        std::unique_lock<std::mutex> a(m);
        std::lock_guard<std::mutex> b(*a.release(), std::adopt_lock);
        (void)b;
    }
    {
        std::unique_lock<std::mutex> a(m);
        auto* mp = a.release();
        std::lock_guard<std::mutex> b(*mp, std::adopt_lock);
        (void)b;
    }
    {
        std::unique_lock<std::mutex> a(m);
        auto* mp = a.release();
        auto* mp2 = mp;
        std::lock_guard<std::mutex> b(*mp2, std::adopt_lock);
        (void)b;
    }
    {
        std::unique_lock<std::mutex> a(m);
        std::mutex& mref = *a.release();
        std::lock_guard<std::mutex> b(mref, std::adopt_lock);
        (void)b;
    }
    {
        std::unique_lock<std::mutex> a(m);
        std::unique_lock<std::mutex> b(*a.release(), std::adopt_lock);
        (void)b;
    }
    {
        std::unique_lock<std::mutex> a(m);
        std::scoped_lock<std::mutex> b(std::adopt_lock, *a.release());
        (void)b;
    }
    {
        std::unique_lock<std::mutex> a1(m);
        std::unique_lock<std::mutex> a2(m2);
        std::scoped_lock<std::mutex, std::mutex> b(std::adopt_lock, *a1.release(), *a2.release());
        (void)b;
    }
    // Move-assignment from temporary adopting guard using *a.release().
    {
        std::unique_lock<std::mutex> a(m);
        std::unique_lock<std::mutex> b;
        b = std::unique_lock<std::mutex>(*a.release(), std::adopt_lock);
    }
    // Self-reassignment adopting its own released mutex.
    {
        std::unique_lock<std::mutex> a(m);
        a = std::unique_lock<std::mutex>(*a.release(), std::adopt_lock);
    }
    // Deferred lock released then acquired by a new guard (direct and via pointer).
    {
        std::unique_lock<std::mutex> a(m, std::defer_lock);
        std::lock_guard<std::mutex> b(*a.release());
        (void)b;
    }
    {
        std::unique_lock<std::mutex> a(m, std::defer_lock);
        auto* mp = a.release();
        std::lock_guard<std::mutex> b(*mp);
        (void)b;
    }
    {
        std::unique_lock<std::mutex> a(m, std::defer_lock);
        std::lock_guard<std::mutex> b(*a.mutex());
        (void)b;
    }
    {
        std::unique_lock<std::mutex> a(m);
        auto* mp = a.mutex();
        a.unlock();
        std::lock_guard<std::mutex> b(*mp);
        (void)b;
    }
    {
        std::unique_lock<std::mutex> a(m);
        auto* mp = a.mutex();
        (void)a.release();
        std::lock_guard<std::mutex> b(*mp, std::adopt_lock);
        (void)b;
    }
    // Direct a.release()->unlock() and mp->unlock().
    {
        std::unique_lock<std::mutex> a(m);
        a.release()->unlock();
    }
    {
        std::unique_lock<std::mutex> a(m);
        auto* mp = a.release();
        mp->unlock();
    }
    // Branching ownership transfer with released-mutex pointer.
    {
        std::unique_lock<std::mutex> a(m);
        auto* mp = a.release();
        if (cond) {
            std::lock_guard<std::mutex> b(*mp, std::adopt_lock);
            (void)b;
        } else {
            mp->unlock();
        }
    }
    // Checked try_to_lock transfer via *a.release().
    {
        std::unique_lock<std::mutex> a(m, std::try_to_lock);
        if (a.owns_lock()) {
            std::lock_guard<std::mutex> b(*a.release(), std::adopt_lock);
            (void)b;
        }
    }
    {
        std::unique_lock<std::mutex> a(m, std::try_to_lock);
        if (!a.owns_lock()) {
            std::lock_guard<std::mutex> b(*a.release());
            (void)b;
        }
    }
    // Saved owns_lock() bool before release(), then conditional adopt.
    {
        std::unique_lock<std::mutex> a(m, std::try_to_lock);
        bool owned = a.owns_lock();
        auto* mp = a.release();
        if (owned) {
            std::lock_guard<std::mutex> b(*mp, std::adopt_lock);
            (void)b;
        }
    }
    // Recursive mutex transfer via *a.release().
    {
        rm.lock();
        {
            std::unique_lock<std::recursive_mutex> a(rm);
            std::lock_guard<std::recursive_mutex> b(*a.release(), std::adopt_lock);
            (void)b;
        }
        rm.unlock();
    }
    // Pointer reassigned to a.release() after pointing elsewhere.
    {
        std::mutex* mp = &m2;
        std::unique_lock<std::mutex> a(m);
        mp = a.release();
        std::lock_guard<std::mutex> b(*mp, std::adopt_lock);
        (void)b;
    }
    // Inline assignment expression *(mp = a.release()).
    {
        std::mutex* mp = nullptr;
        std::unique_lock<std::mutex> a(m);
        std::lock_guard<std::mutex> b(*(mp = a.release()), std::adopt_lock);
        (void)b;
    }
}

std::unique_lock<std::mutex> test_r13_release_to_returned_guard_ok(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    return std::unique_lock<std::mutex>(*a.release(), std::adopt_lock);
}

void test_r13_release_adopted_then_released_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    std::unique_lock<std::mutex> b(*a.release(), std::adopt_lock);
    (void)b.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r13_release_ptr_adopted_then_released_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    auto* mp = a.release();
    std::unique_lock<std::mutex> b(*mp, std::adopt_lock);
    (void)b.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r13_release_without_adopt_double_lock_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    std::lock_guard<std::mutex> b(*a.release()); // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)b;
}

void test_r13_release_ptr_without_adopt_double_lock_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    auto* mp = a.release();
    std::lock_guard<std::mutex> b(*mp); // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)b;
}

void test_r13_release_scoped_without_adopt_double_lock_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    std::scoped_lock<std::mutex> b(*a.release()); // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)b;
}

void test_r13_release_self_assign_without_adopt_double_lock_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    a = std::unique_lock<std::mutex>(*a.release()); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void test_r13_mutex_ptr_without_unlock_double_lock_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    std::lock_guard<std::mutex> b(*a.mutex()); // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)b;
}

void test_r13_release_discarded_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    (void)a.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r13_release_deferred_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    std::unique_lock<std::mutex> b(*a.release(), std::defer_lock);
    (void)b;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r13_second_release_adopt_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    (void)a.release();
    std::lock_guard<std::mutex> b(*a.release(), std::adopt_lock);
    (void)b;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r13_release_then_mutex_unlock_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    (void)a.release();
    a.mutex()->unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r13_cond_release_then_unguarded_release_adopt_leak_bad(std::mutex& m, bool cond) {
    std::unique_lock<std::mutex> a(m);
    if (cond) {
        (void)a.release();
    }
    std::lock_guard<std::mutex> b(*a.release(), std::adopt_lock);
    (void)b;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r13_release_ptr_reassigned_leak_bad(std::mutex& m, std::mutex& m2) {
    std::unique_lock<std::mutex> a(m);
    auto* mp = a.release();
    mp = &m2;
    m2.lock();
    std::lock_guard<std::mutex> b(*mp, std::adopt_lock);
    (void)b;
} // expected-warning {{mutex locked without matching unlock on exit path}}

// ===========================================================================
// Round 14 regressions: lambda init-capture mutex/stack/detach detection &
// C++17+ compare_exchange(release, acquire/consume) negative checks
// ===========================================================================

void test_r14_capture_init_try_lock_leak_bad(std::mutex& m) {
    auto task = [ok = m.try_lock()]() { (void)ok; };
    (void)task;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r14_capture_init_lock_comma_leak_bad(std::mutex& m) {
    auto task = [p = (m.lock(), 1)]() { (void)p; };
    (void)task;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r14_capture_init_scoped_lock_double_bad(std::mutex& m) {
    auto task = [lk = std::scoped_lock<std::mutex, std::mutex>(m, m)]() { (void)lk; }; // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)task;
}

void test_r14_capture_init_unique_lock_after_lock_double_bad(std::mutex& m) {
    m.lock();
    auto task = [lk = std::unique_lock<std::mutex>(m)]() { (void)lk; }; // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)task;
    m.unlock();
}

void test_r14_capture_init_mutex_clean_ok(std::mutex& m) {
    // RAII unique_lock captured by value unlocks m when the closure dies.
    {
        auto task = [lk = std::unique_lock<std::mutex>(m)]() { (void)lk; };
        (void)task;
    }
    // try_lock result recorded in outer bool and conditionally unlocked.
    {
        bool ok = false;
        auto task = [x = (ok = m.try_lock())]() { (void)x; };
        (void)task;
        if (ok) m.unlock();
    }
    // Adopted lock transferred into lambda capture guard.
    {
        m.lock();
        auto task = [lk = std::unique_lock<std::mutex>(m, std::adopt_lock)]() { (void)lk; };
        (void)task;
    }
    // Unevaluated sizeof in capture init does not trigger lock analysis.
    {
        auto task = [n = sizeof(m.try_lock())]() { (void)n; };
        (void)task;
    }
    // Uninvoked lambda body has its own balanced lock/unlock; enclosing fn is clean.
    {
        auto task = [&m]() {
            m.lock();
            m.unlock();
        };
        (void)task;
    }
}

void test_r14_capture_init_spawn_stack_bad() {
    int local = 7;
    int* p = &local;
    auto task = [x = (custom_spawn_ptr(p), 1)]() { (void)x; }; // expected-warning {{stack address or local reference passed across thread boundary}}
    (void)task;
}

void test_r14_capture_init_detach_stack_bad() {
    int local = 7;
    std::thread t([&local]() { (void)local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto task = [x = (t.detach(), 1)]() { (void)x; };
    (void)task;
}

void test_r14_cmpxchg_release_acquire_cpp17_plus_ok(std::atomic<int>& a) {
    int exp = 0;
    (void)a.compare_exchange_weak(exp, 1, std::memory_order_release, std::memory_order_acquire);
    (void)a.compare_exchange_strong(exp, 2, std::memory_order_release, std::memory_order_consume);
    (void)a.compare_exchange_weak(exp, 3, std::memory_order_release, std::memory_order_relaxed);
}

// ===========================================================================
// Round 15 regressions:
//   1. Temporary lock guard ownership preserved until CFGTemporaryDtor
//   2. Default arguments (CXXDefaultArgExpr / CXXDefaultInitExpr) at thread boundaries
//   3. Constructor member/base/default initializers in mutex pre-scan & CFG
// ===========================================================================

void r15_use_under_lock() {}
bool r15_check_under_lock() { return true; }
void r15_take_ref_guard(const std::lock_guard<std::mutex>&, int) {}
void r15_take_val_guard(std::unique_lock<std::mutex>, int) {}

// --- Finding 1: Temporary guard ownership until destruction ---

void test_r15_temp_lock_guard_comma_double_bad(std::mutex& m) {
    (std::lock_guard<std::mutex>{m}, m.lock()); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r15_temp_unique_lock_comma_double_bad(std::mutex& m) {
    (std::unique_lock<std::mutex>{m}, m.lock()); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r15_temp_scoped_lock_comma_double_bad(std::mutex& m) {
    (std::scoped_lock{m}, m.lock()); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r15_temp_guard_call_arg_double_bad(std::mutex& m) {
    r15_take_ref_guard(std::lock_guard<std::mutex>{m}, (m.lock(), 1)); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r15_temp_val_guard_call_arg_double_bad(std::mutex& m) {
    r15_take_val_guard(std::unique_lock<std::mutex>{m}, (m.lock(), 1)); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r15_temp_two_guards_same_expr_double_bad(std::mutex& m) {
    (std::lock_guard<std::mutex>{m}, std::lock_guard<std::mutex>{m}); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void test_r15_temp_adopt_comma_double_bad(std::mutex& m) {
    m.lock();
    (std::lock_guard<std::mutex>{m, std::adopt_lock}, m.lock()); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void test_r15_temp_try_to_lock_comma_double_bad(std::mutex& m) {
    (std::unique_lock<std::mutex>{m, std::try_to_lock}, m.lock()); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r15_temp_unnamed_guard_no_leak_bad(std::mutex& m) {
    std::lock_guard<std::mutex>{m}; // expected-warning {{unnamed temporary lock guard is immediately destroyed}}
}

void test_r15_temp_adopt_unnamed_no_leak_bad(std::mutex& m) {
    m.lock();
    (std::lock_guard<std::mutex>{m, std::adopt_lock}); // expected-warning {{unnamed temporary lock guard is immediately destroyed}}
}

void test_r15_temp_adopt_ternary_missing_unlock_bad(std::mutex& m, bool cond) {
    m.lock();
    int x = cond ? (std::lock_guard<std::mutex>{m, std::adopt_lock}, 1) : 2;
    (void)x;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r15_temp_release_leak_bad(std::mutex& m) {
    (void)std::unique_lock<std::mutex>{m}.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r15_temp_guard_releases_at_semicolon_ok(std::mutex& m) {
    (std::unique_lock<std::mutex>{m}, r15_use_under_lock());
    m.lock();
    m.unlock();
}

void test_r15_temp_adopt_releases_at_semicolon_ok(std::mutex& m) {
    m.lock();
    (std::lock_guard<std::mutex>{m, std::adopt_lock}, r15_use_under_lock());
    m.lock();
    m.unlock();
}

std::unique_lock<std::mutex> test_r15_elided_return_guard_ok(std::mutex& m) {
    return std::unique_lock<std::mutex>(m);
}

std::unique_lock<std::mutex> test_r15_elided_return_adopt_guard_ok(std::mutex& m) {
    m.lock();
    return std::unique_lock<std::mutex>(m, std::adopt_lock);
}

void test_r15_elided_named_and_conditional_temps_ok(std::mutex& m1, std::mutex& m2, bool cond) {
    {
        auto lk = std::unique_lock<std::mutex>(m1);
        (void)lk;
    }
    if (cond && (std::lock_guard<std::mutex>{m1}, r15_check_under_lock())) {
        m1.lock();
        m1.unlock();
    }
    for (int i = 0; i < 2; ++i) {
        int x = cond ? (std::lock_guard<std::mutex>{m1}, 1)
                     : (std::lock_guard<std::mutex>{m2}, 2);
        (void)x;
        m1.lock();
        m1.unlock();
        m2.lock();
        m2.unlock();
    }
    {
        m1.lock();
        int x = cond ? (std::lock_guard<std::mutex>{m1, std::adopt_lock}, 1)
                     : (m1.unlock(), 2);
        (void)x;
    }
    {
        (std::unique_lock<std::mutex>{m1}.unlock(), m1.lock());
        m1.unlock();
    }
}

void test_r15_temp_recursive_mutex_ok(std::recursive_mutex& rm) {
    (std::lock_guard<std::recursive_mutex>{rm}, rm.lock());
    rm.unlock();
}

// --- Finding 2: Default arguments at annotated thread boundaries ---

static UnsafeCell r15_global_cell{};
static int r15_global_int = 0;

struct R15VoidCellJob {
    void* p = &r15_global_cell;
};

struct R15SafeJob {
    int* p = nullptr;
    void* q = &r15_global_int;
};

struct R15PtrJob {
    int* p = nullptr;
};

inline auto r15_bad_send_lambda = [h = ThreadLocalHandle{}]() { (void)h; };
inline auto r15_bad_sync_lambda = [p = &r15_global_cell]() { (void)p; };
inline auto r15_safe_lambda = [p = &r15_global_int]() { (void)p; };

SAFECPP_SPAWN_THREAD void r15_spawn_def_handle(ThreadLocalHandle h = {}) { (void)h; }
SAFECPP_SPAWN_THREAD void r15_spawn_def_cell_ptr(UnsafeCell* p = &r15_global_cell) { (void)p; }
SAFECPP_SPAWN_THREAD void r15_spawn_def_void_cell(void* p = &r15_global_cell) { (void)p; }
SAFECPP_SPAWN_THREAD void r15_spawn_def_cell_ref(UnsafeCell& r = r15_global_cell) { (void)r; }
SAFECPP_SPAWN_THREAD void r15_spawn_def_sp_cell(
    std::shared_ptr<UnsafeCell> p = std::shared_ptr<UnsafeCell>(&r15_global_cell)) {
    (void)p;
}
SAFECPP_SPAWN_THREAD void r15_spawn_def_rw_cell(
    std::reference_wrapper<UnsafeCell> r = std::ref(r15_global_cell)) {
    (void)r;
}
SAFECPP_SPAWN_THREAD void r15_spawn_def_lam_send(
    decltype(r15_bad_send_lambda) f = r15_bad_send_lambda) {
    (void)f;
}
SAFECPP_SPAWN_THREAD void r15_spawn_def_lam_sync(
    decltype(r15_bad_sync_lambda) f = r15_bad_sync_lambda) {
    (void)f;
}
SAFECPP_SPAWN_THREAD void r15_spawn_def_job_bad(R15VoidCellJob j = {}) { (void)j; }
SAFECPP_SPAWN_THREAD void r15_spawn_def_job_safe(R15SafeJob j = {}) { (void)j; }
SAFECPP_SPAWN_THREAD void r15_spawn_def_safe(int* p = nullptr,
                                             int n = 0,
                                             int* gp = &r15_global_int,
                                             std::basic_string<char> s = {},
                                             decltype(r15_safe_lambda) f = r15_safe_lambda) {
    (void)p;
    (void)n;
    (void)gp;
    (void)s;
    (void)f;
}

struct R15SpawnCtor {
    SAFECPP_SPAWN_THREAD R15SpawnCtor(ThreadLocalHandle h = {}) { (void)h; }
};

struct R15SpawnPool {
    SAFECPP_SPAWN_THREAD void submit(ThreadLocalHandle h = {}) { (void)h; }
};

void test_r15_default_args_bad() {
    r15_spawn_def_handle(); // expected-warning {{non-Send type transferred across thread boundary}}
    r15_spawn_def_cell_ptr(); // expected-warning {{non-Sync type shared across thread boundary}}
    r15_spawn_def_void_cell(); // expected-warning {{non-Sync type shared across thread boundary}}
    r15_spawn_def_cell_ref(); // expected-warning {{non-Sync type shared across thread boundary}}
    r15_spawn_def_sp_cell(); // expected-warning {{non-Sync type shared across thread boundary}}
    r15_spawn_def_rw_cell(); // expected-warning {{non-Sync type shared across thread boundary}}
    r15_spawn_def_lam_send(); // expected-warning {{non-Send type transferred across thread boundary}}
    r15_spawn_def_lam_sync(); // expected-warning {{non-Sync type shared across thread boundary}}
    r15_spawn_def_job_bad(); // expected-warning {{non-Sync type shared across thread boundary}}
    r15_spawn_def_job_bad(R15VoidCellJob{}); // expected-warning {{non-Sync type shared across thread boundary}}
    R15SpawnCtor s; // expected-warning {{non-Send type transferred across thread boundary}}
    (void)s;
    R15SpawnPool pool;
    pool.submit(); // expected-warning {{non-Send type transferred across thread boundary}}

    int local = 42;
    int* q = &r15_global_int;
    q = &local;
    custom_spawn(R15PtrJob{q}); // expected-warning {{stack address or local reference passed across thread boundary}}
}

void test_r15_default_args_ok() {
    r15_spawn_def_safe();
    r15_spawn_def_job_safe();
    r15_spawn_def_job_safe(R15SafeJob{});
    // Explicitly overriding a bad void* default with a safe pointer stays clean.
    r15_spawn_def_void_cell(nullptr);
    r15_spawn_def_void_cell(&r15_global_int);

    int local = 42;
    int* q = &local;
    q = &r15_global_int;
    custom_spawn(R15PtrJob{q});
}

// --- Finding 3: Constructor initializers in mutex pre-scan & CFG ---

struct R15TaskLeak {
    bool acquired;
    R15TaskLeak(std::mutex& m) : acquired(m.try_lock()) {} // expected-warning {{mutex locked without matching unlock on exit path}}
};

struct R15BaseTask {
    explicit R15BaseTask(bool) {}
};

struct R15DerivedTaskLeak : R15BaseTask {
    R15DerivedTaskLeak(std::mutex& m) : R15BaseTask(m.try_lock()) {} // expected-warning {{mutex locked without matching unlock on exit path}}
};

struct R15DoubleInitBad {
    int a;
    int b;
    R15DoubleInitBad(std::mutex& m)
        : a((m.lock(), 1)),
          b((m.lock(), 2)) { // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }
};

struct R15TempGuardInInitBad {
    int x;
    R15TempGuardInInitBad(std::mutex& m)
        : x((std::lock_guard<std::mutex>{m}, m.lock(), 1)) { // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }
};

struct R15DefaultMemberInitLeak {
    std::mutex& m;
    bool ok = m.try_lock();
    R15DefaultMemberInitLeak(std::mutex& mtx) : m(mtx) {} // expected-warning {{mutex locked without matching unlock on exit path}}
};

struct R15TaskClean {
    bool acquired;
    R15TaskClean(std::mutex& m) : acquired(m.try_lock()) {
        if (acquired) m.unlock();
    }
};

struct R15DefaultMemberInitClean {
    std::mutex& m;
    bool ok = m.try_lock();
    R15DefaultMemberInitClean(std::mutex& mtx) : m(mtx) {
        if (ok) m.unlock();
    }
};

struct R15GuardedUnique {
    std::unique_lock<std::mutex> lk;
    R15GuardedUnique(std::mutex& m) : lk(m) {}
};

struct R15GuardedLockGuard {
    std::lock_guard<std::mutex> lk;
    R15GuardedLockGuard(std::mutex& m) : lk(m) {}
};

struct R15GuardedAdopt {
    std::lock_guard<std::mutex> lk;
    R15GuardedAdopt(std::mutex& m) : lk((m.lock(), m), std::adopt_lock) {}
};

struct R15AggWithUnnamedBitfield {
    int : 4;
    int& r;
};

SAFECPP_SPAWN_THREAD void r15_spawn_unnamed_bitfield_agg(R15AggWithUnnamedBitfield a) { (void)a; }

void test_r15_unnamed_bitfield_agg_ref_bad() {
    int local = 1;
    r15_spawn_unnamed_bitfield_agg(R15AggWithUnnamedBitfield{local}); // expected-warning {{stack address or local reference passed across thread boundary}}
}

void test_r15_unnamed_bitfield_agg_ref_ok() {
    r15_spawn_unnamed_bitfield_agg(R15AggWithUnnamedBitfield{r15_global_int});
}

struct R15DefaultInitTempDoubleBad {
    std::mutex& m;
    int a = (std::lock_guard<std::mutex>{m}, m.lock(), 1); // expected-warning {{double lock of non-recursive mutex on same path}}
    R15DefaultInitTempDoubleBad(std::mutex& mtx) : m(mtx) { m.unlock(); }
};

struct R15DefaultInitAdoptTempDoubleBad {
    std::mutex& m;
    int a = (m.lock(), std::lock_guard<std::mutex>{m, std::adopt_lock}, m.lock(), 1); // expected-warning {{double lock of non-recursive mutex on same path}}
    R15DefaultInitAdoptTempDoubleBad(std::mutex& mtx) : m(mtx) {}
};

struct R15DefaultInitTempCleanOk {
    std::mutex& m;
    int a = (std::lock_guard<std::mutex>{m}, 1);
    R15DefaultInitTempCleanOk(std::mutex& mtx) : m(mtx) {
        m.lock();
        m.unlock();
    }
};

struct R15DefaultInitGuardMemberOk {
    std::mutex& m;
    std::unique_lock<std::mutex> lk = std::unique_lock<std::mutex>(m);
    R15DefaultInitGuardMemberOk(std::mutex& mtx) : m(mtx) {}
};

struct R15DefaultInitAdoptMemberOk {
    std::mutex& m;
    std::unique_lock<std::mutex> lk = std::unique_lock<std::mutex>((m.lock(), m), std::adopt_lock);
    R15DefaultInitAdoptMemberOk(std::mutex& mtx) : m(mtx) {}
};

// ===========================================================================
// Round 16 regressions:
//   1. Expand default arguments (CXXDefaultArgExpr) during mutex analysis
//   2. Preserve stack provenance when aggregate arguments are copied/mutated
// ===========================================================================

// --- Finding 1: Default arguments in mutex CFG analysis ---

static std::mutex r16_m;

void r16_consume_try_lock(bool = r16_m.try_lock()) {}
void r16_lock_default(int = (r16_m.lock(), 0)) {}
void r16_done_unlock(int = (r16_m.unlock(), 0)) {}
void r16_hold(std::unique_lock<std::mutex> = std::unique_lock<std::mutex>(r16_m)) {}
void r16_hold_ref(const std::lock_guard<std::mutex>& = std::lock_guard<std::mutex>(r16_m)) {}
void r16_hold_adopt(
    std::unique_lock<std::mutex> = std::unique_lock<std::mutex>(r16_m, std::adopt_lock)) {}
void r16_hold_release(int = (std::unique_lock<std::mutex>(r16_m).release(), 0)) {}

struct R16CtorDefLock {
    R16CtorDefLock(bool = r16_m.try_lock()) {}
};

void test_r16_default_arg_try_lock_leak_bad() {
    r16_consume_try_lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r16_default_arg_lock_leak_bad() {
    r16_lock_default();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r16_default_arg_release_leak_bad() {
    r16_hold_release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r16_ctor_default_arg_try_lock_leak_bad() {
    R16CtorDefLock x;
    (void)x;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r16_default_arg_hold_double_lock_bad() {
    r16_m.lock();
    r16_hold(); // expected-warning {{double lock of non-recursive mutex on same path}}
    r16_m.unlock();
}

void test_r16_default_arg_hold_comma_double_lock_bad() {
    (r16_hold(), r16_m.lock()); // expected-warning {{double lock of non-recursive mutex on same path}}
    r16_m.unlock();
}

struct R16DefInitCallsDefArgDoubleBad {
    int a = (r16_m.lock(), r16_hold(), 0); // expected-warning {{double lock of non-recursive mutex on same path}}
    R16DefInitCallsDefArgDoubleBad() { r16_m.unlock(); }
};

struct R16DefInitCallsDefArgReleaseLeakBad {
    int a = (r16_hold_release(), 0);
    R16DefInitCallsDefArgReleaseLeakBad() {} // expected-warning {{mutex locked without matching unlock on exit path}}
};

void test_r16_default_arg_mutex_ok(bool cond) {
    // Default arg unlocks m -> clean, no false leak.
    r16_m.lock();
    r16_done_unlock();

    // Default arg locks m, second default arg unlocks m -> clean.
    r16_lock_default();
    r16_done_unlock();

    // Temporary unique_lock / lock_guard inside default arg unlocks at end of full-expression.
    r16_hold();
    r16_hold();
    r16_hold_ref();
    r16_m.lock();
    r16_m.unlock();

    // Adopt-lock guard inside default arg releases previously-locked mutex.
    r16_m.lock();
    r16_hold_adopt();

    // Conditional temporary guard in default arg followed by another call.
    int x = cond ? (r16_hold(), 1) : 2;
    (void)x;
    r16_hold();

    r16_m.lock();
    int y = cond ? (r16_hold_adopt(), 1) : (r16_m.unlock(), 2);
    (void)y;

    // Explicit argument overrides default arg (no try_lock executed).
    r16_consume_try_lock(false);
}

struct R16DefInitCallsDefArgOk {
    int a = (r16_hold(), 0);
    R16DefInitCallsDefArgOk() {
        r16_m.lock();
        r16_m.unlock();
    }
};

// --- Finding 2: Aggregate stack provenance across copies, mutations, and lambdas ---

static int r16_shared = 0;

struct R16Packet {
    int* ptr;
};

struct R16Pair {
    int* a;
    int* b;
};

struct R16RefPacket {
    int& r;
};

struct R16Nested {
    R16Packet inner;
};

struct R16NestedPair {
    R16Packet inner;
    int* other;
};

struct R16Wrapper {
    std::span<int> s;
};

struct R16Derived : R16Packet {
    int tag;
};

struct R16WithDef {
    int* a = &r16_shared;
    int* b;
};

struct R16CtorBox {
    int* ptr;
    explicit R16CtorBox(int* p) : ptr(p) {}
};

struct R16RwPacket {
    std::reference_wrapper<int> rw;
};

struct R16VoidPacket {
    void* ptr;
};

SAFECPP_SPAWN_THREAD void r16_spawn_packet(R16Packet p) { (void)p; }
SAFECPP_SPAWN_THREAD void r16_spawn_pair(R16Pair p) { (void)p; }
SAFECPP_SPAWN_THREAD void r16_spawn_ref_packet(R16RefPacket p) { (void)p; }
SAFECPP_SPAWN_THREAD void r16_spawn_nested(R16Nested n) { (void)n; }
SAFECPP_SPAWN_THREAD void r16_spawn_nested_pair(R16NestedPair n) { (void)n; }
SAFECPP_SPAWN_THREAD void r16_spawn_wrapper(R16Wrapper w) { (void)w; }
SAFECPP_SPAWN_THREAD void r16_spawn_derived(R16Derived d) { (void)d; }
SAFECPP_SPAWN_THREAD void r16_spawn_with_def(R16WithDef d) { (void)d; }
SAFECPP_SPAWN_THREAD void r16_spawn_ctor_box(R16CtorBox b) { (void)b; }
SAFECPP_SPAWN_THREAD void r16_spawn_rw_packet(R16RwPacket p) { (void)p; }
SAFECPP_SPAWN_THREAD void r16_spawn_void_packet(R16VoidPacket p) { (void)p; }
SAFECPP_SPAWN_THREAD void r16_spawn_span(std::span<int> s) { (void)s; }

void r16_packet_worker(R16Packet) {}
void r16_opaque_mutate(R16Packet&, int*);
void r16_opaque_read(const R16Packet&);

void test_r16_agg_stack_escape_bad(bool cond) {
    int local = 0;
    int local2 = 1;

    {
        R16Packet p{&local};
        r16_spawn_packet(p); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Packet p{&local};
        R16Packet q = p;
        r16_spawn_packet(q); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Packet p{&r16_shared};
        p = R16Packet{&local};
        r16_spawn_packet(p); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Packet p{&r16_shared};
        p.ptr = &local;
        r16_spawn_packet(p); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Packet p{&r16_shared};
        if (cond) p.ptr = &local;
        r16_spawn_packet(p); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Packet p{&local};
        if (cond) p.ptr = &r16_shared;
        r16_spawn_packet(p); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Pair pr{&local, &local2};
        pr.a = &r16_shared;
        r16_spawn_pair(pr); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16RefPacket rp{local};
        r16_spawn_ref_packet(rp); // expected-warning {{stack address or local reference passed across thread boundary}}
        custom_spawn_int_ref(rp.r); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Nested n{{&local}};
        r16_spawn_nested(n); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Nested n{R16Packet{&local}};
        r16_spawn_nested(n); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16NestedPair np{{&local}, &local2};
        np.inner.ptr = &r16_shared;
        r16_spawn_nested_pair(np); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Wrapper w{std::span<int>{&local, 1}};
        r16_spawn_wrapper(w); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        std::span<int> sp{&local, 1};
        r16_spawn_span(sp); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Derived d{{&local}, 1};
        r16_spawn_derived(d); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16WithDef wd{.b = &local};
        r16_spawn_with_def(wd); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16CtorBox b(&local);
        r16_spawn_ctor_box(b); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Packet p{&local};
        std::thread t1([p] { (void)p; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        t1.detach();
    }
    {
        R16Packet p{&local};
        std::thread t2(r16_packet_worker, p); // expected-warning {{stack address or local reference passed across thread boundary}}
        t2.detach();
    }
    {
        R16Packet p{&local};
        std::jthread jt(r16_packet_worker, p); // expected-warning {{stack address or local reference passed across thread boundary}}
        jt.detach();
    }
    {
        R16Packet p{&local};
        custom_spawn([p] { (void)p; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Packet a{&local};
        R16Packet b{&r16_shared};
        std::swap(a, b);
        r16_spawn_packet(b); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Packet p{&local};
        R16Packet old = std::exchange(p, R16Packet{&r16_shared});
        r16_spawn_packet(old); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Packet p{&r16_shared};
        r16_opaque_mutate(p, &local);
        r16_spawn_packet(p); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Packet p{&local};
        r16_opaque_read(p);
        r16_spawn_packet(p); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Packet p{&local};
        custom_spawn_ptr(p.ptr); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Packet p{&r16_shared};
        R16Packet& ref = p;
        ref.ptr = &local;
        r16_spawn_packet(p); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Packet p{&r16_shared};
        R16Packet* pp = &p;
        pp->ptr = &local;
        r16_spawn_packet(p); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Packet p(&local);
        r16_spawn_packet(p); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16RwPacket p{std::ref(local)};
        r16_spawn_rw_packet(p); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16VoidPacket vp{&local};
        r16_spawn_void_packet(vp); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R16Packet p{&local};
        const R16Packet& cp = p;
        r16_spawn_packet(cp); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        std::array<int*, 2> arr{&local, &r16_shared};
        custom_spawn(arr); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
}

void test_r16_agg_stack_escape_ok() {
    int local = 0;

    {
        R16Packet p{&r16_shared};
        r16_spawn_packet(p);
    }
    {
        R16Packet p{&local};
        p.ptr = &r16_shared;
        r16_spawn_packet(p);
    }
    {
        R16Packet p{&local};
        p = R16Packet{&r16_shared};
        r16_spawn_packet(p);
    }
    {
        R16Packet p{&local};
        R16Packet q = p;
        q.ptr = &r16_shared;
        r16_spawn_packet(q);
    }
    {
        R16Pair pr{&local, &r16_shared};
        pr.a = &r16_shared;
        r16_spawn_pair(pr);
    }
    {
        R16RefPacket rp{r16_shared};
        r16_spawn_ref_packet(rp);
        custom_spawn_int_ref(rp.r);
    }
    {
        R16Nested n{{&local}};
        n.inner.ptr = &r16_shared;
        r16_spawn_nested(n);
    }
    {
        R16Nested n{{&local}};
        n.inner = R16Packet{&r16_shared};
        r16_spawn_nested(n);
    }
    {
        R16Wrapper w{std::span<int>{&r16_shared, 1}};
        r16_spawn_wrapper(w);
    }
    {
        R16Wrapper w{std::span<int>{&local, 1}};
        w.s = std::span<int>{&r16_shared, 1};
        r16_spawn_wrapper(w);
    }
    {
        R16Derived d{{&local}, 1};
        d.ptr = &r16_shared;
        r16_spawn_derived(d);
    }
    {
        R16WithDef wd{.b = &local};
        wd.b = &r16_shared;
        r16_spawn_with_def(wd);
    }
    {
        R16CtorBox b(&local);
        b.ptr = &r16_shared;
        r16_spawn_ctor_box(b);
    }
    {
        R16Packet p{&local};
        p.ptr = &r16_shared;
        std::thread t1([p] { (void)p; });
        t1.detach();
    }
    {
        R16Packet p{&r16_shared};
        std::thread t2(r16_packet_worker, p);
        t2.detach();
    }
    {
        R16Packet p{&local};
        std::thread t_joined([p] { (void)p; });
        t_joined.join();
    }
    {
        R16Packet p{&local};
        std::thread t_joined2(r16_packet_worker, p);
        t_joined2.join();
    }
    {
        R16Packet a{&local};
        R16Packet b{&r16_shared};
        std::swap(a, b);
        r16_spawn_packet(a);
    }
    {
        R16Packet p{&local};
        (void)std::exchange(p, R16Packet{&r16_shared});
        r16_spawn_packet(p);
    }
    {
        R16Packet p{&local};
        R16Packet& ref = p;
        ref.ptr = &r16_shared;
        r16_spawn_packet(p);
    }
    {
        R16Packet p{&local};
        R16Packet* pp = &p;
        pp->ptr = &r16_shared;
        r16_spawn_packet(p);
    }
    {
        R16Packet p{&r16_shared};
        r16_opaque_mutate(p, &r16_shared);
        r16_spawn_packet(p);
    }
    {
        R16Packet p{&local};
        p.ptr = &r16_shared;
        custom_spawn_ptr(p.ptr);
    }
    {
        R16Packet p(&r16_shared);
        r16_spawn_packet(p);
    }
    {
        R16RwPacket p{std::ref(local)};
        p.rw = std::ref(r16_shared);
        r16_spawn_rw_packet(p);
    }
    {
        R16VoidPacket vp{&local};
        vp.ptr = &r16_shared;
        r16_spawn_void_packet(vp);
    }
    {
        std::array<int*, 2> arr{&r16_shared, &r16_shared};
        custom_spawn(arr);
    }
}

// ============================================================================
// Round 17 regressions:
//   1. Transfer moved guard ownership to temporary unique_lock / shared_lock
//   2. Exclude compile-time-only if consteval / consteval edges in mutex CFG
// ============================================================================

void test_r17_moved_temp_comma_double_lock_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    (std::unique_lock<std::mutex>(std::move(g)), m.lock()); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r17_moved_temp_release_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    (std::unique_lock<std::mutex>(std::move(g)).release(), 0);
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r17_moved_temp_try_lock_comma_double_lock_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m, std::try_to_lock);
    (std::unique_lock<std::mutex>(std::move(g)), m.lock()); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r17_moved_temp_defer_comma_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m, std::defer_lock);
    (std::unique_lock<std::mutex>(std::move(g)), m.lock());
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r17_moved_temp_cond_disassociated_release_leak_bad(std::mutex& m, bool cond) {
    std::unique_lock<std::mutex> g(m);
    if (cond) {
        (void)g.release();
    }
    (std::unique_lock<std::mutex>(std::move(g)), 0);
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r17_moved_temp_ternary_false_release_leak_bad(std::mutex& m, bool cond) {
    std::unique_lock<std::mutex> g(m);
    int x = cond ? (std::unique_lock<std::mutex>(std::move(g)), 1)
                 : ((void)g.release(), 2);
    (void)x;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r17_moved_temp_ternary_true_release_leak_bad(std::mutex& m, bool cond) {
    std::unique_lock<std::mutex> g(m);
    int x = cond ? (std::unique_lock<std::mutex>(std::move(g)).release(), 1)
                 : 2;
    (void)x;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r17_moved_temp_unnamed_no_double_or_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    std::unique_lock<std::mutex>(std::move(g)); // expected-warning {{unnamed temporary lock guard is immediately destroyed}}
    m.lock();
    m.unlock();
}

void test_r17_moved_temp_clean_ok(std::mutex& m, std::recursive_mutex& rm, bool cond) {
    {
        std::unique_lock<std::mutex> g(m);
        (std::unique_lock<std::mutex>(std::move(g)), r15_use_under_lock());
        m.lock();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> g(m);
        (std::unique_lock<std::mutex>(std::move(g)).unlock(), m.lock());
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> g(m);
        std::unique_lock<std::mutex>(std::move(g)).release()->unlock();
    }
    {
        std::unique_lock<std::mutex> g(m, std::defer_lock);
        (std::unique_lock<std::mutex>(std::move(g)), m.lock());
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> g(m);
        g.unlock();
        (std::unique_lock<std::mutex>(std::move(g)), m.lock());
        m.unlock();
    }
    {
        std::unique_lock<std::recursive_mutex> g(rm);
        (std::unique_lock<std::recursive_mutex>(std::move(g)), rm.lock());
        rm.unlock();
    }
    {
        std::unique_lock<std::mutex> g(m);
        int x = cond ? (std::unique_lock<std::mutex>(std::move(g)), 1) : 2;
        (void)x;
    }
    {
        std::unique_lock<std::mutex> g(m);
        int x = cond ? (std::unique_lock<std::mutex>(std::move(g)), 1)
                     : (g.unlock(), 2);
        (void)x;
        m.lock();
        m.unlock();
    }
}

void test_r17_consteval_mutex_branches_ok(std::mutex& m) {
    if consteval {
        m.lock();
    }
    if !consteval {
        m.lock();
        m.unlock();
    } else {
        m.lock();
    }
    m.lock();
    if consteval {
        m.lock();
    }
    m.unlock();
    if constexpr (false) {
        m.lock();
    }
}

constexpr void test_r17_constexpr_fn_consteval_mutex_ok(std::mutex& m) {
    if consteval {
        m.lock();
    } else {
        m.lock();
        m.unlock();
    }
}

constexpr void test_r17_constexpr_fn_not_consteval_unlock_ok(std::mutex& m) {
    m.lock();
    if !consteval {
        m.unlock();
    }
}

consteval void test_r17_consteval_fn_mutex_ok(std::mutex& m) {
    m.lock();
}

void test_r17_if_consteval_else_leak_bad(std::mutex& m) {
    if consteval {
    } else {
        m.lock();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r17_if_not_consteval_then_leak_bad(std::mutex& m) {
    if !consteval {
        m.lock();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

constexpr void test_r17_constexpr_fn_if_consteval_else_leak_bad(std::mutex& m) {
    if consteval {
    } else {
        m.lock();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

constexpr void test_r17_constexpr_fn_if_not_consteval_double_bad(std::mutex& m) {
    m.lock();
    if !consteval {
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    }
    m.unlock();
}

// =========================================================================
// Round 18: SAFECPP_SPAWN_THREAD annotated member operators (offsetting
// receiver arg 0 for implicit-object and C++23 static operators, while
// keeping arg 0 paired with param 0 for C++23 explicit-object operators).
// =========================================================================

static int r18_shared_int = 7;

struct R18MemberOpSpawner {
    SAFECPP_SPAWN_THREAD void operator()(int& x) const { (void)x; }
    SAFECPP_SPAWN_THREAD void operator()(UnsafeCell& c) const { (void)c; }
    SAFECPP_SPAWN_THREAD void operator()(ThreadLocalHandle h) const { (void)h; }
    SAFECPP_SPAWN_THREAD void operator()(int* p) const { (void)p; }
    SAFECPP_SPAWN_THREAD void operator<<(int& x) const { (void)x; }
    SAFECPP_SPAWN_THREAD void operator[](int& x) const { (void)x; }
    SAFECPP_SPAWN_THREAD void operator+=(int& x) const { (void)x; }
};

struct R18DefaultArgOpSpawner {
    SAFECPP_SPAWN_THREAD void operator()(int& x = r18_shared_int) const { (void)x; }
};

struct R18NotSendDefaultOpSpawner {
    SAFECPP_SPAWN_THREAD void operator()(int& x, ThreadLocalHandle h = {}) const {
        (void)x;
        (void)h;
    }
};

struct R18StaticOpSpawner {
    SAFECPP_SPAWN_THREAD static void operator()(int& x) { (void)x; }
    SAFECPP_SPAWN_THREAD static void operator()(int* p) { (void)p; }
    SAFECPP_SPAWN_THREAD static void operator[](int& x) { (void)x; }
};

struct R18StaticPtrMutator {
    static void operator()(int*& out, int* in) { out = in; }
};

struct R18ExplicitObjSpawner {
    SAFECPP_SPAWN_THREAD void operator()(this const R18ExplicitObjSpawner&, int& x) { (void)x; }
};

struct R18ExplicitObjByValSpawner {
    SAFECPP_SPAWN_THREAD void operator()(this R18ExplicitObjByValSpawner, int& x) { (void)x; }
};

struct R18ExplicitObjPtrMutator {
    void operator()(this const R18ExplicitObjPtrMutator&, int*& out, int* in) { out = in; }
};

struct SAFECPP_NOT_SEND R18NotSendSpawner {
    SAFECPP_SPAWN_THREAD void run(int& x) const { (void)x; }
    SAFECPP_SPAWN_THREAD void operator()(int& x) const { (void)x; }
};

struct R18TemplateOpSpawner {
    template <typename T>
    SAFECPP_SPAWN_THREAD void operator()(int& x, T&& y) const {
        (void)x;
        (void)y;
    }
};

struct R18MutexPtrMutator {
    void operator()(std::mutex*& mp) const { (void)mp; }
};

static R18MemberOpSpawner r18_global_spawner;
static R18ExplicitObjSpawner r18_global_explicit_spawner;

void test_r18_member_operator_spawn_ok(std::mutex& m) {
    static int shared = 1;
    R18MemberOpSpawner local_spawner;
    R18NotSendSpawner not_send_spawner;
    R18TemplateOpSpawner tpl_spawner;
    R18DefaultArgOpSpawner def_spawner;
    R18StaticOpSpawner static_spawner;
    R18ExplicitObjByValSpawner explicit_val_spawner;
    R18MutexPtrMutator mutex_mut;

    r18_global_spawner(shared);
    local_spawner(shared);
    local_spawner.operator()(shared);
    not_send_spawner.run(shared);
    not_send_spawner(shared);
    local_spawner << shared;
    local_spawner[shared];
    local_spawner += shared;
    def_spawner();
    def_spawner(shared);

    int local = 2;
    tpl_spawner(shared, local);
    int* p = &local;
    p = &shared;
    local_spawner(p);

    static_spawner(shared);
    static_spawner[shared];
    R18StaticOpSpawner::operator()(shared);
    r18_global_explicit_spawner(shared);
    explicit_val_spawner(shared);

    // Member operator mutating std::mutex*& marks `mp` mutated (no false alias to `m`).
    std::mutex* mp = &m;
    mutex_mut(mp);
    mp->lock();
    m.lock();
    m.unlock();
    mp->unlock();
}

void test_r18_member_operator_spawn_bad() {
    static int shared = 1;
    static UnsafeCell static_cell{};
    int local = 1;
    R18MemberOpSpawner local_spawner;
    R18NotSendSpawner not_send_spawner;
    R18TemplateOpSpawner tpl_spawner;
    R18DefaultArgOpSpawner def_spawner;
    R18NotSendDefaultOpSpawner ns_def_spawner;
    R18StaticOpSpawner static_spawner;
    R18StaticPtrMutator static_mut;
    R18ExplicitObjByValSpawner explicit_val_spawner;
    R18ExplicitObjPtrMutator explicit_mut;

    r18_global_spawner(local); // expected-warning {{stack address or local reference passed across thread boundary}}
    local_spawner(local); // expected-warning {{stack address or local reference passed across thread boundary}}
    local_spawner.operator()(local); // expected-warning {{stack address or local reference passed across thread boundary}}
    not_send_spawner.run(local); // expected-warning {{stack address or local reference passed across thread boundary}}
    not_send_spawner(local); // expected-warning {{stack address or local reference passed across thread boundary}}
    tpl_spawner(local, shared); // expected-warning {{stack address or local reference passed across thread boundary}}
    local_spawner(static_cell); // expected-warning {{non-Sync type shared across thread boundary}}
    local_spawner(ThreadLocalHandle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    local_spawner(&local); // expected-warning {{stack address or local reference passed across thread boundary}}

    int* p = &shared;
    p = &local;
    local_spawner(p); // expected-warning {{stack address or local reference passed across thread boundary}}

    local_spawner << local; // expected-warning {{stack address or local reference passed across thread boundary}}
    local_spawner[local]; // expected-warning {{stack address or local reference passed across thread boundary}}
    local_spawner += local; // expected-warning {{stack address or local reference passed across thread boundary}}
    def_spawner(local); // expected-warning {{stack address or local reference passed across thread boundary}}
    ns_def_spawner(shared); // expected-warning {{non-Send type transferred across thread boundary}}

    // C++23 static operator() / operator[]
    static_spawner(local); // expected-warning {{stack address or local reference passed across thread boundary}}
    static_spawner[local]; // expected-warning {{stack address or local reference passed across thread boundary}}
    R18StaticOpSpawner::operator()(local); // expected-warning {{stack address or local reference passed across thread boundary}}

    int* p2 = &shared;
    static_mut(p2, &local);
    static_spawner(p2); // expected-warning {{stack address or local reference passed across thread boundary}}

    // C++23 explicit-object (deducing-this) operator()
    r18_global_explicit_spawner(local); // expected-warning {{stack address or local reference passed across thread boundary}}
    explicit_val_spawner(local); // expected-warning {{stack address or local reference passed across thread boundary}}

    int* p3 = &shared;
    explicit_mut(p3, &local);
    local_spawner(p3); // expected-warning {{stack address or local reference passed across thread boundary}}
}

// =========================================================================
// Round 19 regression tests: deep balanced recursive mutex acquisitions
// =========================================================================

void test_r19_recursive_mutex_balanced_deep_ok(std::recursive_mutex& rm,
                                               std::recursive_timed_mutex& rtm,
                                               bool cond) {
    // 4 balanced lock/unlock calls on std::recursive_mutex
    rm.lock();
    rm.lock();
    rm.lock();
    rm.lock();
    do_work();
    rm.unlock();
    rm.unlock();
    rm.unlock();
    rm.unlock();

    // 5 balanced lock/unlock calls on std::recursive_mutex
    rm.lock();
    rm.lock();
    rm.lock();
    rm.lock();
    rm.lock();
    do_work();
    rm.unlock();
    rm.unlock();
    rm.unlock();
    rm.unlock();
    rm.unlock();

    // 8 balanced lock/unlock calls on std::recursive_mutex
    rm.lock();
    rm.lock();
    rm.lock();
    rm.lock();
    rm.lock();
    rm.lock();
    rm.lock();
    rm.lock();
    do_work();
    rm.unlock();
    rm.unlock();
    rm.unlock();
    rm.unlock();
    rm.unlock();
    rm.unlock();
    rm.unlock();
    rm.unlock();

    // 4, 5, and 8 balanced lock/unlock calls on std::recursive_timed_mutex
    rtm.lock();
    rtm.lock();
    rtm.lock();
    rtm.lock();
    do_work();
    rtm.unlock();
    rtm.unlock();
    rtm.unlock();
    rtm.unlock();

    rtm.lock();
    rtm.lock();
    rtm.lock();
    rtm.lock();
    rtm.lock();
    do_work();
    rtm.unlock();
    rtm.unlock();
    rtm.unlock();
    rtm.unlock();
    rtm.unlock();

    rtm.lock();
    rtm.lock();
    rtm.lock();
    rtm.lock();
    rtm.lock();
    rtm.lock();
    rtm.lock();
    rtm.lock();
    do_work();
    rtm.unlock();
    rtm.unlock();
    rtm.unlock();
    rtm.unlock();
    rtm.unlock();
    rtm.unlock();
    rtm.unlock();
    rtm.unlock();

    // 4 nested std::lock_guard<std::recursive_mutex> guards
    {
        std::lock_guard<std::recursive_mutex> g1(rm);
        std::lock_guard<std::recursive_mutex> g2(rm);
        std::lock_guard<std::recursive_mutex> g3(rm);
        std::lock_guard<std::recursive_mutex> g4(rm);
        do_work();
    }

    // 6 nested lock_guard / unique_lock guards on std::recursive_mutex
    {
        std::lock_guard<std::recursive_mutex> g1(rm);
        std::unique_lock<std::recursive_mutex> g2(rm);
        std::lock_guard<std::recursive_mutex> g3(rm);
        std::unique_lock<std::recursive_mutex> g4(rm);
        std::lock_guard<std::recursive_mutex> g5(rm);
        std::unique_lock<std::recursive_mutex> g6(rm);
        do_work();
    }

    // Conditional 4th lock
    rm.lock();
    rm.lock();
    rm.lock();
    if (cond) {
        rm.lock();
        do_work();
        rm.unlock();
    }
    rm.unlock();
    rm.unlock();
    rm.unlock();

    // 4 locks + 5 unlocks (no leak; unlock-without-lock is not a gate diagnostic)
    rm.lock();
    rm.lock();
    rm.lock();
    rm.lock();
    rm.unlock();
    rm.unlock();
    rm.unlock();
    rm.unlock();
    rm.unlock();

    // Deep nested guards (>= 8) with conditional unique_lock owns_lock() check
    {
        std::lock_guard<std::recursive_mutex> g1(rm);
        std::lock_guard<std::recursive_mutex> g2(rm);
        std::lock_guard<std::recursive_mutex> g3(rm);
        std::lock_guard<std::recursive_mutex> g4(rm);
        std::lock_guard<std::recursive_mutex> g5(rm);
        std::lock_guard<std::recursive_mutex> g6(rm);
        std::lock_guard<std::recursive_mutex> g7(rm);
        std::lock_guard<std::recursive_mutex> g8(rm);
        std::unique_lock<std::recursive_mutex> g9(rm, std::try_to_lock);
        if (g9.owns_lock()) {
            do_work();
            g9.unlock();
        }
    }
}

void test_r19_recursive_mutex_4lock_3unlock_bad(std::recursive_mutex& rm) {
    rm.lock();
    rm.lock();
    rm.lock();
    rm.lock();
    do_work();
    rm.unlock();
    rm.unlock();
    rm.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r19_recursive_timed_mutex_4lock_3unlock_bad(std::recursive_timed_mutex& rtm) {
    rtm.lock();
    rtm.lock();
    rtm.lock();
    rtm.lock();
    do_work();
    rtm.unlock();
    rtm.unlock();
    rtm.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r19_recursive_mutex_5lock_4unlock_bad(std::recursive_mutex& rm) {
    rm.lock();
    rm.lock();
    rm.lock();
    rm.lock();
    rm.lock();
    rm.unlock();
    rm.unlock();
    rm.unlock();
    rm.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r19_recursive_mutex_8lock_7unlock_bad(std::recursive_mutex& rm) {
    rm.lock();
    rm.lock();
    rm.lock();
    rm.lock();
    rm.lock();
    rm.lock();
    rm.lock();
    rm.lock();
    rm.unlock();
    rm.unlock();
    rm.unlock();
    rm.unlock();
    rm.unlock();
    rm.unlock();
    rm.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r19_recursive_mutex_cond_4th_leak_bad(std::recursive_mutex& rm, bool cond) {
    rm.lock();
    rm.lock();
    rm.lock();
    if (cond) {
        rm.lock();
    }
    rm.unlock();
    rm.unlock();
    rm.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r19_recursive_mutex_nested_guards_plus_raw_leak_bad(std::recursive_mutex& rm) {
    std::lock_guard<std::recursive_mutex> g1(rm);
    std::lock_guard<std::recursive_mutex> g2(rm);
    std::lock_guard<std::recursive_mutex> g3(rm);
    std::lock_guard<std::recursive_mutex> g4(rm);
    rm.lock();
    do_work();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r19_recursive_mutex_unbalanced_loop_bad(std::recursive_mutex& rm, bool cond) {
    while (cond) {
        rm.lock();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r19_recursive_mutex_unbalanced_loop_with_branch_and_after_bad(
    std::recursive_mutex& rm, std::mutex& m, bool cond, bool flag) {
    while (cond) {
        if (flag) {
            do_work();
        }
        rm.lock();
    }
    m.lock();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

// =========================================================================
// Round 20 regression tests:
//   1. Lifetime-extended lock guard temporaries (const& / &&)
//   2. Flow-sensitive aliasing of ordinary mutex addresses (&m, addressof, etc.)
// =========================================================================

void r20_reset_ptr_out(std::mutex** pp);
void r20_reset_ptr_ref(std::mutex*& p);
void r20_read_const_ref(std::mutex* const& p);

struct R20MemberMutexHolder {
    std::mutex m;
    std::mutex other;

    void member_ptr_rebind_ok() {
        auto* p = &m;
        p->lock();
        p = &other;
        m.unlock();
    }

    void member_ptr_leak_bad() {
        auto* p = &m;
        p->lock();
        p = &other;
        p->lock();
        other.unlock();
    } // expected-warning {{mutex locked without matching unlock on exit path}}
};

void test_r20_lifetime_extended_guard_ok(std::mutex& m, std::mutex& other, bool cond) {
    // Clean const& lifetime-extended lock_guard (no leak, no unnamed-guard warning).
    {
        const auto& g = std::lock_guard<std::mutex>(m);
        (void)g;
        do_work();
    }

    // Direct-list-initialized const& lifetime-extended lock_guard.
    {
        const std::lock_guard<std::mutex>& g{m};
        (void)g;
        do_work();
    }

    // Comma-expression lifetime-extended lock_guard.
    {
        const auto& g = (do_work(), std::lock_guard<std::mutex>(m));
        (void)g;
    }

    // Lifetime-extended unique_lock unlocked explicitly, then raw lock/unlock.
    {
        auto&& g = std::unique_lock<std::mutex>(m);
        g.unlock();
        m.lock();
        m.unlock();
    }

    // Non-lifetime-extended reference to an existing guard: no double unlock or leak.
    {
        std::unique_lock<std::mutex> a(m);
        auto& ref = a;
        (void)ref;
        do_work();
    }
    {
        std::unique_lock<std::mutex> a(m);
        auto& ref = a;
        ref.unlock();
        m.lock();
        m.unlock();
    }

    // Reference to a lifetime-extended guard mutates that extended guard cleanly.
    {
        auto&& g = std::unique_lock<std::mutex>(m);
        auto& ref = g;
        ref.unlock();
        m.lock();
        m.unlock();
    }

    // Lifetime-extended adopt_lock guard unlocks previously locked mutex at scope exit.
    {
        m.lock();
        const auto& g = std::lock_guard<std::mutex>(m, std::adopt_lock);
        (void)g;
    }

    // Lifetime-extended defer_lock guard does not lock until g.lock().
    {
        auto&& g = std::unique_lock<std::mutex>(m, std::defer_lock);
        m.lock();
        m.unlock();
        g.lock();
    }

    // Lifetime-extended try_to_lock guard with owns_lock() branch refinement.
    {
        auto&& g = std::unique_lock<std::mutex>(m, std::try_to_lock);
        if (g.owns_lock()) {
            do_work();
        } else {
            m.lock();
            m.unlock();
        }
    }

    // Lifetime-extended scoped_lock over two mutexes.
    {
        const auto& g = std::scoped_lock<std::mutex, std::mutex>(m, other);
        (void)g;
    }

    // Lifetime-extended guard move-constructed from local unique_lock.
    {
        std::unique_lock<std::mutex> a(m);
        auto&& g = std::unique_lock<std::mutex>(std::move(a));
        (void)g;
    }

    // Move-assignment and swap on lifetime-extended unique_lock references.
    {
        auto&& g = std::unique_lock<std::mutex>(m);
        g = std::unique_lock<std::mutex>(other);
        m.lock();
        m.unlock();
    }
    {
        auto&& g1 = std::unique_lock<std::mutex>(m);
        auto&& g2 = std::unique_lock<std::mutex>(other);
        std::swap(g1, g2);
        g1.unlock();
        other.lock();
        other.unlock();
    }

    // static_cast<T&&> lifetime-extended unique_lock.
    {
        auto&& g =
            static_cast<std::unique_lock<std::mutex>&&>(std::unique_lock<std::mutex>(m));
        g.unlock();
        m.lock();
        m.unlock();
    }

    // Conditional scope with lifetime-extended guard.
    if (cond) {
        const auto& g = std::lock_guard<std::mutex>(m);
        (void)g;
    }
    m.lock();
    m.unlock();
}

void test_r20_lifetime_extended_lock_guard_double_lock_bad(std::mutex& m) {
    const auto& g = std::lock_guard<std::mutex>(m);
    (void)g;
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r20_lifetime_extended_unique_lock_double_lock_bad(std::mutex& m) {
    auto&& g = std::unique_lock<std::mutex>(m);
    (void)g;
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r20_lifetime_extended_unique_lock_release_leak_bad(std::mutex& m) {
    auto&& g = std::unique_lock<std::mutex>(m);
    (void)g.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r20_lifetime_extended_ref_release_leak_bad(std::mutex& m) {
    auto&& g = std::unique_lock<std::mutex>(m);
    auto& ref = g;
    (void)ref.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r20_existing_guard_ref_release_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    auto& ref = a;
    (void)ref.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r20_lifetime_extended_try_to_lock_double_lock_bad(std::mutex& m) {
    auto&& g = std::unique_lock<std::mutex>(m, std::try_to_lock);
    if (g.owns_lock()) {
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }
}

void test_r20_lifetime_extended_scoped_lock_double_lock_bad(std::mutex& m, std::mutex& other) {
    const auto& g = std::scoped_lock<std::mutex, std::mutex>(m, other);
    (void)g;
    other.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    other.unlock();
}

void test_r20_lifetime_extended_list_init_double_lock_bad(std::mutex& m) {
    const std::lock_guard<std::mutex>& g{m};
    (void)g;
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r20_lifetime_extended_moved_double_lock_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    auto&& g = std::unique_lock<std::mutex>(std::move(a));
    (void)g;
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r20_ordinary_mutex_ptr_aliases_ok(std::mutex& m,
                                            std::mutex& other,
                                            std::recursive_mutex& rm,
                                            std::recursive_mutex& rm2,
                                            bool cond) {
    // Reassign pointer after locking, then unlock original mutex directly.
    {
        auto* p = &m;
        p->lock();
        p = &other;
        m.unlock();
    }

    // Reassign pointer before locking, then unlock new target directly.
    {
        std::mutex* p = &m;
        p = &other;
        p->lock();
        other.unlock();
    }

    // Initialize to nullptr, then assign &m.
    {
        std::mutex* p = nullptr;
        p = &m;
        p->lock();
        m.unlock();
    }

    // Copy tracked pointer before rebinding the original pointer.
    {
        std::mutex* p = &m;
        auto* q = p;
        q->lock();
        p = &other;
        m.unlock();
    }

    // std::addressof(m) initialization and reassignment.
    {
        auto* p = std::addressof(m);
        p->lock();
        p = std::addressof(other);
        m.unlock();
    }

    // Reference bound to *p snapshots target before p is reassigned.
    {
        std::mutex* p = &m;
        std::mutex& r = *p;
        p = &other;
        r.lock();
        m.unlock();
    }

    // Direct reference to mutex plus pointer to reference.
    {
        std::mutex& r = m;
        std::mutex* p = &r;
        p->lock();
        p = &other;
        m.unlock();
    }

    // std::swap exchanges tracked pointer aliases accurately.
    {
        std::mutex* p = &m;
        std::mutex* q = &other;
        std::swap(p, q);
        p->lock();
        other.unlock();
        q->lock();
        m.unlock();
    }

    // std::exchange updates pointer and returns previous alias.
    {
        std::mutex* p = &m;
        auto* old = std::exchange(p, &other);
        old->lock();
        m.unlock();
        p->lock();
        other.unlock();
    }
    {
        std::mutex* p = &m;
        std::exchange(p, &other)->lock();
        p->lock();
        m.unlock();
        other.unlock();
    }

    // Reassignment through std::mutex*& alias updates p.
    {
        std::mutex* p = &m;
        std::mutex*& rp = p;
        rp = &other;
        p->lock();
        other.unlock();
    }

    // Passing by const reference does not invalidate alias.
    {
        std::mutex* p = &m;
        r20_read_const_ref(p);
        p->lock();
        p = &other;
        m.unlock();
    }

    // Matching target on both branches preserves alias across join.
    {
        std::mutex* p = nullptr;
        if (cond) {
            p = &m;
        } else {
            p = &m;
        }
        p->lock();
        m.unlock();
    }

    // Ambiguous pointer across join can still be locked and unlocked via p itself.
    {
        std::mutex* p = &m;
        if (cond) {
            p = &other;
        }
        p->lock();
        p->unlock();
    }

    // Unknown mutation via &p, non-const std::mutex*&, lambda [&p], or **pp erases alias
    // so locking both *p and m does not produce a false double-lock.
    {
        std::mutex* p = &m;
        r20_reset_ptr_out(&p);
        p->lock();
        m.lock();
        m.unlock();
        p->unlock();
    }
    {
        std::mutex* p = &m;
        r20_reset_ptr_ref(p);
        p->lock();
        m.lock();
        m.unlock();
        p->unlock();
    }
    {
        std::mutex* p = &m;
        auto lam = [&p, &other] { p = &other; };
        lam();
        p->lock();
        m.lock();
        m.unlock();
        p->unlock();
    }
    {
        std::mutex* p = &m;
        std::mutex** pp = &p;
        *pp = &other;
        p->lock();
        m.lock();
        m.unlock();
        p->unlock();
    }

    // Guard constructed from dereferenced tracked pointer before rebinding.
    {
        auto* p = &m;
        const auto& g = std::lock_guard<std::mutex>(*p);
        (void)g;
        p = &other;
        p->lock();
        other.unlock();
    }

    // Recursive mutex pointer alias.
    {
        auto* p = &rm;
        p->lock();
        p->lock();
        p = &rm2;
        rm.unlock();
        rm.unlock();
    }
}

void test_r20_ptr_rebind_leak_first_bad(std::mutex& m, std::mutex& other) {
    std::mutex* p = &m;
    p->lock();
    p = &other;
    p->lock();
    other.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r20_ptr_cond_join_mismatch_leak_bad(std::mutex& m, std::mutex& other, bool cond) {
    std::mutex* p = &m;
    if (cond) {
        p = &other;
    }
    p->lock();
    m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r20_ptr_cond_join_rebind_unlock_leak_bad(std::mutex& m, std::mutex& other, bool cond) {
    std::mutex* p = &m;
    if (cond) {
        p = &other;
    }
    p->lock();
    p = &m;
    p->unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r20_ptr_rebind_double_lock_bad(std::mutex& m, std::mutex& other) {
    std::mutex* p = &other;
    p = &m;
    m.lock();
    p->lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    p = &other;
    m.unlock();
}

void test_r20_ptr_swap_mismatch_leak_bad(std::mutex& m, std::mutex& other) {
    std::mutex* p = &m;
    std::mutex* q = &other;
    std::swap(p, q);
    p->lock();
    m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r20_ptr_exchange_mismatch_leak_bad(std::mutex& m, std::mutex& other) {
    std::mutex* p = &m;
    (void)std::exchange(p, &other);
    p->lock();
    m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r20_ptr_exchange_old_leak_bad(std::mutex& m, std::mutex& other) {
    std::mutex* p = &m;
    auto* old = std::exchange(p, &other);
    old->lock();
    other.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r20_ptr_nullptr_clears_alias_leak_bad(std::mutex& m) {
    std::mutex* p = &m;
    p = nullptr;
    p->lock();
    m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r20_ptr_unknown_out_clears_alias_leak_bad(std::mutex& m) {
    std::mutex* p = &m;
    r20_reset_ptr_out(&p);
    p->lock();
    m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r20_ptr_unknown_ref_clears_alias_leak_bad(std::mutex& m) {
    std::mutex* p = &m;
    r20_reset_ptr_ref(p);
    p->lock();
    m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r20_ptr_ref_snapshot_mismatch_leak_bad(std::mutex& m, std::mutex& other) {
    std::mutex* p = &m;
    std::mutex& r = *p;
    p = &other;
    r.lock();
    p->unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r20_ptr_guard_rebind_double_lock_bad(std::mutex& m, std::mutex& other) {
    auto* p = &m;
    const auto& g = std::lock_guard<std::mutex>(*p);
    (void)g;
    p = &other;
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

// =========================================================================
// Round 21 regression tests:
//   Shared-mutex operations (lock_shared / try_lock_shared* / unlock_shared)
//   and std::shared_lock ownership/release/mode tracking in the mutex CFG.
// =========================================================================

std::shared_lock<std::shared_mutex> test_r21_return_adopted_shared_lock_ok(
    std::shared_mutex& m) {
    m.lock_shared();
    return std::shared_lock<std::shared_mutex>(m, std::adopt_lock);
}

void test_r21_shared_unlock_without_local_lock_ok(std::shared_mutex& m) {
    m.unlock_shared();
}

void test_r21_shared_mutex_and_lock_ok(std::shared_mutex& m,
                                       std::shared_mutex& other,
                                       std::shared_timed_mutex& stm,
                                       bool cond) {
    // PRRT_kwDOWaTJHM7KRSCT: manual unlock_shared() after shared_lock::release().
    {
        std::shared_lock<std::shared_mutex> g(m);
        auto* p = g.release();
        p->unlock_shared();
    }

    // Chained release()->unlock_shared() on named and temporary shared_lock.
    {
        std::shared_lock<std::shared_mutex> g(m);
        g.release()->unlock_shared();
    }
    {
        std::shared_lock<std::shared_mutex>(m).release()->unlock_shared();
    }

    // Lifetime-extended shared_lock released and manually unlocked.
    {
        auto&& g = std::shared_lock<std::shared_mutex>(m);
        auto* p = g.release();
        p->unlock_shared();
    }

    // Manual lock_shared() / unlock_shared().
    {
        m.lock_shared();
        do_work();
        m.unlock_shared();
    }

    // Unlocking shared lock then acquiring exclusive lock cleanly.
    {
        std::shared_lock<std::shared_mutex> g(m);
        g.unlock();
        m.lock();
        m.unlock();
    }

    // Adopt shared ownership into std::shared_lock.
    {
        m.lock_shared();
        std::shared_lock<std::shared_mutex> g(m, std::adopt_lock);
        (void)g;
    }
    {
        m.lock_shared();
        std::shared_lock<std::shared_mutex> g(m, std::adopt_lock);
        auto* p = g.release();
        p->unlock_shared();
    }

    // Deferred shared_lock, manual shared lock/unlock, then guard lock.
    {
        std::shared_lock<std::shared_mutex> g(m, std::defer_lock);
        m.lock_shared();
        m.unlock_shared();
        g.lock();
    }

    // try_to_lock and timed shared_lock constructors with owns_lock() / bool refinement.
    {
        std::shared_lock<std::shared_mutex> g(m, std::try_to_lock);
        if (g.owns_lock()) {
            do_work();
        } else {
            m.lock();
            m.unlock();
        }
    }
    {
        std::shared_lock<std::shared_mutex> g(m, std::try_to_lock);
        if (g) {
            auto* p = g.release();
            p->unlock_shared();
        }
    }
    {
        std::shared_lock<std::shared_timed_mutex> g(stm, 10);
        if (g.owns_lock()) {
            auto* p = g.release();
            p->unlock_shared();
        }
    }

    // Conditional guard lock + owns_lock() branch refinement.
    {
        std::shared_lock<std::shared_mutex> g(m, std::defer_lock);
        if (cond) {
            g.lock();
        }
        if (g.owns_lock()) {
            auto* p = g.release();
            p->unlock_shared();
        } else {
            m.lock();
            m.unlock();
        }
    }

    // Manual try_lock_shared / try_lock_shared_for / try_lock_shared_until branches.
    if (m.try_lock_shared()) {
        do_work();
        m.unlock_shared();
    }
    if (stm.try_lock_shared_for(10)) {
        do_work();
        stm.unlock_shared();
    }
    if (stm.try_lock_shared_until(10)) {
        do_work();
        stm.unlock_shared();
    }
    if (!m.try_lock_shared()) {
        return;
    }
    m.unlock_shared();

    // Move construction, move assignment, temporary move, and swap on std::shared_lock.
    {
        std::shared_lock<std::shared_mutex> g1(m);
        std::shared_lock<std::shared_mutex> g2(std::move(g1));
        auto* p = g2.release();
        p->unlock_shared();
    }
    {
        std::shared_lock<std::shared_mutex> g1(m);
        std::shared_lock<std::shared_mutex> g2(other);
        g2 = std::move(g1);
        other.lock();
        other.unlock();
    }
    {
        std::shared_lock<std::shared_mutex> g(m);
        g = std::shared_lock<std::shared_mutex>(other);
        m.lock();
        m.unlock();
    }
    {
        std::shared_lock<std::shared_mutex> g(m);
        std::shared_lock<std::shared_mutex>(std::move(g)).release()->unlock_shared();
    }
    {
        std::shared_lock<std::shared_mutex> g1(m);
        std::shared_lock<std::shared_mutex> g2(other);
        std::swap(g1, g2);
        g1.unlock();
        other.lock();
        other.unlock();
    }
}

void test_r21_manual_lock_shared_leak_bad(std::shared_mutex& m) {
    m.lock_shared();
    do_work();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r21_shared_lock_release_leak_bad(std::shared_mutex& m) {
    std::shared_lock<std::shared_mutex> g(m);
    (void)g.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r21_try_lock_shared_leak_bad(std::shared_mutex& m) {
    if (m.try_lock_shared()) {
        do_work();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r21_try_lock_shared_for_leak_bad(std::shared_timed_mutex& stm) {
    if (stm.try_lock_shared_for(10)) {
        do_work();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r21_try_lock_shared_until_leak_bad(std::shared_timed_mutex& stm) {
    if (stm.try_lock_shared_until(10)) {
        do_work();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r21_lock_shared_wrong_unlock_bad(std::shared_mutex& m) {
    m.lock_shared();
    m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r21_lock_exclusive_wrong_unlock_shared_bad(std::shared_mutex& m) {
    m.lock();
    m.unlock_shared();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r21_shared_lock_release_wrong_unlock_bad(std::shared_mutex& m) {
    std::shared_lock<std::shared_mutex> g(m);
    auto* p = g.release();
    p->unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r21_adopt_shared_with_lock_guard_bad(std::shared_mutex& m) {
    m.lock_shared();
    std::lock_guard<std::shared_mutex> g(m, std::adopt_lock);
    (void)g;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r21_adopt_exclusive_with_shared_lock_bad(std::shared_mutex& m) {
    m.lock();
    std::shared_lock<std::shared_mutex> g(m, std::adopt_lock);
    (void)g;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r21_shared_lock_then_exclusive_lock_bad(std::shared_mutex& m) {
    std::shared_lock<std::shared_mutex> g(m);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r21_exclusive_lock_then_shared_lock_bad(std::shared_mutex& m) {
    m.lock();
    std::shared_lock<std::shared_mutex> g(m); // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)g;
}

void test_r21_double_lock_shared_bad(std::shared_mutex& m) {
    m.lock_shared();
    m.lock_shared(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock_shared();
}

void test_r21_double_shared_lock_guard_bad(std::shared_mutex& m) {
    std::shared_lock<std::shared_mutex> g1(m);
    std::shared_lock<std::shared_mutex> g2(m); // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)g1;
    (void)g2;
}

void test_r21_try_shared_lock_then_exclusive_lock_bad(std::shared_mutex& m) {
    std::shared_lock<std::shared_mutex> g(m, std::try_to_lock);
    if (g.owns_lock()) {
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }
}

// ===========================================================================
// Round 22: Nested pointer non-Sync sharing & std::lock / std::try_lock
// ===========================================================================

UnsafeCell g_r22_cell{};
UnsafeCell* g_r22_cell_ptr = &g_r22_cell;
UnsafeCell** g_r22_cell_pptr = &g_r22_cell_ptr;
UnsafeCell* g_r22_cell_arr[2] = {&g_r22_cell, &g_r22_cell};
int g_r22_int = 0;
int* g_r22_int_ptr = &g_r22_int;
SafeData g_r22_safe{};
SafeData* g_r22_safe_ptr = &g_r22_safe;
SafeData** g_r22_safe_pptr = &g_r22_safe_ptr;

struct R22Packet {
    UnsafeCell** ptr;
};

struct R22DeepPacket {
    UnsafeCell*** ptr;
};

struct R22ConstPtrPacket {
    UnsafeCell* const* ptr;
};

struct R22RefPtrPacket {
    UnsafeCell*& ref;
};

struct R22ArrPtrPacket {
    UnsafeCell* (*arr)[2];
};

struct R22BadNode {
    R22BadNode** next;
    UnsafeCell** cell;
};

struct R22SafeNode {
    R22SafeNode* next;
    R22SafeNode** prev;
    int** val;
};

struct R22SafePacket {
    int** ptr;
    SafeData*** deep;
    void (*cb)(UnsafeCell*);
};

struct R22ThisWithNestedPtr {
    UnsafeCell** ptr = &g_r22_cell_ptr;
    void spawn_bad() {
        std::thread t([this]() { (void)ptr; }); // expected-warning {{non-Sync type shared across thread boundary}}
        t.join();
    }
};

void r22_consume_packet(R22Packet) {}
void r22_consume_safe_packet(R22SafePacket) {}
void r22_consume_safe_node(R22SafeNode) {}
void r22_consume_cell_ppp(UnsafeCell***) {}

void test_r22_nested_ptr_not_sync_bad() {
    R22Packet p{&g_r22_cell_ptr};
    custom_spawn(p); // expected-warning {{non-Sync type shared across thread boundary}}
    std::thread t1(r22_consume_packet, p); // expected-warning {{non-Sync type shared across thread boundary}}
    t1.join();

    R22DeepPacket dp{&g_r22_cell_pptr};
    custom_spawn(dp); // expected-warning {{non-Sync type shared across thread boundary}}

    R22ConstPtrPacket cp{&g_r22_cell_ptr};
    custom_spawn(cp); // expected-warning {{non-Sync type shared across thread boundary}}

    R22RefPtrPacket rp{g_r22_cell_ptr};
    custom_spawn(rp); // expected-warning {{non-Sync type shared across thread boundary}}

    R22ArrPtrPacket ap{&g_r22_cell_arr};
    custom_spawn(ap); // expected-warning {{non-Sync type shared across thread boundary}}

    R22BadNode bn{nullptr, &g_r22_cell_ptr};
    custom_spawn(bn); // expected-warning {{non-Sync type shared across thread boundary}}

    std::shared_ptr<UnsafeCell*> sp_ptr(&g_r22_cell_ptr);
    custom_spawn(sp_ptr); // expected-warning {{non-Sync type shared across thread boundary}}

    std::shared_ptr<UnsafeCell**> sp_pptr(&g_r22_cell_pptr);
    custom_spawn(sp_pptr); // expected-warning {{non-Sync type shared across thread boundary}}

    std::vector<UnsafeCell**> vec_pptr;
    custom_spawn(vec_pptr); // expected-warning {{non-Sync type shared across thread boundary}}

    std::unique_ptr<UnsafeCell*> up_ptr;
    custom_spawn(std::move(up_ptr)); // expected-warning {{non-Sync type shared across thread boundary}}

    UnsafeCell*** ppp = &g_r22_cell_pptr;
    custom_spawn(ppp); // expected-warning {{non-Sync type shared across thread boundary}}
    std::thread t2(r22_consume_cell_ppp, ppp); // expected-warning {{non-Sync type shared across thread boundary}}
    t2.join();

    UnsafeCell** pp = &g_r22_cell_ptr;
    std::thread t3([pp]() { (void)pp; }); // expected-warning {{non-Sync type shared across thread boundary}}
    t3.join();
}

void test_r22_nested_ptr_safe_ok() {
    R22SafePacket sp{&g_r22_int_ptr, &g_r22_safe_pptr, nullptr};
    custom_spawn(sp);
    std::thread t1(r22_consume_safe_packet, sp);
    t1.join();

    R22SafeNode sn{nullptr, nullptr, &g_r22_int_ptr};
    custom_spawn(sn);
    std::thread t2(r22_consume_safe_node, sn);
    t2.join();
}

// --- std::lock / std::try_lock positive (diagnostic expected) cases ---

void test_r22_std_lock_leak_only_bad(std::mutex& a, std::mutex& b) {
    std::lock(a, b);
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r22_std_lock_partial_unlock_leak_bad(std::mutex& a, std::mutex& b) {
    std::lock(a, b);
    a.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r22_std_lock_then_double_lock_bad(std::mutex& a, std::mutex& b) {
    std::lock(a, b);
    a.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    a.unlock();
    b.unlock();
}

void test_r22_lock_then_std_lock_double_bad(std::mutex& a, std::mutex& b) {
    a.lock();
    std::lock(a, b); // expected-warning {{double lock of non-recursive mutex on same path}}
    a.unlock();
    b.unlock();
}

void test_r22_std_lock_self_deadlock_bad(std::mutex& a) {
    std::lock(a, a); // expected-warning {{double lock of non-recursive mutex on same path}}
    a.unlock();
}

void test_r22_std_lock_ptr_alias_self_deadlock_bad(std::mutex& a) {
    std::mutex* p = &a;
    std::lock(*p, a); // expected-warning {{double lock of non-recursive mutex on same path}}
    a.unlock();
}

void test_r22_std_lock_deferred_unique_lock_then_double_bad(std::mutex& a, std::mutex& b) {
    std::unique_lock<std::mutex> lk1(a, std::defer_lock);
    std::unique_lock<std::mutex> lk2(b, std::defer_lock);
    std::lock(lk1, lk2);
    a.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    a.unlock();
}

void test_r22_std_lock_deferred_unique_lock_release_leak_bad(std::mutex& a, std::mutex& b) {
    std::unique_lock<std::mutex> lk1(a, std::defer_lock);
    std::unique_lock<std::mutex> lk2(b, std::defer_lock);
    std::lock(lk1, lk2);
    (void)lk1.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r22_std_lock_already_owning_unique_lock_bad(std::mutex& a, std::mutex& b) {
    std::unique_lock<std::mutex> lk1(a);
    std::unique_lock<std::mutex> lk2(b, std::defer_lock);
    std::lock(lk1, lk2); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void test_r22_std_lock_duplicate_deferred_locks_bad(std::mutex& a) {
    std::unique_lock<std::mutex> lk1(a, std::defer_lock);
    std::unique_lock<std::mutex> lk2(a, std::defer_lock);
    std::lock(lk1, lk2); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void test_r22_std_lock_mixed_raw_and_deferred_leak_bad(std::mutex& a, std::mutex& b) {
    std::unique_lock<std::mutex> lk2(b, std::defer_lock);
    std::lock(a, lk2);
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r22_std_lock_deferred_shared_lock_wrong_unlock_bad(std::shared_mutex& sm, std::mutex& a) {
    std::shared_lock<std::shared_mutex> sl(sm, std::defer_lock);
    std::unique_lock<std::mutex> ul(a, std::defer_lock);
    std::lock(sl, ul);
    auto* p = sl.release();
    p->unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r22_std_try_lock_ignored_leak_bad(std::mutex& a, std::mutex& b) {
    (void)std::try_lock(a, b);
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r22_std_try_lock_partial_unlock_leak_bad(std::mutex& a, std::mutex& b) {
    if (std::try_lock(a, b) == -1) {
        a.unlock();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r22_std_try_lock_double_lock_bad(std::mutex& a, std::mutex& b) {
    if (std::try_lock(a, b) == -1) {
        a.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        a.unlock();
        b.unlock();
    }
}

void test_r22_std_try_lock_truthiness_bug_leak_bad(std::mutex& a, std::mutex& b) {
    int r = std::try_lock(a, b);
    if (r) {
        a.unlock();
        b.unlock();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r22_std_try_lock_deferred_unique_lock_double_bad(std::mutex& a, std::mutex& b) {
    std::unique_lock<std::mutex> lk1(a, std::defer_lock);
    std::unique_lock<std::mutex> lk2(b, std::defer_lock);
    if (std::try_lock(lk1, lk2) == -1) {
        a.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        a.unlock();
    }
}

void test_r22_std_try_lock_deferred_unique_lock_release_leak_bad(std::mutex& a, std::mutex& b) {
    std::unique_lock<std::mutex> lk1(a, std::defer_lock);
    std::unique_lock<std::mutex> lk2(b, std::defer_lock);
    if (std::try_lock(lk1, lk2) == -1) {
        (void)lk1.release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

// --- std::lock / std::try_lock negative (clean) cases ---

void test_r22_std_lock_ok(std::mutex& a,
                          std::mutex& b,
                          std::mutex& c,
                          std::recursive_mutex& rm,
                          std::shared_mutex& sm,
                          bool cond) {
    {
        std::lock(a, b);
        a.unlock();
        b.unlock();
    }
    {
        std::lock(a, b);
        std::lock_guard<std::mutex> g1(a, std::adopt_lock);
        std::lock_guard<std::mutex> g2(b, std::adopt_lock);
        (void)g1;
        (void)g2;
    }
    {
        std::lock(a, b);
        std::scoped_lock<std::mutex, std::mutex> g(std::adopt_lock, a, b);
        (void)g;
    }
    {
        std::lock(a, b, c);
        a.unlock();
        b.unlock();
        c.unlock();
    }
    {
        std::lock(rm, rm);
        rm.unlock();
        rm.unlock();
    }
    {
        std::unique_lock<std::mutex> lk1(a, std::defer_lock);
        std::unique_lock<std::mutex> lk2(b, std::defer_lock);
        std::lock(lk1, lk2);
    }
    {
        std::unique_lock<std::mutex> lk1(a, std::defer_lock);
        std::unique_lock<std::mutex> lk2(b, std::defer_lock);
        std::lock(lk1, lk2);
        lk1.unlock();
    }
    {
        std::shared_lock<std::shared_mutex> sl(sm, std::defer_lock);
        std::unique_lock<std::mutex> ul(a, std::defer_lock);
        std::lock(sl, ul);
    }
    {
        std::unique_lock<std::mutex> lk1(a, std::defer_lock);
        std::unique_lock<std::mutex> lk2(b, std::defer_lock);
        if (cond) {
            std::lock(lk1, lk2);
        }
    }
    {
        std::unique_lock<std::mutex> lk2(b, std::defer_lock);
        std::lock(a, lk2);
        a.unlock();
    }
    {
        std::mutex* p = &a;
        std::lock(*p, b);
        a.unlock();
        b.unlock();
    }
}

void test_r22_std_try_lock_ok(std::mutex& a, std::mutex& b) {
    if (std::try_lock(a, b) == -1) {
        a.unlock();
        b.unlock();
    }
    {
        int r = std::try_lock(a, b);
        if (r < 0) {
            std::lock_guard<std::mutex> g1(a, std::adopt_lock);
            std::lock_guard<std::mutex> g2(b, std::adopt_lock);
            (void)g1;
            (void)g2;
        }
    }
    {
        bool ok = (std::try_lock(a, b) == -1);
        if (ok) {
            a.unlock();
            b.unlock();
        }
    }
    {
        while (std::try_lock(a, b) != -1) {
            do_work();
        }
        a.unlock();
        b.unlock();
    }
    {
        std::unique_lock<std::mutex> lk1(a, std::defer_lock);
        std::unique_lock<std::mutex> lk2(b, std::defer_lock);
        if (std::try_lock(lk1, lk2) == -1) {
            do_work();
        }
    }
    {
        std::unique_lock<std::mutex> lk1(a, std::defer_lock);
        std::unique_lock<std::mutex> lk2(b, std::defer_lock);
        (void)std::try_lock(lk1, lk2);
    }
    if (std::try_lock(a, b) != -1) {
        return;
    }
    a.unlock();
    b.unlock();
}

// ===========================================================================
// Round 23: Preserve MaterializeTemporaryExpr lifetimes for reference escapes
// (Codex P2 PRRT_kwDOWaTJHM7KSPJR)
// ===========================================================================

namespace {

static int r23_global_int = 7;
const int& r23_global_temp_ref = 42;

struct R23Obj {
    int x = 1;
};

struct R23String {
    const char* data = nullptr;
    R23String() = default;
    R23String(const char* s) : data(s) {}
    ~R23String() {}
    operator std::basic_string_view<char>() const { return {data, 0}; }
};

struct R23RefHolder {
    const int& r;
};

struct R23CtorHolder {
    const int& r;
    explicit R23CtorHolder(const int& x) : r(x) {}
};

struct R23Plain {
    int x;
};

struct R23ArrBox {
    int a[2];
};

R23Obj r23_make_obj() { return R23Obj{9}; }

SAFECPP_SPAWN_THREAD void r23_spawn_ref(const int& x) { (void)x; }
SAFECPP_SPAWN_THREAD void r23_spawn_val(int x) { (void)x; }
SAFECPP_SPAWN_THREAD void r23_spawn_rval(int&& x) { (void)x; }
SAFECPP_SPAWN_THREAD void r23_spawn_long_ref(const long& x) { (void)x; }
SAFECPP_SPAWN_THREAD void r23_spawn_ptr(const int* p) { (void)p; }
SAFECPP_SPAWN_THREAD void r23_spawn_cstr(const char* s) { (void)s; }
SAFECPP_SPAWN_THREAD void r23_spawn_char_ref(const char& c) { (void)c; }
template <size_t N>
SAFECPP_SPAWN_THREAD void r23_spawn_carr_ref(const char (&arr)[N]) {
    (void)arr;
}
SAFECPP_SPAWN_THREAD void r23_spawn_obj_ref(const R23Obj& o) { (void)o; }
SAFECPP_SPAWN_THREAD void r23_spawn_str_ref(const R23String& s) { (void)s; }
SAFECPP_SPAWN_THREAD void r23_spawn_str_val(R23String s) { (void)s; }
SAFECPP_SPAWN_THREAD void r23_spawn_bstr_ref(const std::basic_string<char>& s) { (void)s; }
SAFECPP_SPAWN_THREAD void r23_spawn_bstr_val(std::basic_string<char> s) { (void)s; }
SAFECPP_SPAWN_THREAD void r23_spawn_sv(std::basic_string_view<char> sv) { (void)sv; }
SAFECPP_SPAWN_THREAD void r23_spawn_holder(R23RefHolder h) { (void)h; }
SAFECPP_SPAWN_THREAD void r23_spawn_holder_ref(const R23RefHolder& h) { (void)h; }
SAFECPP_SPAWN_THREAD void r23_spawn_ctor_holder(R23CtorHolder h) { (void)h; }
SAFECPP_SPAWN_THREAD void r23_spawn_plain(R23Plain p) { (void)p; }
SAFECPP_SPAWN_THREAD void r23_spawn_rw(std::reference_wrapper<const int> rw) { (void)rw; }
SAFECPP_SPAWN_THREAD void r23_spawn_default_ref(const int& x = 42) { (void)x; }
SAFECPP_SPAWN_THREAD void r23_spawn_default_global_ref(const int& x = r23_global_int) { (void)x; }

template <typename T>
SAFECPP_SPAWN_THREAD void r23_spawn_cref_tpl(const T& x) {
    (void)x;
}

template <typename T>
SAFECPP_SPAWN_THREAD void r23_spawn_fwd_tpl(T&& x) {
    (void)x;
}

struct R23SpawnCtor {
    SAFECPP_SPAWN_THREAD explicit R23SpawnCtor(const int& x) { (void)x; }
};

void r23_thread_int_fn(int x) { (void)x; }
void r23_thread_cref_fn(std::reference_wrapper<const int> rw) { (void)rw; }

void r23_stash_ptr(const int*& out, const int& val) { out = &val; }

}  // namespace

void test_r23_materialized_temporary_escape_bad() {
    // Exact Codex repros: direct temporary and lifetime-extended local reference.
    r23_spawn_ref(42); // expected-warning {{stack address or local reference passed across thread boundary}}
    const int& value = 42;
    r23_spawn_ref(value); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Pointer / address-of / alias derived from lifetime-extended local reference.
    const int* p = &value;
    r23_spawn_ptr(p); // expected-warning {{stack address or local reference passed across thread boundary}}
    r23_spawn_ptr(&value); // expected-warning {{stack address or local reference passed across thread boundary}}
    const int& alias = value;
    r23_spawn_ref(alias); // expected-warning {{stack address or local reference passed across thread boundary}}

    // std::cref / std::reference_wrapper targeting lifetime-extended local reference.
    r23_spawn_rw(std::cref(value)); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto rw = std::cref(value);
    r23_spawn_rw(rw); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Lambda capturing lifetime-extended local reference by reference.
    custom_spawn([&value] { (void)value; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    custom_spawn([&] { (void)value; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    custom_spawn([&r = value] { (void)r; }); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Indirect taint via helper lambda or out-param storing address of temporary.
    const int* p2 = nullptr;
    auto set_p2 = [&] { p2 = &value; };
    set_p2();
    r23_spawn_ptr(p2); // expected-warning {{stack address or local reference passed across thread boundary}}

    const int* p3 = nullptr;
    r23_stash_ptr(p3, 42);
    r23_spawn_ptr(p3); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Materialized objects, strings, members, rvalue-ref lifetime extension.
    auto&& rr = r23_make_obj();
    r23_spawn_obj_ref(rr); // expected-warning {{stack address or local reference passed across thread boundary}}
    r23_spawn_obj_ref(r23_make_obj()); // expected-warning {{stack address or local reference passed across thread boundary}}
    r23_spawn_ref(r23_make_obj().x); // expected-warning {{stack address or local reference passed across thread boundary}}
    const int& member_ref = r23_make_obj().x;
    r23_spawn_ref(member_ref); // expected-warning {{stack address or local reference passed across thread boundary}}
    r23_spawn_ptr(&member_ref); // expected-warning {{stack address or local reference passed across thread boundary}}

    r23_spawn_str_ref(R23String("hi")); // expected-warning {{stack address or local reference passed across thread boundary}}
    r23_spawn_str_ref("hi"); // expected-warning {{stack address or local reference passed across thread boundary}}
    const R23String& str_ref = "hi";
    r23_spawn_str_ref(str_ref); // expected-warning {{stack address or local reference passed across thread boundary}}
    r23_spawn_bstr_ref(std::basic_string<char>{}); // expected-warning {{stack address or local reference passed across thread boundary}}
    r23_spawn_sv(R23String("hi")); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Struct / constructor holding a reference to a temporary.
    r23_spawn_holder(R23RefHolder{42}); // expected-warning {{stack address or local reference passed across thread boundary}}
    r23_spawn_holder_ref(R23RefHolder{r23_global_int}); // expected-warning {{stack address or local reference passed across thread boundary}}
    R23RefHolder local_holder{42};
    r23_spawn_holder(local_holder); // expected-warning {{stack address or local reference passed across thread boundary}}
    r23_spawn_ref(local_holder.r); // expected-warning {{stack address or local reference passed across thread boundary}}
    r23_spawn_ctor_holder(R23CtorHolder(42)); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Temporary arrays and array members decaying / subscripting.
    r23_spawn_ptr(R23ArrBox{1, 2}.a); // expected-warning {{stack address or local reference passed across thread boundary}}
    using IntArr = int[2];
    r23_spawn_ptr(IntArr{1, 2}); // expected-warning {{stack address or local reference passed across thread boundary}}
    r23_spawn_ref(IntArr{1, 2}[0]); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Casts, std::move, implicit conversion temporary, default arg, ctor, template.
    r23_spawn_ref(static_cast<const int&>(42)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r23_spawn_ref(std::move(42)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r23_spawn_long_ref(r23_global_int); // expected-warning {{stack address or local reference passed across thread boundary}}
    r23_spawn_default_ref(); // expected-warning {{stack address or local reference passed across thread boundary}}
    r23_spawn_cref_tpl(42); // expected-warning {{stack address or local reference passed across thread boundary}}
    R23SpawnCtor sc1(42); // expected-warning {{stack address or local reference passed across thread boundary}}
    R23SpawnCtor sc2(value); // expected-warning {{stack address or local reference passed across thread boundary}}
    (void)sc1;
    (void)sc2;

    // Detached std::thread with lifetime-extended local reference.
    std::thread t1([&value] { (void)value; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    t1.detach();
    std::thread t2(r23_thread_cref_fn, std::cref(value)); // expected-warning {{stack address or local reference passed across thread boundary}}
    t2.detach();

    // Nested lambda referencing outer lifetime-extended local reference.
    auto outer = [&value] {
        r23_spawn_ref(value); // expected-warning {{stack address or local reference passed across thread boundary}}
    };
    outer();
}

void test_r23_materialized_temporary_escape_ok(const int& param_ref) {
    // By-value parameters copy/move; no dangling reference to temporary.
    r23_spawn_val(42);
    const int& value = 42;
    r23_spawn_val(value);
    r23_spawn_str_val("hi");
    r23_spawn_str_val(R23String("hi"));
    const R23String& str_ref = "hi";
    r23_spawn_str_val(str_ref);
    r23_spawn_bstr_val(std::basic_string<char>{});
    r23_spawn_plain(R23Plain{42});
    r23_spawn_holder(R23RefHolder{r23_global_int});

    // Forwarding-reference parameters, static-storage rvalue refs, and std::thread value args.
    r23_spawn_rval(std::move(r23_global_int));
    r23_spawn_fwd_tpl(42);
    r23_spawn_fwd_tpl(R23String("hi"));
    std::thread t(r23_thread_int_fn, 42);
    t.detach();

    // String literals have static storage duration.
    r23_spawn_cstr("hi");
    r23_spawn_carr_ref("hi");
    r23_spawn_char_ref("hi"[0]);
    std::basic_string_view<char> lit_sv{"hi", 2};
    r23_spawn_sv(lit_sv);

    // Static, thread_local, and global lifetime-extended temporaries.
    static const int& s_ref = 42;
    r23_spawn_ref(s_ref);
    r23_spawn_ptr(&s_ref);
    r23_spawn_rw(std::cref(s_ref));
    const int& s_alias = s_ref;
    r23_spawn_ref(s_alias);

    thread_local const int& tl_ref = 42;
    r23_spawn_ref(tl_ref);

    r23_spawn_ref(r23_global_temp_ref);
    r23_spawn_ptr(&r23_global_temp_ref);

    static const R23String& s_str = "hi";
    r23_spawn_str_ref(s_str);
    r23_spawn_sv(s_str);

    static const R23Obj& s_obj = r23_make_obj();
    r23_spawn_obj_ref(s_obj);
    r23_spawn_ref(s_obj.x);

    static R23RefHolder s_holder{42};
    r23_spawn_holder(s_holder);
    r23_spawn_ref(s_holder.r);

    // Lambda capturing lifetime-extended local reference BY VALUE is safe.
    custom_spawn([value] { (void)value; });
    custom_spawn([v = value] { (void)v; });

    // Default ref pointing to global, and caller-supplied ref parameter.
    r23_spawn_default_global_ref();
    r23_spawn_ref(param_ref);

    // Nested lambda referencing outer static lifetime-extended reference.
    auto outer = [] {
        r23_spawn_ref(s_ref);
    };
    outer();
}

// ============================================================================
// Round 24: Invalidate try-lock predicates across mutating calls/aliases &
//           Resolve constant-index mutex array elements
// ============================================================================

namespace {

void r24_clear_bool_ref(bool& b) noexcept { b = false; }
void r24_clear_bool_ptr(bool* b) { *b = false; }
void r24_clear_bool_rref(bool&& b) { b = false; }
void r24_clear_int_ref(int& r) { r = 0; }
void r24_clear_int_ptr(int* r) { *r = 0; }
void r24_log_bool_val(bool b) { (void)b; }
void r24_log_bool_cref(const bool& b) noexcept { (void)b; }
void r24_log_bool_cptr(const bool* b) { (void)b; }
void r24_log_int_val(int r) { (void)r; }
void r24_log_int_cref(const int& r) { (void)r; }
void r24_log_variadic(const char*, ...) {}

struct R24BoolMutator {
    void operator()(bool& b) const { b = false; }
    void reset(bool& b) const { b = false; }
    void observe(const bool& b) const { (void)b; }
};

struct R24BoolCtorMutator {
    explicit R24BoolCtorMutator(bool& b) { b = false; }
};

struct R24BoolCtorObserver {
    explicit R24BoolCtorObserver(const bool& b) { (void)b; }
};

struct R24BoolRefBox {
    bool& ref;
};

struct R24BoolConstRefBox {
    const bool& ref;
};

void r24_mutate_ref_box(R24BoolRefBox box) { box.ref = false; }

struct R24FieldBoolGuard {
    std::mutex& m;
    bool ok = false;

    explicit R24FieldBoolGuard(std::mutex& mtx) : m(mtx) {}

    void reset_self() { ok = false; }
    void noop_const() const {}

    void bad_pass_non_const_ref() {
        ok = m.try_lock();
        r24_clear_bool_ref(ok);
        if (ok) m.unlock();
    } // expected-warning {{mutex locked without matching unlock on exit path}}

    void bad_non_const_method_on_this() {
        ok = m.try_lock();
        reset_self();
        if (ok) m.unlock();
    } // expected-warning {{mutex locked without matching unlock on exit path}}

    void bad_ref_alias_to_field() {
        ok = m.try_lock();
        bool& r = ok;
        r24_clear_bool_ref(r);
        if (ok) m.unlock();
    } // expected-warning {{mutex locked without matching unlock on exit path}}

    void ok_const_observer() {
        ok = m.try_lock();
        r24_log_bool_cref(ok);
        r24_log_bool_val(ok);
        noop_const();
        if (ok) m.unlock();
    }
};

struct R24MutexArrayHolder {
    std::mutex ms[2];
    std::array<std::mutex, 2> arr;

    void bad_member_array_leak() {
        ms[0].lock();
    } // expected-warning {{mutex locked without matching unlock on exit path}}

    void bad_member_array_double() {
        ms[0].lock();
        ms[0].lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        ms[0].unlock();
    }

    void ok_member_array_distinct() {
        ms[0].lock();
        ms[1].lock();
        ms[1].unlock();
        ms[0].unlock();
        arr[0].lock();
        arr[1].lock();
        arr.at(1).unlock();
        std::get<0>(arr).unlock();
    }
};

struct R24MutexSlot {
    std::mutex m;
};

enum R24SlotIdx {
    R24SlotA = 0,
    R24SlotB = 1,
};

bool r24_global_ok = false;
void r24_clobber_globals() { r24_global_ok = false; }

}  // namespace

// --- PRRT_kwDOWaTJHM7KTEFU: positive (diagnostic expected) cases ---

void test_r24_try_lock_pred_pass_non_const_ref_bad(std::mutex& m) {
    // Exact Codex repro: clear(bool&) mutates saved try_lock result.
    bool ok = m.try_lock();
    r24_clear_bool_ref(ok);
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_pass_ptr_bad(std::mutex& m) {
    bool ok = m.try_lock();
    r24_clear_bool_ptr(&ok);
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_pass_addressof_bad(std::mutex& m) {
    bool ok = m.try_lock();
    r24_clear_bool_ptr(std::addressof(ok));
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_indirect_ptr_write_bad(std::mutex& m) {
    bool ok = m.try_lock();
    bool* p = &ok;
    *p = false;
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_indirect_ptr_call_bad(std::mutex& m) {
    bool ok = m.try_lock();
    bool* p = &ok;
    r24_clear_bool_ptr(p);
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_ref_alias_call_bad(std::mutex& m) {
    bool ok = m.try_lock();
    bool& r = ok;
    r24_clear_bool_ref(r);
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_ref_alias_assign_bad(std::mutex& m) {
    bool ok = m.try_lock();
    bool& r = ok;
    r = false;
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_const_ref_alias_of_mutated_bad(std::mutex& m) {
    bool ok = m.try_lock();
    const bool& cr = ok;
    r24_clear_bool_ref(ok);
    if (cr) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_rvalue_ref_call_bad(std::mutex& m) {
    bool ok = m.try_lock();
    r24_clear_bool_rref(std::move(ok));
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_lambda_ref_capture_bad(std::mutex& m) {
    bool ok = m.try_lock();
    auto fn = [&ok]() { ok = false; };
    fn();
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_lambda_init_ref_capture_bad(std::mutex& m) {
    bool ok = m.try_lock();
    auto fn = [&r = ok]() { r = false; };
    fn();
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_member_and_functor_bad(std::mutex& m) {
    bool ok = m.try_lock();
    R24BoolMutator mut;
    mut(ok);
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_ctor_non_const_ref_bad(std::mutex& m) {
    bool ok = m.try_lock();
    R24BoolCtorMutator mut(ok);
    (void)mut;
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_ref_box_aggregate_bad(std::mutex& m) {
    bool ok = m.try_lock();
    R24BoolRefBox box{ok};
    r24_mutate_ref_box(box);
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_fn_ptr_non_const_ref_bad(std::mutex& m) {
    bool ok = m.try_lock();
    void (*fp)(bool&) noexcept = &r24_clear_bool_ref;
    fp(ok);
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_swap_and_compound_bad(std::mutex& m) {
    bool ok = m.try_lock();
    bool other = false;
    std::swap(ok, other);
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_compound_assign_bad(std::mutex& m) {
    bool ok = m.try_lock();
    ok &= false;
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_std_try_lock_int_pred_ref_bad(std::mutex& a, std::mutex& b) {
    int res = std::try_lock(a, b);
    r24_clear_int_ref(res);
    if (res == -1) {
        a.unlock();
        b.unlock();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_std_try_lock_int_pred_ptr_bad(std::mutex& a, std::mutex& b) {
    int res = std::try_lock(a, b);
    r24_clear_int_ptr(&res);
    if (res == -1) {
        a.unlock();
        b.unlock();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_std_try_lock_int_pred_inc_bad(std::mutex& a, std::mutex& b) {
    int res = std::try_lock(a, b);
    ++res;
    if (res == -1) {
        a.unlock();
        b.unlock();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_exchange_bad(std::mutex& m) {
    bool ok = m.try_lock();
    (void)std::exchange(ok, false);
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_conditional_ref_bad(std::mutex& m1, std::mutex& m2, bool cond) {
    bool ok1 = m1.try_lock();
    bool ok2 = m2.try_lock();
    bool& r = cond ? ok1 : ok2;
    r = false;
    if (ok1) m1.unlock();
    if (ok2) m2.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_global_call_bad(std::mutex& m) {
    r24_global_ok = m.try_lock();
    r24_clobber_globals();
    if (r24_global_ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_try_lock_pred_param_ref_call_bad(std::mutex& m, bool& ok) {
    ok = m.try_lock();
    r24_clobber_globals();
    if (ok) m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_unique_lock_owns_pred_mutated_double_bad(std::mutex& m) {
    std::unique_lock<std::mutex> lk(m, std::try_to_lock);
    bool ok = lk.owns_lock();
    r24_clear_bool_ref(ok);
    if (!ok) {
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

// --- PRRT_kwDOWaTJHM7KTEFU: negative (clean) cases ---

void test_r24_try_lock_pred_const_observers_ok(std::mutex& m, std::mutex& a, std::mutex& b) {
    {
        bool ok = m.try_lock();
        r24_log_bool_val(ok);
        r24_log_bool_cref(ok);
        r24_log_variadic("%d", ok);
        R24BoolMutator obs;
        obs.observe(ok);
        R24BoolCtorObserver cobs(ok);
        (void)cobs;
        R24BoolConstRefBox box{ok};
        (void)box;
        void (*fp)(const bool&) noexcept = &r24_log_bool_cref;
        fp(ok);
        auto by_val = [ok]() { r24_log_bool_val(ok); };
        by_val();
        if (ok) m.unlock();
    }
    {
        const bool ok = m.try_lock();
        r24_log_bool_cptr(&ok);
        if (ok) m.unlock();
    }
    {
        bool ok = m.try_lock();
        bool copy = ok;
        r24_clear_bool_ref(ok);
        if (copy) m.unlock();
    }
    {
        int res = std::try_lock(a, b);
        r24_log_int_val(res);
        r24_log_int_cref(res);
        if (res == -1) {
            a.unlock();
            b.unlock();
        }
    }
    {
        std::unique_lock<std::mutex> lk(m, std::try_to_lock);
        bool ok = lk.owns_lock();
        r24_log_bool_cref(ok);
        if (!ok) {
            m.lock();
            m.unlock();
        }
    }
}

// --- PRRT_kwDOWaTJHM7KTEFW: positive (diagnostic expected) cases ---

void test_r24_raw_array_leak_bad(std::mutex (&ms)[2]) {
    // Exact Codex repro: raw array element lock without unlock.
    ms[0].lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_raw_array_double_lock_bad(std::mutex (&ms)[2]) {
    // Exact Codex repro: double lock on same raw array element.
    ms[0].lock();
    ms[0].lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    ms[0].unlock();
}

void test_r24_raw_array_reversed_subscript_double_bad(std::mutex (&ms)[2]) {
    ms[0].lock();
    0[ms].lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    ms[0].unlock();
}

void test_r24_raw_array_2d_leak_and_double_bad(std::mutex (&ms)[2][2]) {
    ms[0][1].lock();
    ms[0][1].lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_raw_array_ptr_alias_double_bad(std::mutex (&ms)[2]) {
    std::mutex* p = &ms[1];
    ms[1].lock();
    p->lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    p->unlock();
}

void test_r24_raw_array_decay_ptr_leak_bad(std::mutex (&ms)[2]) {
    std::mutex* p = ms;
    (p + 1)->lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_raw_array_lock_guard_double_bad(std::mutex (&ms)[2]) {
    std::lock_guard<std::mutex> g(ms[0]);
    ms[0].lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    ms[0].unlock();
}

void test_r24_raw_array_scoped_lock_same_elem_double_bad(std::mutex (&ms)[2]) {
    std::scoped_lock<std::mutex, std::mutex> g(ms[0], ms[0]); // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)g;
}

void test_r24_raw_array_unique_lock_release_leak_bad(std::mutex (&ms)[2]) {
    std::unique_lock<std::mutex> g(ms[1]);
    (void)g.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_raw_array_obj_field_leak_bad(R24MutexArrayHolder& h) {
    h.ms[1].lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_struct_array_field_double_bad(R24MutexSlot (&slots)[2]) {
    slots[0].m.lock();
    slots[0].m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    slots[0].m.unlock();
}

void test_r24_std_array_leak_bad(std::array<std::mutex, 2>& ms) {
    ms[0].lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r24_std_array_double_lock_bad(std::array<std::mutex, 2>& ms) {
    ms[0].lock();
    ms.at(0).lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    std::get<0>(ms).unlock();
}

void test_r24_std_array_get_front_back_double_bad(std::array<std::mutex, 2>& ms) {
    ms.front().lock();
    std::get<0>(ms).lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    ms[0].unlock();
    ms.back().lock();
    ms.data()[1].lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    ms[1].unlock();
}

void test_r24_ptr_param_array_double_bad(std::mutex* ms) {
    ms[0].lock();
    ms->lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    ms[0].unlock();
    ms[1].lock();
    (ms + 1)->lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    ms[1].unlock();
}

void test_r24_array_try_lock_pred_mutated_leak_bad(std::mutex (&ms)[2]) {
    bool ok = ms[0].try_lock();
    r24_clear_bool_ref(ok);
    if (ok) ms[0].unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

// --- PRRT_kwDOWaTJHM7KTEFW: negative (clean) cases ---

void test_r24_raw_array_distinct_and_aliases_ok(std::mutex (&ms)[2],
                                                std::mutex (&grid)[2][2],
                                                R24MutexSlot (&slots)[2],
                                                std::array<std::mutex, 2>& arr,
                                                std::mutex* ptr,
                                                int runtime_idx) {
    // Distinct constant indices do not falsely double-lock.
    ms[0].lock();
    ms[1].lock();
    ms[1].unlock();
    0[ms].unlock();

    // Constexpr / enum / arithmetic constant indices match canonical element.
    constexpr int kOne = 1;
    ms[R24SlotA].lock();
    ms[kOne].lock();
    ms[0 + 1].unlock();
    ms[0].unlock();

    // 2D array distinct elements.
    grid[0][1].lock();
    grid[1][0].lock();
    grid[1][0].unlock();
    grid[0][1].unlock();

    // Pointer-to-element and decayed array pointer arithmetic match raw subscript.
    std::mutex* p0 = &ms[0];
    p0->lock();
    ms[0].unlock();
    std::mutex* p_base = ms;
    (p_base + 1)->lock();
    ms[1].unlock();
    p_base = &ms[1];
    p_base->lock();
    p_base[-1].lock();
    ms[0].unlock();
    ms[1].unlock();

    // RAII guards with distinct array elements.
    {
        std::lock_guard<std::mutex> g(ms[0]);
        ms[1].lock();
        ms[1].unlock();
    }
    {
        std::scoped_lock<std::mutex, std::mutex> g(ms[0], ms[1]);
        (void)g;
    }
    {
        std::unique_lock<std::mutex> g(ms[0]);
        g.release()->unlock();
    }
    {
        std::lock(ms[0], ms[1]);
        ms[0].unlock();
        ms[1].unlock();
    }
    {
        bool ok = ms[0].try_lock();
        r24_log_bool_cref(ok);
        if (ok) ms[0].unlock();
    }

    // Array of structs containing mutexes.
    slots[0].m.lock();
    slots[1].m.lock();
    slots[1].m.unlock();
    slots[0].m.unlock();

    // std::array distinct indices and equivalent accessors.
    arr[0].lock();
    arr[1].lock();
    arr.at(1).unlock();
    std::get<0>(arr).unlock();
    arr.front().lock();
    arr.data()[0].unlock();
    arr.back().lock();
    arr[1].unlock();
    {
        bool ok = arr[0].try_lock();
        if (ok) arr[0].unlock();
    }

    // Raw pointer parameter distinct elements.
    ptr[0].lock();
    ptr[1].lock();
    (ptr + 1)->unlock();
    ptr->unlock();

    // Non-constant runtime index must not alias constant indices or crash.
    ms[runtime_idx].lock();
    ms[0].lock();
    ms[0].unlock();
    ms[runtime_idx].unlock();

    arr[static_cast<size_t>(runtime_idx)].lock();
    arr[0].lock();
    arr[0].unlock();
    arr[static_cast<size_t>(runtime_idx)].unlock();
}

// ===========================================================================
// Round 25: Check explicit reference lifetimes before std::ref/std::cref fast path
// (Codex P2 PRRT_kwDOWaTJHM7KTvAf)
// ===========================================================================

namespace {

static int r25_global_int = 11;

struct SAFECPP_NOT_SYNC R25NotSync {
    int v = 0;
};

static R25NotSync r25_global_not_sync{};

SAFECPP_SPAWN_THREAD void r25_spawn_rw_ref(const std::reference_wrapper<int>& rw) { (void)rw; }
SAFECPP_SPAWN_THREAD void r25_spawn_crw_ref(const std::reference_wrapper<const int>& rw) {
    (void)rw;
}
SAFECPP_SPAWN_THREAD void r25_spawn_ns_rw_ref(const std::reference_wrapper<R25NotSync>& rw) {
    (void)rw;
}
SAFECPP_SPAWN_THREAD void r25_spawn_rw_val(std::reference_wrapper<int> rw) { (void)rw; }
SAFECPP_SPAWN_THREAD void r25_spawn_crw_val(std::reference_wrapper<const int> rw) { (void)rw; }
SAFECPP_SPAWN_THREAD void r25_spawn_int_ref(const int& x) { (void)x; }
SAFECPP_SPAWN_THREAD void r25_spawn_sv_ref(const std::basic_string_view<char>& sv) { (void)sv; }
SAFECPP_SPAWN_THREAD void r25_spawn_span_ref(const std::span<int>& sp) { (void)sp; }
SAFECPP_SPAWN_THREAD void r25_spawn_ptr_ref(const int* const& p) { (void)p; }
SAFECPP_SPAWN_THREAD void r25_spawn_sp_ref(const std::shared_ptr<int>& sp) { (void)sp; }
SAFECPP_SPAWN_THREAD void r25_spawn_default_rw_ref(
    const std::reference_wrapper<int>& rw = std::ref(r25_global_int)) {
    (void)rw;
}

template <typename T>
SAFECPP_SPAWN_THREAD void r25_spawn_const_ref_tpl(const T& x) {
    (void)x;
}

template <typename T>
SAFECPP_SPAWN_THREAD void r25_spawn_fwd_tpl(T&& x) {
    (void)x;
}

struct R25SpawnCtorRwRef {
    SAFECPP_SPAWN_THREAD explicit R25SpawnCtorRwRef(const std::reference_wrapper<int>& rw) {
        (void)rw;
    }
};

void r25_thread_rw_fn(std::reference_wrapper<int> rw) { (void)rw; }

}  // namespace

void test_r25_std_ref_param_lval_ref_escape_bad() {
    // Exact Codex repro: temporary std::ref(global) bound to const reference_wrapper&.
    r25_spawn_rw_ref(std::ref(r25_global_int)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r25_spawn_crw_ref(std::cref(r25_global_int)); // expected-warning {{stack address or local reference passed across thread boundary}}
    static auto r25_static_rw = std::ref(r25_global_int);
    r25_spawn_rw_ref(std::ref(r25_static_rw)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r25_spawn_crw_ref(std::cref(r25_static_rw)); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Explicit const T& template and SAFECPP_SPAWN_THREAD constructor / default arg.
    r25_spawn_const_ref_tpl(std::ref(r25_global_int)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r25_spawn_const_ref_tpl(std::cref(r25_global_int)); // expected-warning {{stack address or local reference passed across thread boundary}}
    R25SpawnCtorRwRef ctor_rw(std::ref(r25_global_int)); // expected-warning {{stack address or local reference passed across thread boundary}}
    (void)ctor_rw;
    r25_spawn_default_rw_ref(); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Local wrapper variable, direct temporary wrapper, and automatic-lifetime ref.
    auto rw = std::ref(r25_global_int);
    r25_spawn_rw_ref(rw); // expected-warning {{stack address or local reference passed across thread boundary}}
    r25_spawn_rw_ref(std::reference_wrapper<int>(r25_global_int)); // expected-warning {{stack address or local reference passed across thread boundary}}
    const std::reference_wrapper<int>& lrw = std::ref(r25_global_int);
    r25_spawn_rw_ref(lrw); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Non-Sync target still diagnosed alongside or without stack-escape warning.
    static const auto ns_srw = std::ref(r25_global_not_sync);
    r25_spawn_ns_rw_ref(ns_srw); // expected-warning {{non-Sync type shared across thread boundary}}
    r25_spawn_ns_rw_ref(std::ref(r25_global_not_sync)); // expected-warning {{non-Sync type shared across thread boundary}} expected-warning {{stack address or local reference passed across thread boundary}}

    // By-value std::reference_wrapper wrapping a local variable still diagnosed.
    int local = 1;
    r25_spawn_rw_val(std::ref(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r25_spawn_crw_val(std::cref(local)); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Sibling fast-path types bound to explicit const T& parameters.
    r25_spawn_const_ref_tpl([]() {}); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto fn = []() {};
    r25_spawn_const_ref_tpl(fn); // expected-warning {{stack address or local reference passed across thread boundary}}
    r25_spawn_sv_ref(std::basic_string_view<char>{"ok", 2}); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::basic_string_view<char> lsv{"ok", 2};
    r25_spawn_sv_ref(lsv); // expected-warning {{stack address or local reference passed across thread boundary}}
    r25_spawn_span_ref(std::span<int>{&r25_global_int, 1}); // expected-warning {{stack address or local reference passed across thread boundary}}
    r25_spawn_ptr_ref(&r25_global_int); // expected-warning {{stack address or local reference passed across thread boundary}}
    const int* lp = &r25_global_int;
    r25_spawn_ptr_ref(lp); // expected-warning {{stack address or local reference passed across thread boundary}}
    r25_spawn_sp_ref(std::shared_ptr<int>(&r25_global_int)); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::shared_ptr<int> lsp(&r25_global_int);
    r25_spawn_sp_ref(lsp); // expected-warning {{stack address or local reference passed across thread boundary}}
}

void test_r25_std_ref_param_lval_ref_escape_ok() {
    // Static storage wrappers and static lifetime-extended references are safe.
    static const auto srw = std::ref(r25_global_int);
    r25_spawn_rw_ref(srw);
    static const auto scrw = std::cref(r25_global_int);
    r25_spawn_crw_ref(scrw);
    static const std::reference_wrapper<int>& grw = std::ref(r25_global_int);
    r25_spawn_rw_ref(grw);
    static const std::reference_wrapper<const int>& gcrw = std::cref(r25_global_int);
    r25_spawn_crw_ref(gcrw);

    // By-value parameters and forwarding / std::thread args remain exempt.
    r25_spawn_rw_val(std::ref(r25_global_int));
    r25_spawn_crw_val(std::cref(r25_global_int));
    r25_spawn_fwd_tpl(std::ref(r25_global_int));
    r25_spawn_fwd_tpl(std::cref(r25_global_int));
    std::thread t(r25_thread_rw_fn, std::ref(r25_global_int));
    t.detach();

    // Implicit operator T&() binds directly to r25_global_int, not the temporary wrapper.
    r25_spawn_int_ref(std::ref(r25_global_int));

    // Sibling static-storage values bound to explicit const T& parameters are safe.
    static const auto gfn = []() {};
    r25_spawn_const_ref_tpl(gfn);
    static const std::basic_string_view<char> gsv{"ok", 2};
    r25_spawn_sv_ref(gsv);
    static const std::span<int> gspan{&r25_global_int, 1};
    r25_spawn_span_ref(gspan);
    static const int* const gp = &r25_global_int;
    r25_spawn_ptr_ref(gp);
    static const std::shared_ptr<int> gsp(&r25_global_int);
    r25_spawn_sp_ref(gsp);
}

// =========================================================================
// Round 26: Retain ownership for guards stored in local lambda captures
// and local aggregate objects until the owning object is destroyed.
// =========================================================================
namespace {

struct R26Holder {
    std::unique_lock<std::mutex> g;
};

struct R26Holder2 {
    std::unique_lock<std::mutex> g1;
    std::unique_lock<std::mutex> g2;
};

struct R26RefHolder {
    const std::unique_lock<std::mutex>& g;
};

template <typename F>
void r26_inspect_const(const F& f) {
    (void)f;
}

template <typename F>
void r26_consume_val(F f) {
    (void)f;
}

template <typename F>
void r26_consume_rval(F&& f) {
    auto local = std::move(f);
    (void)local;
}

void r26_unlock_helper(std::unique_lock<std::mutex>& lk) {
    lk.unlock();
}

}  // namespace

// Exact Codex repro: guard constructed directly into local lambda capture.
void test_r26_lambda_capture_unique_lock_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m)] {};
    (void)task;
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r26_lambda_capture_lock_guard_double_bad(std::mutex& m) {
    auto task = [g = std::lock_guard<std::mutex>(m)] {};
    (void)task;
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r26_lambda_capture_shared_lock_double_bad(std::shared_mutex& sm) {
    auto task = [g = std::shared_lock<std::shared_mutex>(sm)] {};
    (void)task;
    sm.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    sm.unlock();
}

void test_r26_lambda_capture_scoped_lock_double_bad(std::mutex& m1, std::mutex& m2) {
    auto task = [g = std::scoped_lock<std::mutex, std::mutex>(m1, m2)] {};
    (void)task;
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

void test_r26_lambda_capture_lifetime_ext_const_ref_double_bad(std::mutex& m) {
    const auto& task = [g = std::unique_lock<std::mutex>(m)] {};
    (void)task;
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r26_lambda_capture_lifetime_ext_rval_ref_double_bad(std::mutex& m) {
    auto&& task = [g = std::unique_lock<std::mutex>(m)] {};
    (void)task;
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r26_lambda_capture_multi_guards_double_bad(std::mutex& m1, std::mutex& m2) {
    auto task = [g1 = std::unique_lock<std::mutex>(m1),
                 g2 = std::unique_lock<std::mutex>(m2)] {};
    (void)task;
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

void test_r26_lambda_capture_same_mutex_twice_bad(std::mutex& m) {
    auto task = [g1 = std::unique_lock<std::mutex>(m), g2 = std::unique_lock<std::mutex>(m)] {}; // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)task;
}

void test_r26_lambda_capture_moved_unique_lock_double_bad(std::mutex& m) {
    std::unique_lock<std::mutex> lk(m);
    auto task = [g = std::move(lk)] {};
    (void)task;
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r26_lambda_capture_adopt_lock_double_bad(std::mutex& m) {
    m.lock();
    auto task = [g = std::unique_lock<std::mutex>(m, std::adopt_lock)] {};
    (void)task;
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r26_lambda_capture_try_to_lock_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::try_to_lock)] {};
    (void)task;
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r26_lambda_capture_cond_adopt_or_defer_leak_bad(std::mutex& m, bool cond) {
    m.lock();
    auto task = [g = cond ? std::unique_lock<std::mutex>(m, std::adopt_lock)
                          : std::unique_lock<std::mutex>(m, std::defer_lock)] {};
    (void)task;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r26_lambda_capture_cond_two_mutexes_double_bad(std::mutex& m1,
                                                         std::mutex& m2,
                                                         bool cond) {
    auto task = [g = cond ? std::unique_lock<std::mutex>(m1)
                          : std::unique_lock<std::mutex>(m2)] {};
    (void)task;
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();
}

void test_r26_lambda_capture_moved_closure_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m)] {};
    auto task2 = std::move(task);
    (void)task2;
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r26_lambda_capture_const_ref_inspect_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m)] {};
    r26_inspect_const(task);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r26_lambda_capture_invoked_non_mutating_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m), count = 0]() mutable { ++count; };
    task();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r26_lambda_capture_mutable_release_leak_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m)]() mutable { (void)g.release(); };
    task();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r26_temp_lambda_same_full_expr_double_bad(std::mutex& m) {
    ([g = std::unique_lock<std::mutex>(m)] {}(),
     m.lock(), // expected-warning {{double lock of non-recursive mutex on same path}}
     m.unlock());
}

void test_r26_temp_lambda_moved_same_full_expr_double_bad(std::mutex& m) {
    std::unique_lock<std::mutex> lk(m);
    ([g = std::move(lk)] {}(),
     m.lock(), // expected-warning {{double lock of non-recursive mutex on same path}}
     m.unlock());
}

void test_r26_nested_lambda_capture_double_bad(std::mutex& m) {
    auto outer = [inner = [g = std::unique_lock<std::mutex>(m)] {}] {};
    (void)outer;
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r26_aggregate_holder_double_bad(std::mutex& m) {
    R26Holder h{std::unique_lock<std::mutex>(m)};
    (void)h;
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r26_aggregate_holder_moved_guard_double_bad(std::mutex& m) {
    std::unique_lock<std::mutex> lk(m);
    R26Holder h{std::move(lk)};
    (void)h;
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r26_aggregate_holder_move_ctor_double_bad(std::mutex& m) {
    R26Holder h1{std::unique_lock<std::mutex>(m)};
    R26Holder h2 = std::move(h1);
    (void)h2;
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r26_aggregate_holder_member_release_leak_bad(std::mutex& m) {
    R26Holder h{std::unique_lock<std::mutex>(m)};
    (void)h.g.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r26_aggregate_holder2_partial_unlock_double_bad(std::mutex& m1, std::mutex& m2) {
    R26Holder2 h{std::unique_lock<std::mutex>(m1), std::unique_lock<std::mutex>(m2)};
    h.g1.unlock();
    m1.lock();
    m1.unlock();
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

// Positive (clean) regression tests: no false double-lock or mutex-leak warnings.
auto test_r26_return_prvalue_lambda_ok(std::mutex& m) {
    return [g = std::unique_lock<std::mutex>(m)] {};
}

auto test_r26_return_named_lambda_ok(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m)] {};
    return task;
}

auto test_r26_return_moved_guard_lambda_ok(std::mutex& m) {
    std::unique_lock<std::mutex> lk(m);
    return [g = std::move(lk)] {};
}

auto test_r26_return_adopted_guard_lambda_ok(std::mutex& m) {
    m.lock();
    return [g = std::unique_lock<std::mutex>(m, std::adopt_lock)] {};
}

R26Holder test_r26_return_holder_ok(std::mutex& m) {
    R26Holder h{std::unique_lock<std::mutex>(m)};
    return h;
}

void test_r26_lambda_capture_clean_ok(std::mutex& m,
                                      std::mutex& m2,
                                      std::recursive_mutex& rm,
                                      bool cond) {
    // Unlocked when task is destroyed at scope exit (no false leak).
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        (void)task;
    }
    m.lock();
    m.unlock();

    // Lifetime-extended const ref destroyed at inner scope exit.
    {
        const auto& task = [g = std::unique_lock<std::mutex>(m)] {};
        (void)task;
    }
    m.lock();
    m.unlock();

    // Multiple captured guards unlocked at inner scope exit.
    {
        auto task = [g1 = std::unique_lock<std::mutex>(m),
                     g2 = std::unique_lock<std::mutex>(m2)] {};
        (void)task;
    }
    m.lock();
    m.unlock();
    m2.lock();
    m2.unlock();

    // Moved-in unique_lock unlocked when inner closure leaves scope.
    {
        std::unique_lock<std::mutex> lk(m);
        {
            auto task = [g = std::move(lk)] {};
            (void)task;
        }
        m.lock();
        m.unlock();
    }

    // Deferred guard does not own m.
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)] {};
        (void)task;
        m.lock();
        m.unlock();
    }

    // Adopted lock is unlocked when task leaves scope.
    {
        m.lock();
        auto task = [g = std::unique_lock<std::mutex>(m, std::adopt_lock)] {};
        (void)task;
    }
    m.lock();
    m.unlock();

    // try_to_lock captured guard cleanly released on scope exit.
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::try_to_lock)] {};
        (void)task;
    }

    // Unnamed temporary lambda destroyed at the semicolon.
    [g = std::unique_lock<std::mutex>(m)] {}();
    m.lock();
    m.unlock();

    // Unnamed temporary lambda with moved-in guard destroyed at the semicolon.
    {
        std::unique_lock<std::mutex> lk(m);
        [g = std::move(lk)] {}();
        m.lock();
        m.unlock();
    }

    // Unnamed temporary lambda with adopted lock destroyed at the semicolon.
    m.lock();
    [g = std::unique_lock<std::mutex>(m, std::adopt_lock)] {}();
    m.lock();
    m.unlock();

    // Temporary guard on LHS of comma is NOT owned by the lambda closure.
    {
        auto task = [x = (std::unique_lock<std::mutex>(m), 1)] {};
        (void)task;
        m.lock();
        m.unlock();
    }

    // Mutable lambda that explicitly unlocks its captured guard on invocation.
    {
        auto task = [g = std::unique_lock<std::mutex>(m)]() mutable { g.unlock(); };
        task();
        m.lock();
        m.unlock();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m)]() mutable { r26_unlock_helper(g); };
        task();
        m.lock();
        m.unlock();
    }

    // Short-circuit conditional temporary lambda with moved-in guard.
    {
        std::unique_lock<std::mutex> lk(m);
        (void)(cond && ([g = std::move(lk)] {}(), true));
    }

    // Closure moved into a by-value or rvalue-ref consumer releases ownership.
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        r26_consume_val(std::move(task));
        m.lock();
        m.unlock();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        r26_consume_rval(std::move(task));
        m.lock();
        m.unlock();
    }

    // Conditional capture initializers unlock cleanly on scope exit.
    {
        auto task = [g = cond ? std::unique_lock<std::mutex>(m)
                              : std::unique_lock<std::mutex>(m2)] {};
        (void)task;
    }
    {
        auto task = [g = cond ? std::unique_lock<std::mutex>(m)
                              : std::unique_lock<std::mutex>(m, std::defer_lock)] {};
        (void)task;
    }

    // Recursive mutex captured twice in same closure.
    {
        auto task = [g1 = std::unique_lock<std::recursive_mutex>(rm),
                     g2 = std::unique_lock<std::recursive_mutex>(rm)] {};
        (void)task;
        rm.lock();
        rm.unlock();
    }

    // Aggregate holder: scope exit, explicit member unlock, member move, temp holder, ref holder.
    {
        R26Holder h{std::unique_lock<std::mutex>(m)};
        (void)h;
    }
    m.lock();
    m.unlock();

    {
        R26Holder h{std::unique_lock<std::mutex>(m)};
        h.g.unlock();
        m.lock();
        m.unlock();
    }

    {
        R26Holder h{std::unique_lock<std::mutex>(m)};
        auto lk = std::move(h.g);
        lk.unlock();
        m.lock();
        m.unlock();
    }

    {
        (void)R26Holder{std::unique_lock<std::mutex>(m)};
        m.lock();
        m.unlock();
    }

    {
        R26RefHolder rh{std::unique_lock<std::mutex>(m)};
        (void)rh;
    }
}

// =========================================================================
// Round 27:
// 1. Preserve closure guard ownership on conditional unlock/release and
//    restrict call-operator updates to the specific capture fields affected.
// 2. Check explicit non-forwarding rvalue-reference parameters on
//    SAFECPP_SPAWN_THREAD boundaries for lifetime escapes.
// =========================================================================
namespace {

int r27_global_int = 7;
std::string r27_global_str{};
UnsafeCell r27_global_cell{};

SAFECPP_SPAWN_THREAD void r27_spawn_int_rref(int&& x) { (void)x; }
SAFECPP_SPAWN_THREAD void r27_spawn_const_int_rref(const int&& x) { (void)x; }
SAFECPP_SPAWN_THREAD void r27_spawn_str_rref(std::string&& s) { (void)s; }
SAFECPP_SPAWN_THREAD void r27_spawn_cell_rref(UnsafeCell&& c) { (void)c; }
SAFECPP_SPAWN_THREAD void r27_spawn_int_val(int x) { (void)x; }
SAFECPP_SPAWN_THREAD void r27_spawn_str_val(std::string s) { (void)s; }
SAFECPP_SPAWN_THREAD void r27_spawn_default_rref(int&& x = 42) { (void)x; }

template <typename T>
SAFECPP_SPAWN_THREAD void r27_spawn_fwd(T&& x) {
    (void)x;
}

template <typename... Args>
SAFECPP_SPAWN_THREAD void r27_spawn_fwd_pack(Args&&... args) {
    ((void)args, ...);
}

SAFECPP_SPAWN_THREAD void r27_spawn_auto_fwd(auto&& x) { (void)x; }

template <typename T>
SAFECPP_SPAWN_THREAD void r27_spawn_const_tpl_rref(const T&& x) {
    (void)x;
}

template <typename T>
struct R27ClassSpawner {
    SAFECPP_SPAWN_THREAD void spawn(T&& x) const { (void)x; }

    template <typename U>
    SAFECPP_SPAWN_THREAD void spawn_mixed(T&& a, U&& b) const {
        (void)a;
        (void)b;
    }
};

struct R27SpawnRRefCtor {
    SAFECPP_SPAWN_THREAD explicit R27SpawnRRefCtor(int&& x) { (void)x; }
};

void r27_thread_str_fn(std::string s) { (void)s; }

}  // namespace

// --- Thread 1 negative (must-diagnose) tests ---

// Exact Codex repro: conditional unlock must preserve ownership.
void test_r27_lambda_cond_unlock_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m)](bool unlock) mutable {
        if (unlock) g.unlock();
    };
    task(false);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r27_lambda_early_return_unlock_double_bad(std::mutex& m, bool skip) {
    auto task = [g = std::unique_lock<std::mutex>(m)](bool s) mutable {
        if (s) return;
        g.unlock();
    };
    task(skip);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r27_lambda_short_circuit_unlock_double_bad(std::mutex& m, bool cond) {
    auto task = [g = std::unique_lock<std::mutex>(m)](bool c) mutable {
        (void)(c && (g.unlock(), true));
    };
    task(cond);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r27_lambda_ternary_unlock_double_bad(std::mutex& m, bool cond) {
    auto task = [g = std::unique_lock<std::mutex>(m)](bool c) mutable {
        c ? g.unlock() : (void)0;
    };
    task(cond);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r27_lambda_cond_helper_unlock_double_bad(std::mutex& m, bool cond) {
    auto task = [g = std::unique_lock<std::mutex>(m)](bool c) mutable {
        if (c) r26_unlock_helper(g);
    };
    task(cond);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r27_lambda_loop_unlock_double_bad(std::mutex& m, bool cond) {
    auto task = [g = std::unique_lock<std::mutex>(m)](bool c) mutable {
        while (c) {
            g.unlock();
            break;
        }
    };
    task(cond);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r27_lambda_unlock_then_relock_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m)]() mutable {
        g.unlock();
        g.lock();
    };
    task();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r27_lambda_unlock_then_cond_relock_double_bad(std::mutex& m, bool relock) {
    auto task = [g = std::unique_lock<std::mutex>(m)](bool r) mutable {
        g.unlock();
        if (r) g.lock();
    };
    task(relock);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r27_lambda_noop_std_move_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m)]() mutable { (void)std::move(g); };
    task();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r27_lambda_cond_release_leak_bad(std::mutex& m, bool rel) {
    auto task = [g = std::unique_lock<std::mutex>(m)](bool r) mutable {
        if (r) (void)g.release();
    };
    task(rel);
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r27_lambda_cond_release_double_bad(std::mutex& m, bool rel) {
    auto task = [g = std::unique_lock<std::mutex>(m)](bool r) mutable {
        if (r) (void)g.release();
    };
    task(rel);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r27_lambda_unlock_or_release_leak_bad(std::mutex& m, bool cond) {
    auto task = [g = std::unique_lock<std::mutex>(m)](bool c) mutable {
        if (c) {
            g.unlock();
        } else {
            (void)g.release();
        }
    };
    task(cond);
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r27_lambda_move_local_then_release_leak_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m)]() mutable {
        auto tmp = std::move(g);
        (void)tmp.release();
    };
    task();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r27_lambda_multi_capture_only_one_unlocked_double_bad(std::mutex& m1, std::mutex& m2) {
    auto task = [g1 = std::unique_lock<std::mutex>(m1),
                 g2 = std::unique_lock<std::mutex>(m2)]() mutable { g1.unlock(); };
    task();
    m1.lock();
    m1.unlock();
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

void test_r27_lambda_multi_capture_one_released_other_owned_double_bad(std::mutex& m1,
                                                                       std::mutex& m2) {
    auto task = [g1 = std::unique_lock<std::mutex>(m1),
                 g2 = std::unique_lock<std::mutex>(m2)]() mutable { (void)g1.release(); };
    task();
    m1.unlock();
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

void test_r27_lambda_multi_capture_swap_each_other_double_bad(std::mutex& m1, std::mutex& m2) {
    auto task = [g1 = std::unique_lock<std::mutex>(m1),
                 g2 = std::unique_lock<std::mutex>(m2)]() mutable { g1.swap(g2); };
    task();
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

void test_r27_lambda_multi_capture_move_assign_other_double_bad(std::mutex& m1, std::mutex& m2) {
    auto task = [g1 = std::unique_lock<std::mutex>(m1),
                 g2 = std::unique_lock<std::mutex>(m2)]() mutable { g1 = std::move(g2); };
    task();
    m1.lock();
    m1.unlock();
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

void test_r27_lambda_generic_if_constexpr_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m)](auto tag) mutable {
        if constexpr (sizeof(tag) == 1) {
            g.unlock();
        }
    };
    task(42);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r27_lambda_ptr_alias_release_leak_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m)]() mutable {
        auto* p = &g;
        (void)p->release();
    };
    task();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r27_lambda_mutated_ptr_cond_release_leak_bad(std::mutex& m, bool rel) {
    auto task = [g = std::unique_lock<std::mutex>(m)](bool r) mutable {
        std::unique_lock<std::mutex>* p = nullptr;
        if (r) p = &g;
        if (p) (void)p->release();
    };
    task(rel);
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r27_lambda_moved_closure_partial_unlock_double_bad(std::mutex& m1, std::mutex& m2) {
    auto task1 = [g1 = std::unique_lock<std::mutex>(m1),
                  g2 = std::unique_lock<std::mutex>(m2)]() mutable { g1.unlock(); };
    auto task2 = std::move(task1);
    task2();
    m1.lock();
    m1.unlock();
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

// --- Thread 1 positive (clean) tests ---

void test_r27_lambda_guard_clean_ok(std::mutex& m1, std::mutex& m2, bool cond) {
    // Conditional unlock with no manual re-lock cleans up at scope exit (no false leak).
    {
        auto task = [g = std::unique_lock<std::mutex>(m1)](bool unlock) mutable {
            if (unlock) g.unlock();
        };
        task(cond);
    }
    m1.lock();
    m1.unlock();

    // Unconditional unlock on all branches releases ownership cleanly.
    {
        auto task = [g = std::unique_lock<std::mutex>(m1)](bool c) mutable {
            if (c) {
                g.unlock();
            } else {
                g.unlock();
            }
        };
        task(cond);
        m1.lock();
        m1.unlock();
    }

    // Unconditional unlock across early-return and fallthrough paths.
    {
        auto task = [g = std::unique_lock<std::mutex>(m1)](bool c) mutable {
            if (c) {
                g.unlock();
                return;
            }
            g.unlock();
        };
        task(cond);
        m1.lock();
        m1.unlock();
    }

    // Unconditional unlock via do-while executing at least once.
    {
        auto task = [g = std::unique_lock<std::mutex>(m1)]() mutable {
            do {
                g.unlock();
            } while (false);
        };
        task();
        m1.lock();
        m1.unlock();
    }

    // Unconditional move to local unique_lock without release unlocks on call exit.
    {
        auto task = [g = std::unique_lock<std::mutex>(m1)]() mutable {
            auto tmp = std::move(g);
            (void)tmp;
        };
        task();
        m1.lock();
        m1.unlock();
    }

    // Unconditional unlock of one capture leaves the other owned until scope exit.
    {
        auto task = [g1 = std::unique_lock<std::mutex>(m1),
                     g2 = std::unique_lock<std::mutex>(m2)]() mutable { g1.unlock(); };
        task();
        m1.lock();
        m1.unlock();
    }
    m2.lock();
    m2.unlock();

    // Generic lambda with if constexpr true branch unconditionally unlocks.
    {
        auto task = [g = std::unique_lock<std::mutex>(m1)](auto tag) mutable {
            if constexpr (sizeof(tag) == 1) {
                g.unlock();
            }
        };
        task('a');
        m1.lock();
        m1.unlock();
    }

    // Unconditional unlock via non-mutated local pointer alias.
    {
        auto task = [g = std::unique_lock<std::mutex>(m1)]() mutable {
            auto* p = &g;
            p->unlock();
        };
        task();
        m1.lock();
        m1.unlock();
    }
}

// --- Thread 2 negative (must-diagnose) tests ---

void test_r27_explicit_rvalue_ref_escape_bad() {
    int local = 10;
    std::string local_str{};

    // Exact Codex repro: temporary bound to explicit int&& spawn parameter.
    r27_spawn_int_rref(42); // expected-warning {{stack address or local reference passed across thread boundary}}
    r27_spawn_int_rref(local + 1); // expected-warning {{stack address or local reference passed across thread boundary}}
    r27_spawn_int_rref(std::move(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r27_spawn_int_rref(static_cast<int&&>(local)); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Explicit const int&& and std::string&& parameters.
    r27_spawn_const_int_rref(42); // expected-warning {{stack address or local reference passed across thread boundary}}
    r27_spawn_const_int_rref(std::move(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r27_spawn_str_rref(std::string{}); // expected-warning {{stack address or local reference passed across thread boundary}}
    r27_spawn_str_rref(std::move(local_str)); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Non-forwarding template rvalue references (const T&&, class-template T&&).
    r27_spawn_const_tpl_rref(42); // expected-warning {{stack address or local reference passed across thread boundary}}
    r27_spawn_const_tpl_rref(std::move(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
    R27ClassSpawner<int> spawner{};
    spawner.spawn(42); // expected-warning {{stack address or local reference passed across thread boundary}}
    spawner.spawn(std::move(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
    spawner.spawn_mixed(42, 99); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Annotated constructor and default argument taking explicit int&&.
    R27SpawnRRefCtor ctor_tmp(42); // expected-warning {{stack address or local reference passed across thread boundary}}
    (void)ctor_tmp;
    R27SpawnRRefCtor ctor_local(std::move(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
    (void)ctor_local;
    r27_spawn_default_rref(); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Non-Sync static object passed to explicit rvalue-reference parameter.
    r27_spawn_cell_rref(std::move(r27_global_cell)); // expected-warning {{non-Sync type shared across thread boundary}}
}

// --- Thread 2 positive (clean) tests ---

void test_r27_explicit_rvalue_ref_clean_ok() {
    int local = 10;
    std::string local_str{};
    static int s_int = 5;
    static std::string s_str{};

    // Static / global storage bound to explicit rvalue-reference parameters stays clean.
    r27_spawn_int_rref(std::move(r27_global_int));
    r27_spawn_int_rref(std::move(s_int));
    r27_spawn_const_int_rref(std::move(r27_global_int));
    r27_spawn_str_rref(std::move(r27_global_str));
    r27_spawn_str_rref(std::move(s_str));
    r27_spawn_const_tpl_rref(std::move(r27_global_int));

    R27ClassSpawner<int> spawner{};
    spawner.spawn(std::move(r27_global_int));
    spawner.spawn_mixed(std::move(r27_global_int), 99);
    spawner.spawn_mixed(std::move(s_int), local);

    R27SpawnRRefCtor ctor_global(std::move(r27_global_int));
    (void)ctor_global;

    // Deduced forwarding references remain exempt.
    r27_spawn_fwd(42);
    r27_spawn_fwd(local);
    r27_spawn_fwd(std::string{});
    r27_spawn_fwd(std::move(local_str));
    r27_spawn_fwd_pack(42, local, std::string{}, std::move(local_str));
    r27_spawn_auto_fwd(42);
    r27_spawn_auto_fwd(local);
    r27_spawn_auto_fwd(std::string{});

    // By-value parameters and std::thread-style ctors remain clean.
    r27_spawn_int_val(42);
    r27_spawn_int_val(std::move(local));
    r27_spawn_str_val(std::string{});
    r27_spawn_str_val(std::move(local_str));
    std::thread t1(r27_thread_str_fn, std::string{});
    t1.detach();
    std::thread t2(r27_thread_str_fn, std::move(local_str));
    t2.detach();
}

// ===========================================================================
// Round 28 regressions:
//   Thread 1: Resolve tracked unique_lock / shared_lock arguments wrapped by
//             standard guards (scoped_lock, lock_guard, unique_lock) and keep
//             inner/outer ownership synchronized across construction, lock,
//             try_lock, unlock, release, and destruction.
//   Thread 2: Recognize shared mutex try_lock_shared* / unlock_shared, guard
//             member lock/try_lock/unlock, std::lock/try_lock, and pthread_*
//             sync functions in signal handlers.
// ===========================================================================

// --- Thread 1 negative (must-diagnose) tests ---

void test_r28_nested_guard_double_lock_bad(std::mutex& m,
                                           std::mutex& m2,
                                           std::shared_mutex& sm) {
    // Exact Codex repro: deferred unique_lock wrapped by scoped_lock.
    {
        std::unique_lock<std::mutex> deferred(m, std::defer_lock);
        std::scoped_lock guard(deferred);
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }

    // Already-owning unique_lock wrapped by acquiring scoped_lock.
    {
        std::unique_lock<std::mutex> owned(m);
        std::scoped_lock guard(owned); // expected-warning {{double lock of non-recursive mutex on same path}}
    }

    // lock_guard wrapping deferred unique_lock.
    {
        std::unique_lock<std::mutex> deferred(m, std::defer_lock);
        std::lock_guard<std::unique_lock<std::mutex>> guard(deferred);
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }

    // unique_lock wrapping deferred unique_lock.
    {
        std::unique_lock<std::mutex> inner(m, std::defer_lock);
        std::unique_lock<std::unique_lock<std::mutex>> outer(inner);
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }

    // outer.release() leaves inner owning m -> subsequent m.lock() double-locks.
    {
        std::unique_lock<std::mutex> inner(m, std::defer_lock);
        {
            std::unique_lock<std::unique_lock<std::mutex>> outer(inner);
            (void)outer.release();
        }
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }

    // Deferred outer calling outer.lock() acquires through inner.
    {
        std::unique_lock<std::mutex> inner(m, std::defer_lock);
        std::unique_lock<std::unique_lock<std::mutex>> outer(inner, std::defer_lock);
        outer.lock();
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }

    // try_to_lock outer: true branch of outer.owns_lock() / inner.owns_lock() holds m.
    {
        std::unique_lock<std::mutex> inner(m, std::defer_lock);
        std::unique_lock<std::unique_lock<std::mutex>> outer(inner, std::try_to_lock);
        if (outer.owns_lock()) {
            m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
            m.unlock();
        }
    }
    {
        std::unique_lock<std::mutex> inner(m, std::defer_lock);
        std::unique_lock<std::unique_lock<std::mutex>> outer(inner, std::try_to_lock);
        if (inner.owns_lock()) {
            m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
            m.unlock();
        }
    }

    // Multi-arg scoped_lock: two deferred unique_locks on distinct mutexes.
    {
        std::unique_lock<std::mutex> u1(m, std::defer_lock);
        std::unique_lock<std::mutex> u2(m2, std::defer_lock);
        std::scoped_lock guard(u1, u2);
        m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m2.unlock();
    }

    // Multi-arg scoped_lock: mixed unique_lock + raw mutex.
    {
        std::unique_lock<std::mutex> u1(m, std::defer_lock);
        std::scoped_lock guard(u1, m2);
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }

    // Multi-arg scoped_lock: two guards wrapping the same mutex, or guard + same mutex.
    {
        std::unique_lock<std::mutex> u1(m, std::defer_lock);
        std::unique_lock<std::mutex> u2(m, std::defer_lock);
        std::scoped_lock guard(u1, u2); // expected-warning {{double lock of non-recursive mutex on same path}}
    }
    {
        std::unique_lock<std::mutex> u1(m, std::defer_lock);
        std::scoped_lock guard(u1, m); // expected-warning {{double lock of non-recursive mutex on same path}}
    }

    // Deferred shared_lock wrapped by scoped_lock / mixed scoped_lock.
    {
        std::shared_lock<std::shared_mutex> sl(sm, std::defer_lock);
        std::scoped_lock guard(sl);
        sm.lock_shared(); // expected-warning {{double lock of non-recursive mutex on same path}}
        sm.unlock_shared();
    }
    {
        std::unique_lock<std::mutex> ul(m, std::defer_lock);
        std::shared_lock<std::shared_mutex> sl(sm, std::defer_lock);
        std::scoped_lock guard(ul, sl);
        sm.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        sm.unlock();
    }

    // adopt_lock scoped_lock wrapping owned unique_lock still holds lock inside scope.
    {
        std::unique_lock<std::mutex> owned(m);
        std::scoped_lock guard(std::adopt_lock, owned);
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }

    // 3-level nested guard acquisition.
    {
        std::unique_lock<std::mutex> l1(m, std::defer_lock);
        std::unique_lock<std::unique_lock<std::mutex>> l2(l1, std::defer_lock);
        std::scoped_lock l3(l2);
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }

    // Member-field inner unique_lock wrapped by scoped_lock.
    {
        struct Holder {
            std::unique_lock<std::mutex> ul;
        };
        Holder h{std::unique_lock<std::mutex>(m, std::defer_lock)};
        std::scoped_lock guard(h.ul);
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }
}

void test_r28_nested_guard_leak_after_scope_bad(std::mutex& m) {
    // Once ~guard() runs, deferred no longer owns m, so a subsequent manual
    // m.lock() without m.unlock() must be reported as a leak.
    std::unique_lock<std::mutex> deferred(m, std::defer_lock);
    {
        std::scoped_lock guard(deferred);
    }
    m.lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r28_nested_guard_both_released_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> inner(m, std::defer_lock);
    {
        std::unique_lock<std::unique_lock<std::mutex>> outer(inner);
        (void)outer.release();
    }
    (void)inner.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r28_nested_recursive_leak_after_scope_bad(std::recursive_mutex& rm) {
    std::unique_lock<std::recursive_mutex> deferred(rm, std::defer_lock);
    {
        std::scoped_lock guard(deferred);
    }
    rm.lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

// --- Thread 1 positive (clean) tests ---

void test_r28_nested_guard_clean_ok(std::mutex& m,
                                    std::mutex& m2,
                                    std::shared_mutex& sm,
                                    std::recursive_mutex& rm,
                                    bool cond) {
    // Clean exit of scoped_lock unlocks m and clears deferred ownership.
    {
        std::unique_lock<std::mutex> deferred(m, std::defer_lock);
        {
            std::scoped_lock guard(deferred);
        }
        m.lock();
        m.unlock();
    }

    // Reacquiring deferred after enclosing scoped_lock exits is clean.
    {
        std::unique_lock<std::mutex> deferred(m, std::defer_lock);
        {
            std::scoped_lock guard(deferred);
        }
        deferred.lock();
    }

    // adopt_lock on owned unique_lock unlocks on guard exit and clears inner ownership.
    {
        std::unique_lock<std::mutex> owned(m);
        {
            std::scoped_lock guard(std::adopt_lock, owned);
        }
        m.lock();
        m.unlock();
    }

    // Mixed exclusive unique_lock + shared_lock in scoped_lock (acquire & adopt).
    {
        std::unique_lock<std::mutex> ul(m, std::defer_lock);
        std::shared_lock<std::shared_mutex> sl(sm, std::defer_lock);
        {
            std::scoped_lock guard(ul, sl);
        }
        m.lock();
        m.unlock();
        sm.lock();
        sm.unlock();
        sm.lock_shared();
        sm.unlock_shared();
    }
    {
        std::unique_lock<std::mutex> ul(m);
        std::shared_lock<std::shared_mutex> sl(sm);
        {
            std::scoped_lock guard(std::adopt_lock, ul, sl);
        }
        m.lock();
        m.unlock();
        sm.lock();
        sm.unlock();
    }

    // lock_guard wrapping shared_lock (acquire & adopt).
    {
        std::shared_lock<std::shared_mutex> sl(sm, std::defer_lock);
        {
            std::lock_guard<std::shared_lock<std::shared_mutex>> guard(sl);
        }
        sm.lock();
        sm.unlock();
    }
    {
        std::shared_lock<std::shared_mutex> sl(sm);
        {
            std::lock_guard<std::shared_lock<std::shared_mutex>> guard(sl, std::adopt_lock);
        }
        sm.lock();
        sm.unlock();
    }

    // unique_lock wrapping unique_lock: defer, lock/unlock, release, try_to_lock, branches.
    {
        std::unique_lock<std::mutex> inner(m, std::defer_lock);
        {
            std::unique_lock<std::unique_lock<std::mutex>> outer(inner, std::defer_lock);
            m.lock();
            m.unlock();
            outer.lock();
            outer.unlock();
            m.lock();
            m.unlock();
        }
    }
    {
        std::unique_lock<std::mutex> inner(m, std::defer_lock);
        {
            std::unique_lock<std::unique_lock<std::mutex>> outer(inner);
            (void)outer.release();
        }
        // ~inner() unlocks m cleanly on exit.
    }
    {
        std::unique_lock<std::mutex> inner(m, std::defer_lock);
        std::unique_lock<std::unique_lock<std::mutex>> outer(inner, std::try_to_lock);
        if (!outer.owns_lock()) {
            m.lock();
            m.unlock();
        }
    }
    {
        std::unique_lock<std::mutex> inner(m, std::defer_lock);
        std::unique_lock<std::unique_lock<std::mutex>> outer(inner, std::try_to_lock);
        if (!inner.owns_lock()) {
            m.lock();
            m.unlock();
        }
    }
    {
        std::unique_lock<std::mutex> inner(m, std::defer_lock);
        std::unique_lock<std::unique_lock<std::mutex>> outer;
        if (cond) {
            outer = std::unique_lock<std::unique_lock<std::mutex>>(inner);
        } else {
            inner.lock();
        }
    }
    {
        std::unique_lock<std::mutex> ul(m, std::try_to_lock);
        if (!ul.owns_lock()) {
            std::scoped_lock guard(ul);
        }
    }

    // Multi-target rebound inner guard wrapped by scoped_lock.
    {
        std::unique_lock<std::mutex> ul;
        if (cond) {
            ul = std::unique_lock<std::mutex>(m, std::defer_lock);
        } else {
            ul = std::unique_lock<std::mutex>(m2, std::defer_lock);
        }
        {
            std::scoped_lock guard(ul);
        }
        m.lock();
        m.unlock();
        m2.lock();
        m2.unlock();
    }

    // Recursive mutex double-wrap cleans up both acquisitions on guard exit.
    {
        std::unique_lock<std::recursive_mutex> u1(rm, std::defer_lock);
        std::unique_lock<std::recursive_mutex> u2(rm, std::defer_lock);
        {
            std::scoped_lock guard(u1, u2);
        }
        rm.lock();
        rm.unlock();
    }

    // 3-level nested guard cleans up all levels.
    {
        std::unique_lock<std::mutex> l1(m, std::defer_lock);
        std::unique_lock<std::unique_lock<std::mutex>> l2(l1, std::defer_lock);
        {
            std::scoped_lock l3(l2);
        }
        m.lock();
        m.unlock();
    }

    // Member-field inner guard cleans up cleanly.
    {
        struct Holder {
            std::unique_lock<std::mutex> ul;
        };
        Holder h{std::unique_lock<std::mutex>(m, std::defer_lock)};
        {
            std::scoped_lock guard(h.ul);
        }
        m.lock();
        m.unlock();
    }
}

// --- Thread 2 negative (must-diagnose) tests ---

std::shared_mutex g_r28_sm;
std::shared_timed_mutex g_r28_stm;
std::timed_mutex g_r28_tm;
std::mutex g_r28_m2;
std::unique_lock<std::timed_mutex> g_r28_ul(g_r28_tm, std::defer_lock);
std::shared_lock<std::shared_timed_mutex> g_r28_sl(g_r28_stm, std::defer_lock);
pthread_rwlock_t g_r28_rwlock{};
pthread_mutex_t g_r28_pmtx{};
pthread_cond_t g_r28_cond{};
pthread_spinlock_t g_r28_spin{};
pthread_barrier_t g_r28_barrier{};
pthread_once_t g_r28_once = 0;
void r28_once_init() {}

SAFECPP_SIGNAL_HANDLER void test_r28_signal_shared_trylock_bad(int) {
    // Exact Codex repro: shared try_lock_shared + unlock_shared.
    if (g_r28_sm.try_lock_shared()) // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        g_r28_sm.unlock_shared(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Timed shared mutex & timed mutex try_lock / unlock variants.
    if (g_r28_stm.try_lock_shared_for(1)) // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        g_r28_stm.unlock_shared(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    if (g_r28_stm.try_lock_shared_until(2)) // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        g_r28_stm.unlock_shared(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    if (g_r28_tm.try_lock_for(1)) // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        g_r28_tm.unlock(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    if (g_r28_tm.try_lock_until(2)) // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        g_r28_tm.unlock(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // unique_lock / shared_lock member lock / try_lock / unlock calls.
    if (g_r28_ul.try_lock()) // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        g_r28_ul.unlock(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    if (g_r28_ul.try_lock_for(1)) // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        g_r28_ul.unlock(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    if (g_r28_ul.try_lock_until(2)) // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        g_r28_ul.unlock(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    if (g_r28_sl.try_lock()) // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        g_r28_sl.unlock(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    if (g_r28_sl.try_lock_for(1)) // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        g_r28_sl.unlock(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    if (g_r28_sl.try_lock_until(2)) // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        g_r28_sl.unlock(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // std::lock / std::try_lock free functions and adopt_lock scoped_lock.
    if (std::try_lock(g_sig_mtx, g_r28_m2) == -1) { // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        std::scoped_lock<std::mutex, std::mutex> adopted(std::adopt_lock, g_sig_mtx, g_r28_m2); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        (void)adopted;
    }

    // POSIX pthread_rwlock_* and other pthread sync functions.
    struct timespec ts{0, 0};
    (void)pthread_rwlock_init(&g_r28_rwlock, nullptr); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)pthread_rwlock_rdlock(&g_r28_rwlock); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)pthread_rwlock_tryrdlock(&g_r28_rwlock); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)pthread_rwlock_timedrdlock(&g_r28_rwlock, &ts); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)pthread_rwlock_wrlock(&g_r28_rwlock); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)pthread_rwlock_trywrlock(&g_r28_rwlock); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)pthread_rwlock_timedwrlock(&g_r28_rwlock, &ts); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)pthread_rwlock_unlock(&g_r28_rwlock); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)pthread_rwlock_destroy(&g_r28_rwlock); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)pthread_mutex_trylock(&g_r28_pmtx); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)pthread_cond_signal(&g_r28_cond); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)pthread_cond_broadcast(&g_r28_cond); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)pthread_spin_lock(&g_r28_spin); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)pthread_spin_trylock(&g_r28_spin); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)pthread_spin_unlock(&g_r28_spin); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)pthread_barrier_wait(&g_r28_barrier); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)pthread_once(&g_r28_once, r28_once_init); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

// --- Thread 2 positive (clean) tests ---

void test_r28_non_signal_shared_trylock_ok() {
    if (g_r28_sm.try_lock_shared()) {
        g_r28_sm.unlock_shared();
    }
    if (g_r28_stm.try_lock_shared_for(1)) {
        g_r28_stm.unlock_shared();
    }
    if (pthread_rwlock_tryrdlock(&g_r28_rwlock) == 0) {
        (void)pthread_rwlock_unlock(&g_r28_rwlock);
    }
}

SAFECPP_SIGNAL_HANDLER void test_r28_signal_safe_ok(int) {
    g_sig_flag = 1;
    if constexpr (false) {
        if (g_r28_sm.try_lock_shared()) {
            g_r28_sm.unlock_shared();
        }
    }
}

// ===========================================================================
// Round 29: Resolve constant callees before checking annotated thread
// boundaries and stack-escape pre-scan / lifetime analysis
// (Codex P2 PRRT_kwDOWaTJHM7KY_yr)
// ===========================================================================

namespace {

struct SAFECPP_NOT_SEND R29Handle {};

int r29_global_int = 0;
UnsafeCell r29_global_cell{};

SAFECPP_SPAWN_THREAD void r29_spawn_handle(R29Handle h);
void r29_spawn_handle(R29Handle h) { (void)h; }
SAFECPP_SPAWN_THREAD void r29_spawn_handle_b(R29Handle h) { (void)h; }
void r29_safe_handle(R29Handle h) { (void)h; }

SAFECPP_SPAWN_THREAD void r29_spawn_cell_ptr(UnsafeCell* p) { (void)p; }
SAFECPP_SPAWN_THREAD void r29_spawn_cell_ref(UnsafeCell& c) { (void)c; }

SAFECPP_SPAWN_THREAD void r29_spawn_int_ptr(int* p) { (void)p; }
SAFECPP_SPAWN_THREAD void r29_spawn_int_ptr_b(int* p) { (void)p; }
SAFECPP_SPAWN_THREAD void r29_spawn_int_ref(int& x) { (void)x; }
SAFECPP_SPAWN_THREAD void r29_spawn_rw(std::reference_wrapper<int> rw) { (void)rw; }

template <typename F>
SAFECPP_SPAWN_THREAD void r29_spawn_tpl(F f) {
    (void)f;
}

struct R29Spawner {
    SAFECPP_SPAWN_THREAD void spawn_handle(R29Handle h) { (void)h; }
    SAFECPP_SPAWN_THREAD void spawn_int_ptr(int* p) { (void)p; }
    SAFECPP_SPAWN_THREAD static void static_spawn(R29Handle h) { (void)h; }
    void safe_handle(R29Handle h) { (void)h; }

    static constexpr auto kSpawn = &r29_spawn_handle;
    static constexpr auto kPmfHandle = &R29Spawner::spawn_handle;
    static constexpr auto kPmfPtr = &R29Spawner::spawn_int_ptr;
};

struct R29Dispatcher {
    void (*fn)(R29Handle);
};

constexpr R29Dispatcher kR29Dispatcher{&r29_spawn_handle};
constexpr void (*kR29Table[])(R29Handle) = {&r29_spawn_handle, &r29_safe_handle};

constexpr auto r29_get_spawn() { return &r29_spawn_handle; }

template <auto Fn>
void r29_call_nttp_bad(R29Handle h) {
    Fn(h); // expected-warning {{non-Send type transferred across thread boundary}}
}

template <auto Fn>
void r29_call_nttp_ok(R29Handle h) {
    Fn(h);
}

void* r29_pthread_worker(void* p) { return p; }

}  // namespace

// --- Positive (must-diagnose) cases ---

void test_r29_indirect_spawn_send_sync_bad(bool cond) {
    // Exact Codex repro: constexpr function pointer to SAFECPP_SPAWN_THREAD.
    constexpr auto indirect_spawn = &r29_spawn_handle;
    indirect_spawn(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}

    // const function pointer, decay without '&', function reference, const ref to fn ptr.
    void (*const const_fp)(R29Handle) = &r29_spawn_handle;
    const_fp(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    void (*const decay_fp)(R29Handle) = r29_spawn_handle;
    decay_fp(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    void (&fn_ref)(R29Handle) = r29_spawn_handle;
    fn_ref(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    const auto& ref_to_fp = indirect_spawn;
    ref_to_fp(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}

    // Address-of, deref, unary-+, comma expressions.
    (&r29_spawn_handle)(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    (*indirect_spawn)(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    (+r29_spawn_handle)(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    ((void)0, &r29_spawn_handle)(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}

    // Static constexpr member, static member fn ptr, pointer-to-member-function.
    R29Spawner sp;
    R29Spawner* spp = &sp;
    R29Spawner::kSpawn(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    sp.kSpawn(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    constexpr auto static_fp = &R29Spawner::static_spawn;
    static_fp(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    (sp.*R29Spawner::kPmfHandle)(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    (spp->*R29Spawner::kPmfHandle)(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}

    // Constexpr struct field, constexpr array table, constexpr helper, NTTP.
    kR29Dispatcher.fn(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    kR29Table[0](R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    r29_get_spawn()(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    r29_call_nttp_bad<&r29_spawn_handle>(R29Handle{});

    // Multi-target ternary: single diagnostic even when both branches are SAFECPP_SPAWN_THREAD.
    (cond ? &r29_spawn_handle : &r29_spawn_handle_b)(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    (cond ? &r29_safe_handle : &r29_spawn_handle)(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    void (*const cond_fp)(R29Handle) = cond ? &r29_spawn_handle : &r29_safe_handle;
    cond_fp(R29Handle{}); // expected-warning {{non-Send type transferred across thread boundary}}

    // Non-Sync pointer and reference through constant function pointers.
    constexpr auto fp_cell_ptr = &r29_spawn_cell_ptr;
    fp_cell_ptr(&r29_global_cell); // expected-warning {{non-Sync type shared across thread boundary}}
    constexpr auto fp_cell_ref = &r29_spawn_cell_ref;
    fp_cell_ref(r29_global_cell); // expected-warning {{non-Sync type shared across thread boundary}}
}

void test_r29_indirect_spawn_lifetime_bad(bool cond) {
    int local = 0;

    // Direct &local and flow-sensitive reassigned pointer via constexpr fn ptr.
    constexpr auto fp_ptr = &r29_spawn_int_ptr;
    fp_ptr(&local); // expected-warning {{stack address or local reference passed across thread boundary}}
    int* p = &r29_global_int;
    p = &local;
    fp_ptr(p); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Pointer-to-member-function stack escape.
    R29Spawner sp;
    (sp.*R29Spawner::kPmfPtr)(&local); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Explicit lvalue-reference parameter via function reference & const fn ptr.
    void (&ref_spawn)(int&) = r29_spawn_int_ref;
    ref_spawn(local); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Flow-sensitive std::reference_wrapper via constexpr fn ptr.
    constexpr auto fp_rw = &r29_spawn_rw;
    auto rw = std::ref(r29_global_int);
    rw = std::ref(local);
    fp_rw(rw); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Dangling by-ref and pointer-capturing lambdas via template specialization fn ptr.
    auto lam_ref = [&local]() { (void)local; };
    constexpr auto fp_lam_ref = &r29_spawn_tpl<decltype(lam_ref)>;
    fp_lam_ref(lam_ref); // expected-warning {{stack address or local reference passed across thread boundary}}

    int* lp = &r29_global_int;
    lp = &local;
    auto lam_ptr = [lp]() { (void)lp; };
    constexpr auto fp_lam_ptr = &r29_spawn_tpl<decltype(lam_ptr)>;
    fp_lam_ptr(lam_ptr); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Multi-target ternary stack escape (deduplicated to one warning).
    (cond ? &r29_spawn_int_ptr : &r29_spawn_int_ptr_b)(&local); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Constant function pointer to pthread_create.
    constexpr auto pc = &pthread_create;
    pthread_t tid{};
    pc(&tid, nullptr, r29_pthread_worker, &local); // expected-warning {{stack address or local reference passed across thread boundary}}
}

// --- Negative (clean) cases ---

void test_r29_param_fp_ok(void (*const param_fp)(R29Handle) = &r29_spawn_handle) {
    param_fp(R29Handle{});
}

void test_r29_indirect_spawn_ok(int runtime_idx) {
    // Mutable / reassigned non-const function pointers must not trigger false positives.
    void (*mut_fp)(R29Handle) = &r29_spawn_handle;
    mut_fp = &r29_safe_handle;
    mut_fp(R29Handle{});

    auto mut_fp2 = &r29_spawn_handle;
    mut_fp2(R29Handle{});

    // Const reference / const pointer to mutable function pointer.
    void (*const& ref_mut)(R29Handle) = mut_fp;
    ref_mut(R29Handle{});
    void (**const pp_mut)(R29Handle) = &mut_fp;
    (*pp_mut)(R29Handle{});

    // Volatile const function pointer.
    void (*const volatile vfp)(R29Handle) = &r29_spawn_handle;
    vfp(R29Handle{});

    // Mutable pointer-to-member-function.
    R29Spawner sp;
    void (R29Spawner::*mut_pmf)(R29Handle) = &R29Spawner::spawn_handle;
    mut_pmf = &R29Spawner::safe_handle;
    (sp.*mut_pmf)(R29Handle{});

    // Compile-time constant false ternary, safe table entry, runtime table index, safe NTTP.
    (false ? &r29_spawn_handle : &r29_safe_handle)(R29Handle{});
    kR29Table[1](R29Handle{});
    kR29Table[runtime_idx](R29Handle{});
    r29_call_nttp_ok<&r29_safe_handle>(R29Handle{});

    // Flow-sensitive SAFE stack provenance via constant fn ptr (verifies CFG pre-scan & collection).
    int local = 0;
    constexpr auto fp_ptr = &r29_spawn_int_ptr;
    int* p = &local;
    p = &r29_global_int;
    fp_ptr(p);

    constexpr auto fp_rw = &r29_spawn_rw;
    auto rw = std::ref(local);
    rw = std::ref(r29_global_int);
    fp_rw(rw);

    constexpr auto fp_ref = &r29_spawn_int_ref;
    fp_ref(r29_global_int);

    int* p2 = &local;
    p2 = &r29_global_int;
    auto lam_ok = [p2]() { (void)p2; };
    constexpr auto fp_lam_ok = &r29_spawn_tpl<decltype(lam_ok)>;
    fp_lam_ok(lam_ok);

    constexpr auto pc = &pthread_create;
    pthread_t tid{};
    int* p3 = &local;
    p3 = &r29_global_int;
    pc(&tid, nullptr, r29_pthread_worker, p3);
}

// ===========================================================================
// Round 30 regressions:
//   (1) Stack provenance through std::array & view accessors (syntactic + CFG)
//   (2) Closure guard summaries for explicit `.operator()()` & `std::invoke`
// ===========================================================================

int r30_global_int = 0;
std::array<int, 2> r30_global_arr{};
std::array<char, 4> r30_global_chars{};

SAFECPP_SPAWN_THREAD void r30_spawn_ptr(int* p) { (void)p; }
SAFECPP_SPAWN_THREAD void r30_spawn_cptr(const int* p) { (void)p; }
SAFECPP_SPAWN_THREAD void r30_spawn_cchar(const char* p) { (void)p; }
SAFECPP_SPAWN_THREAD void r30_spawn_pptr(int** p) { (void)p; }
SAFECPP_SPAWN_THREAD void r30_spawn_ref(int& x) { (void)x; }
SAFECPP_SPAWN_THREAD void r30_spawn_cref(const int& x) { (void)x; }
SAFECPP_SPAWN_THREAD void r30_spawn_rw(std::reference_wrapper<int> rw) { (void)rw; }
SAFECPP_SPAWN_THREAD void r30_spawn_span(std::span<int> sp) { (void)sp; }
SAFECPP_SPAWN_THREAD void r30_spawn_sv(std::basic_string_view<char> sv) { (void)sv; }
template <typename F>
SAFECPP_SPAWN_THREAD void r30_spawn_tpl(F f) {
    (void)f;
}
void* r30_pthread_worker(void* p) { return p; }

// --- Issue 1: Positive (bad) cases ---

void test_r30_std_array_stack_bad() {
    std::array<int, 2> local{};
    r30_spawn_ptr(local.data()); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(local.begin()); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(local.end()); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_cptr(local.cbegin()); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_cptr(local.cend()); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Pointer arithmetic on std::array::data / begin / end.
    r30_spawn_ptr(local.data() + 0); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(local.data() + 1); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(local.begin() + 1); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(local.end() - 1); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Element-reference accessors (address, ref param, std::ref).
    r30_spawn_ptr(&local[0]); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(&local.operator[](0)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(&local.at(0)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(&local.front()); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(&local.back()); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(&std::get<0>(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ref(local[0]); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ref(local.at(0)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ref(local.front()); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ref(local.back()); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ref(std::get<0>(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_rw(std::ref(local[0])); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_rw(std::ref(local.front())); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_rw(std::ref(std::get<0>(local))); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Free std:: helpers on std::array and C-array.
    r30_spawn_ptr(std::data(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(std::begin(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(std::end(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_cptr(std::cbegin(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_cptr(std::cend(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
    int local_c_arr[2]{};
    r30_spawn_ptr(std::data(local_c_arr)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(std::begin(local_c_arr)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(std::end(local_c_arr)); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Temporary std::array.
    r30_spawn_cptr(std::array<int, 2>{}.data()); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Flow-sensitive CFG transfer through pointers, references, views, and lambdas.
    int* p = r30_global_arr.data();
    p = local.data();
    r30_spawn_ptr(p); // expected-warning {{stack address or local reference passed across thread boundary}}

    int* p2 = r30_global_arr.data();
    p2 = std::data(local);
    r30_spawn_ptr(p2); // expected-warning {{stack address or local reference passed across thread boundary}}

    std::array<int, 2>* ap = &r30_global_arr;
    ap = &local;
    r30_spawn_ptr(ap->data()); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(&ap->front()); // expected-warning {{stack address or local reference passed across thread boundary}}

    std::array<int, 2>& ar = local;
    r30_spawn_ptr(ar.data()); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(&ar.at(0)); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Sequenced subexpression evaluation in CFG before ap3 is overwritten.
    std::array<int, 2>* ap3 = &local;
    int* p_seq = nullptr;
    r30_spawn_ptr((p_seq = ap3->data(), ap3 = &r30_global_arr, p_seq)); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Lambda init-capture of local.data().
    auto lam = [dp = local.data()]() { (void)dp; };
    r30_spawn_tpl(lam); // expected-warning {{stack address or local reference passed across thread boundary}}

    // pthread_create with local.data().
    pthread_t tid{};
    pthread_create(&tid, nullptr, r30_pthread_worker, local.data()); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Views (span / string_view) built from local std::array.
    std::span<int> sp{local.data(), 2};
    r30_spawn_span(sp); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(sp.data()); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(std::data(sp)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(&sp[0]); // expected-warning {{stack address or local reference passed across thread boundary}}

    std::array<char, 4> local_chars{};
    std::basic_string_view<char> sv{local_chars.data(), 4};
    r30_spawn_sv(sv); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_cchar(sv.data()); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_cchar(&sv[0]); // expected-warning {{stack address or local reference passed across thread boundary}}

    // std::array<int*, 2>: data() is local stack storage, and element stores propagate taint.
    std::array<int*, 2> ptrs{&r30_global_int, &r30_global_int};
    r30_spawn_pptr(ptrs.data()); // expected-warning {{stack address or local reference passed across thread boundary}}
    int local_int = 0;
    ptrs[0] = &local_int;
    r30_spawn_ptr(ptrs[0]); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(ptrs.front()); // expected-warning {{stack address or local reference passed across thread boundary}}
    r30_spawn_ptr(std::get<0>(ptrs)); // expected-warning {{stack address or local reference passed across thread boundary}}
}

// --- Issue 1: Negative (clean) cases ---

void test_r30_std_array_stack_ok() {
    static std::array<int, 2> s_arr{};
    r30_spawn_ptr(s_arr.data());
    r30_spawn_ptr(s_arr.begin());
    r30_spawn_ptr(s_arr.end());
    r30_spawn_cptr(s_arr.cbegin());
    r30_spawn_cptr(s_arr.cend());
    r30_spawn_ptr(s_arr.data() + 1);
    r30_spawn_ptr(&s_arr[0]);
    r30_spawn_ptr(&s_arr.operator[](0));
    r30_spawn_ptr(&s_arr.at(0));
    r30_spawn_ptr(&s_arr.front());
    r30_spawn_ptr(&s_arr.back());
    r30_spawn_ptr(&std::get<0>(s_arr));
    r30_spawn_ref(s_arr[0]);
    r30_spawn_ref(s_arr.front());
    r30_spawn_rw(std::ref(s_arr.front()));
    r30_spawn_ptr(std::data(s_arr));
    r30_spawn_ptr(std::begin(s_arr));
    r30_spawn_ptr(std::end(s_arr));
    r30_spawn_cptr(std::cbegin(s_arr));
    r30_spawn_cptr(std::cend(s_arr));

    // Global & heap std::array and local pointer/reference to non-stack std::array.
    r30_spawn_ptr(r30_global_arr.data());
    auto* p_static = &s_arr;
    r30_spawn_ptr(p_static->data());
    r30_spawn_ptr(&p_static->front());
    auto& ref_static = s_arr;
    r30_spawn_ptr(ref_static.data());
    std::unique_ptr<std::array<int, 2>> heap_arr(new std::array<int, 2>());
    r30_spawn_ptr(heap_arr->data());
    r30_spawn_ptr(heap_arr->begin());
    r30_spawn_ptr(&heap_arr->front());

    // Flow-sensitive overwrite from local to non-stack.
    std::array<int, 2> local{};
    int* p = local.data();
    p = r30_global_arr.data();
    r30_spawn_ptr(p);

    std::array<int, 2>* ap = &local;
    ap = &r30_global_arr;
    r30_spawn_ptr(ap->data());

    // Views pointing to non-stack storage.
    std::span<int> sp{local.data(), 2};
    sp = std::span<int>{r30_global_arr.data(), 2};
    r30_spawn_span(sp);
    r30_spawn_ptr(sp.data());
    r30_spawn_ptr(std::data(sp));
    r30_spawn_ptr(&sp[0]);

    std::basic_string_view<char> sv{r30_global_chars.data(), 4};
    r30_spawn_sv(sv);
    r30_spawn_cchar(sv.data());
    r30_spawn_cchar(&sv[0]);

    // Local std::array<int*, 2> holding non-stack pointers: element value is non-stack.
    std::array<int*, 2> clean_ptrs{&r30_global_int, &r30_global_int};
    r30_spawn_ptr(clean_ptrs[0]);
    r30_spawn_ptr(clean_ptrs.front());
    r30_spawn_ptr(std::get<0>(clean_ptrs));

    static int g_c_arr[2]{};
    r30_spawn_ptr(std::data(g_c_arr));
    r30_spawn_ptr(std::begin(g_c_arr));
}

// --- Issue 2: Closure guard summaries on explicit `.operator()()` & `std::invoke` ---

void test_r30_closure_explicit_op_call_ok() {
    std::mutex m1;
    auto task1 = [g = std::unique_lock<std::mutex>(m1)]() mutable { g.unlock(); };
    task1.operator()();
    m1.lock();
    m1.unlock();

    std::mutex m2;
    auto task2 = [g = std::unique_lock<std::mutex>(m2)]() mutable { g.unlock(); };
    (&task2)->operator()();
    m2.lock();
    m2.unlock();

    std::mutex m3;
    auto task3 = [g = std::unique_lock<std::mutex>(m3)]() mutable { g.unlock(); };
    auto* p3 = &task3;
    p3->operator()();
    m3.lock();
    m3.unlock();

    std::mutex m4;
    auto task4 = [g = std::unique_lock<std::mutex>(m4)]() mutable { g.unlock(); };
    auto& ref4 = task4;
    ref4.operator()();
    m4.lock();
    m4.unlock();

    std::mutex m5;
    auto task5 = [g = std::unique_lock<std::mutex>(m5)]() mutable { g.unlock(); };
    std::addressof(task5)->operator()();
    m5.lock();
    m5.unlock();

    std::mutex m6;
    auto task6 = [g = std::unique_lock<std::mutex>(m6)](auto x) mutable {
        (void)x;
        g.unlock();
    };
    task6.operator()(1);
    m6.lock();
    m6.unlock();

    std::mutex m7;
    auto task7 = [g = std::unique_lock<std::mutex>(m7)]() mutable { (void)g.release(); };
    task7.operator()();
    m7.unlock();

    std::mutex m8;
    auto task8 = [g = std::unique_lock<std::mutex>(m8)]() mutable { g.unlock(); };
    std::invoke(task8);
    m8.lock();
    m8.unlock();

    std::mutex m9;
    auto task9 = [g = std::unique_lock<std::mutex>(m9)]() mutable { g.unlock(); };
    std::invoke(std::ref(task9));
    m9.lock();
    m9.unlock();

    std::mutex m10;
    auto task10 = [g = std::unique_lock<std::mutex>(m10)]() mutable { g.unlock(); };
    std::invoke(&decltype(task10)::operator(), task10);
    m10.lock();
    m10.unlock();

    std::mutex m11;
    auto task11 = [g = std::unique_lock<std::mutex>(m11)]() mutable { g.unlock(); };
    std::invoke_r<void>(task11);
    m11.lock();
    m11.unlock();

    std::mutex m12;
    auto task12 = [g = std::unique_lock<std::mutex>(m12)]() mutable { g.unlock(); };
    std::move(task12).operator()();
    m12.lock();
    m12.unlock();
}

void test_r30_closure_explicit_double_lock_bad(bool cond) {
    std::mutex m1;
    auto task1 = [g = std::unique_lock<std::mutex>(m1)](bool c) mutable {
        if (c) g.unlock();
    };
    task1.operator()(cond);
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();

    std::mutex m2;
    auto task2 = [g = std::unique_lock<std::mutex>(m2)]() mutable {
        g.unlock();
        g.lock();
    };
    (&task2)->operator()();
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();

    std::mutex m3;
    auto task3 = [g = std::unique_lock<std::mutex>(m3)](bool c) mutable {
        if (c) g.unlock();
    };
    std::invoke(task3, cond);
    m3.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m3.unlock();
}

void test_r30_closure_explicit_release_leak_bad() {
    std::mutex m;
    auto task = [g = std::unique_lock<std::mutex>(m)]() mutable { (void)g.release(); };
    task.operator()();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r30_closure_arrow_release_leak_bad() {
    std::mutex m;
    auto task = [g = std::unique_lock<std::mutex>(m)]() mutable { (void)g.release(); };
    (&task)->operator()();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r30_closure_ref_release_leak_bad() {
    std::mutex m;
    auto task = [g = std::unique_lock<std::mutex>(m)]() mutable { (void)g.release(); };
    auto& ref = task;
    ref.operator()();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r30_closure_cond_release_leak_bad(bool cond) {
    std::mutex m;
    auto task = [g = std::unique_lock<std::mutex>(m)](bool c) mutable {
        if (c) (void)g.release();
    };
    task.operator()(cond);
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r30_closure_invoke_release_leak_bad() {
    std::mutex m;
    auto task = [g = std::unique_lock<std::mutex>(m)]() mutable { (void)g.release(); };
    std::invoke(task);
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r30_closure_invoke_move_release_leak_bad() {
    std::mutex m;
    auto task = [g = std::unique_lock<std::mutex>(m)]() mutable { (void)g.release(); };
    std::invoke(std::move(task));
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r30_closure_temp_explicit_release_leak_bad() {
    std::mutex m;
    [g = std::unique_lock<std::mutex>(m)]() mutable { (void)g.release(); }.operator()();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r30_closure_move_explicit_release_leak_bad() {
    std::mutex m;
    auto task = [g = std::unique_lock<std::mutex>(m)]() mutable { (void)g.release(); };
    std::move(task).operator()();
} // expected-warning {{mutex locked without matching unlock on exit path}}

// ===========================================================================
// Round 31 regressions:
//   Retain guard ownership in local array initializers (C arrays, nested
//   arrays, arrays in structs, arrays of structs, std::array, C++20 paren
//   init, default member initializers, lifetime-extended array refs, temp
//   arrays, and element-level operations).
// ===========================================================================

namespace {

std::mutex r31_global_m;

struct R31LockHolder {
    std::lock_guard<std::mutex> g;
};

struct R31UniqueHolder {
    std::unique_lock<std::mutex> g;
};

struct R31ArrInStruct {
    std::lock_guard<std::mutex> g[2];
};

struct R31UniqueArrInStruct {
    std::unique_lock<std::mutex> g[2];
};

struct R31DefaultHolder {
    int x = 0;
    std::lock_guard<std::mutex> g{r31_global_m};
};

} // namespace

// --- Round 31 positive (diagnostic expected) cases ---

// Exact Codex repro: single-element local C array of std::lock_guard.
void test_r31_array_lock_guard_single_double_bad(std::mutex& m) {
    std::lock_guard<std::mutex> guards[] = {std::lock_guard<std::mutex>(m)};
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r31_array_lock_guard_multi_double_bad(std::mutex& m1, std::mutex& m2) {
    std::lock_guard<std::mutex> guards[2] = {
        std::lock_guard<std::mutex>(m1),
        std::lock_guard<std::mutex>(m2),
    };
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

void test_r31_array_lock_guard_duplicate_elem_bad(std::mutex& m) {
    std::lock_guard<std::mutex> guards[2] = {
        std::lock_guard<std::mutex>(m),
        std::lock_guard<std::mutex>(m), // expected-warning {{double lock of non-recursive mutex on same path}}
    };
    (void)guards;
}

void test_r31_array_unique_lock_modes_double_bad(std::mutex& m1,
                                                 std::mutex& m2,
                                                 std::mutex& m3,
                                                 std::mutex& m4) {
    m4.lock();
    std::unique_lock<std::mutex> guards[4] = {
        std::unique_lock<std::mutex>(m1),
        {m2, std::defer_lock},
        {m3, std::try_to_lock},
        {m4, std::adopt_lock},
    };
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();
    guards[1].lock();
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
    m3.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m3.unlock();
    m4.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m4.unlock();
}

void test_r31_array_scoped_and_shared_lock_double_bad(std::mutex& m1,
                                                      std::mutex& m2,
                                                      std::shared_mutex& sm) {
    std::scoped_lock<std::mutex, std::mutex> sl[1] = {
        std::scoped_lock<std::mutex, std::mutex>(m1, m2),
    };
    (void)sl;
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();

    std::shared_lock<std::shared_mutex> sh[2] = {
        std::shared_lock<std::shared_mutex>(sm),
        {sm, std::defer_lock},
    };
    (void)sh;
    sm.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    sm.unlock();
}

void test_r31_array_multidim_double_bad(std::mutex& m1, std::mutex& m2) {
    std::lock_guard<std::mutex> guards[2][1] = {
        {std::lock_guard<std::mutex>(m1)},
        {std::lock_guard<std::mutex>(m2)},
    };
    (void)guards;
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

void test_r31_array_multidim_dup_bad(std::mutex& m) {
    std::lock_guard<std::mutex> guards[2][1] = {
        {std::lock_guard<std::mutex>(m)},
        {std::lock_guard<std::mutex>(m)}, // expected-warning {{double lock of non-recursive mutex on same path}}
    };
    (void)guards;
}

void test_r31_array_of_structs_and_struct_of_array_double_bad(std::mutex& m1,
                                                              std::mutex& m2,
                                                              std::mutex& m3,
                                                              std::mutex& m4) {
    R31LockHolder hs[2] = {
        {std::lock_guard<std::mutex>(m1)},
        {std::lock_guard<std::mutex>(m2)},
    };
    (void)hs;
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();

    R31ArrInStruct s = {{
        std::lock_guard<std::mutex>(m3),
        std::lock_guard<std::mutex>(m4),
    }};
    (void)s;
    m3.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m3.unlock();
    m4.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m4.unlock();
}

void test_r31_std_array_guards_double_bad(std::mutex& m1, std::mutex& m2) {
    std::array<std::unique_lock<std::mutex>, 2> sa = {
        std::unique_lock<std::mutex>(m1),
        std::unique_lock<std::mutex>(m2),
    };
    sa[0].unlock();
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

void test_r31_array_elem_release_leak_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> guards[2] = {
        std::unique_lock<std::mutex>(m1),
        std::unique_lock<std::mutex>(m2),
    };
    (void)guards[0].release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r31_std_array_front_release_leak_bad(std::mutex& m1, std::mutex& m2) {
    std::array<std::unique_lock<std::mutex>, 2> sa = {
        std::unique_lock<std::mutex>(m1),
        std::unique_lock<std::mutex>(m2),
    };
    (void)sa.front().release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r31_struct_array_release_leak_bad(std::mutex& m1, std::mutex& m2) {
    R31UniqueArrInStruct s = {{
        std::unique_lock<std::mutex>(m1),
        std::unique_lock<std::mutex>(m2),
    }};
    (void)s.g[1].release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r31_array_elem_assign_and_dynamic_double_bad(std::mutex& m1,
                                                       std::mutex& m2,
                                                       int idx) {
    std::unique_lock<std::mutex> guards[2];
    guards[0] = std::unique_lock<std::mutex>(m1);
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();

    std::unique_lock<std::mutex> dyn[2];
    dyn[idx] = std::unique_lock<std::mutex>(m2);
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

void test_r31_array_move_in_out_cond_ref_temp_bad(std::mutex& m1,
                                                  std::mutex& m2,
                                                  std::mutex& m3,
                                                  std::mutex& m4,
                                                  std::mutex& m5,
                                                  bool cond) {
    std::unique_lock<std::mutex> lk(m1);
    std::unique_lock<std::mutex> moved_in[1] = {std::move(lk)};
    (void)moved_in;
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();

    std::unique_lock<std::mutex> cond_arr[1] = {
        cond ? std::unique_lock<std::mutex>(m2) : std::unique_lock<std::mutex>(m3),
    };
    (void)cond_arr;
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();

    const std::lock_guard<std::mutex> (&ref_arr)[1] = {std::lock_guard<std::mutex>(m4)};
    (void)ref_arr;
    m4.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m4.unlock();

    using GuardArr1 = std::lock_guard<std::mutex>[1];
    ((void)GuardArr1{std::lock_guard<std::mutex>(m5)},
     m5.lock(), // expected-warning {{double lock of non-recursive mutex on same path}}
     m5.unlock());
}

void test_r31_array_paren_init_and_swap_and_binding_bad(std::mutex& m1,
                                                        std::mutex& m2,
                                                        std::mutex& m3,
                                                        std::mutex& m4) {
    std::unique_lock<std::mutex> pguards[2](
        std::unique_lock<std::mutex>(m1),
        std::unique_lock<std::mutex>(m2, std::defer_lock));
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();

    std::unique_lock<std::mutex> sw[2] = {
        std::unique_lock<std::mutex>(m3),
        std::unique_lock<std::mutex>(m4),
    };
    sw[0].swap(sw[1]);
    sw[0].unlock(); // unlocks m4, leaving m3 locked
    m3.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m3.unlock();
}

void test_r31_array_structured_binding_double_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> guards[2] = {
        std::unique_lock<std::mutex>(m1),
        std::unique_lock<std::mutex>(m2),
    };
    auto [g0, g1] = std::move(guards);
    g0.unlock();
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

void test_r31_array_default_member_init_dup_bad() {
    R31DefaultHolder dh[2] = {{1}, {2}}; // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)dh;
}

void test_r31_array_default_member_init_partial_bad() {
    R31DefaultHolder dh[2] = {{1}}; // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)dh;
}

void test_r31_array_default_member_init_zero_bad() {
    R31DefaultHolder dh[2] = {}; // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)dh;
}

// --- Round 31 negative (clean) cases ---

void test_r31_array_scope_exit_clean_ok(std::mutex& m1,
                                        std::mutex& m2,
                                        std::shared_mutex& sm,
                                        bool cond,
                                        int idx) {
    {
        std::lock_guard<std::mutex> g1[] = {std::lock_guard<std::mutex>(m1)};
        (void)g1;
    }
    m1.lock();
    m1.unlock();

    {
        std::lock_guard<std::mutex> g2[2] = {
            std::lock_guard<std::mutex>(m1),
            std::lock_guard<std::mutex>(m2),
        };
        (void)g2;
    }
    m1.lock();
    m1.unlock();
    m2.lock();
    m2.unlock();

    {
        std::unique_lock<std::mutex> u[2] = {
            std::unique_lock<std::mutex>(m1),
            {m2, std::defer_lock},
        };
        (void)u;
        m2.lock();
        m2.unlock();
    }
    m1.lock();
    m1.unlock();

    {
        std::unique_lock<std::mutex> partial[2] = {std::unique_lock<std::mutex>(m1)};
        (void)partial;
    }
    m1.lock();
    m1.unlock();

    {
        std::scoped_lock<std::mutex, std::mutex> sl[1] = {
            std::scoped_lock<std::mutex, std::mutex>(m1, m2),
        };
        (void)sl;
    }
    m1.lock();
    m1.unlock();
    m2.lock();
    m2.unlock();

    {
        std::shared_lock<std::shared_mutex> sh[2] = {
            std::shared_lock<std::shared_mutex>(sm),
            {sm, std::defer_lock},
        };
        (void)sh;
    }
    sm.lock();
    sm.unlock();

    {
        std::lock_guard<std::mutex> g2d[2][1] = {
            {std::lock_guard<std::mutex>(m1)},
            {std::lock_guard<std::mutex>(m2)},
        };
        (void)g2d;
    }
    m1.lock();
    m1.unlock();
    m2.lock();
    m2.unlock();

    {
        R31LockHolder hs[2] = {
            {std::lock_guard<std::mutex>(m1)},
            {std::lock_guard<std::mutex>(m2)},
        };
        (void)hs;
    }
    m1.lock();
    m1.unlock();
    m2.lock();
    m2.unlock();

    {
        R31ArrInStruct s = {{
            std::lock_guard<std::mutex>(m1),
            std::lock_guard<std::mutex>(m2),
        }};
        (void)s;
    }
    m1.lock();
    m1.unlock();
    m2.lock();
    m2.unlock();

    {
        std::array<std::unique_lock<std::mutex>, 2> sa = {
            std::unique_lock<std::mutex>(m1),
            std::unique_lock<std::mutex>(m2),
        };
        (void)sa;
    }
    m1.lock();
    m1.unlock();
    m2.lock();
    m2.unlock();

    {
        const std::lock_guard<std::mutex> (&ref_arr)[1] = {std::lock_guard<std::mutex>(m1)};
        (void)ref_arr;
    }
    m1.lock();
    m1.unlock();

    using GuardArr1 = std::lock_guard<std::mutex>[1];
    (void)GuardArr1{std::lock_guard<std::mutex>(m1)};
    m1.lock();
    m1.unlock();

    {
        std::unique_lock<std::mutex> cond_arr[1] = {
            cond ? std::unique_lock<std::mutex>(m1) : std::unique_lock<std::mutex>(m2),
        };
        (void)cond_arr;
    }
    m1.lock();
    m1.unlock();
    m2.lock();
    m2.unlock();

    {
        std::unique_lock<std::mutex> pguards[2](
            std::unique_lock<std::mutex>(m1),
            std::unique_lock<std::mutex>(m2, std::defer_lock));
        (void)pguards;
    }
    m1.lock();
    m1.unlock();

    {
        std::unique_lock<std::mutex> dyn[2];
        dyn[idx] = std::unique_lock<std::mutex>(m1);
    }
    m1.lock();
    m1.unlock();

    {
        R31DefaultHolder single[1] = {};
        (void)single;
    }
    r31_global_m.lock();
    r31_global_m.unlock();
}

void test_r31_array_elem_ops_clean_ok(std::mutex& m1, std::mutex& m2) {
    // Element unlock, release, lock, try_lock, mutex(), swap, aliases, bindings.
    {
        std::unique_lock<std::mutex> guards[2] = {
            std::unique_lock<std::mutex>(m1),
            {m2, std::defer_lock},
        };
        guards[0].unlock();
        m1.lock();
        m1.unlock();
        guards[1].lock();
        guards[1].unlock();
        m2.lock();
        m2.unlock();
    }

    {
        std::unique_lock<std::mutex> guards[2] = {
            std::unique_lock<std::mutex>(m1),
            std::unique_lock<std::mutex>(m2),
        };
        auto* pm = guards[0].release();
        pm->unlock();
        auto& g1 = guards[1];
        g1.unlock();
        m2.lock();
        m2.unlock();
    }

    {
        std::unique_lock<std::mutex> guards[2] = {
            std::unique_lock<std::mutex>(m1),
            std::unique_lock<std::mutex>(m2),
        };
        auto* p = guards;
        p[1].unlock();
        m2.lock();
        m2.unlock();
        guards->unlock();
        m1.lock();
        m1.unlock();
    }

    {
        std::unique_lock<std::mutex> guards[2] = {
            std::unique_lock<std::mutex>(m1),
            std::unique_lock<std::mutex>(m2),
        };
        guards[0].swap(guards[1]);
        guards[0].unlock(); // unlocked m2
        m2.lock();
        m2.unlock();
    }

    {
        std::unique_lock<std::mutex> guards[2] = {
            {m1, std::defer_lock},
            {m2, std::defer_lock},
        };
        std::lock(guards[0], guards[1]);
    }
    m1.lock();
    m1.unlock();
    m2.lock();
    m2.unlock();

    {
        std::unique_lock<std::mutex> guards[1] = {{m1, std::defer_lock}};
        if (guards[0].try_lock()) {
            guards[0].unlock();
        }
        m1.lock();
        m1.unlock();
    }

    {
        std::unique_lock<std::mutex> guards[2] = {
            std::unique_lock<std::mutex>(m1),
            std::unique_lock<std::mutex>(m2),
        };
        auto& [g0, g1] = guards;
        g0.unlock();
        m1.lock();
        m1.unlock();
        (void)g1;
    }

    {
        std::unique_lock<std::mutex> guards[2] = {
            std::unique_lock<std::mutex>(m1),
            std::unique_lock<std::mutex>(m2),
        };
        auto [g0, g1] = std::move(guards);
        g0.unlock();
        m1.lock();
        m1.unlock();
        (void)g1;
    }

    {
        R31UniqueHolder hs[2] = {
            {std::unique_lock<std::mutex>(m1)},
            {std::unique_lock<std::mutex>(m2)},
        };
        hs[0].g.unlock();
        m1.lock();
        m1.unlock();
        R31UniqueHolder moved = std::move(hs[1]);
        moved.g.unlock();
        m2.lock();
        m2.unlock();
    }

    {
        R31UniqueArrInStruct s = {{
            std::unique_lock<std::mutex>(m1),
            std::unique_lock<std::mutex>(m2),
        }};
        s.g[0].unlock();
        m1.lock();
        m1.unlock();
    }

    {
        std::array<std::unique_lock<std::mutex>, 2> sa = {
            std::unique_lock<std::mutex>(m1),
            std::unique_lock<std::mutex>(m2),
        };
        sa[0].unlock();
        m1.lock();
        m1.unlock();
        sa.back().unlock();
        m2.lock();
        m2.unlock();
    }

    {
        std::array<std::unique_lock<std::mutex>, 2> sa = {
            std::unique_lock<std::mutex>(m1),
            std::unique_lock<std::mutex>(m2),
        };
        std::get<0>(sa).unlock();
        m1.lock();
        m1.unlock();
        sa.at(1).unlock();
        m2.lock();
        m2.unlock();
    }

    {
        std::recursive_mutex rm;
        std::lock_guard<std::recursive_mutex> rg[2] = {
            std::lock_guard<std::recursive_mutex>(rm),
            std::lock_guard<std::recursive_mutex>(rm),
        };
        (void)rg;
        rm.lock();
        rm.unlock();
    }
}

// ===========================================================================
// Round 32: Resolve member/array guards in std::try_lock transfer & edge
// refinement (Codex P2 PRRT_kwDOWaTJHM7Ka7zR)
// ===========================================================================

struct R32Pair {
    std::unique_lock<std::mutex> x;
    std::unique_lock<std::mutex> y;
};

struct R32SharedPair {
    std::shared_lock<std::shared_mutex> x;
    std::unique_lock<std::mutex> y;
};

struct R32Nested {
    R32Pair inner;
    std::unique_lock<std::mutex> arr[2];
};

struct R32WrapperPair {
    std::unique_lock<std::unique_lock<std::mutex>> x;
    std::unique_lock<std::mutex> y;
};

// --- Positive (diagnostic expected) cases ---

void test_r32_try_lock_member_both_release_leak_bad(std::mutex& a, std::mutex& b) {
    R32Pair p{
        std::unique_lock<std::mutex>(a, std::defer_lock),
        std::unique_lock<std::mutex>(b, std::defer_lock),
    };
    if (std::try_lock(p.x, p.y) == -1) {
        (void)p.x.release();
        (void)p.y.release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r32_try_lock_member_single_release_leak_bad(std::mutex& a, std::mutex& b) {
    R32Pair p{
        std::unique_lock<std::mutex>(a, std::defer_lock),
        std::unique_lock<std::mutex>(b, std::defer_lock),
    };
    if (std::try_lock(p.x, p.y) == -1) {
        (void)p.x.release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r32_try_lock_member_success_double_lock_bad(std::mutex& a, std::mutex& b) {
    R32Pair p{
        std::unique_lock<std::mutex>(a, std::defer_lock),
        std::unique_lock<std::mutex>(b, std::defer_lock),
    };
    if (std::try_lock(p.x, p.y) == -1) {
        a.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        a.unlock();
    }
}

void test_r32_try_lock_member_saved_lt_zero_leak_bad(std::mutex& a, std::mutex& b) {
    R32Pair p{
        std::unique_lock<std::mutex>(a, std::defer_lock),
        std::unique_lock<std::mutex>(b, std::defer_lock),
    };
    int r = std::try_lock(p.x, p.y);
    if (r < 0) {
        (void)p.y.release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r32_try_lock_member_ne_fallthrough_leak_bad(std::mutex& a, std::mutex& b) {
    R32Pair p{
        std::unique_lock<std::mutex>(a, std::defer_lock),
        std::unique_lock<std::mutex>(b, std::defer_lock),
    };
    if (std::try_lock(p.x, p.y) != -1) {
        return;
    }
    (void)p.x.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r32_try_lock_c_array_leak_bad(std::mutex& a, std::mutex& b) {
    std::unique_lock<std::mutex> guards[2] = {
        {a, std::defer_lock},
        {b, std::defer_lock},
    };
    if (std::try_lock(guards[0], guards[1]) == -1) {
        (void)guards[0].release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r32_try_lock_std_array_leak_and_double_bad(std::mutex& a, std::mutex& b) {
    {
        std::array<std::unique_lock<std::mutex>, 2> sa = {
            std::unique_lock<std::mutex>(a, std::defer_lock),
            std::unique_lock<std::mutex>(b, std::defer_lock),
        };
        if (std::try_lock(sa[0], sa.at(1)) == -1) {
            a.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
            a.unlock();
        }
    }
    {
        std::array<std::unique_lock<std::mutex>, 2> sa = {
            std::unique_lock<std::mutex>(a, std::defer_lock),
            std::unique_lock<std::mutex>(b, std::defer_lock),
        };
        if (std::try_lock(std::get<0>(sa), sa.back()) == -1) {
            (void)sa.at(1).release();
        }
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r32_try_lock_nested_leak_bad(std::mutex& a, std::mutex& b, std::mutex& c, std::mutex& d) {
    R32Nested n{
        {{a, std::defer_lock}, {b, std::defer_lock}},
        {{c, std::defer_lock}, {d, std::defer_lock}},
    };
    if (std::try_lock(n.inner.x, n.arr[1]) == -1) {
        (void)n.arr[1].release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r32_try_lock_shared_member_leak_bad(std::shared_mutex& sm, std::mutex& m) {
    R32SharedPair sp{
        std::shared_lock<std::shared_mutex>(sm, std::defer_lock),
        std::unique_lock<std::mutex>(m, std::defer_lock),
    };
    if (std::try_lock(sp.x, sp.y) == -1) {
        (void)sp.x.release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r32_try_lock_shared_member_wrong_unlock_bad(std::shared_mutex& sm, std::mutex& m) {
    R32SharedPair sp{
        std::shared_lock<std::shared_mutex>(sm, std::defer_lock),
        std::unique_lock<std::mutex>(m, std::defer_lock),
    };
    if (std::try_lock(sp.x, sp.y) == -1) {
        (void)sp.x.release();
        sm.unlock();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r32_try_lock_shared_member_double_lock_bad(std::shared_mutex& sm, std::mutex& m) {
    R32SharedPair sp{
        std::shared_lock<std::shared_mutex>(sm, std::defer_lock),
        std::unique_lock<std::mutex>(m, std::defer_lock),
    };
    if (std::try_lock(sp.x, sp.y) == -1) {
        sm.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        sm.unlock();
    }
}

void test_r32_try_lock_mixed_raw_member_local_leak_bad(std::mutex& m1,
                                                       std::mutex& m2,
                                                       std::mutex& m3) {
    R32Pair p{
        std::unique_lock<std::mutex>(m2, std::defer_lock),
        std::unique_lock<std::mutex>(),
    };
    std::unique_lock<std::mutex> local_g(m3, std::defer_lock);
    if (std::try_lock(m1, p.x, local_g) == -1) {
        m1.unlock();
        (void)p.x.release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r32_try_lock_wrapped_member_both_release_leak_bad(std::mutex& a, std::mutex& b) {
    std::unique_lock<std::mutex> inner(a, std::defer_lock);
    R32WrapperPair pw{
        std::unique_lock<std::unique_lock<std::mutex>>(inner, std::defer_lock),
        std::unique_lock<std::mutex>(b, std::defer_lock),
    };
    if (std::try_lock(pw.x, pw.y) == -1) {
        (void)pw.x.release();
        (void)inner.release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r32_try_lock_outer_wrapping_member_both_release_leak_bad(std::mutex& a, std::mutex& b) {
    R32Pair p{
        std::unique_lock<std::mutex>(a, std::defer_lock),
        std::unique_lock<std::mutex>(b, std::defer_lock),
    };
    std::unique_lock<std::unique_lock<std::mutex>> outer(p.x, std::defer_lock);
    if (std::try_lock(outer, p.y) == -1) {
        (void)outer.release();
        (void)p.x.release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r32_try_lock_member_already_owns_double_bad(std::mutex& a, std::mutex& b) {
    R32Pair p{
        std::unique_lock<std::mutex>(a),
        std::unique_lock<std::mutex>(b, std::defer_lock),
    };
    if (std::try_lock(p.x, p.y) == -1) { // expected-warning {{double lock of non-recursive mutex on same path}}
        do_work();
    }
}

void test_r32_try_lock_array_already_owns_double_bad(std::mutex& a, std::mutex& b) {
    std::unique_lock<std::mutex> guards[2] = {
        std::unique_lock<std::mutex>(a),
        {b, std::defer_lock},
    };
    (void)std::try_lock(guards[0], guards[1]); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void test_r32_try_lock_duplicate_mutex_double_bad(std::mutex& a) {
    R32Pair p{
        std::unique_lock<std::mutex>(a, std::defer_lock),
        std::unique_lock<std::mutex>(),
    };
    if (std::try_lock(p.x, a) == -1) { // expected-warning {{double lock of non-recursive mutex on same path}}
        a.unlock();
    }
}

void test_r32_try_lock_saved_move_leak_bad(std::mutex& a, std::mutex& b) {
    R32Pair p{
        std::unique_lock<std::mutex>(a, std::defer_lock),
        std::unique_lock<std::mutex>(b, std::defer_lock),
    };
    int r = std::try_lock(p.x, p.y);
    std::unique_lock<std::mutex> moved = std::move(p.x);
    if (r == -1) {
        (void)moved.release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r32_try_lock_saved_swap_leak_bad(std::mutex& a, std::mutex& b) {
    R32Pair p{
        std::unique_lock<std::mutex>(a, std::defer_lock),
        std::unique_lock<std::mutex>(b, std::defer_lock),
    };
    int r = std::try_lock(p.x, p.y);
    std::swap(p.x, p.y);
    if (r == -1) {
        (void)p.y.release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

// --- Negative (clean, zero warnings) cases ---

void test_r32_try_lock_member_clean_ok(std::mutex& a,
                                       std::mutex& b,
                                       std::mutex& c,
                                       std::mutex& d,
                                       std::shared_mutex& sm) {
    {
        R32Pair p{
            std::unique_lock<std::mutex>(a, std::defer_lock),
            std::unique_lock<std::mutex>(b, std::defer_lock),
        };
        if (std::try_lock(p.x, p.y) == -1) {
            do_work();
        } else {
            a.lock();
            a.unlock();
            b.lock();
            b.unlock();
        }
    }

    {
        R32Pair p{
            std::unique_lock<std::mutex>(a, std::defer_lock),
            std::unique_lock<std::mutex>(b, std::defer_lock),
        };
        if (std::try_lock(p.x, p.y) == -1) {
            p.x.release()->unlock();
            p.y.release()->unlock();
        }
    }

    {
        R32Pair p{
            std::unique_lock<std::mutex>(a, std::defer_lock),
            std::unique_lock<std::mutex>(b, std::defer_lock),
        };
        int r = std::try_lock(p.x, p.y);
        if (r >= 0) {
            a.lock();
            a.unlock();
            b.lock();
            b.unlock();
        } else {
            p.x.unlock();
            p.y.unlock();
        }
    }

    {
        R32Pair p{
            std::unique_lock<std::mutex>(a, std::defer_lock),
            std::unique_lock<std::mutex>(b, std::defer_lock),
        };
        while (std::try_lock(p.x, p.y) != -1) {
            do_work();
        }
    }

    {
        R32Pair p{
            std::unique_lock<std::mutex>(a, std::defer_lock),
            std::unique_lock<std::mutex>(b, std::defer_lock),
        };
        (void)std::try_lock(p.x, p.y);
        if (!p.x) {
            a.lock();
            a.unlock();
        }
    }

    {
        std::unique_lock<std::mutex> guards[2] = {
            {a, std::defer_lock},
            {b, std::defer_lock},
        };
        if (std::try_lock(guards[0], guards[1]) == -1) {
            do_work();
        } else {
            a.lock();
            a.unlock();
            b.lock();
            b.unlock();
        }
    }

    {
        std::array<std::unique_lock<std::mutex>, 2> sa = {
            std::unique_lock<std::mutex>(a, std::defer_lock),
            std::unique_lock<std::mutex>(b, std::defer_lock),
        };
        if (std::try_lock(sa[0], sa.at(1)) == -1) {
            do_work();
        } else {
            a.lock();
            a.unlock();
            b.lock();
            b.unlock();
        }
    }

    {
        R32Nested n{
            {{a, std::defer_lock}, {b, std::defer_lock}},
            {{c, std::defer_lock}, {d, std::defer_lock}},
        };
        if (std::try_lock(n.inner.x, n.arr[1]) == -1) {
            do_work();
        } else {
            a.lock();
            a.unlock();
            d.lock();
            d.unlock();
        }
    }

    {
        R32SharedPair sp{
            std::shared_lock<std::shared_mutex>(sm, std::defer_lock),
            std::unique_lock<std::mutex>(a, std::defer_lock),
        };
        if (std::try_lock(sp.x, sp.y) == -1) {
            sp.x.release()->unlock_shared();
        } else {
            sm.lock();
            sm.unlock();
            a.lock();
            a.unlock();
        }
    }

    {
        R32Pair p{
            std::unique_lock<std::mutex>(b, std::defer_lock),
            std::unique_lock<std::mutex>(),
        };
        std::unique_lock<std::mutex> local_g(c, std::defer_lock);
        if (std::try_lock(a, p.x, local_g) == -1) {
            a.unlock();
        } else {
            a.lock();
            a.unlock();
            b.lock();
            b.unlock();
            c.lock();
            c.unlock();
        }
    }

    {
        std::unique_lock<std::mutex> inner(a, std::defer_lock);
        R32WrapperPair pw{
            std::unique_lock<std::unique_lock<std::mutex>>(inner, std::defer_lock),
            std::unique_lock<std::mutex>(b, std::defer_lock),
        };
        if (std::try_lock(pw.x, pw.y) == -1) {
            (void)pw.x.release();
        } else {
            (void)inner.try_lock();
        }
    }

    {
        R32Pair p{
            std::unique_lock<std::mutex>(a, std::defer_lock),
            std::unique_lock<std::mutex>(b, std::defer_lock),
        };
        std::unique_lock<std::unique_lock<std::mutex>> outer(p.x, std::defer_lock);
        if (std::try_lock(outer, p.y) == -1) {
            (void)outer.release();
        } else {
            a.lock();
            a.unlock();
            b.lock();
            b.unlock();
        }
    }

    {
        R32Pair p{
            std::unique_lock<std::mutex>(a, std::defer_lock),
            std::unique_lock<std::mutex>(b, std::defer_lock),
        };
        int r = std::try_lock(p.x, p.y);
        std::unique_lock<std::mutex> moved = std::move(p.x);
        if (r != -1) {
            a.lock();
            a.unlock();
            b.lock();
            b.unlock();
        }
        (void)moved;
    }
}

// ===========================================================================
// Round 33 regressions:
// 1. Closure acquisitions on initially deferred/unlocked captured guards.
// 2. Constant member-function pointer resolution in mutex analysis.
// ===========================================================================

void test_r33_closure_deferred_lock_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
        g.lock();
    };
    task();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r33_closure_deferred_lock_twice_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
        g.lock();
    };
    task();
    task(); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void test_r33_closure_deferred_explicit_op_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
        g.lock();
    };
    task.operator()();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r33_closure_deferred_invoke_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
        g.lock();
    };
    std::invoke(task);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r33_closure_deferred_invoke_pmf_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
        g.lock();
    };
    constexpr auto call_op = &decltype(task)::operator();
    std::invoke(call_op, task);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r33_closure_deferred_lock_release_leak_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
        g.lock();
        (void)g.release();
    };
    task();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r33_closure_deferred_trylock_release_leak_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
        if (g.try_lock()) {
            (void)g.release();
        }
    };
    task();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r33_closure_deferred_trylock_unchecked_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
        (void)g.try_lock();
    };
    task();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r33_closure_deferred_trylock_branch_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
        return g.try_lock();
    };
    if (task()) {
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }
}

void test_r33_closure_deferred_trylock_release_branch_leak_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
        if (g.try_lock()) {
            (void)g.release();
            return true;
        }
        return false;
    };
    if (task()) {
        do_work();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r33_closure_deferred_shared_double_bad(std::shared_mutex& sm) {
    auto task = [g = std::shared_lock<std::shared_mutex>(sm, std::defer_lock)]() mutable {
        g.lock();
    };
    task();
    sm.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    sm.unlock();
}

void test_r33_closure_deferred_shared_release_leak_bad(std::shared_mutex& sm) {
    auto task = [g = std::shared_lock<std::shared_mutex>(sm, std::defer_lock)]() mutable {
        g.lock();
        (void)g.release();
    };
    task();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r33_closure_deferred_shared_wrong_unlock_bad(std::shared_mutex& sm) {
    auto task = [g = std::shared_lock<std::shared_mutex>(sm, std::defer_lock)]() mutable {
        g.lock();
        (void)g.release();
    };
    task();
    sm.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r33_closure_toggle_relock_double_bad(std::mutex& m) {
    auto toggle = [g = std::unique_lock<std::mutex>(m)]() mutable {
        if (g.owns_lock()) {
            g.unlock();
        } else {
            g.lock();
        }
    };
    toggle();
    toggle();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r33_closure_deferred_lock_unlock_while_locked_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
        g.lock();
        g.unlock();
    };
    m.lock();
    task(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r33_closure_temp_deferred_release_leak_bad(std::mutex& m) {
    [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
        g.lock();
        (void)g.release();
    }();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r33_closure_moved_deferred_double_bad(std::mutex& m) {
    std::unique_lock<std::mutex> local_g(m, std::defer_lock);
    auto task = [g = std::move(local_g)]() mutable {
        g.lock();
    };
    task();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

template <typename F>
struct R33Holder {
    F fn;
};

void test_r33_closure_member_deferred_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
        g.lock();
    };
    R33Holder<decltype(task)> h{std::move(task)};
    h.fn();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r33_closure_deferred_pmf_lock_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
        constexpr auto glock = &std::unique_lock<std::mutex>::lock;
        (g.*glock)();
    };
    task();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r33_closure_deferred_ok(std::mutex& m, std::shared_mutex& sm,
                                  std::recursive_mutex& rm, bool cond) {
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
            g.lock();
        };
        task();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
            g.lock();
        };
        task.operator()();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
            g.lock();
        };
        std::invoke(task);
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
            g.lock();
            g.unlock();
        };
        task();
        m.lock();
        m.unlock();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
            (void)g.release();
        };
        task();
        m.lock();
        m.unlock();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
            return g.try_lock();
        };
        if (task()) {
            do_work();
        } else {
            m.lock();
            m.unlock();
        }
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
            bool ok = g.try_lock();
            return ok;
        };
        if (task.operator()()) {
            do_work();
        } else {
            m.lock();
            m.unlock();
        }
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable -> bool {
            if (g.try_lock()) return true;
            return false;
        };
        if (std::invoke_r<bool>(task)) {
            do_work();
        } else {
            m.lock();
            m.unlock();
        }
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
            (void)g.try_lock();
            return g.owns_lock();
        };
        if (task()) {
            do_work();
        } else {
            m.lock();
            m.unlock();
        }
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
            return !g.try_lock();
        };
        if (!task()) {
            do_work();
        } else {
            m.lock();
            m.unlock();
        }
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
            if (g.try_lock()) {
                (void)g.release();
                return true;
            }
            return false;
        };
        if (task()) {
            m.unlock();
        } else {
            m.lock();
            m.unlock();
        }
    }
    {
        auto ensure_locked = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
            if (!g.owns_lock()) {
                g.lock();
            }
        };
        if (cond) {
            ensure_locked();
        }
        ensure_locked();
    }
    {
        auto ensure_locked = [g = std::unique_lock<std::mutex>(m, std::try_to_lock)]() mutable {
            if (!g.owns_lock()) {
                g.lock();
            }
        };
        ensure_locked();
    }
    {
        auto toggle = [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
            if (g.owns_lock()) {
                g.unlock();
            } else {
                g.lock();
            }
        };
        toggle();
        toggle();
        m.lock();
        m.unlock();
    }
    {
        auto task = [g = std::shared_lock<std::shared_mutex>(sm, std::defer_lock)]() mutable {
            g.lock();
        };
        task();
    }
    {
        auto task = [g = std::shared_lock<std::shared_mutex>(sm, std::defer_lock)]() mutable {
            g.lock();
            g.unlock();
        };
        task();
        sm.lock();
        sm.unlock();
    }
    {
        auto task = [g = std::shared_lock<std::shared_mutex>(sm, std::defer_lock)]() mutable {
            g.lock();
            (void)g.release();
        };
        task();
        sm.unlock_shared();
    }
    {
        auto task = [g = std::shared_lock<std::shared_mutex>(sm, std::defer_lock)]() mutable {
            return g.try_lock();
        };
        if (task()) {
            do_work();
        } else {
            sm.lock();
            sm.unlock();
        }
    }
    {
        rm.lock();
        auto task = [g = std::unique_lock<std::recursive_mutex>(rm, std::defer_lock)]() mutable {
            g.lock();
        };
        task();
        rm.unlock();
    }
    {
        [g = std::unique_lock<std::mutex>(m, std::defer_lock)]() mutable {
            g.lock();
        }();
        m.lock();
        m.unlock();
    }
}

// --- Thread 2: Constant member-function pointers in mutex analysis ---

void test_r33_pmf_mutex_leak_bad(std::mutex& m) {
    constexpr auto acquire = &std::mutex::lock;
    (m.*acquire)();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r33_pmf_ptr_mutex_leak_bad(std::mutex& m) {
    constexpr auto acquire = &std::mutex::lock;
    ((&m)->*acquire)();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r33_pmf_const_var_mutex_leak_bad(std::mutex& m) {
    void (std::mutex::*const acquire)() = &std::mutex::lock;
    (m.*acquire)();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r33_pmf_mutex_double_bad(std::mutex& m) {
    constexpr auto acquire = &std::mutex::lock;
    constexpr auto release = &std::mutex::unlock;
    (m.*acquire)();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
    (m.*release)();
}

void test_r33_pmf_wrong_receiver_leak_bad(std::mutex& m1, std::mutex& m2) {
    constexpr auto acquire = &std::mutex::lock;
    constexpr auto release = &std::mutex::unlock;
    (m1.*acquire)();
    (m2.*release)();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r33_pmf_shared_leak_bad(std::shared_mutex& sm) {
    constexpr auto acquire = &std::shared_mutex::lock_shared;
    (sm.*acquire)();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r33_pmf_shared_wrong_unlock_bad(std::shared_mutex& sm) {
    constexpr auto acquire = &std::shared_mutex::lock_shared;
    constexpr auto bad_release = &std::shared_mutex::unlock;
    (sm.*acquire)();
    (sm.*bad_release)();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r33_pmf_guard_lock_double_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m, std::defer_lock);
    constexpr auto glock = &std::unique_lock<std::mutex>::lock;
    (g.*glock)();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r33_pmf_guard_release_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    constexpr auto grelease = &std::unique_lock<std::mutex>::release;
    (void)(g.*grelease)();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r33_pmf_invoke_mutex_leak_bad(std::mutex& m) {
    constexpr auto acquire = &std::mutex::lock;
    std::invoke(acquire, m);
} // expected-warning {{mutex locked without matching unlock on exit path}}

std::mutex g_r33_sig_mtx;
SAFECPP_SIGNAL_HANDLER void test_r33_signal_pmf_mutex_bad(int) {
    constexpr auto acquire = &std::mutex::lock;
    constexpr auto release = &std::mutex::unlock;
    ((&g_r33_sig_mtx)->*acquire)(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ((&g_r33_sig_mtx)->*release)(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    std::unique_lock<std::mutex> g(g_r33_sig_mtx, std::defer_lock); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    constexpr auto glock = &std::unique_lock<std::mutex>::lock;
    constexpr auto gunlock = &std::unique_lock<std::mutex>::unlock;
    (g.*glock)(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (g.*gunlock)(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void test_r33_pmf_mutex_ok(std::mutex& m1, std::mutex& m2, std::shared_mutex& sm,
                           bool cond, void (std::mutex::*param_op)()) {
    {
        constexpr auto acquire = &std::mutex::lock;
        constexpr auto release = &std::mutex::unlock;
        (m1.*acquire)();
        m2.lock();
        m2.unlock();
        (m1.*release)();
    }
    {
        constexpr auto acquire = &std::mutex::lock;
        constexpr auto release = &std::mutex::unlock;
        ((&m1)->*acquire)();
        ((&m1)->*release)();
    }
    {
        constexpr auto try_acq = &std::mutex::try_lock;
        constexpr auto release = &std::mutex::unlock;
        if ((m1.*try_acq)()) {
            (m1.*release)();
        }
    }
    {
        constexpr auto acquire = &std::shared_mutex::lock_shared;
        constexpr auto release = &std::shared_mutex::unlock_shared;
        (sm.*acquire)();
        (sm.*release)();
    }
    {
        std::unique_lock<std::mutex> g(m1);
        constexpr auto gunlock = &std::unique_lock<std::mutex>::unlock;
        (g.*gunlock)();
        m1.lock();
        m1.unlock();
    }
    {
        std::unique_lock<std::mutex> g(m1);
        constexpr auto gunlock = &std::unique_lock<std::mutex>::unlock;
        ((&g)->*gunlock)();
        m1.lock();
        m1.unlock();
    }
    {
        std::unique_lock<std::mutex> g(m1);
        constexpr auto grelease = &std::unique_lock<std::mutex>::release;
        (g.*grelease)()->unlock();
    }
    {
        std::unique_lock<std::mutex> g(m1, std::defer_lock);
        constexpr auto gtry = &std::unique_lock<std::mutex>::try_lock;
        if ((g.*gtry)()) {
            do_work();
        } else {
            m1.lock();
            m1.unlock();
        }
    }
    {
        constexpr auto acquire = &std::mutex::lock;
        constexpr auto release = &std::mutex::unlock;
        std::invoke(acquire, m1);
        std::invoke(release, std::ref(m1));
    }
    {
        std::unique_lock<std::mutex> g(m1);
        constexpr auto gunlock = &std::unique_lock<std::mutex>::unlock;
        std::invoke(gunlock, g);
        m1.lock();
        m1.unlock();
    }
    // Mutable / non-const / runtime-ambiguous member pointers must not cause false positives.
    {
        auto fn = &std::mutex::lock;
        if (cond) {
            fn = &std::mutex::unlock;
        }
        if (cond) {
            (m1.*fn)();
        }
    }
    {
        const auto fn = cond ? &std::mutex::lock : &std::mutex::unlock;
        (m1.*fn)();
    }
    {
        const auto fn = cond ? &std::mutex::lock : param_op;
        if (!cond) {
            (m1.*fn)();
        }
    }
    if (cond) {
        (m1.*param_op)();
    }
}

// ===========================================================================
// Round 34 regressions:
//   (1) Guard summaries for generic lambdas invoked through std::invoke /
//       std::invoke_r (including std::ref, std::move, multi-specialization,
//       direct calls, and bool try_lock branches)
//   (2) Unwrap std::invoke / std::invoke_r targets before thread-boundary,
//       stack-boundary pre-scan, and flow-sensitive stack provenance checks
// ===========================================================================

// --- Issue 1: Generic lambda guard summaries via std::invoke / std::invoke_r ---

void test_r34_generic_lambda_invoke_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
        g.lock();
    };
    std::invoke(task, 0);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r34_generic_lambda_invoke_ref_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
        g.lock();
    };
    std::invoke(std::ref(task), 0);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r34_generic_lambda_invoke_move_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
        g.lock();
    };
    std::invoke(std::move(task), 0);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r34_generic_lambda_invoke_r_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
        g.lock();
    };
    std::invoke_r<void>(task, 0);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r34_generic_lambda_direct_and_op_double_bad(std::mutex& m1, std::mutex& m2) {
    {
        auto task = [g = std::unique_lock<std::mutex>(m1, std::defer_lock)](auto) mutable {
            g.lock();
        };
        task(0);
        m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m1.unlock();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m2, std::defer_lock)](auto) mutable {
            g.lock();
        };
        task.operator()(0);
        m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m2.unlock();
    }
}

void test_r34_generic_lambda_invoke_twice_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
        g.lock();
    };
    std::invoke(task, 0);
    std::invoke(task, 1.0); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void test_r34_generic_lambda_multi_spec_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto x) mutable {
        if constexpr (std::is_same_v<decltype(x), int>) {
            g.lock();
        }
    };
    // double specialization does not lock -> safe to lock/unlock m.
    std::invoke(task, 1.0);
    m.lock();
    m.unlock();
    // int specialization DOES lock -> subsequent m.lock() deadlocks.
    std::invoke(task, 0);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r34_generic_lambda_release_leak_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
        g.lock();
        (void)g.release();
    };
    std::invoke(task, 0);
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r34_generic_lambda_temp_release_leak_bad(std::mutex& m) {
    std::invoke([g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
        g.lock();
        (void)g.release();
    }, 0);
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r34_generic_lambda_try_lock_then_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
        return g.try_lock();
    };
    if (std::invoke(task, 0)) {
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }
}

void test_r34_generic_lambda_pmf_spec_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
        g.lock();
    };
    std::invoke(&decltype(task)::template operator()<int>, task, 0);
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r34_generic_lambda_invoke_ok(std::mutex& m, std::recursive_mutex& rm) {
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
            g.lock();
        };
        std::invoke(task, 0);
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
            g.lock();
        };
        std::invoke(std::ref(task), 0);
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
            g.lock();
        };
        std::invoke(std::move(task), 0);
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
            g.lock();
        };
        std::invoke_r<void>(task, 0);
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
            g.lock();
            g.unlock();
        };
        std::invoke(task, 0);
        m.lock();
        m.unlock();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto x) mutable {
            if constexpr (std::is_same_v<decltype(x), int>) {
                g.lock();
            }
        };
        std::invoke(task, 1.0);
        m.lock();
        m.unlock();
        std::invoke(task, 0);
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
            return g.try_lock();
        };
        if (std::invoke(task, 0)) {
            do_work();
        } else {
            m.lock();
            m.unlock();
        }
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m, std::defer_lock)](auto) mutable {
            return g.try_lock();
        };
        if (std::invoke_r<bool>(task, 0)) {
            do_work();
        } else {
            m.lock();
            m.unlock();
        }
    }
    {
        rm.lock();
        auto task =
            [g = std::unique_lock<std::recursive_mutex>(rm, std::defer_lock)](auto) mutable {
                g.lock();
            };
        std::invoke(task, 0);
        rm.unlock();
    }
}

// --- Issue 2: Unwrap std::invoke / std::invoke_r before thread/stack checks ---

struct SAFECPP_NOT_SEND R34NotSendHandle {
    int fd = 0;
};

struct SAFECPP_NOT_SYNC R34NotSyncState {
    int v = 0;
};

SAFECPP_SPAWN_THREAD void r34_spawn_handle(R34NotSendHandle) {}
SAFECPP_SPAWN_THREAD int r34_spawn_handle_ret(R34NotSendHandle) { return 0; }
SAFECPP_SPAWN_THREAD void r34_spawn_int(int) {}
SAFECPP_SPAWN_THREAD void r34_spawn_ptr(int*) {}
SAFECPP_SPAWN_THREAD void r34_spawn_ref(int&) {}
SAFECPP_SPAWN_THREAD void r34_spawn_rw(std::reference_wrapper<int>) {}
SAFECPP_SPAWN_THREAD void r34_spawn_view(std::basic_string_view<char>) {}
SAFECPP_SPAWN_THREAD void r34_spawn_ns_ptr(R34NotSyncState*) {}
SAFECPP_SPAWN_THREAD void r34_spawn_ns_ref(const R34NotSyncState&) {}

struct SAFECPP_NOT_SEND R34Executor {
    SAFECPP_SPAWN_THREAD void spawn_handle(R34NotSendHandle) {}
    SAFECPP_SPAWN_THREAD void spawn_int(int) {}
    SAFECPP_SPAWN_THREAD void spawn_ptr(int*) {}
    SAFECPP_SPAWN_THREAD void spawn_ref(int&) {}
    SAFECPP_SPAWN_THREAD void spawn_ns_ref(const R34NotSyncState&) {}
    SAFECPP_SPAWN_THREAD static void static_spawn_handle(R34NotSendHandle) {}
};

struct R34FunctorSpawner {
    SAFECPP_SPAWN_THREAD void operator()(R34NotSendHandle) const {}
    SAFECPP_SPAWN_THREAD void operator()(int*) const {}
};

static int g_r34_val = 7;
static const char g_r34_str[] = "global";

void* r34_pthread_worker(void* p) { return p; }

void test_r34_invoke_spawn_send_sync_bad(R34Executor& exec, R34NotSyncState& ns) {
    std::invoke(&r34_spawn_handle, R34NotSendHandle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    std::invoke(r34_spawn_handle, R34NotSendHandle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    constexpr auto fp = &r34_spawn_handle;
    std::invoke(fp, R34NotSendHandle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    std::invoke(std::ref(r34_spawn_handle), R34NotSendHandle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    std::invoke(std::ref(fp), R34NotSendHandle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    std::invoke_r<void>(&r34_spawn_handle, R34NotSendHandle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    (void)std::invoke_r<int>(&r34_spawn_handle_ret, R34NotSendHandle{}); // expected-warning {{non-Send type transferred across thread boundary}}

    std::invoke(&R34Executor::spawn_handle, exec, R34NotSendHandle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    std::invoke(&R34Executor::spawn_handle, &exec, R34NotSendHandle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    std::invoke(&R34Executor::spawn_handle, std::ref(exec), R34NotSendHandle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    constexpr auto pmf = &R34Executor::spawn_handle;
    std::invoke(pmf, exec, R34NotSendHandle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    std::invoke_r<void>(&R34Executor::spawn_handle, exec, R34NotSendHandle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    std::invoke(&R34Executor::static_spawn_handle, R34NotSendHandle{}); // expected-warning {{non-Send type transferred across thread boundary}}

    R34FunctorSpawner spawner;
    std::invoke(spawner, R34NotSendHandle{}); // expected-warning {{non-Send type transferred across thread boundary}}
    std::invoke(std::ref(spawner), R34NotSendHandle{}); // expected-warning {{non-Send type transferred across thread boundary}}

    std::invoke(&r34_spawn_ns_ptr, &ns); // expected-warning {{non-Sync type shared across thread boundary}}
    std::invoke(&r34_spawn_ns_ref, ns); // expected-warning {{non-Sync type shared across thread boundary}}
    std::invoke(&R34Executor::spawn_ns_ref, exec, ns); // expected-warning {{non-Sync type shared across thread boundary}}
}

void test_r34_invoke_stack_ptr_bad(R34Executor& exec) {
    int local = 0;
    std::invoke(&r34_spawn_ptr, &local); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&R34Executor::spawn_ptr, exec, &local); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke_r<void>(&r34_spawn_ptr, &local); // expected-warning {{stack address or local reference passed across thread boundary}}
    R34FunctorSpawner spawner;
    std::invoke(spawner, &local); // expected-warning {{stack address or local reference passed across thread boundary}}
}

void test_r34_invoke_stack_ref_rw_view_bad(R34Executor& exec) {
    int local = 0;
    std::invoke(&r34_spawn_ref, local); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&R34Executor::spawn_ref, exec, local); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r34_spawn_rw, std::ref(local)); // expected-warning {{stack address or local reference passed across thread boundary}}

    char buf[8]{};
    std::basic_string_view<char> sv{buf, 4};
    std::invoke(&r34_spawn_view, sv); // expected-warning {{stack address or local reference passed across thread boundary}}
}

void test_r34_invoke_pthread_and_atomic_bad() {
    int local = 0;
    pthread_t tid{};
    (void)std::invoke(&pthread_create, &tid, nullptr, &r34_pthread_worker, &local); // expected-warning {{stack address or local reference passed across thread boundary}}

    std::atomic<int> a{0};
    (void)std::invoke(&std::atomic<int>::load, a, std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    std::invoke(&std::atomic<int>::store, a, 1, std::memory_order_acquire); // expected-warning {{invalid memory_order for atomic store}}
    std::invoke(&std::atomic_thread_fence, std::memory_order_relaxed); // expected-warning {{relaxed atomic_thread_fence has no synchronization effect}}
}

void test_r34_invoke_spawn_and_stack_ok(R34Executor& exec,
                                        void (*param_fp)(R34NotSendHandle),
                                        bool cond) {
    // Mutable / non-const function pointers and PMFs must not false-positive.
    void (*mut_fp)(R34NotSendHandle) = &r34_spawn_handle;
    if (cond) {
        std::invoke(mut_fp, R34NotSendHandle{});
        std::invoke(std::ref(mut_fp), R34NotSendHandle{});
    }
    void (R34Executor::*mut_pmf)(R34NotSendHandle) = &R34Executor::spawn_handle;
    if (cond) {
        std::invoke(mut_pmf, exec, R34NotSendHandle{});
    }
    if (cond) {
        std::invoke(param_fp, R34NotSendHandle{});
    }

    // Safe Send/Sync args and non-Send local receiver on PMF (arg 1 is receiver, not param 0).
    R34Executor local_exec;
    int local = 0;
    std::invoke(&r34_spawn_int, local);
    std::invoke(&R34Executor::spawn_int, local_exec, local);
    std::invoke_r<void>(&R34Executor::spawn_int, std::ref(local_exec), 42);

    // Flow-sensitive CFG provenance: overwritten to global -> safe!
    int* p = &local;
    p = &g_r34_val;
    std::invoke(&r34_spawn_ptr, p);
    std::invoke(&R34Executor::spawn_ptr, local_exec, p);
    std::invoke_r<void>(&r34_spawn_ptr, p);

    auto rw = std::ref(local);
    rw = std::ref(g_r34_val);
    std::invoke(&r34_spawn_rw, rw);

    char buf[8]{};
    std::basic_string_view<char> sv{buf, 4};
    sv = std::basic_string_view<char>{g_r34_str, 6};
    std::invoke(&r34_spawn_view, sv);

    std::invoke(&r34_spawn_ref, g_r34_val);
    std::invoke(&R34Executor::spawn_ref, local_exec, g_r34_val);

    pthread_t tid{};
    (void)std::invoke(&pthread_create, &tid, nullptr, &r34_pthread_worker, p);
}

// ===========================================================================
// Round 35 regressions:
//   (1) Model target-parameter conversions when unwrapping std::invoke /
//       std::invoke_r (temporary materialization on incompatible reference
//       bindings, std::reference_wrapper unwrapping for ref and value params,
//       view/owning conversions, explicit-object receivers)
//   (2) Resolve indirect std::thread / std::jthread detach/join/swap calls
//       via constant PMFs and std::invoke / std::invoke_r consistently across
//       ThreadDetachDetector, analyze_thread_detach_cfg, and fallback collector
// ===========================================================================

// --- Issue 1: std::invoke / std::invoke_r target-parameter conversions ---

struct R35Base {
    int v = 0;
};
struct R35Derived : R35Base {
    int extra = 0;
};

struct R35OwnedStr {
    int len = 0;
    R35OwnedStr() = default;
    R35OwnedStr(const char*) : len(1) {}
    operator std::basic_string_view<char>() const { return {}; }
};

struct SAFECPP_NOT_SEND R35NotSendFromInt {
    int fd = 0;
    R35NotSendFromInt(int x) : fd(x) {}
};

SAFECPP_SPAWN_THREAD void r35_spawn_const_long_ref(const long&) {}
SAFECPP_SPAWN_THREAD void r35_spawn_rval_long_ref(long&&) {}
SAFECPP_SPAWN_THREAD void r35_spawn_rval_int_ref(int&&) {}
SAFECPP_SPAWN_THREAD void r35_spawn_int_ref(int&) {}
SAFECPP_SPAWN_THREAD void r35_spawn_const_int_ref(const int&) {}
SAFECPP_SPAWN_THREAD void r35_spawn_long_val(long) {}
SAFECPP_SPAWN_THREAD void r35_spawn_const_base_ref(const R35Base&) {}
SAFECPP_SPAWN_THREAD void r35_spawn_const_str_ref(const R35OwnedStr&) {}
SAFECPP_SPAWN_THREAD void r35_spawn_owned_str_val(R35OwnedStr) {}
SAFECPP_SPAWN_THREAD void r35_spawn_view_val(std::basic_string_view<char>) {}
SAFECPP_SPAWN_THREAD void r35_spawn_ptr_val(int*) {}
SAFECPP_SPAWN_THREAD void r35_spawn_ptr_ref(int*&) {}
SAFECPP_SPAWN_THREAD void r35_spawn_const_int_ptr_ref(int* const&) {}
SAFECPP_SPAWN_THREAD void r35_spawn_const_cptr_cref(const int* const&) {}
SAFECPP_SPAWN_THREAD void r35_spawn_const_void_ptr_ref(void* const&) {}
SAFECPP_SPAWN_THREAD void r35_spawn_const_rw_ref(const std::reference_wrapper<int>&) {}
SAFECPP_SPAWN_THREAD void r35_spawn_handle_val(R34NotSendHandle) {}
SAFECPP_SPAWN_THREAD void r35_spawn_handle_cref(const R34NotSendHandle&) {}
SAFECPP_SPAWN_THREAD void r35_spawn_ns_val(R34NotSyncState) {}
SAFECPP_SPAWN_THREAD void r35_spawn_ns_cref(const R34NotSyncState&) {}
SAFECPP_SPAWN_THREAD void r35_spawn_ns_from_int(R35NotSendFromInt) {}

struct SAFECPP_NOT_SEND R35Executor {
    SAFECPP_SPAWN_THREAD void spawn_int_ref(int&) {}
    SAFECPP_SPAWN_THREAD void spawn_const_long_ref(const long&) {}
};

struct R35ExplicitObj {
    SAFECPP_SPAWN_THREAD void spawn(this const R35ExplicitObj&, int&) {}
    SAFECPP_SPAWN_THREAD void operator()(this const R35ExplicitObj&, int&) {}
};

static int g_r35_int = 11;
static int g_r35_arr[4] = {1, 2, 3, 4};
static int* g_r35_int_ptr = &g_r35_int;
static const char* g_r35_cstr = "global";
static R35Derived g_r35_derived{};
static R35OwnedStr g_r35_owned_str{};
static R34NotSendHandle g_r35_handle{};
static R34NotSyncState g_r35_ns{};
static R35ExplicitObj g_r35_eobj{};
static auto g_r35_rw = std::ref(g_r35_int);

void test_r35_invoke_target_conversions_bad(R35Executor& exec) {
    int local = 0;
    int* local_ptr = &local;
    int* local_ptr_to_global = &g_r35_int;
    R35OwnedStr local_owned_str{};
    R35ExplicitObj local_eobj{};

    // Incompatible reference binding materializes a temporary on __invoke_impl stack.
    std::invoke(&r35_spawn_const_long_ref, g_r35_int); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke_r<void>(&r35_spawn_const_long_ref, g_r35_int); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r35_spawn_const_long_ref, std::ref(g_r35_int)); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r35_spawn_const_long_ref, std::cref(g_r35_int)); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto rw_global = std::ref(g_r35_int);
    std::invoke(&r35_spawn_const_long_ref, rw_global); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r35_spawn_const_str_ref, g_r35_cstr); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r35_spawn_const_str_ref, "literal"); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r35_spawn_const_void_ptr_ref, g_r35_int_ptr); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r35_spawn_const_int_ptr_ref, g_r35_arr); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r35_spawn_const_int_ref, 42); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r35_spawn_rval_long_ref, std::move(g_r35_int)); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r35_spawn_rval_int_ref, std::move(local)); // expected-warning {{stack address or local reference passed across thread boundary}}

    // std::reference_wrapper targeting local stack (direct and flow-sensitive).
    std::invoke(&r35_spawn_int_ref, std::ref(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r35_spawn_const_int_ref, std::cref(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto rw_local = std::ref(g_r35_int);
    rw_local = std::ref(local);
    std::invoke(&r35_spawn_int_ref, rw_local); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r35_spawn_int_ref, std::ref(rw_local)); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Target parameter expecting const reference_wrapper<int>& binds to the temporary wrapper!
    std::invoke(&r35_spawn_const_rw_ref, std::ref(g_r35_int)); // expected-warning {{stack address or local reference passed across thread boundary}}

    // By-value parameter conversions through std::ref and implicit conversions.
    std::invoke(&r35_spawn_handle_val, std::ref(g_r35_handle)); // expected-warning {{non-Send type transferred across thread boundary}}
    auto rw_handle = std::ref(g_r35_handle);
    std::invoke(&r35_spawn_handle_val, rw_handle); // expected-warning {{non-Send type transferred across thread boundary}}
    std::invoke(&r35_spawn_ns_from_int, 7); // expected-warning {{non-Send type transferred across thread boundary}}
    std::invoke(&r35_spawn_ptr_val, std::ref(local_ptr)); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r35_spawn_ptr_ref, std::ref(local_ptr_to_global)); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r35_spawn_view_val, local_owned_str); // expected-warning {{stack address or local reference passed across thread boundary}}
    char local_buf[8]{};
    std::basic_string_view<char> local_sv{local_buf, 4};
    std::invoke(&r35_spawn_view_val, std::ref(local_sv)); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r35_spawn_ns_cref, std::ref(g_r35_ns)); // expected-warning {{non-Sync type shared across thread boundary}}

    // PMF and explicit-object (deducing-this) target conversions.
    std::invoke(&R35Executor::spawn_const_long_ref, exec, g_r35_int); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&R35Executor::spawn_int_ref, exec, std::ref(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&R35ExplicitObj::spawn, std::ref(local_eobj), std::ref(g_r35_int)); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(std::ref(local_eobj), std::ref(g_r35_int)); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&R35ExplicitObj::spawn, std::ref(g_r35_eobj), std::ref(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
}

void test_r35_invoke_target_conversions_ok() {
    int local = 0;
    char local_buf[8] = "hi";
    R35Executor local_exec{};

    // Compatible reference bindings with std::ref / std::cref / derived-to-base / xvalue global.
    std::invoke(&r35_spawn_int_ref, std::ref(g_r35_int));
    std::invoke_r<void>(&r35_spawn_int_ref, std::ref(g_r35_int));
    std::invoke(&r35_spawn_const_int_ref, std::ref(g_r35_int));
    std::invoke(&r35_spawn_const_int_ref, std::cref(g_r35_int));
    std::invoke(&r35_spawn_const_int_ref, std::move(g_r35_int));
    std::invoke(&r35_spawn_rval_int_ref, std::move(g_r35_int));
    std::invoke(&r35_spawn_const_base_ref, g_r35_derived);
    std::invoke(&r35_spawn_const_base_ref, std::ref(g_r35_derived));
    std::invoke(&r35_spawn_const_cptr_cref, g_r35_int_ptr);
    std::invoke(&r35_spawn_const_rw_ref, g_r35_rw);

    // Flow-sensitively overwritten reference_wrapper targeting global -> safe.
    auto rw = std::ref(local);
    rw = std::ref(g_r35_int);
    std::invoke(&r35_spawn_int_ref, rw);
    std::invoke(&r35_spawn_const_int_ref, rw);
    std::invoke(&r35_spawn_int_ref, std::ref(rw));

    // By-value parameter conversions: no reference escape.
    std::invoke(&r35_spawn_long_val, g_r35_int);
    std::invoke(&r35_spawn_long_val, local);
    std::invoke(&r35_spawn_long_val, std::ref(local));
    std::invoke(&r35_spawn_owned_str_val, local_buf);
    std::invoke(&r35_spawn_view_val, g_r35_owned_str);
    std::basic_string_view<char> sv{local_buf, 4};
    sv = std::basic_string_view<char>{g_r34_str, 6};
    std::invoke(&r35_spawn_view_val, std::ref(sv));

    // Flow-sensitively overwritten pointer passed by value via std::ref -> safe.
    int* p = &local;
    p = &g_r35_int;
    std::invoke(&r35_spawn_ptr_val, std::ref(p));

    // Send/Sync semantics preserved across ref vs value conversions.
    std::invoke(&r35_spawn_handle_cref, std::ref(g_r35_handle));
    std::invoke(&r35_spawn_ns_val, std::ref(g_r35_ns));

    // PMF and explicit-object safe bindings.
    std::invoke(&R35Executor::spawn_int_ref, local_exec, std::ref(g_r35_int));
    std::invoke(&R35ExplicitObj::spawn, std::ref(g_r35_eobj), std::ref(g_r35_int));
    std::invoke(std::ref(g_r35_eobj), std::ref(g_r35_int));
}

// --- Issue 2: Indirect std::thread / std::jthread detach & join resolution ---

void test_r35_indirect_detach_invoke_bad() {
    int local = 0;
    std::thread t([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&std::thread::detach, t);
}

void test_r35_indirect_detach_invoke_ptr_ref_bad() {
    int local = 0;
    {
        std::thread t([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        std::invoke(&std::thread::detach, &t);
    }
    {
        std::thread t([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        std::invoke(&std::thread::detach, std::ref(t));
    }
    {
        std::thread t([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        std::invoke(&std::thread::detach, std::addressof(t));
    }
    {
        std::thread t([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        constexpr auto kDetach = &std::thread::detach;
        std::invoke(std::ref(kDetach), std::ref(t));
    }
    {
        std::thread t([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        std::invoke_r<void>(&std::thread::detach, t);
    }
    {
        std::invoke(&std::thread::detach, std::thread([&local] { ++local; })); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
}

void test_r35_indirect_detach_pmf_and_jthread_bad() {
    int local = 0;
    constexpr auto kDetach = &std::thread::detach;
    constexpr auto kJDetach = &std::jthread::detach;
    {
        std::thread t([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        (t.*kDetach)();
    }
    {
        std::thread t([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        ((&t)->*kDetach)();
    }
    {
        (std::thread([&local] { ++local; }).*kDetach)(); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        std::jthread jt([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        std::invoke(&std::jthread::detach, jt);
    }
    {
        std::jthread jt([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        (jt.*kJDetach)();
    }
    {
        std::thread t1([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        std::thread t2;
        std::invoke(&std::thread::swap, t1, t2);
        std::invoke(&std::thread::detach, t2);
    }
    {
        int* p = &g_r35_int;
        p = &local;
        std::thread t([p] { (void)p; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        std::invoke(&std::thread::detach, t);
    }
}

void test_r35_indirect_join_and_mutable_pmf_ok(void (std::thread::*param_op)(), bool cond) {
    int local = 0;
    constexpr auto kJoin = &std::thread::join;
    constexpr auto kDetach = &std::thread::detach;
    constexpr auto kJJoin = &std::jthread::join;

    // Indirect join calls: never detached -> safe.
    {
        std::thread t([&local] { ++local; });
        std::invoke(&std::thread::join, t);
    }
    {
        std::thread t([&local] { ++local; });
        std::invoke(&std::thread::join, &t);
    }
    {
        std::thread t([&local] { ++local; });
        std::invoke(&std::thread::join, std::ref(t));
    }
    {
        std::thread t([&local] { ++local; });
        std::invoke_r<void>(&std::thread::join, t);
    }
    {
        std::thread t([&local] { ++local; });
        (t.*kJoin)();
    }
    {
        std::thread t([&local] { ++local; });
        ((&t)->*kJoin)();
    }
    {
        std::jthread jt([&local] { ++local; });
        (jt.*kJJoin)();
    }

    // Indirect join clears thread state before a subsequent conditional detach in the same CFG.
    {
        std::thread t([&local] { ++local; });
        std::invoke(&std::thread::join, t);
        if (t.joinable()) {
            std::invoke(&std::thread::detach, t);
        }
    }
    {
        std::thread t([&local] { ++local; });
        (t.*kJoin)();
        if (t.joinable()) {
            (t.*kDetach)();
        }
    }
    {
        std::thread t1([&local] { ++local; });
        std::thread t2;
        std::invoke(&std::thread::swap, std::ref(t1), std::ref(t2));
        std::invoke(&std::thread::join, t2);
        std::invoke(&std::thread::detach, t1);
    }

    // Flow-sensitive pointer overwritten to global before indirect detach -> safe.
    {
        int* p = &local;
        p = &g_r35_int;
        std::thread t([p] { (void)p; });
        std::invoke(&std::thread::detach, t);
    }

    // Mutable, runtime-ambiguous, and parameter PMFs must not false-positive.
    {
        std::thread t([&local] { ++local; });
        void (std::thread::*mut_fn)() = &std::thread::detach;
        if (cond) {
            mut_fn = &std::thread::join;
        }
        if (cond) {
            (t.*mut_fn)();
        }
    }
    {
        std::thread t([&local] { ++local; });
        void (std::thread::*mut_fn)() = &std::thread::detach;
        if (cond) {
            mut_fn = &std::thread::join;
        }
        if (cond) {
            std::invoke(mut_fn, t);
        }
    }
    {
        std::thread t([&local] { ++local; });
        const auto ambig_fn = cond ? &std::thread::detach : &std::thread::join;
        if (!cond) {
            (t.*ambig_fn)();
            std::invoke(ambig_fn, t);
        }
    }
    {
        std::thread t([&local] { ++local; });
        if (cond) {
            (t.*param_op)();
            std::invoke(param_op, t);
        }
    }
}

// =========================================================================
// Round 36 regressions:
// 1. Preserve pointer provenance through tracked dereferences (*pp, **ppp,
//    pp[0], (*pp) + 0, pp->field, *p_view, *p_rw) in both CFG and syntactic paths.
// 2. Track std::thread / std::jthread constructors in local C-array, multi-D,
//    C++20 paren-init, std::array, and struct-containing-array initializers.
// =========================================================================

static int g_r36_int = 42;
static int g_r36_arr[4] = {1, 2, 3, 4};

struct R36PtrHolder {
    int* ptr;
};

struct R36ThreadPool {
    std::thread workers[2];
};

struct R36StdArrayPool {
    std::array<std::thread, 2> workers;
};

SAFECPP_SPAWN_THREAD void r36_spawn_ptr(int*);
SAFECPP_SPAWN_THREAD void r36_spawn_sv(std::basic_string_view<char>);
SAFECPP_SPAWN_THREAD void r36_spawn_span(std::span<int>);
SAFECPP_SPAWN_THREAD void r36_spawn_rw(std::reference_wrapper<int>);

void test_r36_tracked_deref_bad() {
    int local = 0;
    {
        int* p = &local;
        int** pp = &p;
        r36_spawn_ptr(*pp); // expected-warning {{stack address or local reference passed across thread boundary}}
        r36_spawn_ptr(pp[0]); // expected-warning {{stack address or local reference passed across thread boundary}}
        r36_spawn_ptr(0[pp]); // expected-warning {{stack address or local reference passed across thread boundary}}
        r36_spawn_ptr((*pp) + 0); // expected-warning {{stack address or local reference passed across thread boundary}}
        r36_spawn_ptr(*(pp + 0)); // expected-warning {{stack address or local reference passed across thread boundary}}
        int* q = *pp;
        r36_spawn_ptr(q); // expected-warning {{stack address or local reference passed across thread boundary}}
        int*** ppp = &pp;
        r36_spawn_ptr(**ppp); // expected-warning {{stack address or local reference passed across thread boundary}}
        int** qq = *ppp;
        r36_spawn_ptr(*qq); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        int* p = &g_r36_int;
        int** pp = &p;
        *pp = &local;
        r36_spawn_ptr(*pp); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        int* p = &g_r36_int;
        int** pp = &p;
        int*** ppp = &pp;
        **ppp = &local;
        r36_spawn_ptr(**ppp); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R36PtrHolder h{&local};
        R36PtrHolder* hp = &h;
        r36_spawn_ptr(hp->ptr); // expected-warning {{stack address or local reference passed across thread boundary}}
        R36PtrHolder** hpp = &hp;
        r36_spawn_ptr((*hpp)->ptr); // expected-warning {{stack address or local reference passed across thread boundary}}
        int** field_pp = &h.ptr;
        r36_spawn_ptr(*field_pp); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        R36PtrHolder h{&g_r36_int};
        R36PtrHolder* hp = &h;
        hp->ptr = &local;
        r36_spawn_ptr(hp->ptr); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        char buf[8] = "hi";
        std::basic_string_view<char> sv{buf, 2};
        std::basic_string_view<char>* p_sv = &sv;
        r36_spawn_sv(*p_sv); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        int arr[4] = {1, 2, 3, 4};
        std::span<int> sp(arr, 4);
        std::span<int>* p_sp = &sp;
        r36_spawn_span(*p_sp); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        auto rw = std::ref(local);
        auto* p_rw = &rw;
        r36_spawn_rw(*p_rw); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        int* p = &local;
        int** pp = &p;
        std::thread t([q = *pp] { (void)q; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        t.detach();
    }
    {
        int* p = &local;
        int** pp = &p;
        auto outer_deref = [pp]() {
            r36_spawn_ptr(*pp); // expected-warning {{stack address or local reference passed across thread boundary}}
        };
        outer_deref();
    }
}

void test_r36_tracked_deref_ok(int** unknown_pp,
                               std::basic_string_view<char>* unknown_sv,
                               std::span<int>* unknown_sp,
                               std::reference_wrapper<int>* unknown_rw) {
    int local = 0;
    {
        int* p = &local;
        int** pp = &p;
        *pp = &g_r36_int;
        r36_spawn_ptr(*pp);
        r36_spawn_ptr(pp[0]);
    }
    {
        int* p = &local;
        int** pp = &p;
        pp[0] = &g_r36_int;
        r36_spawn_ptr(*pp);
    }
    {
        int* p = &g_r36_int;
        int** pp = &p;
        r36_spawn_ptr(*pp);
        int*** ppp = &pp;
        r36_spawn_ptr(**ppp);
    }
    {
        int* p = &local;
        int** pp = &p;
        pp = unknown_pp;
        r36_spawn_ptr(*pp);
    }
    {
        R36PtrHolder h{&local};
        R36PtrHolder* hp = &h;
        hp->ptr = &g_r36_int;
        r36_spawn_ptr(hp->ptr);
        int** field_pp = &h.ptr;
        r36_spawn_ptr(*field_pp);
    }
    {
        char buf[8] = "hi";
        std::basic_string_view<char> sv{buf, 2};
        std::basic_string_view<char>* p_sv = &sv;
        *p_sv = std::basic_string_view<char>{"literal", 7};
        r36_spawn_sv(*p_sv);
    }
    {
        int arr[4] = {1, 2, 3, 4};
        std::span<int> sp(arr, 4);
        std::span<int>* p_sp = &sp;
        *p_sp = std::span<int>(g_r36_arr, 4);
        r36_spawn_span(*p_sp);
    }
    {
        auto rw = std::ref(local);
        auto* p_rw = &rw;
        *p_rw = std::ref(g_r36_int);
        r36_spawn_rw(*p_rw);
    }
    r36_spawn_ptr(*unknown_pp);
    r36_spawn_sv(*unknown_sv);
    r36_spawn_span(*unknown_sp);
    r36_spawn_rw(*unknown_rw);
}

void test_r36_thread_array_init_bad(size_t idx) {
    int local = 0;
    {
        std::thread workers[] = {std::thread([&local] { ++local; })}; // expected-warning {{stack address or local reference passed across thread boundary}}
        workers[0].detach();
    }
    {
        std::thread workers[2] = {std::thread([&local] { ++local; }), std::thread([] {})}; // expected-warning {{stack address or local reference passed across thread boundary}}
        workers[0].detach();
        workers[1].join();
    }
    {
        std::thread workers[2][1] = {{std::thread([&local] { ++local; })}, {std::thread([] {})}}; // expected-warning {{stack address or local reference passed across thread boundary}}
        workers[0][0].detach();
        workers[1][0].join();
    }
    {
        std::thread workers[2](std::thread{[&local] { ++local; }}, std::thread{[] {}}); // expected-warning {{stack address or local reference passed across thread boundary}}
        workers[0].detach();
        workers[1].join();
    }
    {
        std::array<std::thread, 1> workers{std::thread([&local] { ++local; })}; // expected-warning {{stack address or local reference passed across thread boundary}}
        workers[0].detach();
    }
    {
        std::array<std::thread, 1> workers{std::thread([&local] { ++local; })}; // expected-warning {{stack address or local reference passed across thread boundary}}
        workers.at(0).detach();
    }
    {
        std::array<std::thread, 1> workers{std::thread([&local] { ++local; })}; // expected-warning {{stack address or local reference passed across thread boundary}}
        workers.front().detach();
    }
    {
        std::array<std::thread, 2> workers{std::thread([] {}), std::thread([&local] { ++local; })}; // expected-warning {{stack address or local reference passed across thread boundary}}
        workers.back().detach();
        workers.front().join();
    }
    {
        std::array<std::thread, 1> workers{std::thread([&local] { ++local; })}; // expected-warning {{stack address or local reference passed across thread boundary}}
        std::get<0>(workers).detach();
    }
    {
        std::array<std::thread, 1> workers{std::thread([&local] { ++local; })}; // expected-warning {{stack address or local reference passed across thread boundary}}
        std::invoke(&std::thread::detach, workers[0]);
    }
    {
        R36ThreadPool pool{{std::thread([&local] { ++local; }), std::thread([] {})}}; // expected-warning {{stack address or local reference passed across thread boundary}}
        pool.workers[0].detach();
        pool.workers[1].join();
    }
    {
        R36StdArrayPool pool{{{std::thread([&local] { ++local; }), std::thread([] {})}}}; // expected-warning {{stack address or local reference passed across thread boundary}}
        pool.workers[0].detach();
        pool.workers[1].join();
    }
    {
        std::thread t([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        std::thread workers[] = {std::move(t)};
        workers[0].detach();
    }
    {
        std::thread workers[2] = {std::thread([&local] { ++local; }), std::thread([] {})}; // expected-warning {{stack address or local reference passed across thread boundary}}
        workers[idx].detach();
    }
    {
        std::array<std::thread, 2> workers{std::thread([&local] { ++local; }), std::thread([] {})}; // expected-warning {{stack address or local reference passed across thread boundary}}
        workers.at(idx).detach();
    }
    {
        std::thread workers[2];
        workers[idx] = std::thread([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        workers[0].detach();
    }
    {
        std::thread workers[] = {std::thread([&local] { ++local; })}; // expected-warning {{stack address or local reference passed across thread boundary}}
        for (auto& w : workers) {
            w.detach();
        }
    }
    {
        std::array<std::thread, 1> workers{std::thread([&local] { ++local; })}; // expected-warning {{stack address or local reference passed across thread boundary}}
        for (auto& w : workers) {
            w.detach();
        }
    }
    {
        std::jthread workers[] = {std::jthread([&local] { ++local; })}; // expected-warning {{stack address or local reference passed across thread boundary}}
        workers[0].detach();
    }
}

void test_r36_thread_array_init_ok(size_t idx) {
    int local = 0;
    {
        std::thread workers[2] = {std::thread([&local] { ++local; }), std::thread([] {})};
        workers[1].detach();
        workers[0].join();
    }
    {
        std::thread workers[] = {std::thread([&local] { ++local; })};
        workers[0].join();
    }
    {
        std::array<std::thread, 2> workers{std::thread([&local] { ++local; }), std::thread([] {})};
        workers[1].detach();
        workers[0].join();
    }
    {
        std::thread workers[2][1] = {{std::thread([&local] { ++local; })}, {std::thread([] {})}};
        workers[1][0].detach();
        workers[0][0].join();
    }
    {
        R36ThreadPool pool{{std::thread([&local] { ++local; }), std::thread([] {})}};
        pool.workers[1].detach();
        pool.workers[0].join();
    }
    {
        R36StdArrayPool pool{{{std::thread([&local] { ++local; }), std::thread([] {})}}};
        pool.workers[1].detach();
        pool.workers[0].join();
    }
    {
        std::thread workers[2] = {std::thread([] {}), std::thread([] {})};
        workers[idx].detach();
    }
    {
        std::array<std::thread, 2> workers{std::thread([] {}), std::thread([] {})};
        workers.at(idx).detach();
    }
}

// ===========================================================================
// Round 37 regressions:
//   Recognize explicit allocation/deallocation operator calls (`operator new`,
//   `operator new[]`, `operator delete`, `operator delete[]`, plus builtins
//   and `std::allocator` allocate/deallocate) inside signal handlers while
//   retaining the exemption for reserved global placement operators.
// ===========================================================================

namespace std {
struct nothrow_t {
    explicit nothrow_t() = default;
};
inline constexpr nothrow_t nothrow{};

struct destroying_delete_t {
    explicit destroying_delete_t() = default;
};
inline constexpr destroying_delete_t destroying_delete{};
} // namespace std

void* operator new(size_t, std::align_val_t);
void* operator new[](size_t, std::align_val_t);
void operator delete(void*, std::align_val_t) noexcept;
void operator delete[](void*, std::align_val_t) noexcept;
void operator delete(void*, size_t, std::align_val_t) noexcept;
void operator delete[](void*, size_t, std::align_val_t) noexcept;
void* operator new(size_t, const std::nothrow_t&) noexcept;
void* operator new[](size_t, const std::nothrow_t&) noexcept;
void* operator new(size_t, std::align_val_t, const std::nothrow_t&) noexcept;
void* operator new[](size_t, std::align_val_t, const std::nothrow_t&) noexcept;
void operator delete(void*, const std::nothrow_t&) noexcept;
void operator delete[](void*, const std::nothrow_t&) noexcept;
void operator delete(void*, std::align_val_t, const std::nothrow_t&) noexcept;
void operator delete[](void*, std::align_val_t, const std::nothrow_t&) noexcept;

inline void* operator new(size_t, void* p) noexcept { return p; }
inline void* operator new[](size_t, void* p) noexcept { return p; }
inline void operator delete(void*, void*) noexcept {}
inline void operator delete[](void*, void*) noexcept {}

struct R37PlacementTag {};
void* operator new(size_t, R37PlacementTag);
void* operator new[](size_t, R37PlacementTag);
void operator delete(void*, R37PlacementTag) noexcept;
void operator delete[](void*, R37PlacementTag) noexcept;
void* operator new(size_t, char*);
void* operator new(size_t, const void*);
template <typename T>
void* operator new(size_t, T*);

struct R37ClassAllocDeclOnly {
    static void* operator new(size_t);
    static void* operator new[](size_t);
    static void operator delete(void*) noexcept;
    static void operator delete[](void*) noexcept;
    static void* operator new(size_t, void*) noexcept;
    static void operator delete(void*, void*) noexcept;
};

struct R37ClassAllocInlineBody {
    alignas(16) static inline char pool[64]{};
    static void* operator new(size_t) noexcept { return pool; }
    static void operator delete(void*) noexcept {}
};

struct R37DestroyingDelete {
    static void operator delete(R37DestroyingDelete*, std::destroying_delete_t) noexcept;
};

struct R37ExplicitDeleteDtor {
    void* ptr = nullptr;
    ~R37ExplicitDeleteDtor() { ::operator delete(ptr); }
};

void r37_helper_explicit_new() {
    void* p = ::operator new(16);
    ::operator delete(p);
}

void r37_helper_reserved_placement(void* buf) {
    void* p = ::operator new(sizeof(int), buf);
    ::operator delete(p, buf);
}

SAFECPP_SIGNAL_HANDLER void test_r37_signal_explicit_alloc_ops_bad(int) {
    void* p = ::operator new(16); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ::operator delete(p); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ::operator delete(p, 16); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    void* pa = ::operator new[](32); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ::operator delete[](pa); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ::operator delete[](pa, 32); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    void* pal = ::operator new(16, std::align_val_t{64}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ::operator delete(pal, std::align_val_t{64}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ::operator delete(pal, 16, std::align_val_t{64}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    void* paal = ::operator new[](32, std::align_val_t{64}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ::operator delete[](paal, std::align_val_t{64}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ::operator delete[](paal, 32, std::align_val_t{64}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    void* pnt = ::operator new(16, std::nothrow); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ::operator delete(pnt, std::nothrow); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    void* pant = ::operator new[](32, std::nothrow); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ::operator delete[](pant, std::nothrow); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    void* palnt = ::operator new(16, std::align_val_t{64}, std::nothrow); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ::operator delete(palnt, std::align_val_t{64}, std::nothrow); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    void* paalnt = ::operator new[](32, std::align_val_t{64}, std::nothrow); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ::operator delete[](paalnt, std::align_val_t{64}, std::nothrow); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    alignas(16) char buf[32]{};
    const void* cbuf = buf;
    void* ptag = ::operator new(16, R37PlacementTag{}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ::operator delete(ptag, R37PlacementTag{}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    void* patag = ::operator new[](32, R37PlacementTag{}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ::operator delete[](patag, R37PlacementTag{}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)::operator new(16, buf); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)::operator new(16, cbuf); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)::operator new<void>(16, static_cast<void*>(buf)); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    void* pc1 = R37ClassAllocDeclOnly::operator new(16); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    R37ClassAllocDeclOnly::operator delete(pc1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    void* pc2 = R37ClassAllocDeclOnly::operator new[](32); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    R37ClassAllocDeclOnly::operator delete[](pc2); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    void* pc3 = R37ClassAllocDeclOnly::operator new(16, static_cast<void*>(buf)); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    R37ClassAllocDeclOnly::operator delete(pc3, static_cast<void*>(buf)); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    void* pc4 = R37ClassAllocInlineBody::operator new(16); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    R37ClassAllocInlineBody::operator delete(pc4); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    R37DestroyingDelete* dd = nullptr;
    R37DestroyingDelete::operator delete(dd, std::destroying_delete); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    constexpr auto alloc_fn = static_cast<void* (*)(size_t)>(&::operator new);
    constexpr auto dealloc_fn = static_cast<void (*)(void*) noexcept>(&::operator delete);
    void* pind = alloc_fn(16); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    dealloc_fn(pind); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    void* pinv = std::invoke(alloc_fn, 16); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::invoke(dealloc_fn, pinv); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    void* pbi = __builtin_operator_new(16); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    __builtin_operator_delete(pbi); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    std::allocator<int> alloc;
    int* pstd = alloc.allocate(4); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    alloc.deallocate(pstd, 4); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    r37_helper_explicit_new(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    R37ExplicitDeleteDtor dtor_obj; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)dtor_obj;

    // Nested unsafe call inside reserved placement operator argument must still be caught.
    (void)::operator new(sizeof(int), ::operator new(16)); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

SAFECPP_SIGNAL_HANDLER void test_r37_signal_reserved_placement_ok(int) {
    alignas(int) char buf[32]{};
    void* vbuf = buf;

    void* p1 = ::operator new(sizeof(int), vbuf);
    void* p2 = ::operator new[](sizeof(int) * 2, vbuf);
    ::operator delete(p1, vbuf);
    ::operator delete[](p2, vbuf);

    int* q1 = ::new (vbuf) int(7);
    int* q2 = ::new (vbuf) int[2];
    (void)q1;
    (void)q2;

    constexpr auto place_new = static_cast<void* (*)(size_t, void*) noexcept>(&::operator new);
    constexpr auto place_del = static_cast<void (*)(void*, void*) noexcept>(&::operator delete);
    void* p3 = place_new(sizeof(int), vbuf);
    place_del(p3, vbuf);
    void* p4 = std::invoke(place_new, sizeof(int), vbuf);
    std::invoke(place_del, p4, vbuf);

    r37_helper_reserved_placement(vbuf);

    (void)sizeof(::operator new(16));
    (void)noexcept(::operator delete(nullptr));
    if consteval {
        void* pc = ::operator new(16);
        ::operator delete(pc);
    }
}

// ===========================================================================
// Round 38 regressions:
//   Track explicit `.operator=()` (CXXMemberCallExpr) and `std::invoke`
//   assignment calls identically to `=` (CXXOperatorCallExpr) for
//   std::unique_lock, std::shared_lock, guard-owning aggregates, std::thread,
//   std::jthread, and std::reference_wrapper.
// ===========================================================================

void test_r38_unique_lock_explicit_move_assign_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m), b;
    b.operator=(std::move(a));
    (void)b.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r38_shared_lock_explicit_move_assign_leak_bad(std::shared_mutex& m) {
    std::shared_lock<std::shared_mutex> a(m), b;
    b.operator=(std::move(a));
    (void)b.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r38_unique_lock_explicit_move_assign_double_lock_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m), b;
    b.operator=(std::move(a));
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void test_r38_unique_lock_explicit_move_assign_ok(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> a(m1), b;
    b.operator=(std::move(a));
    // b owns m1 and unlocks it at scope exit; a is empty.

    // Overwriting an already-locked guard unlocks the previously held mutex m2.
    std::unique_lock<std::mutex> c(m2);
    c.operator=(std::move(b));
    m2.lock();
    m2.unlock();
}

void test_r38_shared_lock_explicit_move_assign_ok(std::shared_mutex& m1, std::shared_mutex& m2) {
    std::shared_lock<std::shared_mutex> a(m1), b(m2);
    b.operator=(std::move(a));
    // m2 was unlocked by b.operator=, m1 is unlocked by ~b().
    m2.lock();
    m2.unlock();
}

void test_r38_unique_lock_explicit_self_move_ok(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    a.operator=(std::move(a));
}

void test_r38_unique_lock_explicit_self_move_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    a.operator=(std::move(a));
    (void)a.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r38_unique_lock_explicit_chain_rhs_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m), b, c;
    c.operator=(std::move(b.operator=(std::move(a))));
    (void)c.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r38_unique_lock_explicit_chain_rhs_ok(std::mutex& m) {
    std::unique_lock<std::mutex> a(m), b, c;
    c.operator=(std::move(b.operator=(std::move(a))));
}

void test_r38_unique_lock_explicit_chain_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m), b;
    (void)b.operator=(std::move(a)).release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r38_unique_lock_operator_chain_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m), b;
    (void)(b = std::move(a)).release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r38_unique_lock_explicit_chain_lhs_ok(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> a(m1), b, c(m2);
    (b.operator=(std::move(a))).operator=(std::move(c));
    // m1 was unlocked when b was overwritten by c; m2 is unlocked by ~b().
    m1.lock();
    m1.unlock();
}

void test_r38_unique_lock_explicit_temp_assign_ok(std::mutex& m) {
    std::unique_lock<std::mutex> b;
    b.operator=(std::unique_lock<std::mutex>(m));
}

void test_r38_unique_lock_explicit_temp_assign_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> b;
    b.operator=(std::unique_lock<std::mutex>(m));
    (void)b.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

using R38UniqueLockMoveAssign =
    std::unique_lock<std::mutex>& (std::unique_lock<std::mutex>::*)(
        std::unique_lock<std::mutex>&&) noexcept;

void test_r38_unique_lock_ptr_explicit_assign_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m), b;
    auto* pb = &b;
    pb->operator=(std::move(a));
    (void)b.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r38_unique_lock_pmf_explicit_assign_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m), b;
    constexpr auto pmf =
        static_cast<R38UniqueLockMoveAssign>(&std::unique_lock<std::mutex>::operator=);
    (b.*pmf)(std::move(a));
    (void)b.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r38_unique_lock_invoke_explicit_assign_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m), b;
    constexpr auto pmf =
        static_cast<R38UniqueLockMoveAssign>(&std::unique_lock<std::mutex>::operator=);
    std::invoke(pmf, b, std::move(a));
    (void)b.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r38_unique_lock_invoke_explicit_assign_ok(std::mutex& m) {
    std::unique_lock<std::mutex> a(m), b;
    constexpr auto pmf =
        static_cast<R38UniqueLockMoveAssign>(&std::unique_lock<std::mutex>::operator=);
    std::invoke(pmf, b, std::move(a));
}

void test_r38_unique_lock_pmf_chain_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m), b;
    constexpr auto pmf =
        static_cast<R38UniqueLockMoveAssign>(&std::unique_lock<std::mutex>::operator=);
    (void)(b.*pmf)(std::move(a)).release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r38_unique_lock_invoke_chain_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m), b;
    constexpr auto pmf =
        static_cast<R38UniqueLockMoveAssign>(&std::unique_lock<std::mutex>::operator=);
    (void)std::invoke(pmf, b, std::move(a)).release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r38_unique_lock_try_to_lock_explicit_move_assign_ok(std::mutex& m) {
    std::unique_lock<std::mutex> a(m, std::try_to_lock), b;
    b.operator=(std::move(a));
    if (b) {
        b.unlock();
    }
}

void test_r38_unique_lock_try_to_lock_explicit_move_assign_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m, std::try_to_lock), b;
    b.operator=(std::move(a));
    if (b) {
        (void)b.release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r38_shared_lock_explicit_chain_and_temp(std::shared_mutex& m1, std::shared_mutex& m2) {
    std::shared_lock<std::shared_mutex> a(m1), b, c;
    c.operator=(std::move(b.operator=(std::move(a))));

    std::shared_lock<std::shared_mutex> d;
    d.operator=(std::shared_lock<std::shared_mutex>(m2));
}

struct R38GuardHolder {
    std::unique_lock<std::mutex> lk;
};

void test_r38_member_explicit_move_assign_leak_bad(std::mutex& m) {
    R38GuardHolder h1{std::unique_lock<std::mutex>(m)}, h2{};
    h2.lk.operator=(std::move(h1.lk));
    (void)h2.lk.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r38_holder_explicit_move_assign_leak_bad(std::mutex& m) {
    R38GuardHolder h1{std::unique_lock<std::mutex>(m)}, h2{};
    h2.operator=(std::move(h1));
    (void)h2.lk.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r38_member_and_holder_explicit_move_assign_ok(std::mutex& m1, std::mutex& m2) {
    R38GuardHolder h1{std::unique_lock<std::mutex>(m1)}, h2{};
    h2.lk.operator=(std::move(h1.lk));

    R38GuardHolder h3{std::unique_lock<std::mutex>(m2)}, h4{};
    h4.operator=(std::move(h3));
}

void test_r38_lambda_explicit_move_assign_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    auto lam = [g = std::move(a)]() mutable {
        std::unique_lock<std::mutex> local;
        local.operator=(std::move(g));
        (void)local.release();
    };
    lam();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r38_lambda_explicit_move_assign_ok(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    auto lam = [g = std::move(a)]() mutable {
        std::unique_lock<std::mutex> local;
        local.operator=(std::move(g));
    };
    lam();
    m.lock();
    m.unlock();
}

void test_r38_thread_explicit_move_assign_bad() {
    int local = 42;
    std::thread t1([&local]() { (void)local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread t2;
    t2.operator=(std::move(t1));
    t2.detach();

    int local2 = 7;
    std::thread t3([&local2]() { (void)local2; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread t4;
    t4.operator=(std::move(t3)).detach();

    int local3 = 9;
    std::jthread jt1([&local3]() { (void)local3; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::jthread jt2;
    jt2.operator=(std::move(jt1));
    jt2.detach();
}

void test_r38_thread_explicit_move_assign_ok() {
    int local = 42;
    std::thread t1([&local]() { (void)local; });
    std::thread t2;
    t2.operator=(std::move(t1));
    t2.join();
}

void test_r38_ref_wrapper_explicit_assign_bad() {
    static int g_val = 1;
    int local = 2;
    auto rw = std::ref(g_val);
    rw.operator=(std::ref(local));
    std::thread([rw]() { (void)rw.get(); }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
}

// =========================================================================
// Round 39:
// Preserve guard ownership when binding an rvalue reference / forwarding
// reference unless the callee is proven to consume, transfer, or release it.
// =========================================================================

struct R39Holder {
    std::unique_lock<std::mutex> g;
};

struct R39Holder2 {
    std::unique_lock<std::mutex> g1;
    std::unique_lock<std::mutex> g2;
};

void r39_ext_holder(R39Holder&& h);
void r39_ext_lock(std::unique_lock<std::mutex>&& lk);

namespace {

template <class F>
void r39_inspect(F&& f) {
    (void)f;
}

template <class F>
void r39_fwd_inspect(F&& f) {
    r39_inspect(std::forward<F>(f));
}

void r39_inspect_holder_rref(R39Holder&& h) {
    (void)h;
}

void r39_inspect_lock_rref(std::unique_lock<std::mutex>&& lk) {
    (void)lk;
}

template <class F>
void r39_maybe_consume(F&& f, bool cond) {
    if (cond) {
        auto local = std::move(f);
        (void)local;
    }
}

void r39_take_only_g1(R39Holder2&& h) {
    auto lk = std::move(h.g1);
    (void)lk;
}

template <class F>
F r39_passthrough(F&& f) {
    return std::move(f);
}

template <class F>
F r39_passthrough_two_hop(F&& f) {
    auto l1 = std::move(f);
    auto l2 = std::move(l1);
    return l2;
}

template <class F>
void r39_take_val(F f) {
    (void)f;
}

template <class F>
void r39_consume(F&& f) {
    auto local = std::move(f);
    (void)local;
}

template <class F>
void r39_consume_two_hop(F&& f) {
    auto l1 = std::move(f);
    auto l2 = std::move(l1);
    (void)l2;
}

template <class F>
void r39_fwd_take_val(F&& f) {
    r39_take_val(std::forward<F>(f));
}

template <class F>
void r39_fwd_consume(F&& f) {
    r39_consume(std::forward<F>(f));
}

template <class F>
void r39_consume_both(F&& f, bool cond) {
    if (cond) {
        auto local = std::move(f);
        (void)local;
    } else {
        r39_take_val(std::move(f));
    }
}

struct R39InspectorCtor {
    template <class F>
    explicit R39InspectorCtor(F&& f) {
        (void)f;
    }
};

template <class F>
struct R39Box {
    F fn;
    explicit R39Box(F&& f) : fn(std::move(f)) {}
};

struct R39TransientCtor {
    template <class F>
    explicit R39TransientCtor(F&& f) {
        auto local = std::move(f);
        (void)local;
    }
};

void r39_submit_mof(std::move_only_function<void()> fn) {
    (void)fn;
}

}  // namespace

// --- Positive (must warn on double-lock) ---

// Exact Codex P2 reproducer: forwarding-reference inspect does not consume task.
void test_r39_codex_repro_inspect_rref_double_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m)] {};
    r39_inspect(std::move(task));
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r39_explicit_rref_and_generic_lambda_inspect_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m)] {};
    auto inspect_lam = [](auto&& f) { (void)f; };
    inspect_lam(std::move(task));
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r39_forward_and_cast_and_standalone_move_bad(std::mutex& m1,
                                                       std::mutex& m2,
                                                       std::mutex& m3) {
    auto t1 = [g = std::unique_lock<std::mutex>(m1)] {};
    r39_inspect(std::forward<decltype(t1)>(t1));
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();

    auto t2 = [g = std::unique_lock<std::mutex>(m2)] {};
    r39_inspect(static_cast<decltype(t2)&&>(t2));
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();

    auto t3 = [g = std::unique_lock<std::mutex>(m3)] {};
    (void)std::move(t3);
    m3.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m3.unlock();
}

void test_r39_fwd_inspect_and_maybe_consume_bad(std::mutex& m1, std::mutex& m2, bool cond) {
    auto t1 = [g = std::unique_lock<std::mutex>(m1)] {};
    r39_fwd_inspect(std::move(t1));
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();

    auto t2 = [g = std::unique_lock<std::mutex>(m2)] {};
    r39_maybe_consume(std::move(t2), cond);
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

void test_r39_shared_lock_capture_inspect_bad(std::shared_mutex& sm) {
    auto task = [g = std::shared_lock<std::shared_mutex>(sm)] {};
    r39_inspect(std::move(task));
    sm.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    sm.unlock();
}

void test_r39_holder_non_consuming_rref_and_ext_bad(std::mutex& m1,
                                                    std::mutex& m2,
                                                    std::mutex& m3,
                                                    std::mutex& m4) {
    R39Holder h1{std::unique_lock<std::mutex>(m1)};
    r39_inspect_holder_rref(std::move(h1));
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();

    R39Holder h2{std::unique_lock<std::mutex>(m2)};
    r39_ext_holder(std::move(h2));
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();

    R39Holder h3{std::unique_lock<std::mutex>(m3)};
    r39_inspect_lock_rref(std::move(h3.g));
    m3.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m3.unlock();

    std::unique_lock<std::mutex> lk(m4);
    r39_ext_lock(std::move(lk));
    m4.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m4.unlock();
}

void test_r39_partial_member_move_preserves_other_member_bad(std::mutex& m1, std::mutex& m2) {
    R39Holder2 h{std::unique_lock<std::mutex>(m1), std::unique_lock<std::mutex>(m2)};
    r39_take_only_g1(std::move(h));
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

void test_r39_ctors_passthrough_invoke_and_mof_alive_bad(std::mutex& m1,
                                                         std::mutex& m2,
                                                         std::mutex& m3,
                                                         std::mutex& m4,
                                                         std::mutex& m5,
                                                         std::mutex& m6) {
    auto t1 = [g = std::unique_lock<std::mutex>(m1)] {};
    R39InspectorCtor ins(std::move(t1));
    (void)ins;
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();

    auto t2 = [g = std::unique_lock<std::mutex>(m2)] {};
    R39Box<decltype(t2)> box(std::move(t2));
    (void)box;
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();

    auto t3 = [g = std::unique_lock<std::mutex>(m3)] {};
    auto t3_out = r39_passthrough(std::move(t3));
    (void)t3_out;
    m3.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m3.unlock();

    auto t4 = [g = std::unique_lock<std::mutex>(m4)] {};
    auto t4_out = r39_passthrough_two_hop(std::move(t4));
    (void)t4_out;
    m4.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m4.unlock();

    auto t5 = [g = std::unique_lock<std::mutex>(m5)] {};
    std::invoke(r39_inspect<decltype(t5)>, std::move(t5));
    m5.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m5.unlock();

    auto t6 = [g = std::unique_lock<std::mutex>(m6)] {};
    std::move_only_function<void()> fn(std::move(t6));
    (void)fn;
    m6.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m6.unlock();
}

void test_r39_lambda_body_non_consuming_lock_rref_bad(std::mutex& m) {
    auto task = [g = std::unique_lock<std::mutex>(m)]() mutable {
        r39_inspect_lock_rref(std::move(g));
    };
    task();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

// --- Negative (must remain warning-free) ---

void test_r39_consuming_sinks_and_transfers_clean_ok(std::mutex& m, bool cond) {
    // By-value sink genuinely moves task and destroys the parameter on return.
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        r39_take_val(std::move(task));
        m.lock();
        m.unlock();
    }

    // Consuming rvalue-ref callee moves f into a clean local destroyed on return.
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        r39_consume(std::move(task));
        m.lock();
        m.unlock();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        r39_consume_two_hop(std::move(task));
        m.lock();
        m.unlock();
    }

    // Forwarding wrappers to by-value and rvalue-ref consumers.
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        r39_fwd_take_val(std::move(task));
        m.lock();
        m.unlock();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        r39_fwd_consume(std::move(task));
        m.lock();
        m.unlock();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        r39_consume_both(std::move(task), cond);
        m.lock();
        m.unlock();
    }

    // Consuming generic lambda.
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        auto consumer_lam = [](auto&& f) {
            auto local = std::move(f);
            (void)local;
        };
        consumer_lam(std::move(task));
        m.lock();
        m.unlock();
    }

    // Transient-consuming ctor and inner-scoped member-storing box ctor.
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        R39TransientCtor tc(std::move(task));
        (void)tc;
        m.lock();
        m.unlock();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        {
            R39Box<decltype(task)> box(std::move(task));
            (void)box;
        }
        m.lock();
        m.unlock();
    }

    // Genuine move transfer via std::thread, std::jthread, std::async, and local move-ctor.
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        std::thread(std::move(task)).join();
        m.lock();
        m.unlock();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        std::jthread jt(std::move(task));
        (void)jt;
        m.lock();
        m.unlock();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        auto fut = std::async(std::launch::async, std::move(task));
        fut.get();
        m.lock();
        m.unlock();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        {
            auto task2 = std::move(task);
            (void)task2;
        }
        m.lock();
        m.unlock();
    }

    // std::move_only_function temporary sink, inner scope, and nullptr reset.
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        r39_submit_mof(std::move(task));
        m.lock();
        m.unlock();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        {
            std::move_only_function<void()> fn(std::move(task));
            (void)fn;
        }
        m.lock();
        m.unlock();
    }
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        std::move_only_function<void()> fn(std::move(task));
        fn = nullptr;
        m.lock();
        m.unlock();
    }

    // std::invoke forwarding to by-value sink.
    {
        auto task = [g = std::unique_lock<std::mutex>(m)] {};
        std::invoke(r39_take_val<decltype(task)>, std::move(task));
        m.lock();
        m.unlock();
    }

    // Guard-owning aggregate, member guard, and unique_lock consumed by rvalue-ref callee.
    {
        R39Holder h{std::unique_lock<std::mutex>(m)};
        r39_consume(std::move(h));
        m.lock();
        m.unlock();
    }
    {
        R39Holder h{std::unique_lock<std::mutex>(m)};
        r39_consume(std::move(h.g));
        m.lock();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> lk(m);
        r39_consume(std::move(lk));
        m.lock();
        m.unlock();
    }
}

// ============================================================================
// Round 40: Reference-capturing (const) lambda guard-effect propagation
// ============================================================================

struct R40Holder {
    std::unique_lock<std::mutex> g;
};

struct R40PairHolder {
    std::unique_lock<std::mutex> g1;
    std::unique_lock<std::mutex> g2;
};

// --- Positive (must warn on mutex leak / double lock) ---

void test_r40_ref_capture_explicit_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [&g] { g.release(); };
    drop();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_implicit_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [&] { g.release(); };
    drop();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_init_capture_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [&r = g] { r.release(); };
    drop();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_immediate_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    [&g] { g.release(); }();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_shared_lock_release_bad(std::shared_mutex& sm) {
    std::shared_lock<std::shared_mutex> g(sm);
    auto drop = [&g] { g.release(); };
    drop();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_copied_lambda_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [&g] { g.release(); };
    auto drop2 = drop;
    drop2();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_moved_lambda_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [&g] { g.release(); };
    auto drop2 = std::move(drop);
    drop2();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_invoke_var_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [&g] { g.release(); };
    std::invoke(drop);
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_invoke_ref_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [&g] { g.release(); };
    std::invoke(std::ref(drop));
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_invoke_cref_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [&g] { g.release(); };
    std::invoke(std::cref(drop));
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_invoke_pmf_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [&g] { g.release(); };
    std::invoke(&decltype(drop)::operator(), drop);
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_invoke_immediate_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    std::invoke([&g] { g.release(); });
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_ptr_init_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [p = &g] { p->release(); };
    drop();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_ptr_local_deref_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto* p = &g;
    auto drop = [p] { (*p).release(); };
    drop();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_refwrap_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [rw = std::ref(g)] { rw.get().release(); };
    drop();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_generic_lambda_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [&g](auto) { g.release(); };
    drop(0);
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_aggregate_ref_release_bad(std::mutex& m) {
    R40Holder h{std::unique_lock<std::mutex>(m)};
    auto drop = [&h] { h.g.release(); };
    drop();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_aggregate_ptr_release_bad(std::mutex& m) {
    R40Holder h{std::unique_lock<std::mutex>(m)};
    auto drop = [p = &h] { p->g.release(); };
    drop();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_member_init_release_bad(std::mutex& m) {
    R40Holder h{std::unique_lock<std::mutex>(m)};
    auto drop = [&r = h.g] { r.release(); };
    drop();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_array_release_bad(std::mutex& m) {
    std::array<std::unique_lock<std::mutex>, 1> arr{std::unique_lock<std::mutex>(m)};
    auto drop = [&arr] { arr[0].release(); };
    drop();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_double_lock_bad(std::mutex& m1, std::mutex& m2) {
    {
        std::unique_lock<std::mutex> g1(m1);
        auto relock = [&g1] { g1.lock(); };
        relock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    }
    {
        std::unique_lock<std::mutex> g2(m2, std::defer_lock);
        auto acq = [&g2] { g2.lock(); };
        acq();
        m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m2.unlock();
    }
}

void test_r40_ref_capture_move_out_and_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto steal = [&g] {
        auto u = std::move(g);
        u.release();
    };
    steal();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_conditional_release_bad(std::mutex& m, bool cond) {
    std::unique_lock<std::mutex> g(m);
    auto maybe_drop = [&g, cond] {
        if (cond) g.release();
    };
    maybe_drop();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_conditional_init_release_bad(std::mutex& m1,
                                                       std::mutex& m2,
                                                       bool cond) {
    std::unique_lock<std::mutex> g1(m1);
    std::unique_lock<std::mutex> g2(m2);
    auto drop = [&r = (cond ? g1 : g2)] { r.release(); };
    drop();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_mixed_byval_and_byref_const_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> g1(m1);
    std::unique_lock<std::mutex> g2(m2);
    auto fn = [a = std::move(g1), &g2]() {
        (void)a.owns_lock();
        g2.release();
    };
    fn();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_nested_lambda_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto outer = [&g] {
        auto inner = [&g] { g.release(); };
        inner();
    };
    outer();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_wrapper_lambda_byval_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [&g] { g.release(); };
    auto outer = [drop] { drop(); };
    outer();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_wrapper_lambda_byref_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [&g] { g.release(); };
    auto outer = [&drop] { drop(); };
    outer();
} // expected-warning {{mutex locked without matching unlock on exit path}}

template <typename F>
void r40_consume_and_invoke(F&& f) {
    auto local = std::move(f);
    local();
}

void test_r40_rvalue_param_const_ref_capture_release_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> g1(m1);
    std::unique_lock<std::mutex> g2(m2);
    auto fn = [a = std::move(g1), &g2]() { g2.release(); };
    r40_consume_and_invoke(std::move(fn));
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();
}

void test_r40_reassigned_refwrap_enclosing_double_lock_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> g1(m1);
    std::unique_lock<std::mutex> g2(m2);
    auto rw = std::ref(g1);
    rw = std::ref(g2);
    auto unl = [rw] { rw.get().unlock(); };
    unl();
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();
}

void test_r40_reassigned_refwrap_mutable_lambda_double_lock_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> g1(m1);
    std::unique_lock<std::mutex> g2(m2);
    auto unl = [rw = std::ref(g1), &g2]() mutable {
        rw = std::ref(g2);
        rw.get().unlock();
    };
    unl();
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();
}

void test_r40_reassigned_refwrap_mutable_lambda_release_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> g1(m1);
    std::unique_lock<std::mutex> g2(m2);
    auto rel = [rw = std::ref(g1), &g2]() mutable {
        rw = std::ref(g2);
        rw.get().release();
    };
    rel();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_outer_ref_capture_of_mutable_owning_lambda_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [a = std::move(g)]() mutable { a.release(); };
    auto outer = [&drop] { drop(); };
    outer();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_outer_ptr_capture_of_mutable_owning_lambda_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [a = std::move(g)]() mutable { a.release(); };
    auto outer = [p = &drop] { (*p)(); };
    outer();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_outer_invoke_of_mutable_owning_lambda_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [a = std::move(g)]() mutable { a.release(); };
    auto outer = [&drop] { std::invoke(drop); };
    outer();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_outer_byval_mutable_of_mutable_owning_lambda_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto drop = [a = std::move(g)]() mutable { a.release(); };
    auto outer = [d = std::move(drop)]() mutable { d(); };
    outer();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_swap_then_release_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> g1(m1);
    std::unique_lock<std::mutex> g2(m2, std::defer_lock);
    [&g1, &g2] {
        g1.swap(g2);
        g2.release();
    }();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_std_swap_then_release_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> g1(m1);
    std::unique_lock<std::mutex> g2(m2, std::defer_lock);
    [&g1, &g2] {
        std::swap(g1, g2);
        g2.release();
    }();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r40_ref_capture_move_assign_then_release_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> g1(m1);
    std::unique_lock<std::mutex> g2(m2, std::defer_lock);
    [&g1, &g2] {
        g2 = std::move(g1);
        g2.release();
    }();
} // expected-warning {{mutex locked without matching unlock on exit path}}

// --- Negative (must remain warning-free) ---

void test_r40_ref_capture_unlock_and_relock_clean_ok(std::mutex& m,
                                                     std::shared_mutex& sm,
                                                     bool cond) {
    // Explicit [&g] unlock avoids false double-lock on subsequent m.lock().
    {
        std::unique_lock<std::mutex> g(m);
        auto unl = [&g] { g.unlock(); };
        unl();
        m.lock();
        m.unlock();
    }

    // Implicit [&], init-capture [&r = g], pointer [p = &g], immediate, copied, std::invoke.
    {
        std::unique_lock<std::mutex> g(m);
        auto unl = [&] { g.unlock(); };
        unl();
        m.lock();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> g(m);
        auto unl = [&r = g] { r.unlock(); };
        unl();
        m.lock();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> g(m);
        auto unl = [p = &g] { p->unlock(); };
        unl();
        m.lock();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> g(m);
        [&g] { g.unlock(); }();
        m.lock();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> g(m);
        auto unl = [&g] { g.unlock(); };
        auto unl2 = unl;
        unl2();
        m.lock();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> g(m);
        auto unl = [&g] { g.unlock(); };
        std::invoke(unl);
        m.lock();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> g(m);
        auto unl = [&g] { g.unlock(); };
        std::invoke(std::cref(unl));
        m.lock();
        m.unlock();
    }

    // std::shared_lock unlock via reference capture.
    {
        std::shared_lock<std::shared_mutex> g(sm);
        auto unl = [&g] { g.unlock(); };
        unl();
        sm.lock();
        sm.unlock();
    }

    // Aggregate & array member unlock via reference capture (leaving sibling guard intact).
    {
        std::mutex m2;
        R40PairHolder h{std::unique_lock<std::mutex>(m), std::unique_lock<std::mutex>(m2)};
        auto unl = [&h] { h.g1.unlock(); };
        unl();
        m.lock();
        m.unlock();
    }
    {
        std::array<std::unique_lock<std::mutex>, 1> arr{std::unique_lock<std::mutex>(m)};
        auto unl = [&arr] { arr[0].unlock(); };
        unl();
        m.lock();
        m.unlock();
    }

    // Explicit manual unlock after release avoids leak.
    {
        std::unique_lock<std::mutex> g(m);
        auto rel = [&g] { g.release(); };
        rel();
        m.unlock();
    }

    // Lambda that would release, but is never invoked -> g still owns and unlocks cleanly.
    {
        std::unique_lock<std::mutex> g(m);
        auto rel_unused = [&g] { g.release(); };
        (void)rel_unused;
    }

    // Read-only const inspection does not drop ownership.
    {
        std::unique_lock<std::mutex> g(m);
        [&g] {
            (void)g.owns_lock();
            (void)static_cast<bool>(g);
        }();
    }

    // Move-out without release, move-assign empty, and swap with empty local unlock cleanly.
    {
        std::unique_lock<std::mutex> g(m);
        auto take = [&g] {
            auto u = std::move(g);
            (void)u;
        };
        take();
        m.lock();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> g(m);
        auto clear = [&g] { g = {}; };
        clear();
        m.lock();
        m.unlock();
    }
    {
        std::unique_lock<std::mutex> g(m);
        auto swp = [&g] {
            std::unique_lock<std::mutex> tmp;
            g.swap(tmp);
        };
        swp();
        m.lock();
        m.unlock();
    }

    // Conditional unlock inside lambda keeps path-sensitive ownership sound.
    {
        std::unique_lock<std::mutex> g(m);
        auto maybe_unl = [&g, cond] {
            if (cond) g.unlock();
        };
        maybe_unl();
        if (!g.owns_lock()) {
            m.lock();
            m.unlock();
        }
    }

    // Bool-returning try_lock through reference capture refines both branches.
    {
        std::unique_lock<std::mutex> g(m, std::defer_lock);
        auto try_acq = [&g] { return g.try_lock(); };
        if (try_acq()) {
            g.unlock();
        } else {
            m.lock();
            m.unlock();
        }
    }

    // Guard moved away before lambda invocation -> lambda sees empty guard, g2 unlocks cleanly.
    {
        std::unique_lock<std::mutex> g1(m);
        auto drop = [&g1] { g1.release(); };
        auto g2 = std::move(g1);
        drop();
        (void)g2;
    }

    // Const lambda with mixed by-value + by-ref preserves by-value ownership while unlocking ref.
    {
        std::mutex m2;
        std::unique_lock<std::mutex> g1(m);
        std::unique_lock<std::mutex> g2(m2);
        auto fn = [a = std::move(g1), &g2]() {
            (void)a.owns_lock();
            g2.unlock();
        };
        fn();
        m2.lock();
        m2.unlock();
    }

    // Unlock then re-lock inside reference-capturing lambda is clean.
    {
        std::unique_lock<std::mutex> g(m);
        [&g] {
            g.unlock();
            g.lock();
        }();
    }

    // Wrapper lambda that captures a releasing lambda but never invokes it is clean.
    {
        std::unique_lock<std::mutex> g(m);
        auto drop = [&g] { g.release(); };
        auto outer = [drop] { (void)drop; };
        outer();
    }

    // Wrapper lambda invoking an unlocking lambda unlocks cleanly before subsequent m.lock().
    {
        std::unique_lock<std::mutex> g(m);
        auto unl = [&g] { g.unlock(); };
        auto outer = [unl] { unl(); };
        outer();
        m.lock();
        m.unlock();
    }

    // Mixed by-value + by-ref const lambda releasing ref only leaks m2; unlocking m2 is clean.
    {
        std::mutex m2;
        std::unique_lock<std::mutex> g1(m);
        std::unique_lock<std::mutex> g2(m2);
        auto fn = [a = std::move(g1), &g2]() {
            (void)a.owns_lock();
            g2.release();
        };
        fn();
        m2.unlock();
    }

    // try_to_lock guard conditionally unlocked inside reference-capturing lambda is clean.
    {
        std::unique_lock<std::mutex> g(m, std::try_to_lock);
        [&g] {
            if (g.owns_lock()) g.unlock();
        }();
        m.lock();
        m.unlock();
    }

    // Unmutated local std::reference_wrapper captured by value unlocks cleanly.
    {
        std::unique_lock<std::mutex> g(m);
        auto rw = std::ref(g);
        auto unl = [rw] { rw.get().unlock(); };
        unl();
        m.lock();
        m.unlock();
    }

    // Outer lambda capturing a mutable by-value-owning lambda by ref and unlocking it is clean.
    {
        std::unique_lock<std::mutex> g(m);
        auto unl = [a = std::move(g)]() mutable { a.unlock(); };
        auto outer = [&unl] { unl(); };
        outer();
        m.lock();
        m.unlock();
    }

    // Outer lambda capturing a mutable by-value-owning lambda by ref without invoking it is clean.
    {
        std::unique_lock<std::mutex> g(m);
        auto drop = [a = std::move(g)]() mutable { a.release(); };
        auto outer = [&drop] { (void)drop; };
        outer();
    }

    // Swap or move-assign between two captured guards without release is clean.
    {
        std::mutex m2;
        std::unique_lock<std::mutex> g1(m);
        std::unique_lock<std::mutex> g2(m2, std::defer_lock);
        [&g1, &g2] { g1.swap(g2); }();
    }
    {
        std::mutex m2;
        std::unique_lock<std::mutex> g1(m);
        std::unique_lock<std::mutex> g2(m2, std::defer_lock);
        [&g1, &g2] { g2 = std::move(g1); }();
    }
}

// ============================================================================
// Round 41: std::exchange guard ownership transfer (and std::thread exchange)
// ============================================================================

struct R41Holder {
    std::unique_lock<std::mutex> g;
};

struct R41PairHolder {
    std::unique_lock<std::mutex> g1;
    std::unique_lock<std::mutex> g2;
};

// --- Positive (must warn on mutex leak / double lock / detached stack ref) ---

void test_r41_exchange_codex_repro_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    auto b = std::exchange(a, std::unique_lock<std::mutex>{});
    b.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_shared_lock_release_bad(std::shared_mutex& sm) {
    std::shared_lock<std::shared_mutex> a(sm);
    auto b = std::exchange(a, std::shared_lock<std::shared_mutex>{});
    b.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_member_guard_release_bad(std::mutex& m) {
    R41Holder h{std::unique_lock<std::mutex>(m)};
    auto b = std::exchange(h.g, {});
    b.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_member_guard_temp_release_bad(std::mutex& m) {
    R41Holder h{std::unique_lock<std::mutex>(m)};
    std::exchange(h.g, {}).release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_temp_result_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    std::exchange(a, {}).release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_move_replacement_old_release_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> a(m1);
    std::unique_lock<std::mutex> c(m2);
    auto b = std::exchange(a, std::move(c));
    b.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_move_replacement_double_lock_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> a(m1);
    std::unique_lock<std::mutex> c(m2);
    auto b = std::exchange(a, std::move(c));
    (void)b;
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

void test_r41_exchange_fresh_replacement_release_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> a(m1);
    auto b = std::exchange(a, std::unique_lock<std::mutex>(m2));
    (void)b;
    a.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_fresh_replacement_double_lock_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> a(m1);
    auto b = std::exchange(a, std::unique_lock<std::mutex>(m2));
    (void)b;
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

void test_r41_exchange_move_assign_result_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    std::unique_lock<std::mutex> b;
    b = std::exchange(a, {});
    b.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_brace_init_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    std::unique_lock<std::mutex> b{std::exchange(a, {})};
    b.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_std_move_result_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    std::unique_lock<std::mutex> b = std::move(std::exchange(a, {}));
    b.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_aggregate_release_bad(std::mutex& m) {
    R41Holder h1{std::unique_lock<std::mutex>(m)};
    auto h2 = std::exchange(h1, R41Holder{});
    h2.g.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_aggregate_temp_member_release_bad(std::mutex& m) {
    R41Holder h1{std::unique_lock<std::mutex>(m)};
    std::exchange(h1, R41Holder{}).g.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_aggregate_fresh_replacement_release_bad(std::mutex& m1, std::mutex& m2) {
    R41Holder h1{std::unique_lock<std::mutex>(m1)};
    auto h2 = std::exchange(h1, R41Holder{std::unique_lock<std::mutex>(m2)});
    (void)h2;
    h1.g.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_self_move_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    auto b = std::exchange(a, std::move(a));
    b.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_nested_release_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> a(m1);
    std::unique_lock<std::mutex> c(m2);
    auto b = std::exchange(a, std::exchange(c, {}));
    (void)b;
    a.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_lambda_ref_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    [&g] {
        auto b = std::exchange(g, {});
        b.release();
    }();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_lambda_ref_temp_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    [&g] { std::exchange(g, {}).release(); }();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_lambda_byval_release_bad(std::mutex& m) {
    auto fn = [g = std::unique_lock<std::mutex>(m)]() mutable {
        auto b = std::exchange(g, {});
        b.release();
    };
    fn();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_thread_detach_bad() {
    int x = 0;
    std::thread t([&x] { (void)x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto t2 = std::exchange(t, std::thread{});
    t2.detach();
}

void test_r41_exchange_thread_temp_detach_bad() {
    int x = 0;
    std::thread t([&x] { (void)x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::exchange(t, std::thread{}).detach();
}

void test_r41_exchange_thread_replacement_detach_bad() {
    int x = 0;
    std::thread t1([] {});
    std::thread t2([&x] { (void)x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto old = std::exchange(t1, std::move(t2));
    old.join();
    t1.detach();
}

void test_r41_exchange_self_reassign_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    a = std::exchange(a, {});
    a.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_try_to_lock_replacement_release_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> a(m1);
    auto b = std::exchange(a, std::unique_lock<std::mutex>(m2, std::try_to_lock));
    (void)b;
    if (a.owns_lock()) {
        a.release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_conditional_release_bad(std::mutex& m, bool cond) {
    std::unique_lock<std::mutex> a(m);
    if (cond) {
        auto b = std::exchange(a, {});
        b.release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r41_exchange_jthread_detach_bad() {
    int x = 0;
    std::jthread t([&x] { (void)x; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto t2 = std::exchange(t, std::jthread{});
    t2.detach();
}

// --- Negative (must stay warning-free) ---

std::unique_lock<std::mutex> test_r41_exchange_return_guard_ok(std::mutex& m) {
    std::unique_lock<std::mutex> a(m);
    return std::exchange(a, {});
}

void test_r41_exchange_clean_ok(std::mutex& m, std::mutex& m2, std::shared_mutex& sm) {
    // Both a and b go out of scope cleanly -> b unlocks m.
    {
        std::unique_lock<std::mutex> a(m);
        auto b = std::exchange(a, {});
        (void)b;
    }

    // Discarded temporary guard unlocks m at full-expression end -> no false double-lock.
    {
        std::unique_lock<std::mutex> a(m);
        (void)std::exchange(a, {});
        m.lock();
        m.unlock();
    }

    // Temporary .unlock() unlocks m cleanly.
    {
        std::unique_lock<std::mutex> a(m);
        std::exchange(a, {}).unlock();
        m.lock();
        m.unlock();
    }

    // Temporary .release()->unlock() unlocks m cleanly.
    {
        std::unique_lock<std::mutex> a(m);
        std::exchange(a, {}).release()->unlock();
        m.lock();
        m.unlock();
    }

    // Replacement with fresh lock cleanly unlocks m via b and m2 via a.
    {
        std::unique_lock<std::mutex> a(m);
        auto b = std::exchange(a, std::unique_lock<std::mutex>(m2));
        (void)b;
    }

    // Explicit manual unlock after release is clean.
    {
        std::unique_lock<std::mutex> a(m);
        auto b = std::exchange(a, {});
        b.release();
        m.unlock();
    }

    // std::shared_lock clean exchange + manual unlock_shared.
    {
        std::shared_lock<std::shared_mutex> a(sm);
        auto b = std::exchange(a, {});
        b.release();
        sm.unlock_shared();
    }

    // Self-exchange preserves clean single unlock without double-unlock.
    {
        std::unique_lock<std::mutex> a(m);
        auto b = std::exchange(a, std::move(a));
        (void)b;
    }
    {
        std::unique_lock<std::mutex> a(m);
        (void)std::exchange(a, std::move(a));
        m.lock();
        m.unlock();
    }

    // Swap-via-exchange idiom: b = std::exchange(a, std::move(b)).
    {
        std::unique_lock<std::mutex> a(m);
        std::unique_lock<std::mutex> b(m2);
        b = std::exchange(a, std::move(b));
    }

    // Move-assignment from std::exchange replacing an existing guard.
    {
        std::unique_lock<std::mutex> a(m);
        std::unique_lock<std::mutex> b(m2);
        b = std::exchange(a, {});
    }

    // Guard-owning aggregate exchange with fresh replacement.
    {
        R41Holder h1{std::unique_lock<std::mutex>(m)};
        auto h2 = std::exchange(h1, R41Holder{std::unique_lock<std::mutex>(m2)});
        (void)h2;
    }

    // Pair member exchange within same aggregate.
    {
        R41PairHolder p{std::unique_lock<std::mutex>(m), std::unique_lock<std::mutex>(m2)};
        auto old = std::exchange(p.g1, std::move(p.g2));
        (void)old;
    }

    // try_to_lock guard exchange preserves owns_lock() branch precision.
    {
        std::unique_lock<std::mutex> a(m, std::try_to_lock);
        auto b = std::exchange(a, {});
        if (b.owns_lock()) {
            b.release();
            m.unlock();
        }
    }
    {
        std::unique_lock<std::mutex> a(m);
        auto b = std::exchange(a, std::unique_lock<std::mutex>(m2, std::try_to_lock));
        (void)b;
        if (a.owns_lock()) {
            a.release();
            m2.unlock();
        }
    }

    // Self-reassign from std::exchange preserves clean ownership.
    {
        std::unique_lock<std::mutex> a(m);
        a = std::exchange(a, {});
    }

    // Guard-owning std::move_only_function discarded exchange unlocks m cleanly.
    {
        std::move_only_function<void()> fn([g = std::unique_lock<std::mutex>(m)] {});
        (void)std::exchange(fn, nullptr);
        m.lock();
        m.unlock();
    }

    // Lambda ref-capture clean exchange unlocks m before subsequent m.lock().
    {
        std::unique_lock<std::mutex> g(m);
        [&g] { auto b = std::exchange(g, {}); (void)b; }();
        m.lock();
        m.unlock();
    }

    // std::thread exchange moves thread to t2 (joined); detaching emptied t is not a stack escape.
    {
        int x = 0;
        std::thread t([&x] { (void)x; });
        auto t2 = std::exchange(t, std::thread{});
        t.detach();
        t2.join();
    }
}

// ===========================================================================
// Round 42 regressions:
//   (1) PRRT_kwDOWaTJHM7KhktO: apply Send/Sync transfer checks to converted
//       target argument type in std::invoke / std::invoke_r, retaining source
//       provenance only when the conversion can preserve a borrow or payload.
//   (2) PRRT_kwDOWaTJHM7KhktU: directly recognize out-of-line standard
//       condition-variable and concurrency primitive operations in signal
//       handlers without depending on visible library definitions.
// ===========================================================================

// --- Issue 1: Send/Sync checks on converted argument types ---

struct SAFECPP_NOT_SEND R42LocalOnly {
    int x = 0;
    operator int() const { return x; }
    operator bool() const { return x != 0; }
};

struct SAFECPP_NOT_SEND R42LocalOnlyPtrMember {
    int x = 0;
    operator int*() { return &x; }
};

struct SAFECPP_NOT_SEND R42LocalOnlyPtrHolder {
    int* p = nullptr;
    operator int*() const { return p; }
};

struct SAFECPP_NOT_SEND R42LocalOnlyView {
    int x = 0;
    operator std::basic_string_view<char>() const { return {}; }
    operator std::span<int>() const { return {}; }
};

struct SAFECPP_NOT_SYNC R42NotSync {
    int x = 0;
    operator int() const { return x; }
};

struct SAFECPP_NOT_SEND R42LocalOnlyToNotSyncPtr {
    R42NotSync* p = nullptr;
    operator R42NotSync*() const { return p; }
};

struct R42SendTarget {
    int v = 0;
    R42SendTarget(const R42LocalOnly& h) : v(h.x) {}
};

struct SAFECPP_NOT_SEND R42BadTarget {
    int fd = 0;
    R42BadTarget(int x) : fd(x) {}
};

struct R42BorrowRef {
    const int& r;
    R42BorrowRef(const R42LocalOnly& h) : r(h.x) {}
};

struct R42BorrowPtr {
    const int* p;
    R42BorrowPtr(const R42LocalOnly& h) : p(&h.x) {}
};

struct R42BaseSend {
    int x = 0;
};

struct SAFECPP_NOT_SEND R42DerivedNotSend : R42BaseSend {
    int* p = nullptr;
};

struct R42BaseWithPtr {
    int* bp = nullptr;
};

struct SAFECPP_NOT_SEND R42DerivedNotSendWithPtr : R42BaseWithPtr {
    int fd = 0;
};

SAFECPP_SPAWN_THREAD void r42_spawn_int(int) {}
SAFECPP_SPAWN_THREAD void r42_spawn_bool(bool) {}
SAFECPP_SPAWN_THREAD void r42_spawn_local_val(R42LocalOnly) {}
SAFECPP_SPAWN_THREAD void r42_spawn_local_cref(const R42LocalOnly&) {}
SAFECPP_SPAWN_THREAD void r42_spawn_ns_cref(const R42NotSync&) {}
SAFECPP_SPAWN_THREAD void r42_spawn_target(R42SendTarget) {}
SAFECPP_SPAWN_THREAD void r42_spawn_bad_target(R42BadTarget) {}
SAFECPP_SPAWN_THREAD void r42_spawn_int_ptr(int*) {}
SAFECPP_SPAWN_THREAD void r42_spawn_ns_ptr(R42NotSync*) {}
SAFECPP_SPAWN_THREAD void r42_spawn_void_ptr(void*) {}
SAFECPP_SPAWN_THREAD void r42_spawn_sv(std::basic_string_view<char>) {}
SAFECPP_SPAWN_THREAD void r42_spawn_span(std::span<int>) {}
SAFECPP_SPAWN_THREAD void r42_spawn_borrow_ref(R42BorrowRef) {}
SAFECPP_SPAWN_THREAD void r42_spawn_borrow_ptr(R42BorrowPtr) {}
SAFECPP_SPAWN_THREAD void r42_spawn_base(R42BaseSend) {}
SAFECPP_SPAWN_THREAD void r42_spawn_base_ptr(R42BaseWithPtr) {}
SAFECPP_SPAWN_THREAD void r42_spawn_any(std::any) {}
SAFECPP_SPAWN_THREAD void r42_spawn_fn(std::function<void()>) {}
SAFECPP_SPAWN_THREAD void r42_spawn_sp_base(std::shared_ptr<R42BaseSend>) {}
SAFECPP_SPAWN_THREAD void r42_spawn_up_base(std::unique_ptr<R42BaseSend>) {}

static int g_r42_int = 7;
static R42LocalOnly g_r42_local{};
static R42LocalOnlyPtrMember g_r42_ptr_member{};
static R42LocalOnlyView g_r42_view{};
static R42NotSync g_r42_ns{};

void test_r42_converted_arg_ok() {
    int local = 0;
    R42LocalOnly h{};
    R42NotSync ns{};
    R42DerivedNotSend d{};
    d.p = &local;

    // Only the converted scalar/value crosses the thread boundary -> no NotSend.
    r42_spawn_int(h);
    std::invoke(&r42_spawn_int, h);
    std::invoke_r<void>(&r42_spawn_int, h);
    std::invoke(&r42_spawn_bool, h);
    std::invoke(&r42_spawn_int, ns);
    std::invoke(&r42_spawn_bool, &local);
    std::invoke(&r42_spawn_bool, &g_r42_ns);

    // Converting constructor to Send value type.
    r42_spawn_target(h);
    std::invoke(&r42_spawn_target, h);

    // Slicing DerivedNotSend to non-borrowing BaseSend drops non-Send & pointer field.
    r42_spawn_base(d);
    std::invoke(&r42_spawn_base, d);
    std::invoke(&r42_spawn_base, std::ref(d));
    auto rw_d = std::ref(d);
    std::invoke(&r42_spawn_base, rw_d);

    // Global LocalOnly converting to pointer / view / borrow struct.
    r42_spawn_int_ptr(g_r42_ptr_member);
    std::invoke(&r42_spawn_int_ptr, g_r42_ptr_member);
    std::invoke(&r42_spawn_sv, g_r42_view);
    std::invoke(&r42_spawn_span, g_r42_view);
    r42_spawn_borrow_ref(g_r42_local);
    std::invoke(&r42_spawn_borrow_ref, g_r42_local);
    r42_spawn_borrow_ptr(g_r42_local);
    std::invoke(&r42_spawn_borrow_ptr, g_r42_local);

    // Local pointer-holder pointing to global (direct and flow-sensitively overwritten).
    R42LocalOnlyPtrHolder ok_holder{&g_r42_int};
    r42_spawn_int_ptr(ok_holder);
    std::invoke(&r42_spawn_int_ptr, ok_holder);
    R42LocalOnlyPtrHolder flow_holder{&local};
    flow_holder.p = &g_r42_int;
    r42_spawn_int_ptr(flow_holder);
    std::invoke(&r42_spawn_int_ptr, flow_holder);

    // Global NotSend shared by const ref is Sync; nullptr shares nothing.
    std::invoke(&r42_spawn_local_cref, g_r42_local);
    std::invoke(&r42_spawn_local_cref, std::cref(g_r42_local));
    std::invoke(&r42_spawn_ns_ptr, nullptr);
}

void test_r42_converted_arg_bad() {
    int local = 0;
    R42LocalOnly h{};

    // Unconverted NotSend argument still diagnosed.
    std::invoke(&r42_spawn_local_val, h); // expected-warning {{non-Send type transferred across thread boundary}}
    std::invoke(&r42_spawn_local_val, std::ref(h)); // expected-warning {{non-Send type transferred across thread boundary}}
    auto rw_h = std::ref(h);
    std::invoke(&r42_spawn_local_val, rw_h); // expected-warning {{non-Send type transferred across thread boundary}}

    // std::thread / std::async decay-copy LocalOnly across the boundary before conversion.
    {
        std::thread t(r42_spawn_int, h); // expected-warning {{non-Send type transferred across thread boundary}}
        t.join();
    }
    (void)std::async(std::launch::async, r42_spawn_int, h); // expected-warning {{non-Send type transferred across thread boundary}}

    // Converted target itself is NotSend.
    r42_spawn_bad_target(42); // expected-warning {{non-Send type transferred across thread boundary}}
    std::invoke(&r42_spawn_bad_target, 42); // expected-warning {{non-Send type transferred across thread boundary}}

    // Reference binding to local LocalOnly or global NotSync.
    std::invoke(&r42_spawn_local_cref, h); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r42_spawn_ns_cref, g_r42_ns); // expected-warning {{non-Sync type shared across thread boundary}}

    // LocalOnly converting to pointer borrowing local storage (StackAddr, not NotSend).
    R42LocalOnlyPtrMember local_pm{};
    r42_spawn_int_ptr(local_pm); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r42_spawn_int_ptr, local_pm); // expected-warning {{stack address or local reference passed across thread boundary}}

    R42LocalOnlyPtrHolder bad_holder{&local};
    r42_spawn_int_ptr(bad_holder); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r42_spawn_int_ptr, bad_holder); // expected-warning {{stack address or local reference passed across thread boundary}}

    // LocalOnly converting to NotSync* -> NotSync (not NotSend).
    R42LocalOnlyToNotSyncPtr ns_ptr_conv{&g_r42_ns};
    std::invoke(&r42_spawn_ns_ptr, ns_ptr_conv); // expected-warning {{non-Sync type shared across thread boundary}}

    // LocalOnly converting to view / borrowing struct from local -> StackAddr (not NotSend).
    R42LocalOnlyView local_vc{};
    std::invoke(&r42_spawn_sv, local_vc); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r42_spawn_span, local_vc); // expected-warning {{stack address or local reference passed across thread boundary}}
    r42_spawn_borrow_ref(h); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r42_spawn_borrow_ref, h); // expected-warning {{stack address or local reference passed across thread boundary}}
    r42_spawn_borrow_ptr(h); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r42_spawn_borrow_ptr, h); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Slicing DerivedNotSendWithPtr into borrowing BaseWithPtr preserves StackAddr (not NotSend).
    R42DerivedNotSendWithPtr dp{};
    dp.bp = &local;
    std::invoke(&r42_spawn_base_ptr, dp); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Pointer type-erasure preserves NotSync pointee borrow.
    std::invoke(&r42_spawn_void_ptr, &g_r42_ns); // expected-warning {{non-Sync type shared across thread boundary}}

    // Type-erasing std::any / std::function / shared_ptr / unique_ptr upcast preserves payload checks.
    std::invoke(&r42_spawn_any, h); // expected-warning {{non-Send type transferred across thread boundary}}
    std::invoke(&r42_spawn_fn, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r42_spawn_fn, [h] { (void)h; }); // expected-warning {{non-Send type transferred across thread boundary}}
    std::shared_ptr<R42DerivedNotSend> sp_d{};
    std::invoke(&r42_spawn_sp_base, sp_d); // expected-warning {{non-Send type transferred across thread boundary}}
    std::unique_ptr<R42DerivedNotSend> up_d{};
    std::invoke(&r42_spawn_up_base, std::move(up_d)); // expected-warning {{non-Send type transferred across thread boundary}}
}

// --- Issue 2: Condition-variable and standard concurrency ops in signal handlers ---

static std::mutex g_r42_mtx;
static std::condition_variable g_r42_cv;
static std::condition_variable_any g_r42_cva;
static std::counting_semaphore<4> g_r42_sem{0};
static std::binary_semaphore g_r42_bsem{0};
static std::latch g_r42_latch{1};
static std::barrier g_r42_barrier{1};
static std::once_flag g_r42_once;
static std::thread g_r42_thr;
static std::jthread g_r42_jthr;
static std::stop_source g_r42_stop{std::nostopstate};
static std::promise<int> g_r42_prom;
static std::future<int> g_r42_fut;
static std::shared_future<int> g_r42_sfut;
static std::packaged_task<void()> g_r42_ptask;
static std::atomic<int> g_r42_atom{0};
static std::atomic_flag g_r42_aflag{};
static volatile int g_r42_flag = 0;

struct R42CvHolder {
    std::condition_variable cv;
};

void r42_helper_notify_cv() { g_r42_cv.notify_one(); }

void r42_registered_cv_handler(int) {
    g_r42_cv.notify_all(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void test_r42_register_cv_signal_handler() {
    (void)signal(2, &r42_registered_cv_handler);
}

SAFECPP_SIGNAL_HANDLER void test_r42_signal_concurrency_bad(int) {
    // std::condition_variable (out-of-line decls, direct / PMF / std::invoke / helper)
    g_r42_cv.notify_one(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_cv.notify_all(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    constexpr auto kNotifyOne = &std::condition_variable::notify_one;
    ((&g_r42_cv)->*kNotifyOne)(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::invoke(&std::condition_variable::notify_all, g_r42_cv); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    r42_helper_notify_cv(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // std::condition_variable_any
    g_r42_cva.notify_one(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_cva.notify_all(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Condition-variable construction, destruction, wrapper member, placement-new, explicit dtor
    {
        std::condition_variable local_cv; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        (void)local_cv;
    }
    {
        std::condition_variable local_cv2{}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        (void)local_cv2;
    }
    {
        R42CvHolder holder; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        (void)holder;
    }
    alignas(std::condition_variable) char cv_buf[sizeof(std::condition_variable)]{};
    auto* pcv = new (static_cast<void*>(cv_buf)) std::condition_variable(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    pcv->~condition_variable(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // std::counting_semaphore / std::binary_semaphore
    g_r42_sem.release(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_sem.acquire(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r42_sem.try_acquire(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r42_sem.try_acquire_for(1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r42_sem.try_acquire_until(1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_bsem.release(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_bsem.acquire(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // std::latch
    g_r42_latch.count_down(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_latch.wait(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_latch.arrive_and_wait(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // std::barrier
    auto tok = g_r42_barrier.arrive(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_barrier.wait(std::move(tok)); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_barrier.arrive_and_wait(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_barrier.arrive_and_drop(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // std::call_once
    std::call_once(g_r42_once, [] {}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // std::thread / std::jthread / std::stop_source / std::stop_callback
    g_r42_thr.join(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_thr.detach(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_jthr.join(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_jthr.detach(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r42_jthr.request_stop(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r42_stop.request_stop(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    {
        std::stop_callback<void (*)()> cb(g_r42_stop, +[] {}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        (void)cb;
    }

    // std::promise / std::future / std::shared_future / std::packaged_task / std::async
    g_r42_prom.set_value(1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_prom.set_exception(nullptr); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r42_fut.get(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_fut.wait(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r42_fut.wait_for(1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r42_fut.wait_until(1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r42_sfut.get(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_sfut.wait(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r42_sfut.wait_for(1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r42_sfut.wait_until(1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_ptask(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

SAFECPP_SIGNAL_HANDLER void test_r42_signal_wait_and_exit_bad(int) {
    std::unique_lock<std::mutex> lk(g_r42_mtx); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_cv.wait(lk); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r42_cv.wait_for(lk, 1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r42_cv.wait_until(lk, 1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r42_cva.wait(lk); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r42_cva.wait_for(lk, 1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r42_cva.wait_until(lk, 1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::notify_all_at_thread_exit(g_r42_cv, std::move(lk)); // expected-warning 2 {{call to non-async-signal-safe operation inside signal handler}}
}

SAFECPP_SIGNAL_HANDLER void test_r42_signal_async_safe_ok(int sig) {
    g_r42_flag = sig;
    g_r42_atom.store(sig, std::memory_order_release);
    int cur = g_r42_atom.load(std::memory_order_acquire);
    (void)g_r42_atom.fetch_add(1, std::memory_order_relaxed);
    (void)g_r42_atom.compare_exchange_weak(cur, cur + 1, std::memory_order_acq_rel,
                                           std::memory_order_acquire);
    (void)g_r42_atom.compare_exchange_strong(cur, cur + 1, std::memory_order_acq_rel,
                                             std::memory_order_acquire);
    std::atomic_signal_fence(std::memory_order_seq_cst);
    (void)g_r42_aflag.test_and_set(std::memory_order_acq_rel);
    g_r42_aflag.clear(std::memory_order_release);
    (void)g_r42_latch.try_wait();
    (void)g_r42_stop.stop_requested();
    const char ch = 'x';
    (void)write(2, &ch, 1);
    if (sig == 0) {
        _exit(1);
    }
}

// ===========================================================================
// Round 43 regressions:
//   (1) Preserve local-stack provenance (both direct `this` storage and
//       indirect pointer/reference/view/reference_wrapper member taint)
//       through reference-returning conversion operators in direct calls,
//       CFG reference/pointer provenance, and std::invoke / std::invoke_r.
//   (2) Check Sync/Send and stack provenance on the converted referent of a
//       reference-returning conversion operator rather than on the local proxy
//       itself in std::invoke / std::invoke_r.
// ===========================================================================

static int g_r43_int = 42;
static int g_r43_arr[2] = {1, 2};

struct R43Base {
    int x = 0;
};

struct SAFECPP_NOT_SYNC R43NotSyncTarget {
    int x = 0;
};
static R43NotSyncTarget g_r43_ns_target{};

struct R43Holder {
    int value = 0;
    operator int&() { return value; }
};

struct R43DerivedHolder : R43Holder {};

template <class T>
struct R43GenHolder {
    T value{};
    operator T&() { return value; }
};

struct R43TemplConvHolder {
    int value = 0;
    template <class T>
    operator T&() {
        return value;
    }
};

struct R43TemplConvProxy {
    template <class T>
    operator T&() const {
        return g_r43_int;
    }
};

struct R43SubHolder {
    R43Base base{};
    operator R43Base&() { return (*this).base; }
};

struct R43ArrHolder {
    int arr[2]{};
    operator int&() { return arr[0]; }
};

struct R43StdArrHolder {
    std::array<int, 2> arr{};
    operator int&() { return arr[0]; }
};

struct R43RvalHolder {
    int value = 0;
    operator int&&() { return std::move(value); }
};

struct R43RvalProxy {
    operator int&&() const { return std::move(g_r43_int); }
};

struct R43PtrHolder {
    int* ptr = nullptr;
    operator int&() const { return *ptr; }
};

struct R43RefHolder {
    int& ref;
    operator int&() const { return ref; }
};

struct R43RwHolder {
    std::reference_wrapper<int> rw;
    operator int&() const { return rw.get(); }
};

struct R43SpanHolder {
    std::span<int> s;
    operator int&() const { return s[0]; }
};

struct R43PtrRefHolder {
    int* p = nullptr;
    operator int*&() { return p; }
};

struct R43GlobalProxy {
    operator int&() const { return g_r43_int; }
};

struct SAFECPP_NOT_SYNC R43NotSyncProxy {
    operator int&() const { return g_r43_int; }
};

struct SAFECPP_NOT_SEND R43NotSendProxy {
    operator int&() const { return g_r43_int; }
};

struct R43ProxyToNotSync {
    operator R43NotSyncTarget&() const { return g_r43_ns_target; }
};

struct R43OpaqueProxy {
    operator int&() const;
};

struct R43ConstMismatchProxy {
    int value = 0;
    operator int&() { return value; }
    operator int() const { return g_r43_int; }
};

struct R43ValProxy {
    operator int() const { return g_r43_int; }
};

struct SAFECPP_NOT_SYNC R43NotSyncValProxy {
    operator int() const { return g_r43_int; }
};

struct SAFECPP_NOT_SYNC R43NotSyncHolder {
    int value = 0;
    operator int&() { return value; }
};

struct SAFECPP_NOT_SYNC R43DerivedNotSync : R43Base {};
static R43DerivedNotSync g_r43_derived_ns{};
struct R43ProxyToDerivedNotSync {
    operator R43DerivedNotSync&() const { return g_r43_derived_ns; }
};

static std::shared_ptr<R43NotSyncTarget> g_r43_sp_ns{};
struct R43ProxyToSpNotSync {
    operator std::shared_ptr<R43NotSyncTarget>&() const { return g_r43_sp_ns; }
};

struct R43Inner {
    int x = 0;
};
static R43Inner g_r43_inner{};
struct R43IndirectMemberPtrHolder {
    R43Inner* p = nullptr;
    operator int&() const { return p->x; }
};
struct R43IndirectMemberRefHolder {
    R43Inner& r;
    operator int&() const { return r.x; }
};
struct R43LocalAliasHolder {
    int value = 0;
    operator int&() {
        int& r = value;
        return r;
    }
};
struct R43LocalPtrDerefHolder {
    int value = 0;
    operator int&() {
        int* p = &value;
        return *p;
    }
};
struct R43RefQualProxy {
    int value = 0;
    operator const int&() const& { return value; }
    operator const int&() && { return g_r43_int; }
};

template <class Derived>
struct R43CrtpBase {
    operator int&() { return static_cast<Derived*>(this)->value; }
};
struct R43CrtpHolder : R43CrtpBase<R43CrtpHolder> {
    int value = 0;
};

struct R43GetterHolder {
    int value = 0;
    int& get() { return value; }
    operator int&() { return get(); }
};

struct R43GetterProxy {
    int& get() const { return g_r43_int; }
    operator int&() const { return get(); }
};

struct R43DataDerefHolder {
    int value = 0;
    int* data() { return &value; }
    operator int&() { return *data(); }
};

struct R43HolderWithUnusedPtr {
    int* p = nullptr;
    int value = 0;
    operator int&() { return value; }
};
static R43HolderWithUnusedPtr g_r43_hwp{};

SAFECPP_SPAWN_THREAD void r43_spawn_int_ref(int&) {}
SAFECPP_SPAWN_THREAD void r43_spawn_const_int_ref(const int&) {}
SAFECPP_SPAWN_THREAD void r43_spawn_rval_int_ref(int&&) {}
SAFECPP_SPAWN_THREAD void r43_spawn_int_ptr(int*) {}
SAFECPP_SPAWN_THREAD void r43_spawn_ptr_ref(int*&) {}
SAFECPP_SPAWN_THREAD void r43_spawn_base_ref(R43Base&) {}
SAFECPP_SPAWN_THREAD void r43_spawn_ns_ref(R43NotSyncTarget&) {}
SAFECPP_SPAWN_THREAD void r43_spawn_sp_ns_ref(std::shared_ptr<R43NotSyncTarget>&) {}

static R43Holder g_r43_holder{};
static R43DerivedHolder g_r43_dholder{};
static R43GenHolder<int> g_r43_gholder{};
static R43TemplConvHolder g_r43_tholder{};
static R43SubHolder g_r43_sub_holder{};
static R43ArrHolder g_r43_arr_holder{};
static R43StdArrHolder g_r43_std_arr_holder{};
static R43RvalHolder g_r43_rval_holder{};
static R43PtrRefHolder g_r43_ptr_ref_holder{&g_r43_int};
static R43NotSyncValProxy g_r43_ns_val_proxy{};
static R43NotSyncHolder g_r43_ns_holder{};

void test_r43_ref_conversion_ok() {
    int local = 0;

    // Global holders borrowing `this` storage are safe directly, via CFG alias, and via std::invoke.
    r43_spawn_int_ref(g_r43_holder);
    std::invoke(&r43_spawn_int_ref, g_r43_holder);
    std::invoke_r<void>(&r43_spawn_int_ref, g_r43_holder);
    r43_spawn_const_int_ref(g_r43_holder);
    std::invoke(&r43_spawn_const_int_ref, g_r43_holder);
    int& gr = g_r43_holder;
    r43_spawn_int_ref(gr);
    int* gp = &static_cast<int&>(g_r43_holder);
    r43_spawn_int_ptr(gp);
    r43_spawn_int_ref(g_r43_dholder);
    std::invoke(&r43_spawn_int_ref, g_r43_dholder);
    r43_spawn_int_ref(g_r43_gholder);
    std::invoke(&r43_spawn_int_ref, g_r43_gholder);
    r43_spawn_int_ref(g_r43_tholder);
    std::invoke(&r43_spawn_int_ref, g_r43_tholder);
    r43_spawn_base_ref(g_r43_sub_holder);
    std::invoke(&r43_spawn_base_ref, g_r43_sub_holder);
    r43_spawn_int_ref(g_r43_arr_holder);
    std::invoke(&r43_spawn_int_ref, g_r43_arr_holder);
    r43_spawn_int_ref(g_r43_std_arr_holder);
    std::invoke(&r43_spawn_int_ref, g_r43_std_arr_holder);
    r43_spawn_rval_int_ref(g_r43_rval_holder);
    std::invoke(&r43_spawn_rval_int_ref, g_r43_rval_holder);
    r43_spawn_int_ref(g_r43_ns_holder);
    std::invoke(&r43_spawn_int_ref, g_r43_ns_holder);

    // Local proxies returning global storage (including NotSync/NotSend proxies, temporaries,
    // template conversion ops, rvalue-ref proxies, and opaque declarations).
    R43GlobalProxy p{};
    r43_spawn_int_ref(p);
    std::invoke(&r43_spawn_int_ref, p);
    std::invoke_r<void>(&r43_spawn_int_ref, p);
    r43_spawn_const_int_ref(p);
    std::invoke(&r43_spawn_const_int_ref, p);
    r43_spawn_int_ref(R43GlobalProxy{});
    std::invoke(&r43_spawn_int_ref, R43GlobalProxy{});

    R43NotSyncProxy nsp{};
    r43_spawn_int_ref(nsp);
    std::invoke(&r43_spawn_int_ref, nsp);
    r43_spawn_const_int_ref(nsp);
    std::invoke(&r43_spawn_const_int_ref, nsp);

    R43NotSendProxy nsendp{};
    r43_spawn_int_ref(nsendp);
    std::invoke(&r43_spawn_int_ref, nsendp);

    R43TemplConvProxy tp{};
    r43_spawn_int_ref(tp);
    std::invoke(&r43_spawn_int_ref, tp);

    R43RvalProxy rp{};
    r43_spawn_rval_int_ref(rp);
    std::invoke(&r43_spawn_rval_int_ref, rp);
    r43_spawn_const_int_ref(rp);
    std::invoke(&r43_spawn_const_int_ref, rp);

    R43OpaqueProxy op{};
    r43_spawn_int_ref(op);
    std::invoke(&r43_spawn_int_ref, op);

    // Local pointer/ref/reference_wrapper/span holders pointing to global storage.
    R43PtrHolder ph_ok{&g_r43_int};
    r43_spawn_int_ref(ph_ok);
    std::invoke(&r43_spawn_int_ref, ph_ok);
    int& phr = ph_ok;
    r43_spawn_int_ref(phr);
    r43_spawn_int_ref(R43PtrHolder{&g_r43_int});
    std::invoke(&r43_spawn_int_ref, R43PtrHolder{&g_r43_int});

    R43PtrHolder ph_flow{&local};
    ph_flow.ptr = &g_r43_int;
    r43_spawn_int_ref(ph_flow);
    std::invoke(&r43_spawn_int_ref, ph_flow);
    int& phfr = ph_flow;
    r43_spawn_int_ref(phfr);

    R43RefHolder rh_ok{g_r43_int};
    r43_spawn_int_ref(rh_ok);
    std::invoke(&r43_spawn_int_ref, rh_ok);

    R43RwHolder rwh_ok{std::ref(g_r43_int)};
    r43_spawn_int_ref(rwh_ok);
    std::invoke(&r43_spawn_int_ref, rwh_ok);

    R43SpanHolder sh_ok{std::span<int>{g_r43_arr, 2}};
    r43_spawn_int_ref(sh_ok);
    std::invoke(&r43_spawn_int_ref, sh_ok);

    R43IndirectMemberPtrHolder imph_ok{&g_r43_inner};
    r43_spawn_int_ref(imph_ok);
    std::invoke(&r43_spawn_int_ref, imph_ok);

    R43IndirectMemberRefHolder imrh_ok{g_r43_inner};
    r43_spawn_int_ref(imrh_ok);
    std::invoke(&r43_spawn_int_ref, imrh_ok);

    r43_spawn_const_int_ref(R43RefQualProxy{});
    std::invoke(&r43_spawn_const_int_ref, R43RefQualProxy{});

    R43GetterProxy gp_helper{};
    r43_spawn_int_ref(gp_helper);
    std::invoke(&r43_spawn_int_ref, gp_helper);

    // Global holder with unrelated local-tainted pointer field: operator int&() returns value,
    // not *p, so no false positive.
    g_r43_hwp.p = &local;
    r43_spawn_int_ref(g_r43_hwp);
    std::invoke(&r43_spawn_int_ref, g_r43_hwp);
    g_r43_hwp.p = &g_r43_int;

    // Global PtrRefHolder pointing to global storage.
    g_r43_ptr_ref_holder.p = &g_r43_int;
    r43_spawn_ptr_ref(g_r43_ptr_ref_holder);
    std::invoke(&r43_spawn_ptr_ref, g_r43_ptr_ref_holder);
}

void test_r43_ref_conversion_bad() {
    int local = 0;
    int local_arr[2] = {3, 4};

    // Local Holder borrowing `this->value` escapes across direct calls, CFG refs/ptrs/rw,
    // temporaries, and std::invoke / std::invoke_r.
    R43Holder h{};
    r43_spawn_int_ref(h); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, h); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke_r<void>(&r43_spawn_int_ref, h); // expected-warning {{stack address or local reference passed across thread boundary}}
    r43_spawn_const_int_ref(h); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_const_int_ref, h); // expected-warning {{stack address or local reference passed across thread boundary}}
    int& hr = h;
    r43_spawn_int_ref(hr); // expected-warning {{stack address or local reference passed across thread boundary}}
    int* hp = &static_cast<int&>(h);
    r43_spawn_int_ptr(hp); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto hrw = std::ref(static_cast<int&>(h));
    r43_spawn_int_ref(hrw); // expected-warning {{stack address or local reference passed across thread boundary}}
    r43_spawn_int_ref(R43Holder{}); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, R43Holder{}); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Inherited, template, base-subobject, array, std::array, and rvalue-ref holders.
    R43DerivedHolder dh{};
    r43_spawn_int_ref(dh); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, dh); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43GenHolder<int> gh{};
    r43_spawn_int_ref(gh); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, gh); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43TemplConvHolder th{};
    r43_spawn_int_ref(th); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, th); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43SubHolder subh{};
    r43_spawn_base_ref(subh); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_base_ref, subh); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43ArrHolder arrh{};
    r43_spawn_int_ref(arrh); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, arrh); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43StdArrHolder sarrh{};
    r43_spawn_int_ref(sarrh); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, sarrh); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43RvalHolder rvh{};
    r43_spawn_rval_int_ref(rvh); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_rval_int_ref, rvh); // expected-warning {{stack address or local reference passed across thread boundary}}
    r43_spawn_const_int_ref(rvh); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_const_int_ref, rvh); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Indirect pointer/ref/reference_wrapper/span holders carrying local stack taint.
    R43PtrHolder ph_bad{&local};
    r43_spawn_int_ref(ph_bad); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, ph_bad); // expected-warning {{stack address or local reference passed across thread boundary}}
    int& phbr = ph_bad;
    r43_spawn_int_ref(phbr); // expected-warning {{stack address or local reference passed across thread boundary}}
    r43_spawn_int_ref(R43PtrHolder{&local}); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, R43PtrHolder{&local}); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43PtrHolder ph_flow_bad{&g_r43_int};
    ph_flow_bad.ptr = &local;
    r43_spawn_int_ref(ph_flow_bad); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, ph_flow_bad); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43RefHolder rh_bad{local};
    r43_spawn_int_ref(rh_bad); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, rh_bad); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43RwHolder rwh_bad{std::ref(local)};
    r43_spawn_int_ref(rwh_bad); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, rwh_bad); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43SpanHolder sh_bad{std::span<int>{local_arr, 2}};
    r43_spawn_int_ref(sh_bad); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, sh_bad); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43Inner local_inner{};
    R43IndirectMemberPtrHolder imph_bad{&local_inner};
    r43_spawn_int_ref(imph_bad); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, imph_bad); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43IndirectMemberRefHolder imrh_bad{local_inner};
    r43_spawn_int_ref(imrh_bad); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, imrh_bad); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43LocalAliasHolder lah{};
    r43_spawn_int_ref(lah); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, lah); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43LocalPtrDerefHolder lpdh{};
    r43_spawn_int_ref(lpdh); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, lpdh); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43RefQualProxy rqp{};
    r43_spawn_const_int_ref(rqp); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_const_int_ref, rqp); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43CrtpHolder crtp_h{};
    r43_spawn_int_ref(crtp_h); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, crtp_h); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43GetterHolder gh_helper{};
    r43_spawn_int_ref(gh_helper); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, gh_helper); // expected-warning {{stack address or local reference passed across thread boundary}}

    R43DataDerefHolder ddh{};
    r43_spawn_int_ref(ddh); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, ddh); // expected-warning {{stack address or local reference passed across thread boundary}}

    // PtrRefHolder: local holder borrows stack storage of `p`; global holder with local pointee
    // still escapes local stack via the pointer referent.
    R43PtrRefHolder prh_local{&g_r43_int};
    r43_spawn_ptr_ref(prh_local); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_ptr_ref, prh_local); // expected-warning {{stack address or local reference passed across thread boundary}}
    g_r43_ptr_ref_holder.p = &local;
    r43_spawn_ptr_ref(g_r43_ptr_ref_holder); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_ptr_ref, g_r43_ptr_ref_holder); // expected-warning {{stack address or local reference passed across thread boundary}}
    g_r43_ptr_ref_holder.p = &g_r43_int;

    // Plain proxy returning NotSyncTarget& to global: warns ONLY NotSync (no false StackAddr).
    R43ProxyToNotSync pns{};
    r43_spawn_ns_ref(pns); // expected-warning {{non-Sync type shared across thread boundary}}
    std::invoke(&r43_spawn_ns_ref, pns); // expected-warning {{non-Sync type shared across thread boundary}}

    R43ProxyToDerivedNotSync pdns{};
    r43_spawn_base_ref(pdns); // expected-warning {{non-Sync type shared across thread boundary}}
    std::invoke(&r43_spawn_base_ref, pdns); // expected-warning {{non-Sync type shared across thread boundary}}

    R43ProxyToSpNotSync pspns{};
    r43_spawn_sp_ns_ref(pspns); // expected-warning {{non-Sync type shared across thread boundary}}
    std::invoke(&r43_spawn_sp_ns_ref, pspns); // expected-warning {{non-Sync type shared across thread boundary}}

    // NotSyncHolder returning int& to its own local field: warns ONLY StackAddr (no false NotSync).
    R43NotSyncHolder nsh{};
    r43_spawn_int_ref(nsh); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_int_ref, nsh); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Value-returning conversion op (or const-mismatched ref op) materializes temporary -> StackAddr only.
    R43ValProxy vp{};
    r43_spawn_const_int_ref(vp); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_const_int_ref, vp); // expected-warning {{stack address or local reference passed across thread boundary}}

    const R43ConstMismatchProxy cm{};
    r43_spawn_const_int_ref(cm); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_const_int_ref, cm); // expected-warning {{stack address or local reference passed across thread boundary}}

    r43_spawn_const_int_ref(g_r43_ns_val_proxy); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r43_spawn_const_int_ref, g_r43_ns_val_proxy); // expected-warning {{stack address or local reference passed across thread boundary}}
}

// ===========================================================================
// Round 44 regressions:
//   Select the actual conversion operator overload (via instantiated
//   std::invoke AST inspection and C++ overload resolution ranking, including
//   implicit-object cv/ref-qualification, second standard conversion rank,
//   and template vs non-template tie-breaking) before applying provenance or
//   Sync checks.
// ===========================================================================

static int g_r44_int = 99;
static int g_r44_arr[2] = {10, 20};
static std::span<int> g_r44_span{g_r44_arr, 2};

struct R44Base {
    int x = 0;
};
struct SAFECPP_NOT_SYNC R44DerivedNotSync : R44Base {};
static R44Base g_r44_base{};
static R44DerivedNotSync g_r44_derived_ns{};

struct R44Proxy {
    int member = 0;
    operator int&() { return g_r44_int; }
    operator const int&() const { return member; }
};

struct R44RevProxy {
    int member = 0;
    operator int&() { return member; }
    operator const int&() const { return g_r44_int; }
};

struct R44NotSyncConstProxy {
    operator R44Base&() { return g_r44_base; }
    operator const R44DerivedNotSync&() const { return g_r44_derived_ns; }
};

struct R44PtrProxy {
    int member = 0;
    operator int*() { return &g_r44_int; }
    operator const int*() const { return &member; }
};

struct R44RevPtrProxy {
    int member = 0;
    operator int*() { return &member; }
    operator const int*() const { return &g_r44_int; }
};

struct R44PtrMemberProxy {
    int* ptr = nullptr;
    operator int*() { return &g_r44_int; }
    operator const int*() const { return ptr; }
};

struct R44SameConstPtrProxy {
    int member = 0;
    operator int*() const { return const_cast<int*>(&member); }
    operator const int*() const { return &g_r44_int; }
};

struct R44SameConstPtrProxyBad {
    int member = 0;
    operator int*() const { return &g_r44_int; }
    operator const int*() const { return &member; }
};

struct R44RefQualProxy {
    int member = 0;
    operator int&() & { return g_r44_int; }
    operator int&() && { return member; }
};

struct R44ConstRefQualProxy {
    int member = 0;
    operator const int&() const& { return member; }
    operator const int&() const&& { return g_r44_int; }
};

struct R44BaseConv {
    operator int&() { return g_r44_int; }
};
struct R44DerivedConv : R44BaseConv {
    int member = 0;
    operator const int&() const { return member; }
};

struct R44ExactBaseVsDerived {
    R44DerivedNotSync member{};
    operator const R44Base&() const { return g_r44_base; }
    operator const R44DerivedNotSync&() const { return member; }
};

struct R44SpanRefProxy {
    std::span<int> ms;
    operator std::span<int>&() { return g_r44_span; }
    operator const std::span<int>&() const { return ms; }
};

struct R44VolProxy {
    int member = 0;
    operator int&() { return g_r44_int; }
    operator const int&() volatile { return const_cast<const int&>(member); }
};

struct R44TmplVsNonTmplProxy {
    int member = 0;
    operator int&() const { return g_r44_int; }
    template <class T>
    operator T&() const {
        return member;
    }
};

SAFECPP_SPAWN_THREAD void r44_spawn_cref(const int&) {}
SAFECPP_SPAWN_THREAD void r44_spawn_cbase_ref(const R44Base&) {}
SAFECPP_SPAWN_THREAD void r44_spawn_cptr(const int*) {}
SAFECPP_SPAWN_THREAD void r44_spawn_span_val(std::span<int>) {}

struct R44Executor {
    SAFECPP_SPAWN_THREAD void spawn_cref(const int&) {}
};
struct R44Functor {
    SAFECPP_SPAWN_THREAD void operator()(const int&) const {}
};

void test_r44_conversion_overload_selection_ok() {
    int local = 0;
    int local_arr[2] = {3, 4};

    // Non-const proxy selects non-const operator int&() (global), not const operator const int&() const (member).
    R44Proxy p{};
    r44_spawn_cref(p);
    std::invoke(&r44_spawn_cref, p);
    std::invoke_r<void>(&r44_spawn_cref, p);
    std::invoke(std::ref(r44_spawn_cref), p);

    R44Executor exec{};
    std::invoke(&R44Executor::spawn_cref, exec, p);
    R44Functor fn{};
    std::invoke(fn, p);

    // Reversed: const proxy selects const overload (global).
    const R44RevProxy crp{};
    r44_spawn_cref(crp);
    std::invoke(&r44_spawn_cref, crp);

    // Non-const proxy selects Sync base ref overload, not const NotSync derived ref overload.
    R44NotSyncConstProxy nsp{};
    r44_spawn_cbase_ref(nsp);
    std::invoke(&r44_spawn_cbase_ref, nsp);

    // By-value pointer conversion overloads (non-const beats const; exact pointee cv beats qual conv).
    R44PtrProxy pp{};
    r44_spawn_cptr(pp);
    std::invoke(&r44_spawn_cptr, pp);

    const R44RevPtrProxy crpp{};
    r44_spawn_cptr(crpp);
    std::invoke(&r44_spawn_cptr, crpp);

    R44PtrMemberProxy pmp{&local};
    r44_spawn_cptr(pmp);
    std::invoke(&r44_spawn_cptr, pmp);

    const R44SameConstPtrProxy scpp{};
    r44_spawn_cptr(scpp);
    std::invoke(&r44_spawn_cptr, scpp);

    // Ref-qualified conversion overloads (& vs && and const& vs const&&).
    R44RefQualProxy rqp{};
    r44_spawn_cref(rqp);
    std::invoke(&r44_spawn_cref, rqp);

    const R44ConstRefQualProxy crqp{};
    r44_spawn_cref(std::move(crqp));
    std::invoke(&r44_spawn_cref, std::move(crqp));

    // Inherited non-const base conversion op beats derived const conversion op on non-const receiver.
    R44DerivedConv dc{};
    r44_spawn_cref(dc);
    std::invoke(&r44_spawn_cref, dc);

    // Exact Base& beats Derived& when implicit-object cv matches.
    R44ExactBaseVsDerived ebd{};
    r44_spawn_cbase_ref(ebd);
    std::invoke(&r44_spawn_cbase_ref, ebd);

    // Reference-returning view conversion: non-const selects global span.
    R44SpanRefProxy srp{std::span<int>{local_arr, 2}};
    r44_spawn_span_val(srp);
    std::invoke(&r44_spawn_span_val, srp);

    // Non-volatile beats volatile on non-volatile receiver.
    R44VolProxy vp{};
    r44_spawn_cref(vp);
    std::invoke(&r44_spawn_cref, vp);

    // Non-template conversion op beats template conversion op.
    R44TmplVsNonTmplProxy tvnt{};
    r44_spawn_cref(tvnt);
    std::invoke(&r44_spawn_cref, tvnt);
}

void test_r44_conversion_overload_selection_bad() {
    int local = 0;
    int local_arr[2] = {3, 4};

    // Const proxy selects const operator const int&() const (member) -> StackAddr.
    const R44Proxy cp{};
    r44_spawn_cref(cp); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r44_spawn_cref, cp); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke_r<void>(&r44_spawn_cref, cp); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(std::ref(r44_spawn_cref), cp); // expected-warning {{stack address or local reference passed across thread boundary}}

    R44Proxy p{};
    const R44Proxy& p_cref = p;
    r44_spawn_cref(p_cref); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r44_spawn_cref, p_cref); // expected-warning {{stack address or local reference passed across thread boundary}}
    r44_spawn_cref(std::as_const(p)); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r44_spawn_cref, std::as_const(p)); // expected-warning {{stack address or local reference passed across thread boundary}}

    R44Executor exec{};
    std::invoke(&R44Executor::spawn_cref, exec, cp); // expected-warning {{stack address or local reference passed across thread boundary}}
    R44Functor fn{};
    std::invoke(fn, cp); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Reversed: non-const proxy selects non-const overload (member) -> StackAddr.
    R44RevProxy rp{};
    r44_spawn_cref(rp); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r44_spawn_cref, rp); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Const proxy selects const NotSync derived ref overload -> NotSync.
    const R44NotSyncConstProxy cnsp{};
    r44_spawn_cbase_ref(cnsp); // expected-warning {{non-Sync type shared across thread boundary}}
    std::invoke(&r44_spawn_cbase_ref, cnsp); // expected-warning {{non-Sync type shared across thread boundary}}

    // Pointer conversion overloads selecting member/local-forwarding overload -> StackAddr.
    const R44PtrProxy cpp{};
    r44_spawn_cptr(cpp); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r44_spawn_cptr, cpp); // expected-warning {{stack address or local reference passed across thread boundary}}

    R44RevPtrProxy rpp{};
    r44_spawn_cptr(rpp); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r44_spawn_cptr, rpp); // expected-warning {{stack address or local reference passed across thread boundary}}

    const R44PtrMemberProxy cpmp{&local};
    r44_spawn_cptr(cpmp); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r44_spawn_cptr, cpmp); // expected-warning {{stack address or local reference passed across thread boundary}}

    const R44SameConstPtrProxyBad scppb{};
    r44_spawn_cptr(scppb); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r44_spawn_cptr, scppb); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Ref-qualified conversion overloads selecting member overload -> StackAddr.
    R44RefQualProxy rqp{};
    r44_spawn_cref(std::move(rqp)); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r44_spawn_cref, std::move(rqp)); // expected-warning {{stack address or local reference passed across thread boundary}}
    r44_spawn_cref(R44RefQualProxy{}); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r44_spawn_cref, R44RefQualProxy{}); // expected-warning {{stack address or local reference passed across thread boundary}}

    const R44ConstRefQualProxy crqp{};
    r44_spawn_cref(crqp); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r44_spawn_cref, crqp); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Const derived proxy selects derived const conversion op (member) -> StackAddr.
    const R44DerivedConv cdc{};
    r44_spawn_cref(cdc); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r44_spawn_cref, cdc); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Const span-ref proxy selects local-backed span member -> StackAddr.
    const R44SpanRefProxy csrp{std::span<int>{local_arr, 2}};
    r44_spawn_span_val(csrp); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r44_spawn_span_val, csrp); // expected-warning {{stack address or local reference passed across thread boundary}}

    // Volatile receiver selects volatile overload (member) -> StackAddr.
    volatile R44VolProxy vvp{};
    r44_spawn_cref(vvp); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::invoke(&r44_spawn_cref, vvp); // expected-warning {{stack address or local reference passed across thread boundary}}
}

// ===========================================================================
// Round 45 regressions:
//   Preserve separate subobject identities (mutex, owner_path) for guards
//   inside arrays, aggregates, and lambda captures that refer to the same
//   mutex, across member operations, moves, swaps, std::exchange, CFG joins,
//   and scope-exit destruction.
// ===========================================================================

struct R45RecursivePair {
    std::unique_lock<std::recursive_mutex> a;
    std::unique_lock<std::recursive_mutex> b;
};

struct R45NestedRecursive {
    std::unique_lock<std::recursive_mutex> inner[2];
};

void test_r45_recursive_array_elem0_release_leak_bad(std::recursive_mutex& rm) {
    std::unique_lock<std::recursive_mutex> g[] = {
        std::unique_lock<std::recursive_mutex>(rm),
        std::unique_lock<std::recursive_mutex>(rm),
    };
    (void)g[0].release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_recursive_array_elem1_release_leak_bad(std::recursive_mutex& rm) {
    std::unique_lock<std::recursive_mutex> g[] = {
        std::unique_lock<std::recursive_mutex>(rm),
        std::unique_lock<std::recursive_mutex>(rm),
    };
    (void)g[1].release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_recursive_std_array_elem0_release_leak_bad(std::recursive_mutex& rm) {
    std::array<std::unique_lock<std::recursive_mutex>, 2> g = {
        std::unique_lock<std::recursive_mutex>(rm),
        std::unique_lock<std::recursive_mutex>(rm),
    };
    (void)g[0].release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_recursive_struct_field_release_leak_bad(std::recursive_mutex& rm) {
    R45RecursivePair p{
        std::unique_lock<std::recursive_mutex>(rm),
        std::unique_lock<std::recursive_mutex>(rm),
    };
    (void)p.a.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_recursive_nested_array_release_leak_bad(std::recursive_mutex& rm) {
    R45NestedRecursive n{{
        std::unique_lock<std::recursive_mutex>(rm),
        std::unique_lock<std::recursive_mutex>(rm),
    }};
    (void)n.inner[0].release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_recursive_array_move_out_elem_release_leak_bad(std::recursive_mutex& rm) {
    std::unique_lock<std::recursive_mutex> g[] = {
        std::unique_lock<std::recursive_mutex>(rm),
        std::unique_lock<std::recursive_mutex>(rm),
    };
    auto u = std::move(g[0]);
    (void)u.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_recursive_array_exchange_elem_release_leak_bad(std::recursive_mutex& rm) {
    std::unique_lock<std::recursive_mutex> g[] = {
        std::unique_lock<std::recursive_mutex>(rm),
        std::unique_lock<std::recursive_mutex>(rm),
    };
    (void)std::exchange(g[0], {}).release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_recursive_array_ref_lambda_release_leak_bad(std::recursive_mutex& rm) {
    std::unique_lock<std::recursive_mutex> g[] = {
        std::unique_lock<std::recursive_mutex>(rm),
        std::unique_lock<std::recursive_mutex>(rm),
    };
    [&g] { (void)g[0].release(); }();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_recursive_val_lambda_capture_release_leak_bad(std::recursive_mutex& rm) {
    auto fn = [a = std::unique_lock<std::recursive_mutex>(rm),
               b = std::unique_lock<std::recursive_mutex>(rm)]() mutable {
        (void)a.release();
    };
    fn();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_recursive_temp_val_lambda_capture_release_leak_bad(std::recursive_mutex& rm) {
    [a = std::unique_lock<std::recursive_mutex>(rm),
     b = std::unique_lock<std::recursive_mutex>(rm)]() mutable {
        (void)a.release();
    }();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_recursive_moved_struct_field_release_leak_bad(std::recursive_mutex& rm) {
    R45RecursivePair p{
        std::unique_lock<std::recursive_mutex>(rm),
        std::unique_lock<std::recursive_mutex>(rm),
    };
    auto p2 = std::move(p);
    (void)p2.a.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_recursive_swapped_struct_field_release_leak_bad(std::recursive_mutex& rm) {
    R45RecursivePair p1{
        std::unique_lock<std::recursive_mutex>(rm),
        std::unique_lock<std::recursive_mutex>(rm),
    };
    R45RecursivePair p2{};
    std::swap(p1, p2);
    (void)p2.a.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_recursive_branch_release_one_leak_bad(std::recursive_mutex& rm, bool cond) {
    std::unique_lock<std::recursive_mutex> g[] = {
        std::unique_lock<std::recursive_mutex>(rm),
        std::unique_lock<std::recursive_mutex>(rm),
    };
    if (cond) {
        (void)g[0].release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_recursive_branch_release_both_unlock_one_leak_bad(std::recursive_mutex& rm,
                                                                bool cond) {
    std::unique_lock<std::recursive_mutex> g[] = {
        std::unique_lock<std::recursive_mutex>(rm),
        std::unique_lock<std::recursive_mutex>(rm),
    };
    if (cond) {
        (void)g[0].release();
        (void)g[1].release();
        rm.unlock();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_recursive_branch_unlock_one_release_other_leak_bad(std::recursive_mutex& rm,
                                                                 bool cond) {
    std::unique_lock<std::recursive_mutex> g[] = {
        std::unique_lock<std::recursive_mutex>(rm),
        std::unique_lock<std::recursive_mutex>(rm),
    };
    if (cond) {
        g[0].unlock();
        (void)g[1].release();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_shared_array_same_mutex_double_lock_bad(std::shared_mutex& sm) {
    std::shared_lock<std::shared_mutex> s[] = {
        std::shared_lock<std::shared_mutex>(sm),
        std::shared_lock<std::shared_mutex>(sm), // expected-warning {{double lock of non-recursive mutex on same path}}
    };
    (void)s;
}

void test_r45_shared_array_same_mutex_defer_release_leak_bad(std::shared_mutex& sm) {
    std::shared_lock<std::shared_mutex> s[] = {
        std::shared_lock<std::shared_mutex>(sm),
        std::shared_lock<std::shared_mutex>(sm, std::defer_lock),
    };
    (void)s[0].release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_shared_array_same_mutex_handoff_release_leak_bad(std::shared_mutex& sm) {
    std::shared_lock<std::shared_mutex> s[] = {
        std::shared_lock<std::shared_mutex>(sm),
        std::shared_lock<std::shared_mutex>(sm, std::defer_lock),
    };
    s[0].unlock();
    s[1].lock();
    (void)s[1].release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_shared_array_distinct_release_leak_bad(std::shared_mutex& sm1,
                                                     std::shared_mutex& sm2) {
    std::shared_lock<std::shared_mutex> s[] = {
        std::shared_lock<std::shared_mutex>(sm1),
        std::shared_lock<std::shared_mutex>(sm2),
    };
    (void)s[0].release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_nonrec_array_same_mutex_handoff_release_leak_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g[] = {
        std::unique_lock<std::mutex>(m),
        std::unique_lock<std::mutex>(m, std::defer_lock),
    };
    g[0].unlock();
    g[1].lock();
    (void)g[1].release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r45_same_mutex_subobject_guards_ok(std::recursive_mutex& rm,
                                             std::shared_mutex& sm1,
                                             std::shared_mutex& sm2,
                                             std::mutex& m,
                                             bool cond,
                                             int idx) {
    // Normal scope exit unlocks both recursive acquisitions cleanly.
    {
        std::unique_lock<std::recursive_mutex> g[] = {
            std::unique_lock<std::recursive_mutex>(rm),
            std::unique_lock<std::recursive_mutex>(rm),
        };
        (void)g;
    }

    // Manual unlock balances released g[0]; g[1] unlocks at scope exit.
    {
        std::unique_lock<std::recursive_mutex> g[] = {
            std::unique_lock<std::recursive_mutex>(rm),
            std::unique_lock<std::recursive_mutex>(rm),
        };
        (void)g[0].release();
        rm.unlock();
    }

    // Chained g[0].release()->unlock() balances g[0]; g[1] unlocks at scope exit.
    {
        std::unique_lock<std::recursive_mutex> g[] = {
            std::unique_lock<std::recursive_mutex>(rm),
            std::unique_lock<std::recursive_mutex>(rm),
        };
        g[0].release()->unlock();
    }

    // g[0].unlock() unlocks once; g[1] unlocks once at scope exit.
    {
        std::unique_lock<std::recursive_mutex> g[] = {
            std::unique_lock<std::recursive_mutex>(rm),
            std::unique_lock<std::recursive_mutex>(rm),
        };
        g[0].unlock();
    }

    // Re-locking g[0] after unlocking balances cleanly at scope exit.
    {
        std::unique_lock<std::recursive_mutex> g[] = {
            std::unique_lock<std::recursive_mutex>(rm),
            std::unique_lock<std::recursive_mutex>(rm),
        };
        g[0].unlock();
        g[0].lock();
    }

    // std::array normal exit and balanced release.
    {
        std::array<std::unique_lock<std::recursive_mutex>, 2> g = {
            std::unique_lock<std::recursive_mutex>(rm),
            std::unique_lock<std::recursive_mutex>(rm),
        };
        (void)g;
    }
    {
        std::array<std::unique_lock<std::recursive_mutex>, 2> g = {
            std::unique_lock<std::recursive_mutex>(rm),
            std::unique_lock<std::recursive_mutex>(rm),
        };
        (void)g[0].release();
        rm.unlock();
    }

    // Struct pair normal exit, move, swap, and balanced release.
    {
        R45RecursivePair p{
            std::unique_lock<std::recursive_mutex>(rm),
            std::unique_lock<std::recursive_mutex>(rm),
        };
        auto p2 = std::move(p);
        (void)p2.a.release();
        rm.unlock();
    }
    {
        R45RecursivePair p1{
            std::unique_lock<std::recursive_mutex>(rm),
            std::unique_lock<std::recursive_mutex>(rm),
        };
        R45RecursivePair p2{};
        std::swap(p1, p2);
    }

    // Move out element, exchange element, and ref/value lambdas balanced cleanly.
    {
        std::unique_lock<std::recursive_mutex> g[] = {
            std::unique_lock<std::recursive_mutex>(rm),
            std::unique_lock<std::recursive_mutex>(rm),
        };
        auto u = std::move(g[0]);
        (void)u.release();
        rm.unlock();
    }
    {
        std::unique_lock<std::recursive_mutex> g[] = {
            std::unique_lock<std::recursive_mutex>(rm),
            std::unique_lock<std::recursive_mutex>(rm),
        };
        (void)std::exchange(g[0], {}).release();
        rm.unlock();
    }
    {
        std::unique_lock<std::recursive_mutex> g[] = {
            std::unique_lock<std::recursive_mutex>(rm),
            std::unique_lock<std::recursive_mutex>(rm),
        };
        [&g] { (void)g[0].release(); }();
        rm.unlock();
    }
    {
        auto fn = [a = std::unique_lock<std::recursive_mutex>(rm),
                   b = std::unique_lock<std::recursive_mutex>(rm)]() mutable {
            (void)a.release();
        };
        fn();
        rm.unlock();
    }
    {
        [a = std::unique_lock<std::recursive_mutex>(rm),
         b = std::unique_lock<std::recursive_mutex>(rm)]() mutable {
            (void)a.release();
        }();
        rm.unlock();
    }

    // Branching CFG join clean cases.
    {
        std::unique_lock<std::recursive_mutex> g[] = {
            std::unique_lock<std::recursive_mutex>(rm),
            std::unique_lock<std::recursive_mutex>(rm),
        };
        if (cond) {
            g[0].unlock();
        }
    }
    {
        std::unique_lock<std::recursive_mutex> g[] = {
            std::unique_lock<std::recursive_mutex>(rm),
            std::unique_lock<std::recursive_mutex>(rm),
        };
        if (cond) {
            (void)g[0].release();
            rm.unlock();
        }
    }
    {
        std::unique_lock<std::recursive_mutex> g[] = {
            std::unique_lock<std::recursive_mutex>(rm),
            std::unique_lock<std::recursive_mutex>(rm),
        };
        if (cond) {
            g[0].unlock();
            (void)g[1].release();
            rm.unlock();
        }
    }
    {
        std::unique_lock<std::recursive_mutex> g[] = {
            std::unique_lock<std::recursive_mutex>(rm),
            std::unique_lock<std::recursive_mutex>(rm),
        };
        if (cond) {
            (void)g[0].release();
            (void)g[1].release();
            rm.unlock();
            rm.unlock();
        }
    }

    // Dynamic index on guard array stays free of false positives.
    {
        std::unique_lock<std::recursive_mutex> g[] = {
            std::unique_lock<std::recursive_mutex>(rm),
            std::unique_lock<std::recursive_mutex>(rm),
        };
        if (idx == 0 || idx == 1) {
            g[idx].unlock();
        }
    }

    // std::shared_lock clean cases (distinct mutexes and same-mutex defer handoff).
    {
        std::shared_lock<std::shared_mutex> s[] = {
            std::shared_lock<std::shared_mutex>(sm1),
            std::shared_lock<std::shared_mutex>(sm2),
        };
        (void)s;
    }
    {
        std::shared_lock<std::shared_mutex> s[] = {
            std::shared_lock<std::shared_mutex>(sm1),
            std::shared_lock<std::shared_mutex>(sm2),
        };
        (void)s[0].release();
        sm1.unlock_shared();
    }
    {
        std::shared_lock<std::shared_mutex> s[] = {
            std::shared_lock<std::shared_mutex>(sm1),
            std::shared_lock<std::shared_mutex>(sm1, std::defer_lock),
        };
        s[0].unlock();
        s[1].lock();
    }

    // Non-recursive std::unique_lock same-mutex defer handoff stays clean.
    {
        std::unique_lock<std::mutex> g[] = {
            std::unique_lock<std::mutex>(m),
            std::unique_lock<std::mutex>(m, std::defer_lock),
        };
        g[0].unlock();
        g[1].lock();
    }
}

// ===========================================================================
// Round 46 regressions:
//   Resolve structured bindings (BindingDecl / DecompositionDecl / HoldingVar
//   and tuple-like std::get<I> / std::tie / std::forward_as_tuple / std::pair
//   / std::tuple / std::array) across mutex identity extraction, guard targets,
//   mutated_ptrs tracking, std::thread / std::jthread keys, and stack
//   provenance analysis.
// ===========================================================================

struct R46Pair {
    std::mutex mutex;
};

struct R46TwoMutexes {
    std::mutex m1;
    std::mutex m2;
};

struct R46Inner {
    std::mutex m;
};

struct R46Outer {
    R46Inner inner;
};

struct R46ConstPair {
    mutable std::mutex mutex;
};

struct R46PtrPair {
    std::mutex* pm;
};

struct R46SharedPair {
    std::shared_mutex sm;
};

struct R46RecPair {
    std::recursive_mutex rm;
};

struct R46GuardPair {
    std::unique_lock<std::mutex> g1;
    std::unique_lock<std::mutex> g2;
};

struct R46ThreadWrap {
    std::thread t;
};

struct R46JThreadWrap {
    std::jthread t;
};

struct R46Holder {
    int val;
};

static R46Holder g_r46_holder{1};
static int g_r46_val = 2;

void r46_spawn_ref(int& r) { (void)r; }
void r46_spawn_ptr(int* p) { (void)p; }

// Exact Codex P2 reproducer: struct-member structured binding mutex leak.
void test_r46_struct_binding_leak_bad(R46Pair& p) {
    auto& [m] = p;
    m.lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_struct_binding_double_lock_bad(R46Pair& p) {
    auto& [m] = p;
    m.lock();
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void test_r46_struct_binding_cross_double_lock_bad(R46Pair& p) {
    auto& [m] = p;
    m.lock();
    p.mutex.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    p.mutex.unlock();
}

void test_r46_unique_lock_release_binding_bad(R46Pair& p) {
    auto& [m] = p;
    std::unique_lock<std::mutex> g(m);
    (void)g.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_nested_binding_leak_bad(R46Outer& o) {
    auto& [in] = o;
    auto& [m] = in;
    m.lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_nested_binding_cross_double_bad(R46Outer& o) {
    auto& [in] = o;
    auto& [m] = in;
    m.lock();
    o.inner.m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    o.inner.m.unlock();
}

void test_r46_const_binding_leak_bad(const R46ConstPair& cp) {
    const auto& [cm] = cp;
    cm.lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

struct R46ThisMember {
    R46Pair pair;
    void leak_bad() {
        auto& [m] = pair;
        m.lock();
    } // expected-warning {{mutex locked without matching unlock on exit path}}
    void double_bad() {
        auto& [m] = pair;
        m.lock();
        pair.mutex.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }
    void clean_ok() {
        auto& [m] = pair;
        m.lock();
        pair.mutex.unlock();
    }
};

void test_r46_c_array_binding_leak_bad() {
    std::mutex arr[2];
    auto& [m0, m1] = arr;
    m0.lock();
    (void)m1;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_c_array_binding_cross_double_bad() {
    std::mutex arr[2];
    auto& [m0, m1] = arr;
    m0.lock();
    arr[0].lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    arr[0].unlock();
    (void)m1;
}

void test_r46_std_array_binding_leak_bad(std::array<std::mutex, 2>& arr) {
    auto& [m0, m1] = arr;
    m0.lock();
    (void)m1;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_std_array_binding_cross_double_bad(std::array<std::mutex, 2>& arr) {
    auto& [m0, m1] = arr;
    m0.lock();
    arr[0].lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    arr[0].unlock();
    (void)m1;
}

void test_r46_tie_binding_leak_bad(R46TwoMutexes& tm) {
    auto [m1, m2] = std::tie(tm.m1, tm.m2);
    m1.lock();
    (void)m2;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_tie_binding_cross_double_bad(R46TwoMutexes& tm) {
    auto [m1, m2] = std::tie(tm.m1, tm.m2);
    m1.lock();
    tm.m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    tm.m1.unlock();
    (void)m2;
}

void test_r46_forward_as_tuple_leak_bad(R46TwoMutexes& tm) {
    auto [m1, m2] = std::forward_as_tuple(tm.m1, tm.m2);
    m1.lock();
    tm.m1.unlock();
    m2.lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_pair_binding_cross_double_bad(std::pair<std::mutex, std::mutex>& mp) {
    auto& [m1, m2] = mp;
    m1.lock();
    mp.first.unlock();
    m2.lock();
    mp.second.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

void test_r46_tuple_binding_leak_bad(std::tuple<std::mutex, std::mutex>& tp) {
    auto& [m1, m2] = tp;
    m1.lock();
    std::get<0>(tp).unlock();
    m2.lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_ptr_member_val_leak_bad(R46PtrPair& pp) {
    auto [pm] = pp;
    pm->lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_ptr_member_ref_leak_bad(R46PtrPair& pp) {
    auto& [pm] = pp;
    pm->lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_ptr_member_ref_cross_double_bad(R46PtrPair& pp) {
    auto& [pm] = pp;
    pm->lock();
    pp.pm->lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    pp.pm->unlock();
}

void test_r46_ptr_member_guard_release_bad(R46PtrPair& pp) {
    auto [pm] = pp;
    std::unique_lock<std::mutex> g(*pm);
    (void)g.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_make_pair_ptr_rebind_leak_bad(std::mutex& m1, std::mutex& m2) {
    auto [p0, p1] = std::make_pair(&m1, &m2);
    p0->lock();
    p0 = &m2;
    p0->unlock();
    (void)p1;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_make_pair_ptr_nullptr_bad(std::mutex& m1, std::mutex& m2) {
    auto [p0, p1] = std::make_pair(&m1, &m2);
    p0 = nullptr;
    p0->lock();
    m1.unlock();
    (void)p1;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_make_pair_ptr_cond_bad(std::mutex& m1, std::mutex& m2, bool cond) {
    auto [p0, p1] = std::make_pair(&m1, &m2);
    if (cond) p0 = &m2;
    p0->lock();
    m1.unlock();
    (void)p1;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_make_pair_ptr_swap_bad(std::mutex& m1, std::mutex& m2) {
    auto [p0, p1] = std::make_pair(&m1, &m2);
    std::swap(p0, p1);
    p0->lock();
    m1.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_make_pair_ptr_exchange_bad(std::mutex& m1, std::mutex& m2) {
    auto [p0, p1] = std::make_pair(&m1, &m2);
    auto* old = std::exchange(p0, &m2);
    old->lock();
    m2.unlock();
    (void)p1;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_make_pair_ptr_lambda_ref_bad(std::mutex& m1, std::mutex& m2) {
    auto [p0, p1] = std::make_pair(&m1, &m2);
    auto fn = [&p0, &m2] { p0 = &m2; };
    fn();
    p0->lock();
    m1.unlock();
    (void)p1;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_tie_ptr_mutation_bad(std::mutex& m1, std::mutex& m2) {
    std::mutex* p = &m1;
    auto [rp] = std::tie(p);
    rp = &m2;
    p->lock();
    m1.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_tie_guard_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> lk(m);
    auto [g] = std::tie(lk);
    (void)g.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_lambda_tie_guard_release_bad(R46Pair& p) {
    auto& [m] = p;
    std::unique_lock<std::mutex> lk(m);
    auto [g] = std::tie(lk);
    [&g] { (void)g.release(); }();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_guard_struct_binding_release_bad(std::mutex& m1, std::mutex& m2) {
    R46GuardPair gp{std::unique_lock<std::mutex>(m1), std::unique_lock<std::mutex>(m2)};
    auto& [g1, g2] = gp;
    (void)g1.release();
    (void)g2;
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_std_lock_binding_leak_bad(R46TwoMutexes& tm) {
    auto& [m1, m2] = tm;
    std::lock(m1, m2);
    tm.m1.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_scoped_lock_binding_double_bad(R46TwoMutexes& tm) {
    auto& [m1, m2] = tm;
    m1.lock();
    std::scoped_lock<std::mutex, std::mutex> sl(tm.m1, m2); // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)sl;
    m1.unlock();
}

void test_r46_shared_binding_leak_bad(R46SharedPair& sp) {
    auto& [sm] = sp;
    sm.lock_shared();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_rec_binding_partial_leak_bad(R46RecPair& rp) {
    auto& [rm] = rp;
    rm.lock();
    rp.rm.lock();
    rm.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void test_r46_thread_binding_detach_bad() {
    int local = 42;
    R46ThreadWrap w{std::thread([&local] { (void)local; })}; // expected-warning {{stack address or local reference passed across thread boundary}}
    auto& [t] = w;
    t.detach();
}

void test_r46_jthread_binding_detach_bad() {
    int local = 42;
    R46JThreadWrap w{std::jthread([&local] { (void)local; })}; // expected-warning {{stack address or local reference passed across thread boundary}}
    auto& [t] = w;
    t.detach();
}

void test_r46_std_array_thread_detach_bad() {
    int local = 42;
    std::array<std::thread, 2> ts;
    ts[0] = std::thread([&local] { (void)local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto& [t0, t1] = ts;
    t0.detach();
    (void)t1;
}

void test_r46_stack_prov_binding_bad() {
    R46Holder h{1};
    auto& [v] = h;
    std::thread([&v] { (void)v; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread(r46_spawn_ref, std::ref(v)).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto [v_copy] = h;
    std::thread([&v_copy] { (void)v_copy; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    int x = 0;
    auto [rx] = std::tie(x);
    std::thread([&rx] { (void)rx; }).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto [px, py] = std::make_pair(&x, &h.val);
    std::thread(r46_spawn_ptr, px).detach(); // expected-warning {{stack address or local reference passed across thread boundary}}
    (void)py;
}

void test_r46_structured_bindings_clean_ok(R46Pair& p,
                                           R46Pair* p_ptr,
                                           R46TwoMutexes& tm,
                                           R46Outer& o,
                                           R46PtrPair& pp,
                                           R46SharedPair& sp,
                                           R46RecPair& rp,
                                           std::array<std::mutex, 2>& sarr,
                                           std::mutex* (&ptrs)[2],
                                           std::pair<std::mutex, std::mutex>& mp,
                                           std::tuple<std::mutex, std::mutex>& tp,
                                           R46Holder& param_holder) {
    // Struct-member balanced cross unlock, unique_lock RAII, try_lock, std::invoke.
    {
        auto& [m] = p;
        m.lock();
        p.mutex.unlock();
        std::unique_lock<std::mutex> g(m);
        (void)g;
    }
    {
        auto&& [m] = p;
        if (m.try_lock()) {
            p.mutex.unlock();
        }
        std::invoke(&std::mutex::lock, m);
        std::invoke(&std::mutex::unlock, p.mutex);
    }
    {
        auto& [m] = *p_ptr;
        m.lock();
        p_ptr->mutex.unlock();
    }
    // Nested struct binding balanced cross unlock.
    {
        auto& [in] = o;
        auto& [m] = in;
        m.lock();
        o.inner.m.unlock();
    }
    // C-array distinct keys and cross unlock.
    {
        std::mutex arr[2];
        auto& [m0, m1] = arr;
        m0.lock();
        m1.lock();
        m1.unlock();
        m0.unlock();
        m0.lock();
        arr[0].unlock();
    }
    // std::array distinct keys and cross unlock.
    {
        auto& [m0, m1] = sarr;
        m0.lock();
        m1.lock();
        m1.unlock();
        m0.unlock();
        m0.lock();
        sarr[0].unlock();
    }
    // std::tie / std::forward_as_tuple / std::pair / std::tuple balanced cross unlocks.
    {
        auto [m1, m2] = std::tie(tm.m1, tm.m2);
        m1.lock();
        m2.lock();
        tm.m2.unlock();
        tm.m1.unlock();
    }
    {
        auto [m1, m2] = std::forward_as_tuple(tm.m1, tm.m2);
        m1.lock();
        tm.m1.unlock();
        (void)m2;
    }
    {
        auto& [m1, m2] = mp;
        m1.lock();
        m2.lock();
        mp.second.unlock();
        mp.first.unlock();
    }
    {
        auto& [m1, m2] = tp;
        m1.lock();
        m2.lock();
        std::get<1>(tp).unlock();
        std::get<0>(tp).unlock();
    }
    // Pointer-member and tuple-pointer clean cases.
    {
        auto [pm] = pp;
        pm->lock();
        pm->unlock();
    }
    {
        auto& [pm] = pp;
        pm->lock();
        pp.pm->unlock();
        std::unique_lock<std::mutex> g(*pm);
        (void)g.release();
        pp.pm->unlock();
    }
    {
        auto& [p0, p1] = ptrs;
        p0->lock();
        ptrs[0]->unlock();
        (void)p1;
    }
    {
        auto [p0, p1] = std::make_pair(&tm.m1, &tm.m2);
        p0->lock();
        p0 = &tm.m2;
        p0->lock();
        p0->unlock();
        tm.m1.unlock();
        (void)p1;
    }
    // std::lock, scoped_lock, shared_mutex, recursive_mutex, guard struct/tie bindings.
    {
        auto& [m1, m2] = tm;
        std::lock(m1, m2);
        tm.m1.unlock();
        tm.m2.unlock();
        std::scoped_lock<std::mutex, std::mutex> sl(m1, m2);
        (void)sl;
    }
    {
        auto& [sm] = sp;
        sm.lock_shared();
        sp.sm.unlock_shared();
    }
    {
        auto& [rm] = rp;
        rm.lock();
        rp.rm.lock();
        rm.unlock();
        rp.rm.unlock();
    }
    {
        R46GuardPair gp{std::unique_lock<std::mutex>(tm.m1), std::unique_lock<std::mutex>(tm.m2)};
        auto& [g1, g2] = gp;
        g1.unlock();
        tm.m1.lock();
        tm.m1.unlock();
        (void)g2;
    }
    {
        auto& [m] = p;
        std::unique_lock<std::mutex> lk(m);
        auto [g] = std::tie(lk);
        [&g] { g.unlock(); }();
        p.mutex.lock();
        p.mutex.unlock();
    }
    // Joined thread, auto-joining jthread, and unrelated array thread detach stay clean.
    {
        int local = 42;
        R46ThreadWrap w{std::thread([&local] { (void)local; })};
        auto& [t] = w;
        t.join();
    }
    {
        int local = 42;
        R46JThreadWrap w{std::jthread([&local] { (void)local; })};
        auto& [t] = w;
        (void)t;
    }
    {
        int local = 42;
        std::array<std::thread, 2> ts;
        ts[0] = std::thread([&local] { (void)local; });
        auto& [t0, t1] = ts;
        t1.detach();
        t0.join();
    }
    // Non-local / parameter / global structured bindings stay clean for stack provenance.
    {
        auto& [v] = param_holder;
        std::thread([&v] { (void)v; }).detach();
        auto& [gv] = g_r46_holder;
        std::thread([&gv] { (void)gv; }).detach();
        auto [rgv] = std::tie(g_r46_val);
        std::thread([&rgv] { (void)rgv; }).detach();
        auto [gp, gp2] = std::make_pair(&g_r46_val, &g_r46_holder.val);
        std::thread(r46_spawn_ptr, gp).detach();
        (void)gp2;
    }
}

// ---------------------------------------------------------------------------
// Round 47 regression tests: std::reference_wrapper resolution for mutexes,
// RAII lock guards, and std::thread / std::jthread (PR #27 review finding
// IC_kwDOWaTJHM8AAAAB6oypJA).
// ---------------------------------------------------------------------------

struct R47MutexPair {
    std::mutex m;
};

struct R47MutableMutexHolder {
    mutable std::mutex m;
};

struct R47GuardBox {
    std::unique_lock<std::mutex> lk;
};

struct R47ThreadBox {
    std::thread t;
};

void r47_mutate_rw_extern(std::reference_wrapper<std::mutex>& rw);

// Positive tests (MUST warn)

void r47_ref_wrapper_direct_leak_bad(std::mutex& m) {
    std::ref(m).get().lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_ctor_leak_bad(std::mutex& m) {
    std::reference_wrapper<std::mutex>(m).get().lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_ctad_leak_bad(std::mutex& m) {
    std::reference_wrapper(m).get().lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_double_lock_bad(std::mutex& m) {
    m.lock();
    std::ref(m).get().lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m.unlock();
}

void r47_ref_wrapper_guard_implicit_conv_double_lock_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(std::ref(m));
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void r47_ref_wrapper_guard_get_double_lock_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(std::ref(m).get());
    m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
}

void r47_ref_wrapper_scoped_lock_implicit_double_lock_bad(std::mutex& m1, std::mutex& m2) {
    std::scoped_lock<std::mutex, std::mutex> sl(std::ref(m1), std::ref(m2));
    m2.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    (void)sl;
}

void r47_ref_wrapper_local_leak_bad(std::mutex& m) {
    auto rw = std::ref(m);
    rw.get().lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_copy_leak_bad(std::mutex& m) {
    auto rw1 = std::ref(m);
    auto rw2 = rw1;
    rw2.get().lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_rewrapped_leak_bad(std::mutex& m) {
    auto rw = std::ref(m);
    std::ref(rw).get().lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_member_leak_bad(R47MutexPair& pair) {
    std::ref(pair).get().m.lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_local_member_leak_bad(R47MutexPair& pair) {
    auto rw = std::ref(pair);
    rw.get().m.lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_cref_mutable_leak_bad(const R47MutableMutexHolder& h) {
    std::cref(h).get().m.lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_std_array_leak_bad(std::array<std::mutex, 2>& arr) {
    std::ref(arr).get()[0].lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_c_array_leak_bad(std::mutex (&arr)[2]) {
    std::ref(arr).get()[0].lock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_reassign_wrong_unlock_bad(std::mutex& m1, std::mutex& m2) {
    auto rw = std::ref(m1);
    rw = std::ref(m2);
    rw.get().lock();
    m1.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_reassign_double_lock_m2_bad(std::mutex& m1, std::mutex& m2) {
    auto rw = std::ref(m1);
    rw = std::ref(m2);
    m2.lock();
    rw.get().lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m2.unlock();
}

void r47_ref_wrapper_reassign_after_lock_bad(std::mutex& m1, std::mutex& m2) {
    auto rw = std::ref(m1);
    rw.get().lock();
    rw = std::ref(m2);
    rw.get().unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_cond_reassign_bad(std::mutex& m1, std::mutex& m2, bool cond) {
    auto rw = std::ref(m1);
    if (cond) rw = std::ref(m2);
    rw.get().lock();
    rw = std::ref(m2);
    rw.get().unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_pair_reassign_after_lock_bad(R47MutexPair& p1, R47MutexPair& p2) {
    auto rw = std::ref(p1);
    rw.get().m.lock();
    rw = std::ref(p2);
    rw.get().m.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_assign_expr_receiver_bad(std::mutex& m1, std::mutex& m2) {
    auto rw = std::ref(m1);
    (rw = std::ref(m2)).get().lock();
    m1.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_ref_reassign_bad(std::mutex& m1, std::mutex& m2) {
    auto rw = std::ref(m1);
    auto& rw_ref = rw;
    rw_ref = std::ref(m2);
    rw.get().lock();
    m1.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_extern_mutate_bad(std::mutex& m1) {
    auto rw = std::ref(m1);
    r47_mutate_rw_extern(rw);
    rw.get().lock();
    m1.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_addr_taken_bad(std::mutex& m1, std::mutex& m2) {
    auto rw = std::ref(m1);
    auto* rwp = &rw;
    *rwp = std::ref(m2);
    rw.get().lock();
    m1.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_lambda_mutate_bad(std::mutex& m1, std::mutex& m2) {
    auto rw = std::ref(m1);
    auto f = [&rw, &m2] { rw = std::ref(m2); };
    f();
    rw.get().lock();
    m1.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_ptr_mutated_via_rw_bad(std::mutex& m1, std::mutex& m2) {
    std::mutex* p = &m1;
    auto rw = std::ref(p);
    rw.get() = &m2;
    rw.get()->lock();
    m1.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_ptr_reassigned_lock_rw_bad(std::mutex& m1, std::mutex& m2) {
    std::mutex* p = &m1;
    auto rw = std::ref(p);
    p = &m2;
    rw.get()->lock();
    m1.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_shared_mutex_leak_bad(std::shared_mutex& sm) {
    std::ref(sm).get().lock_shared();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_std_lock_leak_bad(std::mutex& m1, std::mutex& m2) {
    std::lock(std::ref(m1).get(), std::ref(m2).get());
    m1.unlock();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_guard_ref_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    (void)std::ref(g).get().release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_guard_local_rw_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto rw = std::ref(g);
    (void)rw.get().release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_guard_reassign_rw_release_bad(std::mutex& m1, std::mutex& m2) {
    std::unique_lock<std::mutex> g1(m1);
    std::unique_lock<std::mutex> g2(m2);
    auto rw = std::ref(g1);
    rw = std::ref(g2);
    (void)rw.get().release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_member_guard_rw_release_bad(std::mutex& m) {
    R47GuardBox box{std::unique_lock<std::mutex>(m)};
    auto rw = std::ref(box);
    (void)rw.get().lk.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_guard_move_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    std::unique_lock<std::mutex> g2(std::move(std::ref(g).get()));
    (void)g2.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_invoke_mutex_ref_bad(std::mutex& m) {
    std::invoke(&std::mutex::lock, std::ref(m));
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_invoke_mutex_rw_bad(std::mutex& m) {
    auto rw = std::ref(m);
    std::invoke(&std::mutex::lock, rw);
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_invoke_guard_ref_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    (void)std::invoke(&std::unique_lock<std::mutex>::release, std::ref(g));
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_invoke_guard_rw_release_bad(std::mutex& m) {
    std::unique_lock<std::mutex> g(m);
    auto rw = std::ref(g);
    (void)std::invoke(&std::unique_lock<std::mutex>::release, rw);
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_ref_wrapper_thread_ref_detach_bad() {
    int local = 0;
    std::thread t([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::ref(t).get().detach();
}

void r47_ref_wrapper_thread_local_rw_detach_bad() {
    int local = 0;
    std::thread t([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto rw = std::ref(t);
    rw.get().detach();
}

void r47_ref_wrapper_thread_reassign_rw_detach_bad() {
    int local = 0;
    std::thread t1([] {});
    std::thread t2([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto rw = std::ref(t1);
    rw = std::ref(t2);
    rw.get().detach();
    t1.join();
}

void r47_ref_wrapper_thread_cond_reassign_rw_detach_bad(bool cond) {
    int local = 0;
    std::thread t1([] {});
    std::thread t2([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto rw = std::ref(t1);
    if (cond) rw = std::ref(t2);
    rw.get().detach();
    t1.join();
    t2.join();
}

void r47_ref_wrapper_thread_box_rw_detach_bad() {
    int local = 0;
    R47ThreadBox box{std::thread([&local] { ++local; })}; // expected-warning {{stack address or local reference passed across thread boundary}}
    auto rw = std::ref(box);
    rw.get().t.detach();
}

void r47_ref_wrapper_thread_invoke_rw_detach_bad() {
    int local = 0;
    std::thread t([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto rw = std::ref(t);
    std::invoke(&std::thread::detach, rw);
}

void r47_ref_wrapper_jthread_rw_detach_bad() {
    int local = 0;
    std::jthread jt([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto rw = std::ref(jt);
    rw.get().detach();
}

// Negative tests (MUST NOT warn)

void r47_ref_wrapper_clean_all(std::mutex& m1,
                               std::mutex& m2,
                               std::shared_mutex& sm,
                               std::recursive_mutex& rm,
                               R47MutexPair& p1,
                               R47MutexPair& p2,
                               const R47MutableMutexHolder& mh,
                               std::array<std::mutex, 2>& arr,
                               std::mutex (&carr)[2],
                               bool cond) {
    m1.lock();
    std::ref(m1).get().unlock();

    std::ref(m1).get().lock();
    m1.unlock();

    {
        auto rw = std::ref(m1);
        m1.lock();
        rw.get().unlock();
    }
    {
        auto rw1 = std::ref(m1);
        auto rw2 = rw1;
        rw1.get().lock();
        rw2.get().unlock();
    }
    {
        auto rw1 = std::ref(m1);
        auto rw2 = rw1;
        rw1 = std::ref(m2);
        rw2.get().lock();
        m1.unlock();
    }
    {
        std::unique_lock<std::mutex> g(std::ref(m1));
        (void)g;
    }
    {
        std::unique_lock<std::mutex> g(std::ref(m1).get());
        (void)g;
    }
    {
        m1.lock();
        std::unique_lock<std::mutex> g(std::ref(m1), std::adopt_lock);
        (void)g;
    }
    {
        std::lock_guard<std::mutex> g(std::ref(m1));
        (void)g;
    }
    {
        auto rw = std::ref(p1);
        rw.get().m.lock();
        p1.m.unlock();
    }
    {
        std::ref(p1).get().m.lock();
        p1.m.unlock();
    }
    {
        std::cref(mh).get().m.lock();
        mh.m.unlock();
    }
    {
        std::ref(arr).get()[0].lock();
        arr[0].unlock();
        std::ref(carr).get()[1].lock();
        carr[1].unlock();
    }
    {
        auto rw = std::ref(m1);
        rw = std::ref(m2);
        m1.lock();
        rw.get().lock();
        rw.get().unlock();
        m1.unlock();
    }
    {
        auto rw = std::ref(m1);
        rw = std::ref(m2);
        rw.get().lock();
        m2.unlock();
    }
    {
        auto rw = std::ref(m1);
        auto& rw_ref = rw;
        rw_ref = std::ref(m2);
        rw.get().lock();
        m2.unlock();
    }
    {
        auto rw = std::ref(m1);
        if (cond) rw = std::ref(m2);
        rw.get().lock();
        rw.get().unlock();
    }
    {
        auto rw = std::ref(p1);
        rw = std::ref(p2);
        rw.get().m.lock();
        p2.m.unlock();
    }
    {
        auto rw1 = std::ref(m1);
        auto rw2 = std::ref(m2);
        std::swap(rw1, rw2);
        rw1.get().lock();
        m2.unlock();
    }
    {
        auto rw = std::ref(m1);
        auto old = std::exchange(rw, std::ref(m2));
        old.get().lock();
        rw.get().lock();
        m1.unlock();
        m2.unlock();
    }
    {
        std::mutex* p = &m1;
        auto rw = std::ref(p);
        rw.get()->lock();
        m1.unlock();
    }
    {
        std::mutex* p = &m1;
        auto rw = std::ref(p);
        p = &m2;
        rw.get()->lock();
        m2.unlock();
    }
    {
        std::mutex* p = &m1;
        std::ref(p).get() = &m2;
        p->lock();
        m2.unlock();
    }
    {
        auto rw = std::ref(m1);
        if (rw.get().try_lock()) {
            m1.unlock();
        }
    }
    {
        std::lock(std::ref(m1).get(), std::ref(m2).get());
        m1.unlock();
        m2.unlock();
    }
    {
        sm.lock_shared();
        std::ref(sm).get().unlock_shared();
    }
    {
        rm.lock();
        std::ref(rm).get().lock();
        rm.unlock();
        std::ref(rm).get().unlock();
    }
    {
        std::unique_lock<std::mutex> g(m1);
        std::ref(g).get().unlock();
        m1.lock();
        m1.unlock();
    }
    {
        std::unique_lock<std::mutex> g(m1);
        auto rw = std::ref(g);
        rw.get().unlock();
        m1.lock();
        m1.unlock();
    }
    {
        std::unique_lock<std::mutex> g(m1);
        (void)std::ref(g).get().release();
        m1.unlock();
    }
    {
        std::unique_lock<std::mutex> g1(m1);
        std::unique_lock<std::mutex> g2(m2);
        auto rw = std::ref(g1);
        rw = std::ref(g2);
        (void)rw.get().release();
        m2.unlock();
    }
    {
        std::unique_lock<std::mutex> g1(m1);
        std::unique_lock<std::mutex> g2(m2);
        std::ref(g1).get().swap(std::ref(g2).get());
        (void)g1.release();
        m2.unlock();
    }
    {
        R47GuardBox box{std::unique_lock<std::mutex>(m1)};
        std::ref(box).get().lk.unlock();
        m1.lock();
        m1.unlock();
    }
    {
        std::invoke(&std::mutex::lock, std::ref(m1));
        std::invoke(&std::mutex::unlock, std::ref(m1));
    }
    {
        auto rw = std::ref(m1);
        rw = std::ref(m2);
        std::invoke(&std::mutex::lock, rw);
        m2.unlock();
    }
    {
        std::unique_lock<std::mutex> g(m1);
        std::invoke(&std::unique_lock<std::mutex>::unlock, std::ref(g));
        m1.lock();
        m1.unlock();
    }
    {
        int local = 0;
        std::thread t1([&local] { ++local; });
        std::thread t2([] {});
        auto rw = std::ref(t1);
        rw = std::ref(t2);
        rw.get().detach();
        t1.join();
    }
    {
        int local = 0;
        std::thread t([&local] { ++local; });
        auto rw = std::ref(t);
        rw.get().join();
    }
}

struct R47GuardInner {
    std::unique_lock<std::mutex> lk;
};
struct R47GuardOuter {
    R47GuardInner inner;
};
struct R47GuardTop {
    R47GuardOuter outer;
};

void r47_mutate_thread_rw_extern(std::reference_wrapper<std::thread>& rw);

void r47_multistep_member_guard_rw_release_bad(std::mutex& m1, std::mutex& m2) {
    R47GuardTop t1{{R47GuardInner{std::unique_lock<std::mutex>(m1)}}};
    R47GuardTop t2{{R47GuardInner{std::unique_lock<std::mutex>(m2)}}};
    auto rw = std::ref(t1.outer.inner);
    rw = std::ref(t2.outer.inner);
    (void)rw.get().lk.release();
} // expected-warning {{mutex locked without matching unlock on exit path}}

void r47_multistep_member_guard_rw_unlock_clean(std::mutex& m1, std::mutex& m2) {
    R47GuardTop t1{{R47GuardInner{std::unique_lock<std::mutex>(m1)}}};
    R47GuardTop t2{{R47GuardInner{std::unique_lock<std::mutex>(m2)}}};
    auto rw = std::ref(t1.outer.inner);
    rw = std::ref(t2.outer.inner);
    rw.get().lk.unlock();
    m2.lock();
    m2.unlock();
}

void r47_multistep_member_guard_rw_unlock_other_double_lock_bad(std::mutex& m1, std::mutex& m2) {
    R47GuardTop t1{{R47GuardInner{std::unique_lock<std::mutex>(m1)}}};
    R47GuardTop t2{{R47GuardInner{std::unique_lock<std::mutex>(m2)}}};
    auto rw = std::ref(t1.outer.inner);
    rw = std::ref(t2.outer.inner);
    rw.get().lk.unlock();
    m1.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
    m1.unlock();
}

void r47_thread_rw_ptr_mutated_join_bad() {
    int local = 0;
    std::thread t1([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread t2([] {});
    auto rw = std::ref(t1);
    auto* p = &rw;
    *p = std::ref(t2);
    rw.get().join();
    t1.detach();
}

void r47_thread_rw_addressof_mutated_join_bad() {
    int local = 0;
    std::thread t1([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread t2([] {});
    auto rw = std::ref(t1);
    auto* p = std::addressof(rw);
    *p = std::ref(t2);
    rw.get().join();
    t1.detach();
}

void r47_thread_rw_lambda_mutated_join_bad() {
    int local = 0;
    std::thread t1([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::thread t2([] {});
    auto rw = std::ref(t1);
    auto f = [&rw, &t2] { rw = std::ref(t2); };
    f();
    rw.get().join();
    t1.detach();
}

void r47_thread_rw_extern_mutated_join_bad() {
    int local = 0;
    std::thread t1([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto rw = std::ref(t1);
    r47_mutate_thread_rw_extern(rw);
    rw.get().join();
    t1.detach();
}

void r47_thread_rw_cond_extern_mutated_join_bad(bool cond) {
    int local = 0;
    std::thread t1([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto rw = std::ref(t1);
    if (cond) {
        r47_mutate_thread_rw_extern(rw);
    }
    rw.get().join();
    t1.detach();
}

void r47_thread_rw_cond_extern_mutated_detach_bad(bool cond) {
    int local = 0;
    std::thread t1([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto rw = std::ref(t1);
    if (cond) {
        r47_mutate_thread_rw_extern(rw);
    }
    rw.get().detach();
}

void r47_thread_rw_direct_rebind_join_clean() {
    int local = 0;
    std::thread t1([&local] { ++local; });
    std::thread t2([] {});
    auto rw = std::ref(t2);
    rw = std::ref(t1);
    rw.get().join();
    t1.detach();
    t2.join();
}

// ===========================================================================
// Round 48: Non-lock-free atomic operations and atomic wait/notify in signal handlers
// ===========================================================================

namespace std {
template <typename T>
bool atomic_is_lock_free(const atomic<T>* a) noexcept {
    return a->is_lock_free();
}
template <typename T>
T atomic_load(const atomic<T>* a) noexcept {
    return a->load();
}
template <typename T>
T atomic_load_explicit(const atomic<T>* a, memory_order mo) noexcept {
    return a->load(mo);
}
template <typename T>
void atomic_store(atomic<T>* a, T v) noexcept {
    a->store(v);
}
template <typename T>
void atomic_store_explicit(atomic<T>* a, T v, memory_order mo) noexcept {
    a->store(v, mo);
}
template <typename T>
T atomic_exchange(atomic<T>* a, T v) noexcept {
    return a->exchange(v);
}
template <typename T>
bool atomic_compare_exchange_weak(atomic<T>* a, T* expected, T desired) noexcept {
    return a->compare_exchange_weak(*expected, desired);
}
template <typename T>
bool atomic_compare_exchange_strong(atomic<T>* a, T* expected, T desired) noexcept {
    return a->compare_exchange_strong(*expected, desired);
}
template <typename T>
void atomic_wait(const atomic<T>* a, T old) noexcept {
    a->wait(old);
}
template <typename T>
void atomic_notify_one(atomic<T>* a) noexcept {
    a->notify_one();
}
template <typename T>
void atomic_notify_all(atomic<T>* a) noexcept {
    a->notify_all();
}
inline bool atomic_flag_test(const atomic_flag* f) noexcept { return f->test(); }
inline bool atomic_flag_test_and_set(atomic_flag* f) noexcept { return f->test_and_set(); }
inline void atomic_flag_clear(atomic_flag* f) noexcept { f->clear(); }
inline void atomic_flag_wait(const atomic_flag* f, bool old) noexcept { f->wait(old); }
inline void atomic_flag_notify_one(atomic_flag* f) noexcept { f->notify_one(); }
inline void atomic_flag_notify_all(atomic_flag* f) noexcept { f->notify_all(); }
template <typename T>
shared_ptr<T> atomic_load(const shared_ptr<T>*) noexcept;
}  // namespace std

struct R48Large {
    long words[8];
};

struct R48S3 {
    char a[3];
};

struct R48S4 {
    char a[4];
};

struct R48CustomNonLockFree {
    int x;
};

struct R48CustomLockFree {
    long words[8];
};

namespace std {
template <>
struct atomic<R48CustomNonLockFree> {
    static constexpr bool is_always_lock_free = false;
    R48CustomNonLockFree val{};
    R48CustomNonLockFree load(memory_order = memory_order::seq_cst) const noexcept { return val; }
    bool is_lock_free() const noexcept { return false; }
};

template <>
struct atomic<R48CustomLockFree> {
    static constexpr bool is_always_lock_free = true;
    R48CustomLockFree val{};
    R48CustomLockFree load(memory_order = memory_order::seq_cst) const noexcept { return val; }
    bool is_lock_free() const noexcept { return true; }
};
}  // namespace std

struct __attribute__((packed)) R48PackedInt {
    char c;
    int x;
};

struct R48InnerInt {
    int x;
};

struct __attribute__((packed)) R48PackedOuter {
    char c;
    R48InnerInt in;
};

static std::atomic<int> g_r48_ai{0};
static std::atomic<long> g_r48_al{0};
static std::atomic<void*> g_r48_aptr{nullptr};
static std::atomic<R48Large*> g_r48_alarge_ptr{nullptr};
static std::atomic<bool> g_r48_abool{false};
static std::atomic<R48S4> g_r48_as4{};
static std::atomic<R48Large> g_r48_alarge{};
static std::atomic<R48S3> g_r48_as3{};
static std::atomic<R48CustomNonLockFree> g_r48_acustom_nlf{};
static std::atomic<R48CustomLockFree> g_r48_acustom_lf{};
static std::atomic<std::shared_ptr<int>> g_r48_ashared{};
static std::atomic_flag g_r48_aflag{};
static std::shared_ptr<int> g_r48_sp{};
static R48Large g_r48_raw_large{};
static R48S3 g_r48_raw_s3{};
static R48S4 g_r48_raw_s4{};
alignas(4) static R48S4 g_r48_aligned_s4{};
static int g_r48_raw_int = 0;
static R48PackedInt g_r48_packed{};
static R48PackedOuter g_r48_packed_outer{};
static _Atomic(R48Large) g_r48_c11_large;
static _Atomic(int) g_r48_c11_int;
#if defined(__SIZEOF_INT128__) && !defined(__GCC_HAVE_SYNC_COMPARE_AND_SWAP_16)
static _Atomic(__int128) g_r48_c11_128;
#endif

static void r48_helper_load_large() {
    (void)g_r48_alarge.load();
}

static void r48_helper_builtin_large() {
    R48Large out{};
    __atomic_load(&g_r48_raw_large, &out, __ATOMIC_SEQ_CST);
}

static void r48_helper_lock_free_ok() {
    (void)g_r48_ai.load(std::memory_order_relaxed);
    g_r48_ai.store(1, std::memory_order_release);
    (void)g_r48_as4.load();
}

template <typename T>
void r48_tmpl_atomic_helper(std::atomic<T>& a) {
    (void)a.load();
}

static void r48_registered_large_handler(int) {
    (void)g_r48_alarge.load(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void r48_register_signal_handler() {
    (void)signal(2, &r48_registered_large_handler);
}

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Waddress-of-packed-member"

SAFECPP_SIGNAL_HANDLER void test_r48_signal_atomic_non_lock_free_bad(int) {
    // Direct std::atomic<R48Large> member operations
    (void)g_r48_alarge.load(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r48_alarge.store(g_r48_raw_large); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r48_alarge.exchange(g_r48_raw_large); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    R48Large exp{};
    (void)g_r48_alarge.compare_exchange_weak(exp, g_r48_raw_large); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r48_alarge.compare_exchange_strong(exp, g_r48_raw_large); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    R48Large conv = g_r48_alarge; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r48_alarge = conv; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Odd non-power-of-two size, explicit is_always_lock_free = false, and atomic<shared_ptr>
    (void)g_r48_as3.load(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r48_acustom_nlf.load(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)g_r48_ashared.load(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // std::atomic_ref on non-lock-free types
    std::atomic_ref<R48Large> ar_large(g_r48_raw_large);
    (void)ar_large.load(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ar_large.store(conv); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    R48Large conv_ref = ar_large; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ar_large = conv_ref; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::atomic_ref<R48S3> ar_s3(g_r48_raw_s3);
    (void)ar_s3.load(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Free std::atomic_* functions on non-lock-free atomics and shared_ptr
    (void)std::atomic_load(&g_r48_alarge); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::atomic_load_explicit(&g_r48_alarge, std::memory_order_relaxed); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::atomic_store(&g_r48_alarge, conv); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::atomic_exchange(&g_r48_alarge, conv); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::atomic_compare_exchange_weak(&g_r48_alarge, &exp, conv); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::atomic_compare_exchange_strong(&g_r48_alarge, &exp, conv); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::atomic_load(&g_r48_sp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // PMF, std::invoke, helper recursion, and template helper instantiation
    constexpr auto kLoad = &std::atomic<R48Large>::load;
    (void)(g_r48_alarge.*kLoad)(std::memory_order_relaxed); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::invoke(kLoad, g_r48_alarge, std::memory_order_relaxed); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    r48_helper_load_large(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    r48_helper_builtin_large(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    r48_tmpl_atomic_helper(g_r48_alarge); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Blocking wait / notify are NEVER async-signal-safe, even on lock-free atomics/atomic_flag
    g_r48_ai.wait(0); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r48_ai.notify_one(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r48_ai.notify_all(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r48_aflag.wait(false); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r48_aflag.notify_one(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r48_aflag.notify_all(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::atomic_ref<int> ar_int(g_r48_raw_int);
    ar_int.wait(0); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ar_int.notify_one(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::atomic_wait(&g_r48_ai, 0); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::atomic_notify_one(&g_r48_ai); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::atomic_notify_all(&g_r48_ai); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::atomic_flag_wait(&g_r48_aflag, false); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::atomic_flag_notify_one(&g_r48_aflag); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::atomic_flag_notify_all(&g_r48_aflag); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Direct compiler atomic builtins and C11 _Atomic on non-lock-free / misaligned targets
    R48Large out{};
    __atomic_load(&g_r48_raw_large, &out, __ATOMIC_SEQ_CST); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    __atomic_store(&g_r48_raw_large, &out, __ATOMIC_SEQ_CST); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    R48S4 s4_out{};
    __atomic_load(&g_r48_raw_s4, &s4_out, __ATOMIC_SEQ_CST); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)__atomic_load_n(&g_r48_packed.x, __ATOMIC_SEQ_CST); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)__atomic_load_n(&g_r48_packed_outer.in.x, __ATOMIC_SEQ_CST); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    R48Large c11_out = __c11_atomic_load(&g_r48_c11_large, __ATOMIC_SEQ_CST); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)c11_out;
#if defined(__SIZEOF_INT128__) && !defined(__GCC_HAVE_SYNC_COMPARE_AND_SWAP_16)
    __int128 v128 = g_r48_c11_128; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r48_c11_128 = v128; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ++g_r48_c11_128; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r48_c11_128 += 1; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    __int128 raw128 = 0;
    (void)__sync_fetch_and_add(&raw128, 1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
#endif
}

#pragma clang diagnostic pop

SAFECPP_SIGNAL_HANDLER void test_r48_signal_atomic_lock_free_clean(int) {
    // Plain lock-free std::atomic<T> operations
    (void)g_r48_ai.load(std::memory_order_relaxed);
    g_r48_ai.store(1, std::memory_order_release);
    (void)g_r48_ai.exchange(2);
    int exp = 2;
    (void)g_r48_ai.compare_exchange_weak(exp, 3);
    (void)g_r48_ai.compare_exchange_strong(exp, 4);
    (void)g_r48_ai.fetch_add(1, std::memory_order_relaxed);
    int v = g_r48_ai;
    g_r48_ai = v;

    (void)g_r48_al.load();
    (void)g_r48_aptr.load();
    (void)g_r48_alarge_ptr.load();
    (void)g_r48_abool.load();
    (void)g_r48_as4.load();
    (void)g_r48_acustom_lf.load();
    (void)std::atomic_load(&g_r48_ai);
    (void)std::atomic_load(&g_r48_as4);
    std::atomic_store(&g_r48_ai, 5);

    // std::atomic_ref on lock-free types, and constructing atomic_ref<Large> without atomic op
    std::atomic_ref<int> ar_int(g_r48_raw_int);
    (void)ar_int.load(std::memory_order_relaxed);
    ar_int.store(1, std::memory_order_release);
    (void)ar_int.is_lock_free();
    std::atomic_ref<R48Large> ar_large_unused(g_r48_raw_large);
    (void)ar_large_unused.is_lock_free();
    std::atomic<R48Large> local_large{};
    (void)local_large.is_lock_free();

    // Metadata queries, fences, and guaranteed lock-free atomic_flag operations
    (void)g_r48_ai.is_lock_free();
    (void)g_r48_alarge.is_lock_free();
    (void)std::atomic_is_lock_free(&g_r48_alarge);
    std::atomic_thread_fence(std::memory_order_acq_rel);
    std::atomic_signal_fence(std::memory_order_acq_rel);
    (void)g_r48_aflag.test(std::memory_order_relaxed);
    (void)g_r48_aflag.test_and_set(std::memory_order_acquire);
    g_r48_aflag.clear(std::memory_order_release);
    (void)std::atomic_flag_test(&g_r48_aflag);
    (void)std::atomic_flag_test_and_set(&g_r48_aflag);
    std::atomic_flag_clear(&g_r48_aflag);

    // Discarded if constexpr branch must not warn
    if constexpr (std::atomic<R48CustomNonLockFree>::is_always_lock_free) {
        (void)g_r48_acustom_nlf.load();
    }

    // Lock-free direct builtins, C11 _Atomic(int), and helpers
    (void)__atomic_load_n(&g_r48_raw_int, __ATOMIC_SEQ_CST);
    R48S4 s4_out{};
    __atomic_load(&g_r48_aligned_s4, &s4_out, __ATOMIC_SEQ_CST);
    int c11_v = g_r48_c11_int;
    g_r48_c11_int = c11_v + 1;
    ++g_r48_c11_int;
    (void)__c11_atomic_load(&g_r48_c11_int, __ATOMIC_SEQ_CST);
    (void)__sync_fetch_and_add(&g_r48_raw_int, 1);
    __sync_synchronize();
    r48_helper_lock_free_ok();
    r48_tmpl_atomic_helper(g_r48_ai);
}

// Non-signal-handler using non-lock-free atomics must never warn
void test_r48_non_signal_handler_large_atomic_clean() {
    (void)g_r48_alarge.load();
    g_r48_ai.wait(0);
    R48Large out{};
    __atomic_load(&g_r48_raw_large, &out, __ATOMIC_SEQ_CST);
}

// ===========================================================================
// Round 49: Memory-order validation for atomic wait, atomic_flag test/clear/wait,
// and free *_explicit entry points (direct, PMF, std::invoke, constexpr/aliases)
// ===========================================================================

namespace std {
template <typename T>
void atomic_wait_explicit(const atomic<T>* a, T old, memory_order mo) noexcept {
    a->wait(old, mo);
}
inline void atomic_flag_wait_explicit(const atomic_flag* f, bool old, memory_order mo) noexcept {
    f->wait(old, mo);
}
inline bool atomic_flag_test_explicit(const atomic_flag* f, memory_order mo) noexcept {
    return f->test(mo);
}
inline bool atomic_flag_test_and_set_explicit(atomic_flag* f, memory_order mo) noexcept {
    return f->test_and_set(mo);
}
inline void atomic_flag_clear_explicit(atomic_flag* f, memory_order mo) noexcept {
    f->clear(mo);
}
template <typename T>
bool atomic_compare_exchange_weak_explicit(atomic<T>* a, T* expected, T desired,
                                           memory_order succ, memory_order fail) noexcept {
    return a->compare_exchange_weak(*expected, desired, succ, fail);
}
template <typename T>
bool atomic_compare_exchange_strong_explicit(atomic<T>* a, T* expected, T desired,
                                             memory_order succ, memory_order fail) noexcept {
    return a->compare_exchange_strong(*expected, desired, succ, fail);
}
template <typename T>
shared_ptr<T> atomic_load_explicit(const shared_ptr<T>*, memory_order) noexcept;
template <typename T>
void atomic_store_explicit(shared_ptr<T>*, shared_ptr<T>, memory_order) noexcept;
template <typename T>
bool atomic_compare_exchange_weak_explicit(shared_ptr<T>*, shared_ptr<T>*, shared_ptr<T>,
                                           memory_order, memory_order) noexcept;
template <typename T>
bool atomic_compare_exchange_strong_explicit(shared_ptr<T>*, shared_ptr<T>*, shared_ptr<T>,
                                             memory_order, memory_order) noexcept;
}  // namespace std

template <std::memory_order Order>
void r49_template_wait(std::atomic<int>& a) {
    a.wait(0, Order); // expected-warning {{invalid memory_order for atomic load}}
}

template <std::memory_order Order>
void r49_template_wait_ok(std::atomic<int>& a) {
    a.wait(0, Order);
}

constexpr std::memory_order r49_pick_release() {
    return std::memory_order::release;
}

constexpr std::memory_order r49_pick_acquire() {
    return std::memory_order::acquire;
}

struct R49OrderPair {
    std::memory_order bad_load;
    std::memory_order bad_store;
};

void test_r49_atomic_wait_and_flag_orders_bad(std::atomic<int>& a,
                                              std::atomic_flag& flag,
                                              int& ref_target,
                                              std::shared_ptr<int>& sp) {
    // std::atomic<T>::wait (scoped enum, C++11 constants, constexpr, const ref alias, template)
    a.wait(0, std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    a.wait(0, std::memory_order_acq_rel); // expected-warning {{invalid memory_order for atomic load}}
    a.wait(0, std::memory_order::release); // expected-warning {{invalid memory_order for atomic load}}
    a.wait(0, std::memory_order::acq_rel); // expected-warning {{invalid memory_order for atomic load}}
    constexpr std::memory_order kRel = std::memory_order::release;
    const std::memory_order& kRelRef = kRel;
    const std::memory_order& kAcqRelTempRef = std::memory_order::acq_rel;
    a.wait(0, kRel); // expected-warning {{invalid memory_order for atomic load}}
    a.wait(0, kRelRef); // expected-warning {{invalid memory_order for atomic load}}
    a.wait(0, kAcqRelTempRef); // expected-warning {{invalid memory_order for atomic load}}
    a.wait(0, r49_pick_release()); // expected-warning {{invalid memory_order for atomic load}}
    constexpr R49OrderPair kPair{std::memory_order::release, std::memory_order::acquire};
    const auto [kBadLoad, kBadStore] = kPair;
    a.wait(0, kBadLoad); // expected-warning {{invalid memory_order for atomic load}}
    r49_template_wait<std::memory_order::release>(a);

    // std::atomic_ref<T>::wait
    std::atomic_ref<int> aref(ref_target);
    aref.wait(0, std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    aref.wait(0, std::memory_order::acq_rel); // expected-warning {{invalid memory_order for atomic load}}

    // std::atomic_flag::wait, test, clear
    flag.wait(false, std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    flag.wait(false, std::memory_order::acq_rel); // expected-warning {{invalid memory_order for atomic load}}
    (void)flag.test(std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    (void)flag.test(std::memory_order::acq_rel); // expected-warning {{invalid memory_order for atomic load}}
    flag.clear(std::memory_order_consume); // expected-warning {{invalid memory_order for atomic store}}
    flag.clear(std::memory_order_acquire); // expected-warning {{invalid memory_order for atomic store}}
    flag.clear(std::memory_order::acq_rel); // expected-warning {{invalid memory_order for atomic store}}
    flag.clear(kBadStore); // expected-warning {{invalid memory_order for atomic store}}

    // Free *_explicit functions (atomic_wait_explicit, atomic_flag_*_explicit)
    std::atomic_wait_explicit(&a, 0, std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    std::atomic_wait_explicit(&a, 0, std::memory_order::acq_rel); // expected-warning {{invalid memory_order for atomic load}}
    std::atomic_flag_wait_explicit(&flag, false, std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    std::atomic_flag_wait_explicit(&flag, false, std::memory_order::acq_rel); // expected-warning {{invalid memory_order for atomic load}}
    (void)std::atomic_flag_test_explicit(&flag, std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    (void)std::atomic_flag_test_explicit(&flag, std::memory_order::acq_rel); // expected-warning {{invalid memory_order for atomic load}}
    std::atomic_flag_clear_explicit(&flag, std::memory_order_consume); // expected-warning {{invalid memory_order for atomic store}}
    std::atomic_flag_clear_explicit(&flag, std::memory_order_acquire); // expected-warning {{invalid memory_order for atomic store}}
    std::atomic_flag_clear_explicit(&flag, std::memory_order::acq_rel); // expected-warning {{invalid memory_order for atomic store}}

    // Free atomic_*_explicit for atomic<T> and shared_ptr<T>
    int exp = 0;
    (void)std::atomic_load_explicit(&a, std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    std::atomic_store_explicit(&a, 1, std::memory_order_acquire); // expected-warning {{invalid memory_order for atomic store}}
    (void)std::atomic_compare_exchange_weak_explicit(&a, &exp, 1, std::memory_order_seq_cst, std::memory_order_release); // expected-warning {{invalid failure memory_order for atomic compare_exchange}}
    (void)std::atomic_compare_exchange_strong_explicit(&a, &exp, 1, std::memory_order_seq_cst, std::memory_order_acq_rel); // expected-warning {{invalid failure memory_order for atomic compare_exchange}}
    (void)std::atomic_load_explicit(&sp, std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    std::atomic_store_explicit(&sp, sp, std::memory_order_acquire); // expected-warning {{invalid memory_order for atomic store}}
    std::shared_ptr<int> sp_exp;
    (void)std::atomic_compare_exchange_weak_explicit(&sp, &sp_exp, sp, std::memory_order_seq_cst, std::memory_order_release); // expected-warning {{invalid failure memory_order for atomic compare_exchange}}
    (void)std::atomic_compare_exchange_strong_explicit(&sp, &sp_exp, sp, std::memory_order_seq_cst, std::memory_order_acq_rel); // expected-warning {{invalid failure memory_order for atomic compare_exchange}}

    // PMF and std::invoke dispatch for wait / test / clear / free explicit fns
    constexpr auto kAtomicWait = &std::atomic<int>::wait;
    constexpr auto kRefWait = &std::atomic_ref<int>::wait;
    constexpr auto kFlagWait = &std::atomic_flag::wait;
    constexpr auto kFlagTest = &std::atomic_flag::test;
    constexpr auto kFlagClear = &std::atomic_flag::clear;
    (a.*kAtomicWait)(0, std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    (aref.*kRefWait)(0, std::memory_order_acq_rel); // expected-warning {{invalid memory_order for atomic load}}
    (flag.*kFlagWait)(false, std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    (void)(flag.*kFlagTest)(std::memory_order_acq_rel); // expected-warning {{invalid memory_order for atomic load}}
    (flag.*kFlagClear)(std::memory_order_acquire); // expected-warning {{invalid memory_order for atomic store}}

    std::invoke(kAtomicWait, a, 0, std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    std::invoke(kAtomicWait, std::cref(a), 0, kRelRef); // expected-warning {{invalid memory_order for atomic load}}
    std::invoke(kRefWait, aref, 0, std::memory_order::acq_rel); // expected-warning {{invalid memory_order for atomic load}}
    std::invoke(kFlagWait, flag, false, std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    (void)std::invoke(kFlagTest, flag, std::memory_order::release); // expected-warning {{invalid memory_order for atomic load}}
    std::invoke(kFlagClear, flag, std::memory_order::acquire); // expected-warning {{invalid memory_order for atomic store}}
    std::invoke(&std::atomic_wait_explicit<int>, &a, 0, std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    std::invoke(&std::atomic_flag_wait_explicit, &flag, false, std::memory_order_acq_rel); // expected-warning {{invalid memory_order for atomic load}}
    (void)std::invoke(&std::atomic_flag_test_explicit, &flag, std::memory_order_release); // expected-warning {{invalid memory_order for atomic load}}
    std::invoke(&std::atomic_flag_clear_explicit, &flag, std::memory_order_acquire); // expected-warning {{invalid memory_order for atomic store}}
}

void test_r49_atomic_wait_and_flag_orders_clean(
    std::atomic<int>& a,
    std::atomic_flag& flag,
    int& ref_target,
    std::shared_ptr<int>& sp,
    std::memory_order runtime_ord,
    const std::memory_order defaulted_param = std::memory_order_release) {
    std::atomic_ref<int> aref(ref_target);

    // Default-argument calls and non-explicit free functions
    a.wait(0);
    aref.wait(0);
    flag.wait(false);
    (void)flag.test();
    flag.clear();
    std::atomic_wait(&a, 0);
    std::atomic_flag_wait(&flag, false);
    (void)std::atomic_flag_test(&flag);
    std::atomic_flag_clear(&flag);

    // All valid load orders on wait / test
    a.wait(0, std::memory_order::relaxed);
    a.wait(0, std::memory_order::consume);
    a.wait(0, std::memory_order::acquire);
    a.wait(0, std::memory_order::seq_cst);
    a.wait(0, r49_pick_acquire());
    r49_template_wait_ok<std::memory_order::acquire>(a);
    aref.wait(0, std::memory_order_relaxed);
    aref.wait(0, std::memory_order_consume);
    aref.wait(0, std::memory_order_acquire);
    aref.wait(0, std::memory_order_seq_cst);
    flag.wait(false, std::memory_order::relaxed);
    flag.wait(false, std::memory_order::consume);
    flag.wait(false, std::memory_order::acquire);
    flag.wait(false, std::memory_order::seq_cst);
    (void)flag.test(std::memory_order::relaxed);
    (void)flag.test(std::memory_order::consume);
    (void)flag.test(std::memory_order::acquire);
    (void)flag.test(std::memory_order::seq_cst);
    std::atomic_wait_explicit(&a, 0, std::memory_order::relaxed);
    std::atomic_wait_explicit(&a, 0, std::memory_order::consume);
    std::atomic_wait_explicit(&a, 0, std::memory_order::acquire);
    std::atomic_wait_explicit(&a, 0, std::memory_order::seq_cst);
    std::atomic_flag_wait_explicit(&flag, false, std::memory_order::acquire);
    (void)std::atomic_flag_test_explicit(&flag, std::memory_order::acquire);

    // All valid store orders on clear
    flag.clear(std::memory_order::relaxed);
    flag.clear(std::memory_order::release);
    flag.clear(std::memory_order::seq_cst);
    std::atomic_flag_clear_explicit(&flag, std::memory_order::relaxed);
    std::atomic_flag_clear_explicit(&flag, std::memory_order::release);
    std::atomic_flag_clear_explicit(&flag, std::memory_order::seq_cst);

    // RMW test_and_set allows all six orders
    (void)flag.test_and_set(std::memory_order::relaxed);
    (void)flag.test_and_set(std::memory_order::consume);
    (void)flag.test_and_set(std::memory_order::acquire);
    (void)flag.test_and_set(std::memory_order::release);
    (void)flag.test_and_set(std::memory_order::acq_rel);
    (void)flag.test_and_set(std::memory_order::seq_cst);
    (void)std::atomic_flag_test_and_set_explicit(&flag, std::memory_order::release);
    (void)std::atomic_flag_test_and_set_explicit(&flag, std::memory_order::acq_rel);

    // Valid shared_ptr free atomic_*_explicit calls
    std::shared_ptr<int> sp_exp;
    (void)std::atomic_load_explicit(&sp, std::memory_order::acquire);
    std::atomic_store_explicit(&sp, sp, std::memory_order::release);
    (void)std::atomic_compare_exchange_weak_explicit(&sp, &sp_exp, sp, std::memory_order::acq_rel, std::memory_order::acquire);
    (void)std::atomic_compare_exchange_strong_explicit(&sp, &sp_exp, sp, std::memory_order::seq_cst, std::memory_order::relaxed);

    // Runtime / non-const / defaulted-param orders must not warn
    a.wait(0, runtime_ord);
    a.wait(0, defaulted_param);
    flag.clear(runtime_ord);
    std::memory_order mut_ord = std::memory_order::release;
    const std::memory_order& mut_ref = mut_ord;
    a.wait(0, mut_ord);
    a.wait(0, mut_ref);

    // Discarded if constexpr and unevaluated operands must not warn
    if constexpr (false) {
        a.wait(0, std::memory_order_release);
        flag.clear(std::memory_order_acquire);
    }
    (void)noexcept(a.wait(0, std::memory_order_release));
}

// ===========================================================================
// Round 50: Signal handler validation for standard streams, container mutators,
// exception throw expressions, and exception runtime functions
// ===========================================================================

namespace std {
enum class byte : unsigned char {};
constexpr byte operator<<(byte b, int shift) noexcept {
    return static_cast<byte>(static_cast<unsigned char>(b) << shift);
}
constexpr byte operator>>(byte b, int shift) noexcept {
    return static_cast<byte>(static_cast<unsigned char>(b) >> shift);
}

template <size_t N>
struct bitset {
    unsigned long bits = 0;
    bitset operator<<(size_t n) const noexcept { return {bits << n}; }
    bitset operator>>(size_t n) const noexcept { return {bits >> n}; }
};

struct locale {};

struct ios_base {
    using fmtflags = unsigned;
    using iostate = unsigned;
    using openmode = unsigned;
    static constexpr iostate goodbit = 0;
    static constexpr iostate failbit = 1;
    struct Init {
        Init();
        ~Init();
    };
    fmtflags flags() const noexcept;
    fmtflags flags(fmtflags);
    long precision() const noexcept;
    long precision(long);
    long width() const noexcept;
    long width(long);
    locale imbue(const locale&);
    locale getloc() const;
    static bool sync_with_stdio(bool = true);
    static int xalloc();
    long& iword(int);
    void*& pword(int);
};

template <typename CharT, typename Traits = char_traits<CharT>>
struct basic_streambuf {
    basic_streambuf();
    ~basic_streambuf();
    int sputc(CharT);
    long sputn(const CharT*, long);
    int sgetc();
    int pubsync();
};

template <typename CharT, typename Traits = char_traits<CharT>>
struct basic_ios : ios_base {
    bool good() const noexcept;
    bool eof() const noexcept;
    bool fail() const noexcept;
    bool bad() const noexcept;
    iostate rdstate() const noexcept;
    void clear(iostate = goodbit);
    void setstate(iostate);
    iostate exceptions() const noexcept;
    void exceptions(iostate);
    CharT fill() const;
    CharT fill(CharT);
    basic_streambuf<CharT, Traits>* rdbuf() const noexcept;
    basic_streambuf<CharT, Traits>* rdbuf(basic_streambuf<CharT, Traits>*);
    explicit operator bool() const noexcept;
    bool operator!() const noexcept;
};

template <typename CharT, typename Traits = char_traits<CharT>>
struct basic_ostream : basic_ios<CharT, Traits> {
    struct sentry {
        explicit sentry(basic_ostream&);
        ~sentry();
    };
    basic_ostream& operator<<(int);
    basic_ostream& operator<<(double);
    basic_ostream& operator<<(basic_ostream& (*)(basic_ostream&));
    basic_ostream& put(CharT);
    basic_ostream& write(const CharT*, long);
    basic_ostream& flush();
    basic_ostream& seekp(long);
    long tellp();
    basic_ostream* tie() const noexcept;
    basic_ostream* tie(basic_ostream*);
};

template <typename CharT, typename Traits = char_traits<CharT>>
struct basic_istream : basic_ios<CharT, Traits> {
    struct sentry {
        explicit sentry(basic_istream&);
        ~sentry();
    };
    basic_istream& operator>>(int&);
    int get();
    basic_istream& getline(CharT*, long);
    basic_istream& read(CharT*, long);
    int peek();
    basic_istream& ignore(long = 1);
    int sync();
    long gcount() const noexcept;
};

template <typename CharT, typename Traits = char_traits<CharT>>
struct basic_iostream : basic_istream<CharT, Traits>, basic_ostream<CharT, Traits> {};

template <typename CharT, typename Traits = char_traits<CharT>>
struct basic_ostringstream : basic_ostream<CharT, Traits> {
    basic_ostringstream();
    ~basic_ostringstream();
    basic_string<CharT, Traits> str() const;
    void str(const basic_string<CharT, Traits>&);
};

template <typename CharT, typename Traits = char_traits<CharT>>
struct basic_ifstream : basic_istream<CharT, Traits> {
    basic_ifstream();
    explicit basic_ifstream(const char*);
    ~basic_ifstream();
    void open(const char*);
    void close();
    bool is_open() const noexcept;
};

template <typename CharT, typename Traits = char_traits<CharT>>
struct basic_osyncstream : basic_ostream<CharT, Traits> {
    explicit basic_osyncstream(basic_ostream<CharT, Traits>&);
    ~basic_osyncstream();
    void emit();
};

using ostream = basic_ostream<char>;
using istream = basic_istream<char>;
using ostringstream = basic_ostringstream<char>;
using ifstream = basic_ifstream<char>;
using osyncstream = basic_osyncstream<char>;

extern ostream cout;
extern ostream cerr;
extern istream cin;

template <typename CharT, typename Traits>
basic_ostream<CharT, Traits>& operator<<(basic_ostream<CharT, Traits>&, const CharT*);
template <typename CharT, typename Traits, typename Alloc>
basic_ostream<CharT, Traits>& operator<<(basic_ostream<CharT, Traits>&,
                                         const basic_string<CharT, Traits, Alloc>&);
template <typename Ostream, typename T>
Ostream&& operator<<(Ostream&&, const T&);
template <typename CharT, typename Traits, typename Alloc>
basic_istream<CharT, Traits>& operator>>(basic_istream<CharT, Traits>&,
                                         basic_string<CharT, Traits, Alloc>&);

template <typename CharT, typename Traits, typename Alloc>
basic_istream<CharT, Traits>& getline(basic_istream<CharT, Traits>&,
                                      basic_string<CharT, Traits, Alloc>&);
template <typename CharT, typename Traits>
basic_ostream<CharT, Traits>& endl(basic_ostream<CharT, Traits>&);
template <typename CharT, typename Traits>
basic_ostream<CharT, Traits>& ends(basic_ostream<CharT, Traits>&);
template <typename CharT, typename Traits>
basic_ostream<CharT, Traits>& flush(basic_ostream<CharT, Traits>&);
template <typename CharT, typename Traits>
basic_istream<CharT, Traits>& ws(basic_istream<CharT, Traits>&);

template <typename... Args>
void print(const char*, Args&&...);
template <typename... Args>
void println(const char*, Args&&...);
template <typename... Args>
string format(const char*, Args&&...);
template <typename OutIt, typename... Args>
OutIt format_to(OutIt, const char*, Args&&...);
string to_string(int);
int stoi(const string&);

namespace chrono {
struct seconds {
    long count = 0;
};
template <typename CharT, typename Traits>
basic_ostream<CharT, Traits>& operator<<(basic_ostream<CharT, Traits>&, seconds);
}  // namespace chrono

struct exception {};
struct runtime_error : exception {
    explicit runtime_error(const char*);
};
struct exception_ptr {};
exception_ptr current_exception() noexcept;
template <typename E>
exception_ptr make_exception_ptr(E) noexcept;
[[noreturn]] void rethrow_exception(exception_ptr);
template <typename T>
[[noreturn]] void throw_with_nested(T&&);
template <typename T>
void rethrow_if_nested(const T&);
}  // namespace std

std::string g_r50_str{};
std::vector<int> g_r50_vec{};
std::deque<int> g_r50_deq{};
std::list<int> g_r50_lst{};
std::map<int, int> g_r50_map{};
std::unordered_map<int, int> g_r50_umap{};
std::set<int> g_r50_set{};
std::exception_ptr g_r50_eptr{};
std::runtime_error g_r50_err("err");

struct R50MyStream : std::ostream {};
struct R50StreamHolder {
    std::ostringstream os;
};
struct R50CustomVal {
    int v;
};
inline std::ostream& operator<<(std::ostream& os, const R50CustomVal& c) {
    return os << c.v;
}

struct R50ThrowCtor {
    R50ThrowCtor() { throw 1; }
};
struct R50ThrowDtor {
    ~R50ThrowDtor() noexcept(false) { throw 1; }
};
struct R50ThrowDefaultInit {
    int x = (throw 1, 0);
};
void r50_default_arg_throw(int x = (throw 1, 0)) {
    (void)x;
}
void r50_helper_cout() {
    std::cout << 42;
}
void r50_helper_throw() {
    try {
        throw 42;
    } catch (...) {
    }
}
template <typename T>
void r50_tmpl_log(const T& v) {
    std::cout << v;
}
template <typename T>
void r50_tmpl_throw(T v) {
    throw v;
}

consteval int r50_consteval_checked(int x) {
    if (x < 0) throw 1;
    return x;
}
constexpr int r50_constexpr_checked(int x) {
    if (x < 0) throw 1;
    return x;
}

void r50_registered_stream_handler(int) {
    std::cout << 42; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}
void r50_registered_throw_handler(int) {
    try {
        throw 42; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    } catch (...) {
    }
}
void r50_register_signals() {
    signal(2, r50_registered_stream_handler);
    struct sigaction sa{};
    sa.sa_handler = r50_registered_throw_handler;
    (void)sa;
}

SAFECPP_SIGNAL_HANDLER void test_r50_signal_streams_bad(int, std::ifstream& ext_ifs,
                                                        R50MyStream& my_os) {
    // Member and free operator<< / operator>> (including chained ops and sub-namespace)
    std::cout << 42; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cout << "hello"; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cout << std::endl; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cout << 1 << " two " << 3.14 << std::endl; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cout << 1 << malloc(4); // expected-warning 2 {{call to non-async-signal-safe operation inside signal handler}}
    std::cout << malloc(4) << 1; // expected-warning 2 {{call to non-async-signal-safe operation inside signal handler}}
    std::cerr << g_r50_str; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cout << std::chrono::seconds{1}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    my_os << "derived"; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    R50CustomVal cv{7};
    std::cout << cv; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    int x = 0;
    std::cin >> x; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cin >> g_r50_str; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cin >> x >> x; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Stream and streambuf member methods
    std::cout.put('a'); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cout.write("hi", 2); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cout.flush(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cout.seekp(0); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::cout.tellp(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cout.clear(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cout.setstate(std::ios_base::failbit); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::cout.fill(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::cout.flags(1u); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::cout.precision(4); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::cout.width(4); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cout.exceptions(std::ios_base::failbit); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::cout.tie(&std::cerr); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::cout.rdbuf(nullptr); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::cout.getloc(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::cout.imbue(std::locale{}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::ios_base::sync_with_stdio(false); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::ios_base::xalloc(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::cout.rdbuf()->sputc('a'); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::cout.rdbuf()->pubsync(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::cin.get(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    char buf[8];
    std::cin.getline(buf, 8); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cin.read(buf, 4); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::cin.peek(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cin.ignore(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::cin.sync(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ext_ifs.open("x"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    ext_ifs.close(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Free stream / manipulator / formatting / conversion functions
    std::getline(std::cin, g_r50_str); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::endl(std::cout); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::ends(std::cout); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::flush(std::cout); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::ws(std::cin); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::print("x={}", 1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::println("x={}", 1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::format("x={}", 1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::format_to(buf, "x={}", 1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::to_string(42); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::stoi(g_r50_str); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Stream construction / destruction / aux types / rvalue stream insertion
    {
        std::ostringstream oss; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        oss << 1; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        (void)oss.str(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    }
    {
        std::ifstream ifs("foo"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    }
    {
        std::osyncstream sync_out(std::cout); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        sync_out.emit(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    }
    {
        std::ostream::sentry s(std::cout); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        (void)s;
    }
    {
        std::ios_base::Init init; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        (void)init;
    }
    {
        R50StreamHolder holder; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        (void)holder;
    }
    (void)std::ifstream("temp"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::ostringstream() << 42; // expected-warning 2 {{call to non-async-signal-safe operation inside signal handler}}

    // PMF, std::invoke, helper recursion, template helper
    constexpr auto kFlush = &std::ostream::flush;
    (std::cout.*kFlush)(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::invoke(&std::ostream::put, std::cout, 'z'); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::invoke(static_cast<std::ostream& (std::ostream::*)(int)>(&std::ostream::operator<<), std::cout, 7); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    r50_helper_cout(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    r50_tmpl_log(42); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

SAFECPP_SIGNAL_HANDLER void test_r50_signal_containers_bad(int) {
    g_r50_str += "x"; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r50_str.append("y"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r50_str.assign("z"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)(g_r50_str + "w"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r50_vec.push_back(1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r50_vec.reserve(8); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r50_deq.push_front(2); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r50_lst.push_back(3); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r50_map[1] = 2; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r50_umap[1] = 2; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    g_r50_set.insert(4); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

SAFECPP_SIGNAL_HANDLER void test_r50_signal_throws_bad(int sig) {
    // Direct throw, locally caught throw, and rethrow
    try {
        throw 42; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    } catch (...) {
        throw; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    }
    try {
        throw std::runtime_error("boom"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    } catch (...) {
    }

    // Transitive throws: helpers, templates, lambdas, std::invoke, ctors/dtors/default inits/args
    r50_helper_throw(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    r50_tmpl_throw(sig); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    []() { throw 1; }(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::invoke([]() { throw 1; }); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    constexpr void (*kThrowFn)() = &r50_helper_throw;
    kThrowFn(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    {
        R50ThrowCtor tc; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        (void)tc;
    }
    {
        R50ThrowDtor td; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        (void)td;
    }
    {
        R50ThrowDefaultInit tdi{}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        (void)tdi;
    }
    r50_default_arg_throw(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto cap_throw = [v = (throw 1, 0)]() { (void)v; }; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)cap_throw;
    // Runtime call to constexpr function containing throw
    int rt_val = r50_constexpr_checked(sig); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)rt_val;

    // Exception runtime free functions
    (void)std::current_exception(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::make_exception_ptr(42); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::rethrow_exception(g_r50_eptr); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    try {
        std::throw_with_nested(42); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    } catch (...) {
    }
    try {
        std::rethrow_if_nested(g_r50_err); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    } catch (...) {
    }
}

SAFECPP_SIGNAL_HANDLER void test_r50_signal_func_try_throw_bad(int) try {
    throw 7; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
} catch (...) {
}

SAFECPP_SIGNAL_HANDLER void test_r50_signal_streams_and_try_clean(int, std::ifstream& ext_ifs) {
    // Pure stream state queries and stream pointers/references
    (void)std::cout.good();
    (void)std::cout.fail();
    (void)std::cout.bad();
    (void)std::cout.eof();
    (void)std::cout.rdstate();
    (void)std::cout.flags();
    (void)std::cout.precision();
    (void)std::cout.width();
    (void)std::cout.exceptions();
    (void)std::cout.tie();
    (void)std::cout.rdbuf();
    (void)std::cin.gcount();
    (void)ext_ifs.is_open();
    (void)static_cast<bool>(std::cout);
    (void)!std::cout;
    std::ostream& os_ref = std::cout;
    std::ostream* os_ptr = &std::cout;
    (void)os_ref.good();
    (void)os_ptr->fail();

    // Non-stream operator<< / operator>> (bitwise shifts on std::byte and std::bitset)
    std::byte b = std::byte{1} << 2;
    b = b >> 1;
    (void)b;
    std::bitset<8> bs{1};
    bs = bs << 2;
    bs = bs >> 1;
    (void)bs;

    // Read-only container queries and non-allocating types
    (void)g_r50_str.size();
    (void)g_r50_str.empty();
    (void)g_r50_str.c_str();
    (void)g_r50_str[0];
    (void)g_r50_vec.size();
    (void)g_r50_vec.empty();
    (void)g_r50_vec[0];
    (void)g_r50_map.size();
    (void)g_r50_map.empty();

    // try/catch with no throw or unsafe calls must not warn
    try {
        int safe_v = 1;
        (void)safe_v;
    } catch (...) {
    }

    // Discarded branches, unevaluated contexts, uninvoked lambdas, and compile-time-only calls
    if constexpr (false) {
        throw 42;
        std::cout << 42;
    }
    if consteval {
        throw 42;
        std::cout << 42;
    }
    (void)noexcept(throw 42);
    (void)noexcept(std::cout << 42);
    using T = decltype(throw 42);
    (void)sizeof(T*);
    constexpr bool kCanThrow = requires { throw 42; };
    (void)kCanThrow;
    int ce_val = r50_consteval_checked(42);
    constexpr int cx_val = r50_constexpr_checked(42);
    (void)ce_val;
    (void)cx_val;
    auto uninvoked = []() {
        throw 42;
        std::cout << 42;
    };
    (void)uninvoked;
}

void test_r50_non_signal_handler_clean() {
    std::cout << 42 << std::endl;
    try {
        throw 42;
    } catch (...) {
    }
    g_r50_str += "ok";
    g_r50_map[1] = 2;
}

// ===========================================================================
// Round 51 regressions:
//   Recognize formatted C input (scanf/fscanf/sscanf/vscanf/vfscanf/vsscanf,
//   wide wscanf/fwscanf/swscanf/vwscanf/vfwscanf/vswscanf, glibc
//   __isoc99_*/__isoc23_* redirects, Annex K *_s) and complete the audit of
//   non-async-signal-safe C/POSIX stdio, wide-stdio, stdlib, time, locale,
//   syslog, dynamic-loader, and NSS functions while keeping POSIX
//   async-signal-safe functions and unrelated user functions clean.
// ===========================================================================

extern "C" {
struct R51File {
    int dummy;
};
struct R51Tm {
    int tm_sec;
};
struct R51AddrInfo {
    int ai_flags;
};
struct R51Sem {
    int dummy;
};

int scanf(const char*, ...);
int fscanf(R51File*, const char*, ...);
int sscanf(const char*, const char*, ...);
int vscanf(const char*, __builtin_va_list);
int vfscanf(R51File*, const char*, __builtin_va_list);
int vsscanf(const char*, const char*, __builtin_va_list);
int wscanf(const wchar_t*, ...);
int fwscanf(R51File*, const wchar_t*, ...);
int swscanf(const wchar_t*, const wchar_t*, ...);
int vwscanf(const wchar_t*, __builtin_va_list);
int vfwscanf(R51File*, const wchar_t*, __builtin_va_list);
int vswscanf(const wchar_t*, const wchar_t*, __builtin_va_list);
int __isoc99_scanf(const char*, ...);
int __isoc99_fscanf(R51File*, const char*, ...);
int __isoc99_sscanf(const char*, const char*, ...);
int __isoc23_scanf(const char*, ...);
int __isoc23_vswscanf(const wchar_t*, const wchar_t*, __builtin_va_list);
int scanf_s(const char*, ...);
int sscanf_s(const char*, const char*, ...);

int vsprintf(char*, const char*, __builtin_va_list);
int vsnprintf(char*, size_t, const char*, __builtin_va_list);
int dprintf(int, const char*, ...);
int vdprintf(int, const char*, __builtin_va_list);
int asprintf(char**, const char*, ...);
int vasprintf(char**, const char*, __builtin_va_list);
int wprintf(const wchar_t*, ...);
int fwprintf(R51File*, const wchar_t*, ...);
int swprintf(wchar_t*, size_t, const wchar_t*, ...);
int vwprintf(const wchar_t*, __builtin_va_list);
int vfwprintf(R51File*, const wchar_t*, __builtin_va_list);
int vswprintf(wchar_t*, size_t, const wchar_t*, __builtin_va_list);
int __printf_chk(int, const char*, ...);
int __fgets_chk(char*, size_t, int, R51File*);

int putchar(int);
int putc(int, R51File*);
int fputc(int, R51File*);
char* fgets(char*, int, R51File*);
int getchar(void);
int getc(R51File*);
int fgetc(R51File*);
int ungetc(int, R51File*);
size_t fread(void*, size_t, size_t, R51File*);
size_t fwrite(const void*, size_t, size_t, R51File*);
R51File* fopen(const char*, const char*);
R51File* freopen(const char*, const char*, R51File*);
R51File* fdopen(int, const char*);
int fclose(R51File*);
int fflush(R51File*);
int fseek(R51File*, long, int);
long ftell(R51File*);
void rewind(R51File*);
int setvbuf(R51File*, char*, int, size_t);
R51File* tmpfile(void);
void perror(const char*);
long getline(char**, size_t*, R51File*);
long getdelim(char**, size_t*, int, R51File*);
R51File* popen(const char*, const char*);
int pclose(R51File*);
void flockfile(R51File*);
void funlockfile(R51File*);
int ftrylockfile(R51File*);
int getc_unlocked(R51File*);
int putc_unlocked(int, R51File*);
int fgetwc(R51File*);
int fputwc(wchar_t, R51File*);
wchar_t* fgetws(wchar_t*, int, R51File*);
int fputws(const wchar_t*, R51File*);
int fwide(R51File*, int);
R51File* open_memstream(char**, size_t*);
R51File* fmemopen(void*, size_t, const char*);

void* aligned_alloc(size_t, size_t);
int posix_memalign(void**, size_t, size_t);
char* strdup(const char*);
int atexit(void (*)(void));
void quick_exit(int);
int at_quick_exit(void (*)(void));
int system(const char*);
int setenv(const char*, const char*, int);
int unsetenv(const char*);
int putenv(char*);
int rand(void);
void srand(unsigned);
char* ctime(const long*);
char* asctime(const R51Tm*);
long mktime(R51Tm*);
size_t strftime(char*, size_t, const char*, const R51Tm*);
void tzset(void);
char* setlocale(int, const char*);
void* localeconv(void);
char* strtok(char*, const char*);
void vsyslog(int, const char*, __builtin_va_list);
void openlog(const char*, int, int);
void closelog(void);
void* dlopen(const char*, int);
void* dlsym(void*, const char*);
int dlclose(void*);
char* dlerror(void);
int getaddrinfo(const char*, const char*, const R51AddrInfo*, R51AddrInfo**);
void freeaddrinfo(R51AddrInfo*);
void* getpwnam(const char*);
void* getpwuid(unsigned);
void* getgrnam(const char*);
void* getgrgid(unsigned);
int mkstemp(char*);
char* mkdtemp(char*);
char* realpath(const char*, char*);
void qsort(void*, size_t, size_t, int (*)(const void*, const void*));

// Async-signal-safe POSIX/C functions (must NOT be flagged)
void _Exit(int);
void abort(void);
long read(int, void*, size_t);
int open(const char*, int);
int close(int);
int kill(int, int);
int raise(int);
int sigaction(int, const struct sigaction*, struct sigaction*);
int sigprocmask(int, const void*, void*);
int sem_post(R51Sem*);
void* memcpy(void*, const void*, size_t);
void* memmove(void*, const void*, size_t);
void* memset(void*, int, size_t);
size_t strlen(const char*);
int strcmp(const char*, const char*);
size_t strnlen(const char*, size_t);
char* stpcpy(char*, const char*);
char* strncpy(char*, const char*, size_t);
char* strtok_r(char*, const char*, char**);
long __read_chk(int, void*, size_t, size_t);
}  // extern "C"

namespace std {
using ::scanf;
using ::fscanf;
using ::sscanf;
using ::vscanf;
using ::vfscanf;
using ::vsscanf;
using ::wscanf;
using ::fwscanf;
using ::swscanf;
using ::vwscanf;
using ::vfwscanf;
using ::vswscanf;
using ::vsprintf;
using ::vsnprintf;
using ::wprintf;
using ::fwprintf;
using ::swprintf;
using ::vwprintf;
using ::vfwprintf;
using ::vswprintf;
using ::fgets;
using ::fread;
using ::fwrite;
using ::fopen;
using ::fclose;
using ::fflush;
using ::perror;
using ::exit;
using ::_Exit;
using ::quick_exit;
using ::system;
using ::rand;
using ::srand;
using ::ctime;
using ::asctime;
using ::mktime;
using ::strftime;
using ::setlocale;
using ::strtok;
using ::abort;
using ::memcpy;
using ::memset;
using ::strlen;
}  // namespace std

namespace r51_user_ns {
int scanf(const char*, int*) { return 0; }
void fgets(char*, int) {}
void exit(int) {}
void localtime(const long*) {}
}  // namespace r51_user_ns

struct R51CustomScanner {
    int scanf(const char*, int*) { return 0; }
    void exit(int) {}
};

static int r51_helper_scanf(int* out) {
    return std::scanf("%d", out);
}

SAFECPP_SIGNAL_HANDLER void test_r51_signal_scanf_family_bad(
    int, R51File* fp, __builtin_va_list ap) {
    int v = 0;
    char buf[16] = "42";
    wchar_t wbuf[16] = L"42";

    (void)std::scanf("%d", &v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)::scanf("%d", &v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::fscanf(fp, "%d", &v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::sscanf(buf, "%d", &v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::vscanf("%d", ap); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::vfscanf(fp, "%d", ap); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::vsscanf(buf, "%d", ap); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    (void)std::wscanf(L"%d", &v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::fwscanf(fp, L"%d", &v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::swscanf(wbuf, L"%d", &v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::vwscanf(L"%d", ap); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::vfwscanf(fp, L"%d", ap); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::vswscanf(wbuf, L"%d", ap); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    (void)__isoc99_scanf("%d", &v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)__isoc99_fscanf(fp, "%d", &v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)__isoc99_sscanf(buf, "%d", &v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)__isoc23_scanf("%d", &v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)__isoc23_vswscanf(wbuf, L"%d", ap); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)scanf_s("%d", &v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)sscanf_s(buf, "%d", &v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Function pointer, std::invoke, and transitive helper
    constexpr auto kScanf = &std::scanf;
    (void)kScanf("%d", &v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::invoke(&std::vscanf, "%d", ap); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r51_helper_scanf(&v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

SAFECPP_SIGNAL_HANDLER void test_r51_signal_stdio_and_posix_bad(
    int, R51File* fp, __builtin_va_list ap) {
    char buf[32] = {};
    wchar_t wbuf[32] = {};
    char* line = nullptr;
    size_t cap = 0;
    void* mem = nullptr;
    long t = 0;
    R51Tm tm_v{};
    R51AddrInfo* ai = nullptr;

    // Formatted output (narrow, wide, POSIX, fortified)
    (void)std::vsprintf(buf, "%d", ap); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::vsnprintf(buf, sizeof(buf), "%d", ap); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)dprintf(1, "%d", 1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)vdprintf(1, "%d", ap); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)asprintf(&line, "%d", 1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)vasprintf(&line, "%d", ap); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::wprintf(L"%d", 1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::fwprintf(fp, L"%d", 1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::swprintf(wbuf, 32, L"%d", 1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::vwprintf(L"%d", ap); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::vfwprintf(fp, L"%d", ap); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::vswprintf(wbuf, 32, L"%d", ap); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)__printf_chk(1, "%d", 1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)__fgets_chk(buf, sizeof(buf), 16, fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Other stdio / wide-stdio FILE* operations
    (void)putchar('a'); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)putc('a', fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)fputc('a', fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::fgets(buf, sizeof(buf), fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)getchar(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)getc(fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)fgetc(fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)ungetc('a', fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::fread(buf, 1, 4, fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::fwrite(buf, 1, 4, fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::fopen("a", "r"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)freopen("a", "r", fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)fdopen(1, "r"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::fclose(fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::fflush(fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)fseek(fp, 0, 0); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)ftell(fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    rewind(fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)setvbuf(fp, buf, 0, sizeof(buf)); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)tmpfile(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::perror("err"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)getline(&line, &cap, fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)getdelim(&line, &cap, '\n', fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)popen("ls", "r"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)pclose(fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    flockfile(fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    funlockfile(fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)ftrylockfile(fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)getc_unlocked(fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)putc_unlocked('a', fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)fgetwc(fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)fputwc(L'a', fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)fgetws(wbuf, 32, fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)fputws(L"hi", fp); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)fwide(fp, 0); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)open_memstream(&line, &cap); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)fmemopen(buf, sizeof(buf), "r"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // stdlib, time, locale, syslog, dlfcn, NSS
    (void)aligned_alloc(16, 16); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)posix_memalign(&mem, 16, 16); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)strdup("a"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)atexit(nullptr); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::quick_exit(1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)at_quick_exit(nullptr); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::system("true"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)setenv("K", "V", 1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)unsetenv("K"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)putenv(buf); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::rand(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::srand(1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::ctime(&t); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::asctime(&tm_v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::mktime(&tm_v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::strftime(buf, sizeof(buf), "%Y", &tm_v); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    tzset(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::setlocale(0, ""); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)localeconv(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::strtok(buf, ","); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    vsyslog(1, "%s", ap); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    openlog("app", 0, 0); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    closelog(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)dlopen("lib.so", 0); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)dlsym(mem, "sym"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)dlclose(mem); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)dlerror(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)getaddrinfo("localhost", "80", nullptr, &ai); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    freeaddrinfo(ai); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)getpwnam("root"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)getpwuid(0); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)getgrnam("root"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)getgrgid(0); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)mkstemp(buf); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)mkdtemp(buf); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)realpath("a", buf); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    qsort(buf, 4, 1, nullptr); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

SAFECPP_SIGNAL_HANDLER void test_r51_signal_async_safe_and_user_clean(int sig, R51Sem* sem) {
    char buf[16] = "a,b";
    char dst[16] = {};
    char* save = nullptr;
    struct sigaction sa{};

    // POSIX async-signal-safe calls must remain clean
    (void)write(2, "ok", 2);
    (void)read(0, buf, sizeof(buf));
    (void)__read_chk(0, buf, 4, sizeof(buf));
    int fd = open("/dev/null", 0);
    (void)close(fd);
    (void)kill(0, sig);
    (void)raise(sig);
    (void)sigaction(sig, nullptr, &sa);
    (void)sigprocmask(0, nullptr, nullptr);
    (void)sem_post(sem);
    (void)std::memcpy(dst, buf, 4);
    (void)memmove(dst, buf, 4);
    (void)std::memset(dst, 0, sizeof(dst));
    (void)__builtin_memcpy(dst, buf, 4);
    (void)std::strlen(buf);
    (void)strcmp(dst, buf);
    (void)strnlen(buf, sizeof(buf));
    (void)stpcpy(dst, buf);
    (void)strncpy(dst, buf, sizeof(dst));
    (void)strtok_r(buf, ",", &save);

    // User-defined functions in non-std namespaces and member functions must remain clean
    int v = 0;
    (void)r51_user_ns::scanf("%d", &v);
    r51_user_ns::fgets(buf, sizeof(buf));
    r51_user_ns::exit(0);
    long t = 0;
    r51_user_ns::localtime(&t);
    R51CustomScanner cs;
    (void)cs.scanf("%d", &v);
    cs.exit(0);

    // Discarded / unevaluated contexts must remain clean
    if constexpr (false) {
        (void)std::scanf("%d", &v);
    }
    if consteval {
        (void)std::scanf("%d", &v);
    }
    (void)sizeof(std::scanf("%d", &v));

    if (sig == 0) {
        _exit(1);
    } else if (sig == 1) {
        std::_Exit(1);
    } else if (sig == 2) {
        std::abort();
    }
}

void test_r51_non_signal_handler_clean(R51File* fp) {
    int v = 0;
    char buf[16] = {};
    (void)std::scanf("%d", &v);
    (void)std::fgets(buf, sizeof(buf), fp);
    (void)std::setlocale(0, "");
    std::exit(0);
}

// ===========================================================================
// Round 52: Guarded local static / thread_local initialization in signal handlers
// ===========================================================================

static volatile int g_r52_sig_flag = 1;
static int g_r52_ext = 7;

static int r52_init() {
    return g_r52_sig_flag;
}

static int r52_malloc_wrapper() {
    void* p = malloc(8);
    return p != nullptr ? 1 : 0;
}

struct R52ConstexprTrivial {
    int a;
    int b;
    constexpr R52ConstexprTrivial(int x, int y) : a(x), b(y) {}
};

struct R52TrivialPOD {
    int a;
    int b;
};

struct R52DefaultInitConst {
    int x = 0;
};

struct R52DefaultInitDyn {
    int x = r52_init();
};

struct R52NonTrivialCtor {
    int a;
    R52NonTrivialCtor() : a(g_r52_sig_flag) {}
};

struct R52ConstexprCtorDynArg {
    int a;
    constexpr R52ConstexprCtorDynArg(int x) : a(x) {}
};

struct R52NonTrivialDtor {
    int a;
    constexpr R52NonTrivialDtor(int x) : a(x) {}
    ~R52NonTrivialDtor() {}
};

struct R52HasNonTrivialDtorMember {
    R52NonTrivialDtor m;
    constexpr R52HasNonTrivialDtorMember(int x) : m(x) {}
};

struct R52AggWithRef {
    const R52NonTrivialDtor& r;
};

struct R52ConstexprDtorSafe {
    int a;
    constexpr R52ConstexprDtorSafe(int x) : a(x) {}
    constexpr ~R52ConstexprDtorSafe() {
        if (!__builtin_is_constant_evaluated()) {
            g_r52_sig_flag = 0;
        }
    }
};

struct R52Pair {
    int a;
    int b;
};

static constexpr R52Pair r52_make_pair_ce() {
    return {1, 2};
}

static R52Pair r52_make_pair_dyn() {
    return {r52_init(), 2};
}

static constexpr int r52_compile_time_only() {
    if consteval {
        return 42;
    }
    return r52_malloc_wrapper();
}

static int r52_cached() {
    static int value = r52_init();
    return value;
}

static int r52_cached_nontrivial_dtor() {
    static R52NonTrivialDtor obj{1};
    return obj.a;
}

static int r52_cached_tl_dyn() {
    thread_local int value = r52_init();
    return value;
}

static int r52_cached_const_safe() {
    static int value = 0;
    static std::atomic<int> atom{0};
    return value + atom.load();
}

template <typename T>
static T r52_tmpl_cached() {
    static T value = static_cast<T>(r52_init());
    return value;
}

template <typename T>
static T r52_tmpl_const_safe() {
    static T value = T{};
    return value;
}

// Uninstantiated dependent signal handler template must not crash constant-init checks.
template <typename T>
SAFECPP_SIGNAL_HANDLER void test_r52_dependent_template_no_crash(int) {
    static T dep_val = r52_tmpl_const_safe<T>();
    (void)dep_val;
}

SAFECPP_SIGNAL_HANDLER void test_r52_signal_guarded_static_bad(int) {
    int local_x = 1;

    // Direct dynamically initialized local statics
    static int v_dyn = r52_init(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)v_dyn;
    static int v_unsafe = r52_malloc_wrapper(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)v_unsafe;
    static R52NonTrivialCtor ntc; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)ntc;
    static R52ConstexprCtorDynArg ce_dyn{r52_init()}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)ce_dyn;
    static R52DefaultInitDyn def_dyn; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)def_dyn;

    // Constant-initialized local statics with non-trivial destructors (__cxa_guard + __cxa_atexit)
    static R52NonTrivialDtor ntd{1}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)ntd;
    static constinit R52NonTrivialDtor ci_ntd{1}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)ci_ntd;
    static R52HasNonTrivialDtorMember ntd_mem{1}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)ntd_mem;
    static R52NonTrivialDtor ntd_arr[2]{1, 2}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)ntd_arr;

    // Dynamic or lifetime-extended-dtor static references and structured bindings
    static const int& lref_dyn = r52_init(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)lref_dyn;
    static int&& rref_dyn = r52_init(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)rref_dyn;
    static const int& lref_auto = local_x; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)lref_auto;
    static const R52NonTrivialDtor& lref_ntd = R52NonTrivialDtor{1}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)lref_ntd;
    static R52AggWithRef agg_ntd{R52NonTrivialDtor{1}}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)agg_ntd;
    static auto [sb_a, sb_b] = r52_make_pair_dyn(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)sb_a;
    (void)sb_b;

    // Dynamically initialized or non-trivially destructed local thread_local variables
    thread_local int tl_dyn = r52_init(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)tl_dyn;
    thread_local R52NonTrivialCtor tl_ntc; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)tl_ntc;
    thread_local R52NonTrivialDtor tl_ntd{1}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)tl_ntd;
    static thread_local int stl_dyn = r52_init(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)stl_dyn;

    // Inside if init-statement, active if constexpr, and invoked lambda
    if (static int if_dyn = r52_init(); if_dyn > 0) { // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    }
    if constexpr (true) {
        static int active_dyn = r52_init(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        (void)active_dyn;
    }
    (void)[]() { static int lam_dyn = r52_init(); return lam_dyn; }(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Transitive helpers, constructors, and template helpers
    (void)r52_cached(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r52_cached_nontrivial_dtor(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r52_cached_tl_dyn(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r52_tmpl_cached<int>(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    {
        struct R52CtorStaticLocal {
            R52CtorStaticLocal() {
                static int ctor_v = r52_init();
                (void)ctor_v;
            }
        };
        R52CtorStaticLocal cs; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        (void)cs;
    }
}

static void r52_signal_reg_handler(int) {
    (void)r52_cached(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

static void r52_sigaction_reg_handler(int) {
    static int reg_dyn = r52_init(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)reg_dyn;
}

static void r52_register_handlers() {
    (void)signal(2, r52_signal_reg_handler);
    struct sigaction sa{};
    sa.sa_handler = r52_sigaction_reg_handler;
    (void)sigaction(2, &sa, nullptr);
}

SAFECPP_SIGNAL_HANDLER void test_r52_signal_const_static_clean(int) {
    // Constant-initialized, trivially destructed local statics must remain clean
    static volatile int flag = 0;
    static int counter = 0;
    static int uninit;
    static constexpr int k = 42;
    static constinit int ci = 7;
    static R52ConstexprTrivial s{1, 2};
    static R52TrivialPOD pod;
    static R52TrivialPOD pod_arr[4];
    static R52DefaultInitConst def_const;
    static std::atomic<int> atom_init{0};
    static std::atomic<int> atom_def;
    static const int& lref_global = g_r52_ext;
    static const int& lref_lit = 42;
    static int& lref_static = counter;
    static auto [ce_a, ce_b] = r52_make_pair_ce();
    static int ce_only = r52_compile_time_only();
    [[clang::no_destroy]] static R52NonTrivialDtor nd_ce{1};
    static R52ConstexprDtorSafe ce_dtor{1};
    extern int g_r52_ext_decl;

    // Constant-initialized, trivially destructed local thread_local variables must remain clean
    thread_local int tl_zero = 0;
    thread_local int tl_uninit;
    thread_local R52TrivialPOD tl_pod;
    thread_local std::atomic<int> tl_atom{0};

    // Transitive constant-initialized helpers
    (void)r52_cached_const_safe();
    (void)r52_tmpl_const_safe<int>();

    // Discarded / unevaluated / uninvoked contexts must remain clean
    if constexpr (false) {
        static int discarded = r52_init();
        (void)discarded;
    }
    if consteval {
        static int ce_branch = r52_init();
        (void)ce_branch;
    }
    (void)sizeof([]() {
        static int uneval = r52_init();
        return uneval;
    }());
    auto uninvoked = []() {
        static int uninv = r52_init();
        return uninv;
    };

    (void)flag;
    (void)counter;
    (void)uninit;
    (void)k;
    (void)ci;
    (void)s;
    (void)pod;
    (void)pod_arr;
    (void)def_const;
    (void)atom_init.load();
    (void)atom_def.load();
    (void)lref_global;
    (void)lref_lit;
    (void)lref_static;
    (void)ce_a;
    (void)ce_b;
    (void)ce_only;
    (void)nd_ce;
    (void)ce_dtor;
    (void)g_r52_ext_decl;
    (void)tl_zero;
    (void)tl_uninit;
    (void)tl_pod;
    (void)tl_atom.load();
    (void)uninvoked;
}

void test_r52_non_signal_handler_clean() {
    static int v_dyn = r52_init();
    static R52NonTrivialDtor ntd{1};
    thread_local int tl_dyn = r52_init();
    (void)v_dyn;
    (void)ntd;
    (void)tl_dyn;
    (void)r52_cached();
}

// ===========================================================================
// Round 53: Dynamic non-local thread_local initialization at handler accesses
// ===========================================================================

static int r53_initialize() {
    puts("init");
    return 1;
}

struct R53EmptyPOD {};

struct R53PartialDefaultInit {
    R52TrivialPOD p;
    int x = 1;
};

struct R53Incomplete;

struct R53PolyBase {
    virtual ~R53PolyBase() = default;
};

R53PolyBase* r53_get_poly();

struct R53TupleLike {
    int a;
    int b;
};

namespace std {
template <>
struct tuple_size<R53TupleLike> {
    static constexpr size_t value = 2;
};
template <size_t I>
struct tuple_element<I, R53TupleLike> {
    using type = int;
};
}  // namespace std

template <size_t I>
static int get(const R53TupleLike& t) {
    return I == 0 ? t.a : t.b;
}

// Dynamically initialized or non-trivially destructed non-local TLS
thread_local int r53_value = r53_initialize();
thread_local int r53_dyn_safe_fn = r52_init();
static thread_local int r53_st_dyn = r52_init();
inline thread_local int r53_inl_dyn = r52_init();
namespace {
thread_local int r53_anon_dyn = r52_init();
}  // namespace
thread_local R52NonTrivialCtor r53_ntc;
thread_local R52NonTrivialDtor r53_ntd{1};
thread_local constinit R52NonTrivialDtor r53_ci_ntd{1};
thread_local R52HasNonTrivialDtorMember r53_ntd_mem{1};
thread_local R52NonTrivialDtor r53_ntd_arr[2]{1, 2};
thread_local R53PartialDefaultInit r53_pdi;
thread_local R52TrivialPOD r53_pod;
thread_local R52TrivialPOD r53_pod_arr[4];
static R53PolyBase g_r53_poly;
thread_local R53PolyBase* r53_poly_dyn = r53_get_poly();
thread_local R53PolyBase& r53_poly_const = g_r53_poly;

extern thread_local int r53_ext_tl;
extern thread_local int r53_ext_arr[];
extern constinit thread_local int r53_ext_ci_arr[];
extern constinit thread_local R52NonTrivialDtor r53_ext_ci_ntd;
extern constinit thread_local R52ConstexprDtorSafe r53_ext_ci_ced;
extern thread_local R53Incomplete r53_ext_inc;
extern constinit thread_local R53Incomplete r53_ext_inc_ci;
extern thread_local int r53_ext_then_dyn;
extern thread_local int r53_ext_then_const;

template <typename T>
thread_local T r53_vt_dyn = static_cast<T>(r52_init());
template <typename T>
thread_local T r53_vt_const = T{};
template <typename T>
thread_local T r53_vt_ext_const = T{};
extern template thread_local int r53_vt_ext_const<int>;
template <typename T>
constinit thread_local T r53_vt_ext_ci = T{};
extern template thread_local int r53_vt_ext_ci<int>;

struct R53Holder {
    static thread_local int s_dyn;
    static thread_local int s_const;
    static thread_local int s_ext_only;
    static constinit thread_local int s_ext_ci;
    static thread_local R52NonTrivialDtor s_ntd;
    inline static thread_local int s_inline_dyn = r52_init();
    inline static thread_local int s_inline_const = 5;
    static int read_dyn() { return s_dyn; }
    static int read_const() { return s_const; }
};
thread_local int R53Holder::s_dyn = r52_init();
thread_local int R53Holder::s_const = 3;
thread_local R52NonTrivialDtor R53Holder::s_ntd{1};

// Constant-initialized, trivially destructed non-local TLS and GNU __thread
thread_local int r53_zero = 0;
thread_local int r53_uninit;
thread_local int r53_int_arr[4];
thread_local volatile int r53_sig_flag = 0;
thread_local constexpr int r53_ce = 42;
thread_local constinit int r53_ci = 7;
thread_local const int r53_const_k = 5;
thread_local R52ConstexprTrivial r53_s{1, 2};
thread_local R52TrivialPOD r53_pod_val{};
thread_local R52TrivialPOD r53_pod_arr_val[4]{};
thread_local R53EmptyPOD r53_empty_pod;
thread_local R52DefaultInitConst r53_def_const;
thread_local std::atomic<int> r53_atom_zero{0};
thread_local std::atomic<int> r53_atom_def;
thread_local int* r53_ptr_null = nullptr;
thread_local int* r53_ptr_g = &g_r52_ext;
thread_local int& r53_ref_g = g_r52_ext;
[[clang::no_destroy]] thread_local R52NonTrivialDtor r53_nd_ntd{1};
thread_local R52ConstexprDtorSafe r53_ced{1};
extern constinit thread_local int r53_ext_ci_tl;
[[clang::require_constant_initialization]] extern thread_local int r53_ext_rci_tl;
[[clang::no_destroy]] extern constinit thread_local R52NonTrivialDtor r53_ext_ci_nd_ntd;
__thread int r53_gnu_tl = 0;
extern __thread int r53_ext_gnu_tl;
static thread_local int r53_st_const = 0;
inline thread_local int r53_inl_const = 9;

// TLS references/pointers to TLS temporaries or TLS objects (dynamically initialized)
thread_local const int& r53_ref_lit = 42;
thread_local int& r53_ref_tl = r53_zero;
thread_local int* r53_ptr_tl = &r53_zero;
thread_local const R52NonTrivialDtor& r53_ref_ntd = R52NonTrivialDtor{1};
thread_local R52AggWithRef r53_agg_ntd{R52NonTrivialDtor{1}};

// Structured bindings
thread_local auto [r53_sb_ce_a, r53_sb_ce_b] = r52_make_pair_ce();
thread_local auto [r53_sb_dyn_a, r53_sb_dyn_b] = r52_make_pair_dyn();
thread_local auto [r53_sb_tup_a, r53_sb_tup_b] = R53TupleLike{1, 2};

struct R53WithDefInitBad {
    int x = r53_value;
};

struct R53WithDefInitGood {
    int x = r53_zero;
};

static void r53_take_def_arg_bad(int x = r53_value) {
    (void)x;
}

static void r53_take_def_arg_good(int x = r53_zero) {
    (void)x;
}

struct R53WithCtorInitBad {
    int x;
    R53WithCtorInitBad() : x(r53_value) {}
};

struct R53WithDtorUseBad {
    ~R53WithDtorUseBad() { (void)r53_value; }
};

static int r53_helper_read_dyn() {
    return r53_value;
}

static int r53_helper_read_const() {
    return r53_zero + r53_atom_zero.load() + r53_atom_def.load();
}

template <typename T>
struct R53DepHolder {
    static thread_local T s_tl;
};

// Uninstantiated dependent template must not crash or false-positive.
template <typename T>
SAFECPP_SIGNAL_HANDLER void test_r53_dependent_template_no_crash(int) {
    (void)R53DepHolder<T>::s_tl;
    (void)r53_vt_dyn<T>;
}

template <typename T>
SAFECPP_SIGNAL_HANDLER void test_r53_instantiated_template_bad(int) {
    (void)r53_vt_dyn<T>; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

static void r53_force_instantiation() {
    test_r53_instantiated_template_bad<int>(0);
}

SAFECPP_SIGNAL_HANDLER void test_r53_signal_non_local_tls_bad(int) {
    // Namespace-scope / static / inline / anon / template dynamically initialized TLS
    (void)r53_value; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)&r53_value; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    r53_value = 2; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    int& r_ref = r53_value; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r_ref;
    (void)r53_dyn_safe_fn; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_st_dyn; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_inl_dyn; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_anon_dyn; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_ntc.a; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_ntd.a; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_ci_ntd.a; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_ntd_mem.m.a; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_ntd_arr[0].a; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_pdi.x; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_pod.a; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_pod_arr[0].a; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_vt_dyn<int>; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_vt_ext_const<int>; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Extern non-constinit, non-trivial dtor, incomplete, and later-defined dynamic TLS
    (void)r53_ext_tl; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_ext_arr[0]; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_ext_ci_ntd.a; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_ext_ci_ced.a; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)&r53_ext_inc; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)&r53_ext_inc_ci; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_ext_then_dyn; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    extern thread_local int r53_blk_ext;
    (void)r53_blk_ext; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Class static thread_local data members (DeclRefExpr and MemberExpr)
    R53Holder h;
    R53Holder* hp = &h;
    (void)R53Holder::s_dyn; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)h.s_dyn; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)hp->s_dyn; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)R53Holder::s_ext_only; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)R53Holder::s_ntd.a; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)R53Holder::s_inline_dyn; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)R53Holder::read_dyn(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Dynamically initialized TLS references/pointers and structured bindings
    (void)r53_ref_lit; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_ref_tl; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_ptr_tl; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_ref_ntd.a; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_agg_ntd.r.a; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_sb_dyn_a; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)r53_sb_tup_a; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Transitive helpers, lambdas, default init/arg, ctor/dtor, polymorphic typeid
    (void)r53_helper_read_dyn(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)[]() { return r53_value; }(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto cap = [x = r53_value]() { return x; }; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)cap;
    R53WithDefInitBad wdi; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)wdi;
    r53_take_def_arg_bad(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    R53WithCtorInitBad wci; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)wci;
    R53WithDtorUseBad wdu; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)wdu;
    (void)typeid(*r53_poly_dyn); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

static void r53_signal_reg_handler(int) {
    (void)r53_value; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

static void r53_sigaction_reg_handler(int) {
    (void)r53_helper_read_dyn(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

static void r53_register_handlers() {
    (void)signal(2, r53_signal_reg_handler);
    struct sigaction sa{};
    sa.sa_handler = r53_sigaction_reg_handler;
    (void)sigaction(2, &sa, nullptr);
}

SAFECPP_SIGNAL_HANDLER void test_r53_signal_const_non_local_tls_clean(int) {
    R53Holder h;
    R53Holder* hp = &h;
    (void)r53_zero;
    (void)r53_uninit;
    (void)r53_int_arr[0];
    (void)r53_sig_flag;
    (void)r53_ce;
    (void)r53_ci;
    (void)r53_const_k;
    (void)r53_s.a;
    (void)r53_pod_val.a;
    (void)r53_pod_arr_val[0].a;
    (void)r53_empty_pod;
    (void)r53_def_const.x;
    (void)r53_atom_zero.load();
    (void)r53_atom_def.load();
    (void)r53_ptr_null;
    (void)r53_ptr_g;
    (void)r53_ref_g;
    (void)r53_nd_ntd.a;
    (void)r53_ced.a;
    (void)r53_ext_ci_tl;
    (void)r53_ext_ci_arr[0];
    (void)r53_ext_rci_tl;
    (void)r53_ext_ci_nd_ntd.a;
    (void)r53_gnu_tl;
    (void)r53_ext_gnu_tl;
    (void)r53_st_const;
    (void)r53_inl_const;
    (void)r53_ext_then_const;
    (void)r53_vt_const<int>;
    (void)r53_vt_ext_ci<int>;
    (void)R53Holder::s_const;
    (void)h.s_const;
    (void)hp->s_const;
    (void)R53Holder::s_ext_ci;
    (void)R53Holder::s_inline_const;
    (void)R53Holder::read_const();
    (void)r53_sb_ce_a;
    (void)r53_helper_read_const();
    R53WithDefInitGood wdig;
    (void)wdig;
    r53_take_def_arg_good();

    extern constinit thread_local int r53_blk_ext_ci;
    (void)r53_blk_ext_ci;
    extern thread_local int r53_zero;
    (void)r53_zero;

    // Unevaluated, discarded, and uninvoked contexts must remain clean
    (void)sizeof(r53_value);
    (void)sizeof(h.s_dyn);
    decltype(r53_value) x = 0;
    (void)x;
    (void)noexcept(r53_value);
    (void)requires { r53_value; };
    (void)typeid(r53_value);
    (void)typeid(r53_poly_const);
    if constexpr (false) {
        (void)r53_value;
        (void)h.s_dyn;
    }
    if consteval {
        (void)r53_value;
    }
    auto uninvoked = []() { return r53_value; };
    (void)uninvoked;
}

void test_r53_non_signal_handler_clean() {
    (void)r53_value;
    (void)R53Holder::s_dyn;
    (void)r53_ext_tl;
    (void)r53_sb_dyn_a;
    (void)r53_helper_read_dyn();
}

thread_local int r53_ext_then_const = 42;
thread_local int r53_ext_then_dyn = r52_init();

// ===========================================================================
// Round 55 regressions (IC_kwDOWaTJHM8AAAAB6xBp_g):
// Include exceptional exits and scoped RAII unwinding in mutex leak analysis
// ===========================================================================

namespace r55_eh_mutex {

void may_throw();
int may_throw_int();
void no_throw() noexcept;
[[noreturn]] void throw_error();

void trivial_local_helper(int& x) { ++x; }

void wrapper_calling_may_throw() { may_throw(); }

void safe_catching_helper() {
    try {
        may_throw();
    } catch (...) {
    }
}

void rethrow_helper() {
    try {
        may_throw();
    } catch (...) {
        throw;
    }
}

void take_throwing_default(int = may_throw_int()) noexcept {}

struct ThrowingCtor {
    ThrowingCtor();
    ~ThrowingCtor() noexcept {}
};

struct NoThrowCtor {
    NoThrowCtor() noexcept {}
    ~NoThrowCtor() noexcept {}
};

struct PolyBase {
    virtual ~PolyBase() = default;
    virtual void v_may_throw() {}
    virtual void v_no_throw() noexcept {}
};

struct PolyDerived : PolyBase {};

struct UnlockGuard {
    std::mutex& m;
    ~UnlockGuard() { m.unlock(); }
};

struct SharedUnlockGuard {
    std::shared_mutex& m;
    explicit SharedUnlockGuard(std::shared_mutex& mtx) : m(mtx) {}
    ~SharedUnlockGuard() { m.unlock_shared(); }
};

struct DismissablePtrGuard {
    std::mutex* m;
    void dismiss() { m = nullptr; }
    ~DismissablePtrGuard() {
        if (m) m->unlock();
    }
};

template <typename F>
struct ScopeGuard {
    F fn;
    ~ScopeGuard() { fn(); }
};
template <typename F>
ScopeGuard(F) -> ScopeGuard<F>;

struct CondGuardBad {
    std::mutex& m;
    bool active;
    ~CondGuardBad() {
        if (active) m.unlock();
    }
};

struct EarlyReturnGuardBad {
    std::mutex& m;
    bool skip;
    ~EarlyReturnGuardBad() {
        if (skip) return;
        m.unlock();
    }
};

// --- Positive tests (leaks / double-locks MUST be diagnosed) ---

// Exact Codex reproducer: throwing call between manual lock/unlock.
void eh_manual_lock_may_throw_bad(std::mutex& m) {
    m.lock();
    may_throw(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Typed catch does not catch all exception types.
void eh_typed_catch_escapes_bad(std::mutex& m) {
    m.lock();
    try { // expected-warning {{mutex locked without matching unlock on exit path}}
        may_throw();
    } catch (int) {
        m.unlock();
    }
    m.unlock();
}

// Catch-all forgets to unlock before falling through.
void eh_catch_all_forgets_unlock_bad(std::mutex& m) {
    m.lock();
    try {
        may_throw();
    } catch (...) {
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

// Catch-all throws before unlocking.
void eh_catch_all_throws_before_unlock_bad(std::mutex& m) {
    m.lock();
    try {
        may_throw();
    } catch (...) {
        may_throw(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
        throw;
    }
    m.unlock();
}

// Released unique_lock no longer protects against throwing calls.
void eh_released_unique_lock_bad(std::mutex& m) {
    std::unique_lock<std::mutex> lk(m);
    (void)lk.release();
    may_throw(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Conditionally released unique_lock leaks on the released branch.
void eh_cond_released_unique_lock_bad(std::mutex& m, bool cond) {
    std::unique_lock<std::mutex> lk(m);
    if (cond) {
        (void)lk.release();
    }
    may_throw(); // expected-warning {{mutex locked without matching unlock on exit path}}
    if (!lk.owns_lock()) {
        m.unlock();
    }
}

// Multiple mutexes: one guarded, one manual -> manual mutex still leaks on throw.
void eh_partial_manual_guard_bad(std::mutex& m1, std::mutex& m2) {
    m1.lock();
    std::lock_guard<std::mutex> lk2(m2);
    may_throw(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m1.unlock();
}

// Loop catch breaking out without unlocking leaks.
void eh_loop_catch_break_leak_bad(std::mutex& m, int n) {
    for (int i = 0; i < n; ++i) {
        m.lock();
        try {
            may_throw();
        } catch (...) {
            break;
        }
        m.unlock();
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

// Conditional temporary adopting guard: false branch leaves mutex unprotected on throw.
void eh_cond_temp_guard_bad(std::mutex& m, bool cond) {
    m.lock();
    (void)(cond ? (void)std::unique_lock<std::mutex>(m, std::adopt_lock) : (void)0),
        may_throw(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Deferred unique_lock does not unlock manual lock during unwinding.
void eh_deferred_unique_lock_bad(std::mutex& m) {
    std::unique_lock<std::mutex> lk(m, std::defer_lock);
    m.lock();
    may_throw(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Explicit throw leaks manual lock.
void eh_explicit_throw_bad(std::mutex& m) {
    m.lock();
    throw 1; // expected-warning {{mutex locked without matching unlock on exit path}}
}

// Throwing operator new leaks manual lock.
void eh_new_expr_bad(std::mutex& m) {
    m.lock();
    int* p = new int(1); // expected-warning {{mutex locked without matching unlock on exit path}}
    (void)p;
    m.unlock();
}

// nothrow new with throwing constructor still leaks manual lock.
void eh_nothrow_new_throwing_ctor_bad(std::mutex& m) {
    m.lock();
    ThrowingCtor* p = new (std::nothrow) ThrowingCtor(); // expected-warning {{mutex locked without matching unlock on exit path}}
    (void)p;
    m.unlock();
}

// Throwing stack constructor leaks manual lock.
void eh_throwing_ctor_bad(std::mutex& m) {
    m.lock();
    ThrowingCtor obj; // expected-warning {{mutex locked without matching unlock on exit path}}
    (void)obj;
    m.unlock();
}

// dynamic_cast to reference may throw std::bad_cast.
void eh_dynamic_cast_ref_bad(std::mutex& m, PolyBase& b) {
    m.lock();
    auto& d = dynamic_cast<PolyDerived&>(b); // expected-warning {{mutex locked without matching unlock on exit path}}
    (void)d;
    m.unlock();
}

// typeid of dereferenced potentially-null polymorphic pointer may throw std::bad_typeid.
void eh_typeid_poly_ptr_bad(std::mutex& m, PolyBase* p) {
    m.lock();
    (void)typeid(*p); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Defined helper that transitively calls may_throw() leaks manual lock.
void eh_wrapper_throwing_bad(std::mutex& m) {
    m.lock();
    wrapper_calling_may_throw(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Defined helper that rethrows leaks manual lock.
void eh_rethrow_helper_bad(std::mutex& m) {
    m.lock();
    rethrow_helper(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Non-noexcept [[noreturn]] function may throw and leak.
void eh_noreturn_may_throw_bad(std::mutex& m, bool err) {
    m.lock();
    if (err) {
        throw_error(); // expected-warning {{mutex locked without matching unlock on exit path}}
    }
    m.unlock();
}

// Throwing default argument leaks manual lock even when callee is noexcept.
void eh_throwing_default_arg_bad(std::mutex& m) {
    m.lock();
    take_throwing_default(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Virtual non-noexcept call may throw in override.
void eh_virtual_call_bad(std::mutex& m, PolyBase& b) {
    m.lock();
    b.v_may_throw(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Indirect non-noexcept function pointer call may throw.
void eh_fn_ptr_call_bad(std::mutex& m, void (*fp)()) {
    m.lock();
    fp(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// shared_mutex lock_shared leaked across throwing call.
void eh_shared_mutex_bad(std::shared_mutex& sm) {
    sm.lock_shared();
    may_throw(); // expected-warning {{mutex locked without matching unlock on exit path}}
    sm.unlock_shared();
}

// try_lock branch leaked across throwing call.
void eh_try_lock_branch_bad(std::mutex& m) {
    if (m.try_lock()) {
        may_throw(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
}

// Recursive mutex depth 2 with only 1 RAII guard still leaks 1 level on throw.
void eh_recursive_partial_guard_bad(std::recursive_mutex& rm) {
    rm.lock();
    rm.lock();
    std::lock_guard<std::recursive_mutex> lk(rm, std::adopt_lock);
    may_throw(); // expected-warning {{mutex locked without matching unlock on exit path}}
    rm.unlock();
}

// Guard declared OUTSIDE try is still alive in catch -> double lock!
void eh_guard_outside_try_double_lock_bad(std::mutex& m) {
    std::lock_guard<std::mutex> lk(m);
    try {
        may_throw();
    } catch (...) {
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }
}

// noexcept function catching internally and returning without unlocking still leaks!
void eh_noexcept_fn_caught_leak_bad(std::mutex& m) noexcept {
    m.lock();
    try {
        may_throw();
    } catch (...) {
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

// Custom pointer unlocker dismissed before may_throw() leaks.
void eh_custom_ptr_guard_dismissed_bad(std::mutex& m) {
    m.lock();
    DismissablePtrGuard g{&m};
    g.dismiss();
    may_throw(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Conditional custom guard is not guaranteed to unlock on throw.
void eh_custom_cond_guard_bad(std::mutex& m, bool flag) {
    m.lock();
    CondGuardBad g{m, flag};
    may_throw(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Early-return custom guard is not guaranteed to unlock on throw.
void eh_custom_early_return_guard_bad(std::mutex& m, bool skip) {
    m.lock();
    EarlyReturnGuardBad g{m, skip};
    may_throw(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Nested try with inner catch(...) rethrowing to outer catch(...) that unlocks.
void eh_nested_rethrow_to_outer_ok(std::mutex& m) {
    m.lock();
    try {
        try {
            may_throw();
        } catch (...) {
            throw;
        }
    } catch (...) {
        m.unlock();
        throw;
    }
    m.unlock();
}

// Function-try-block catch forgets to unlock.
void eh_func_try_leak_bad(std::mutex& m) try {
    m.lock();
    may_throw();
    m.unlock();
} catch (...) {
} // expected-warning {{mutex locked without matching unlock on exit path}}

// Constructor member initializer throws with manual lock held (no function-try-block).
struct EhCtorInitLeakBad {
    int x;
    explicit EhCtorInitLeakBad(std::mutex& m) : x((m.lock(), may_throw_int())) { // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
};

// --- Negative tests (clean exception-safe code MUST NOT warn) ---

// catch-all unlocks and rethrows.
void eh_catch_all_unlock_rethrow_ok(std::mutex& m) {
    m.lock();
    try {
        may_throw();
    } catch (...) {
        m.unlock();
        throw;
    }
    m.unlock();
}

// catch-all unlocks and returns.
void eh_catch_all_unlock_return_ok(std::mutex& m) {
    m.lock();
    try {
        may_throw();
    } catch (...) {
        m.unlock();
        return;
    }
    m.unlock();
}

// RAII lock_guard unwinds on throw.
void eh_lock_guard_ok(std::mutex& m) {
    std::lock_guard<std::mutex> lk(m);
    may_throw();
}

// RAII lock_guard unwinds on explicit throw.
void eh_lock_guard_explicit_throw_ok(std::mutex& m) {
    std::lock_guard<std::mutex> lk(m);
    throw 1;
}

// Adopted unique_lock unwinds on throw.
void eh_adopted_unique_lock_ok(std::mutex& m) {
    m.lock();
    std::unique_lock<std::mutex> lk(m, std::adopt_lock);
    may_throw();
}

// Branch adopting lock vs unlocking immediately.
void eh_branch_adopt_or_unlock_ok(std::mutex& m, bool cond) {
    m.lock();
    if (cond) {
        std::lock_guard<std::mutex> lk(m, std::adopt_lock);
        may_throw();
    } else {
        m.unlock();
    }
}

// noexcept call between lock/unlock.
void eh_noexcept_call_ok(std::mutex& m) {
    m.lock();
    no_throw();
    m.unlock();
}

// Non-throwing arithmetic and trivial local helper between lock/unlock.
void eh_nonthrowing_ops_and_helper_ok(std::mutex& m) {
    m.lock();
    int x = 1 + 2;
    trivial_local_helper(x);
    safe_catching_helper();
    m.unlock();
}

// Balanced manual lock/unlock with no throwing ops.
void eh_direct_lock_unlock_ok(std::mutex& m) {
    m.lock();
    m.unlock();
}

// nothrow new, placement new, and noexcept ctor do not throw.
void eh_nothrow_new_and_ctor_ok(std::mutex& m, void* buf) {
    m.lock();
    int* p1 = new (std::nothrow) int(1);
    int* p2 = new (buf) int(2);
    NoThrowCtor obj;
    (void)p1;
    (void)p2;
    (void)obj;
    m.unlock();
}

// dynamic_cast to pointer, typeid on reference/non-null, noexcept virtual, noexcept fp.
void eh_nonthrowing_casts_and_calls_ok(std::mutex& m, PolyBase& b, void (*nfp)() noexcept) {
    m.lock();
    auto* d = dynamic_cast<PolyDerived*>(&b);
    (void)d;
    (void)typeid(b);
    b.v_no_throw();
    nfp();
    m.unlock();
}

// noexcept function without try terminates on uncaught exception rather than returning leaked.
void eh_noexcept_fn_ok(std::mutex& m) noexcept {
    m.lock();
    may_throw();
    m.unlock();
}

// Guard declared INSIDE try is unwound before catch -> re-locking in catch is safe!
void eh_guard_inside_try_relock_in_catch_ok(std::mutex& m) {
    try {
        std::lock_guard<std::mutex> lk(m);
        may_throw();
    } catch (...) {
        m.lock();
        m.unlock();
    }
}

// Nested try blocks: inner catch keeps lk alive; outer catch unwinds lk and unlocks m1.
void eh_nested_try_scoped_unwind_ok(std::mutex& m1, std::mutex& m2) {
    m1.lock();
    try {
        std::lock_guard<std::mutex> lk(m2);
        try {
            may_throw();
        } catch (int) {
        }
    } catch (...) {
        m1.unlock();
        throw;
    }
    m1.unlock();
}

// try block with only throwing `new` (no CallExpr) reaches catch(...) and unlocks.
void eh_try_only_new_ok(std::mutex& m) {
    m.lock();
    try {
        int* p = new int(1);
        (void)p;
    } catch (...) {
        m.unlock();
        throw;
    }
    m.unlock();
}

// Non-noexcept [[noreturn]] caught by catch(...) and unlocked.
void eh_noreturn_caught_ok(std::mutex& m) {
    m.lock();
    try {
        throw_error();
    } catch (...) {
        m.unlock();
        throw;
    }
}

// shared_lock and recursive_mutex with matching guards unwind cleanly.
void eh_shared_and_recursive_guards_ok(std::shared_mutex& sm, std::recursive_mutex& rm) {
    {
        std::shared_lock<std::shared_mutex> sl(sm);
        may_throw();
    }
    {
        rm.lock();
        std::lock_guard<std::recursive_mutex> g1(rm, std::adopt_lock);
        rm.lock();
        std::lock_guard<std::recursive_mutex> g2(rm, std::adopt_lock);
        may_throw();
    }
}

// Custom RAII unlockers (UnlockGuard, SharedUnlockGuard, DismissablePtrGuard, ScopeGuard).
void eh_custom_raii_unlockers_ok(std::mutex& m, std::shared_mutex& sm) {
    {
        m.lock();
        UnlockGuard g{m};
        may_throw();
    }
    {
        sm.lock_shared();
        SharedUnlockGuard g(sm);
        may_throw();
    }
    {
        m.lock();
        DismissablePtrGuard g{&m};
        may_throw();
    }
    {
        m.lock();
        ScopeGuard g{[&]() { m.unlock(); }};
        may_throw();
    }
}

// Function-try-block unlocking in catch(...).
void eh_func_try_ok(std::mutex& m) try {
    m.lock();
    may_throw();
    m.unlock();
} catch (...) {
    m.unlock();
    throw;
}

// Constructor function-try-block unlocking in catch(...).
struct EhCtorTryOk {
    int x;
    explicit EhCtorTryOk(std::mutex& m) try : x((m.lock(), may_throw_int())) {
        m.unlock();
    } catch (...) {
        m.unlock();
    }
};

// Loop catch unlocking and continuing is clean.
void eh_loop_catch_continue_ok(std::mutex& m, int n) {
    for (int i = 0; i < n; ++i) {
        m.lock();
        try {
            may_throw();
        } catch (...) {
            m.unlock();
            continue;
        }
        m.unlock();
    }
}

// Nested unique_lock, lambda-captured unique_lock, temporary adopting guard, and
// by-value move into throwing callee outside/inside try all unwind cleanly.
void consume_lock_may_throw(std::unique_lock<std::mutex> lk);

void eh_nested_lambda_temp_and_moved_ok(std::mutex& m, std::mutex& m2) {
    {
        std::unique_lock<std::mutex> inner(m, std::defer_lock);
        std::unique_lock<std::unique_lock<std::mutex>> outer(inner);
        may_throw();
    }
    {
        auto task = [lk = std::unique_lock<std::mutex>(m)] {};
        (void)task;
        may_throw();
    }
    {
        m.lock();
        (void)(std::unique_lock<std::mutex>(m, std::adopt_lock), may_throw(), 0);
    }
    {
        std::unique_lock<std::mutex> lk(m);
        try {
            consume_lock_may_throw(std::move(lk));
        } catch (...) {
            m.lock();
            m.unlock();
        }
    }
    {
        std::scoped_lock<std::mutex, std::mutex> sl(m, m2);
        may_throw();
    }
}

}  // namespace r55_eh_mutex

// ---------------------------------------------------------------------------
// Round 56: throwing implicit destructors in exceptional-exit checks
// ---------------------------------------------------------------------------
namespace r56_eh_implicit_dtor {

struct ThrowDtor {
    ~ThrowDtor() noexcept(false) { throw 42; }
};

struct ExtThrowDtor {
    ~ExtThrowDtor() noexcept(false);
};

struct SafeDtor {
    ~SafeDtor() {}
};

struct EmptyNoexceptFalseDtor {
    ~EmptyNoexceptFalseDtor() noexcept(false) {}
};

struct WrapThrowDtor {
    ThrowDtor x;
};

struct WrapExplicitDefaultThrowDtor {
    ThrowDtor x;
    ~WrapExplicitDefaultThrowDtor() = default;
};

struct WrapEmptyBodyThrowMember {
    ThrowDtor x;
    ~WrapEmptyBodyThrowMember() noexcept(false) {}
};

struct WrapBaseThrowDtor : ThrowDtor {};

struct WrapExtThrowDtor {
    ExtThrowDtor x;
};

struct SafeWrapDtor {
    SafeDtor x;
};

struct EmptyNoexceptFalseWrap {
    EmptyNoexceptFalseDtor x;
};

struct NoexceptWrapThrowing {
    ThrowDtor x;
    ~NoexceptWrapThrowing() noexcept {}
};

struct NonPolyBase {
    ~NonPolyBase() {}
};

struct DerivedThrowMember : NonPolyBase {
    ThrowDtor x;
};

struct PolyNoexceptFalseBase {
    virtual ~PolyNoexceptFalseBase() noexcept(false) {}
};

struct PolySafeBase {
    virtual ~PolySafeBase() = default;
};

struct UnlockGuard {
    std::mutex& m;
    ~UnlockGuard() { m.unlock(); }
};

int use_x_noexcept(const ThrowDtor&) noexcept { return 1; }
void take_throwing_temp_default(int = use_x_noexcept(ThrowDtor{})) noexcept {}
void may_throw();

void helper_throwing_local_dtor() {
    ThrowDtor x;
    (void)x;
}

void helper_throwing_temp_dtor() {
    (void)ThrowDtor{};
}

void helper_catching_local_dtor() {
    try {
        ThrowDtor x;
        (void)x;
    } catch (...) {
    }
}

// --- Positive tests (leaks / double-locks MUST be diagnosed) ---

// Exact Codex reproducer: throwing automatic destructor between lock/unlock.
void eh_dtor_auto_repro_bad(std::mutex& m) {
    m.lock();
    { ThrowDtor x; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Multi-line block: diagnostic lands on closing brace where destruction runs.
void eh_dtor_auto_multiline_bad(std::mutex& m) {
    m.lock();
    {
        ThrowDtor x;
        (void)x;
    } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Lock acquired inside x's scope and unlocked after x's scope.
void eh_dtor_lock_inside_scope_bad(std::mutex& m) {
    {
        ThrowDtor x;
        (void)x;
        m.lock();
    } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Throwing temporary destructor between lock/unlock.
void eh_dtor_temp_bad(std::mutex& m) {
    m.lock();
    (void)ThrowDtor{}; // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Conditional throwing temporary destructor.
void eh_dtor_cond_temp_bad(std::mutex& m, bool cond) {
    m.lock();
    cond ? (void)ThrowDtor{} : (void)0; // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Array of throwing-destructor elements (1D, 2D, and array temporary).
void eh_dtor_array_bad(std::mutex& m) {
    m.lock();
    { ThrowDtor arr[2]; (void)arr; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void eh_dtor_array_2d_bad(std::mutex& m) {
    m.lock();
    { ThrowDtor arr[2][3]; (void)arr; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void eh_dtor_array_temp_bad(std::mutex& m) {
    using Arr = ThrowDtor[2];
    m.lock();
    (void)Arr{}; // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Wrapper structs whose defaulted/empty/base destructors inherit throwing member/base dtors.
void eh_dtor_wrap_default_bad(std::mutex& m) {
    m.lock();
    { WrapThrowDtor w; (void)w; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void eh_dtor_wrap_explicit_default_bad(std::mutex& m) {
    m.lock();
    { WrapExplicitDefaultThrowDtor w; (void)w; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void eh_dtor_wrap_empty_body_bad(std::mutex& m) {
    m.lock();
    { WrapEmptyBodyThrowMember w; (void)w; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void eh_dtor_wrap_base_bad(std::mutex& m) {
    m.lock();
    { WrapBaseThrowDtor w; (void)w; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Extern noexcept(false) destructor (direct and wrapped).
void eh_dtor_extern_bad(std::mutex& m) {
    m.lock();
    { ExtThrowDtor x; (void)x; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void eh_dtor_wrap_extern_bad(std::mutex& m) {
    m.lock();
    { WrapExtThrowDtor w; (void)w; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Lifetime-extended temporaries bound to references (direct and non-polymorphic base).
void eh_dtor_ref_lifetime_ext_bad(std::mutex& m) {
    m.lock();
    { const ThrowDtor& r = ThrowDtor{}; (void)r; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void eh_dtor_ref_base_lifetime_ext_bad(std::mutex& m) {
    m.lock();
    { const NonPolyBase& r = DerivedThrowMember{}; (void)r; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Typed catch does not catch all exceptions from throwing automatic/temporary dtor.
void eh_dtor_typed_catch_auto_bad(std::mutex& m) {
    m.lock();
    try { // expected-warning {{mutex locked without matching unlock on exit path}}
        ThrowDtor x;
        (void)x;
    } catch (double) {
        m.unlock();
    }
    m.unlock();
}

void eh_dtor_typed_catch_temp_bad(std::mutex& m) {
    m.lock();
    try { // expected-warning {{mutex locked without matching unlock on exit path}}
        (void)ThrowDtor{};
    } catch (double) {
        m.unlock();
    }
    m.unlock();
}

// Catch-all forgets to unlock after throwing automatic destructor.
void eh_dtor_catch_all_forgets_unlock_bad(std::mutex& m) {
    m.lock();
    try {
        ThrowDtor x;
        (void)x;
    } catch (...) {
    }
} // expected-warning {{mutex locked without matching unlock on exit path}}

// Guard outside try stays alive when throwing dtor inside try enters catch -> double lock!
void eh_dtor_guard_outside_try_double_lock_bad(std::mutex& m) {
    std::lock_guard<std::mutex> lk(m);
    try {
        ThrowDtor x;
        (void)x;
    } catch (...) {
        m.lock(); // expected-warning {{double lock of non-recursive mutex on same path}}
        m.unlock();
    }
}

// Variable declared OUTSIDE try is NOT protected by try when destroyed after try or on break.
void eh_dtor_outer_var_after_try_bad(std::mutex& m) {
    m.lock();
    {
        ThrowDtor x;
        (void)x;
        try {
        } catch (...) {
            m.unlock();
            throw;
        }
    } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void eh_dtor_outer_var_break_from_try_bad(std::mutex& m, bool cond) {
    m.lock();
    for (int i = 0; i < 1; ++i) {
        ThrowDtor outer;
        (void)outer;
        try {
            if (cond) break; // expected-warning {{mutex locked without matching unlock on exit path}}
        } catch (...) {
            m.unlock();
            throw;
        }
    } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// if init-statement variable with throwing destructor.
void eh_dtor_if_init_bad(std::mutex& m, bool cond) {
    m.lock();
    if (ThrowDtor x; cond) {
        (void)x;
    } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Exception parameter with throwing destructor destroyed when leaving catch.
void eh_dtor_catch_param_bad(std::mutex& m) {
    try {
        may_throw();
    } catch (ThrowDtor ex) {
        (void)ex;
        m.lock();
    } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Explicit destructor call and delete (must emit 1 warning, no duplicate from CFGDeleteDtor).
void eh_dtor_explicit_call_bad(std::mutex& m, ThrowDtor* p) {
    m.lock();
    p->~ThrowDtor(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void eh_dtor_delete_bad(std::mutex& m, ThrowDtor* p) {
    m.lock();
    delete p; // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void eh_dtor_delete_poly_noexcept_false_bad(std::mutex& m, PolyNoexceptFalseBase* p) {
    m.lock();
    delete p; // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Helper functions whose local or temporary destructors throw.
void eh_dtor_helper_local_bad(std::mutex& m) {
    m.lock();
    helper_throwing_local_dtor(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void eh_dtor_helper_temp_bad(std::mutex& m) {
    m.lock();
    helper_throwing_temp_dtor(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Default argument temporary with throwing destructor (also called twice: inside & outside try).
void eh_dtor_default_arg_temp_bad(std::mutex& m) {
    m.lock();
    try {
        take_throwing_temp_default();
    } catch (...) {
        m.unlock();
        throw;
    }
    take_throwing_temp_default(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Member destructor inside a noexcept(false) destructor that fails to unlock (1 warning, no dup).
struct EhDtorMemberLeakBad {
    ThrowDtor x;
    std::mutex& m;
    ~EhDtorMemberLeakBad() noexcept(false) {
        m.lock();
    } // expected-warning {{mutex locked without matching unlock on exit path}}
};

// By-value parameter temporary destroyed in caller with manual lock held.
void take_throw_dtor_by_val(ThrowDtor p) noexcept { (void)p; }
void eh_dtor_by_val_param_bad(std::mutex& m, const ThrowDtor& x) {
    m.lock();
    take_throw_dtor_by_val(x); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Throwing temporary destructor in constructor member initializer (uncaught vs function-try-block).
struct EhDtorCtorInitTempBad {
    int a;
    explicit EhDtorCtorInitTempBad(std::mutex& m)
        : a((m.lock(), use_x_noexcept(ThrowDtor{}))) { // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
};

struct EhDtorCtorInitTempFnTryOk {
    int a;
    explicit EhDtorCtorInitTempFnTryOk(std::mutex& m) try
        : a((m.lock(), use_x_noexcept(ThrowDtor{}))) {
        m.unlock();
    } catch (...) {
        m.unlock();
    }
};

// --- Negative tests (clean code MUST NOT warn) ---

// catch(...) catches throwing automatic/temporary destructor and unlocks.
void eh_dtor_try_catch_all_auto_ok(std::mutex& m) {
    m.lock();
    try {
        ThrowDtor x;
        (void)x;
    } catch (...) {
        m.unlock();
        throw;
    }
    m.unlock();
}

void eh_dtor_try_catch_all_temp_ok(std::mutex& m) {
    m.lock();
    try {
        (void)ThrowDtor{};
    } catch (...) {
        m.unlock();
        throw;
    }
    m.unlock();
}

// Variable declared INSIDE try destroyed by break is caught by that try's catch(...).
void eh_dtor_inner_var_break_from_try_ok(std::mutex& m, bool cond) {
    m.lock();
    for (int i = 0; i < 1; ++i) {
        try {
            ThrowDtor inner;
            (void)inner;
            if (cond) break;
        } catch (...) {
            m.unlock();
            throw;
        }
    }
    m.unlock();
}

// RAII guard unwinds cleanly regardless of declaration order relative to ThrowDtor.
void eh_dtor_raii_guard_before_ok(std::mutex& m) {
    std::lock_guard<std::mutex> lk(m);
    {
        ThrowDtor x;
        (void)x;
    }
}

void eh_dtor_raii_guard_after_ok(std::mutex& m) {
    ThrowDtor x;
    (void)x;
    std::lock_guard<std::mutex> lk(m);
}

void eh_dtor_custom_unlocker_ok(std::mutex& m) {
    m.lock();
    UnlockGuard g{m};
    {
        ThrowDtor x;
        (void)x;
    }
}

// Guard declared INSIDE try is unwound before catch when ThrowDtor throws -> re-lock is safe!
void eh_dtor_guard_inside_try_relock_ok(std::mutex& m) {
    try {
        std::lock_guard<std::mutex> lk(m);
        ThrowDtor x;
        (void)x;
    } catch (...) {
        m.lock();
        m.unlock();
    }
}

// Manual unlock happens BEFORE ThrowDtor runs at scope exit.
void eh_dtor_unlocked_before_scope_exit_ok(std::mutex& m) {
    m.lock();
    ThrowDtor x;
    (void)x;
    m.unlock();
}

// Temporary adopting guard unwinds cleanly in either order with ThrowDtor temporary.
void eh_dtor_temp_guard_order_ok(std::mutex& m) {
    {
        m.lock();
        (void)(std::unique_lock<std::mutex>(m, std::adopt_lock), (void)ThrowDtor{}, 0);
    }
    {
        m.lock();
        (void)((void)ThrowDtor{}, std::unique_lock<std::mutex>(m, std::adopt_lock), 0);
    }
}

// Implicitly noexcept destructors, empty noexcept(false) bodies, noexcept wrappers, and safe delete.
void eh_dtor_nonthrowing_ok(std::mutex& m, PolySafeBase* psb) {
    m.lock();
    { SafeDtor x; (void)x; }
    { SafeWrapDtor w; (void)w; }
    { EmptyNoexceptFalseDtor x; (void)x; }
    { EmptyNoexceptFalseWrap w; (void)w; }
    { NoexceptWrapThrowing w; (void)w; }
    { PolyNoexceptFalseBase b; (void)b; }
    delete psb;
    helper_catching_local_dtor();
    m.unlock();
}

// Enclosing noexcept function terminates instead of leaking to caller.
void eh_dtor_noexcept_fn_ok(std::mutex& m) noexcept {
    m.lock();
    { ThrowDtor x; (void)x; }
    m.unlock();
}

// Default argument throwing temporary caught by try/catch(...).
void eh_dtor_default_arg_temp_caught_ok(std::mutex& m) {
    m.lock();
    try {
        take_throwing_temp_default();
    } catch (...) {
        m.unlock();
        throw;
    }
    m.unlock();
}

// Member destructor inside destructors that properly unlock beforehand.
struct EhDtorMemberCleanNoexceptFalse {
    ThrowDtor x;
    std::mutex& m;
    ~EhDtorMemberCleanNoexceptFalse() noexcept(false) {
        m.lock();
        m.unlock();
    }
};

struct EhDtorMemberCleanNoexcept {
    ThrowDtor x;
    std::mutex& m;
    ~EhDtorMemberCleanNoexcept() noexcept {
        m.lock();
        m.unlock();
    }
};

}  // namespace r56_eh_implicit_dtor

namespace r57_fn_try_block_implicit_rethrow {

int may_throw_int();
[[noreturn]] void rethrow_helper() { throw 99; }
[[noreturn]] void noreturn_nothrow_die() noexcept;
bool g_cond = false;
std::mutex g_mtx;

// Exact Codex reproducer: reaching the end of a constructor function-try-block
// handler implicitly rethrows per C++ [except.handle]/14.
struct X {
    X() try {
        throw 42;
    } catch (...) {
    }
};

struct InitThrow {
    int v;
    InitThrow() try : v(may_throw_int()) {
    } catch (...) {
    }
};

struct NsdmiThrow {
    int v = may_throw_int();
    NsdmiThrow() try {
    } catch (...) {
    }
};

struct BaseThrow {
    BaseThrow() { throw 1; }
};

struct DerivedFTB : BaseThrow {
    DerivedFTB() try : BaseThrow() {
    } catch (...) {
    }
};

struct CtorThrowNoReturn {
    CtorThrowNoReturn() try {
        throw 42;
    } catch (...) {
        rethrow_helper();
    }
};

struct DtorFTB {
    ~DtorFTB() noexcept(false) try {
        throw 42;
    } catch (...) {
    }
};

struct DtorCondRet {
    ~DtorCondRet() noexcept(false) try {
        throw 42;
    } catch (...) {
        if (g_cond) return;
    }
};

struct DtorTypedFalloff {
    ~DtorTypedFalloff() noexcept(false) try {
        throw 42;
    } catch (int) {
    } catch (...) {
        return;
    }
};

struct ThrowingSub {
    ~ThrowingSub() noexcept(false) { throw 7; }
};

struct DtorSubFalloff {
    ThrowingSub s;
    ~DtorSubFalloff() noexcept(false) try {
    } catch (...) {
    }
};

struct DtorHandlerThrows {
    ~DtorHandlerThrows() noexcept(false) try {
        throw 42;
    } catch (...) {
        (void)may_throw_int();
        return;
    }
};

struct CtorOwnFTBLeak {
    CtorOwnFTBLeak(std::mutex& m) try {
        m.lock();
        throw 42;
    } catch (...) {
    } // expected-warning {{mutex locked without matching unlock on exit path}}
};

struct CtorOwnFTBClean {
    CtorOwnFTBClean(std::mutex& m) try {
        m.lock();
        throw 42;
    } catch (...) {
        m.unlock();
    }
};

struct DtorOwnFTBLeak {
    ~DtorOwnFTBLeak() noexcept(false) try {
        g_mtx.lock();
        throw 42;
    } catch (...) {
    } // expected-warning {{mutex locked without matching unlock on exit path}}
};

struct DtorOwnFTBClean {
    ~DtorOwnFTBClean() noexcept(false) try {
        g_mtx.lock();
        throw 42;
    } catch (...) {
        g_mtx.unlock();
        return;
    }
};

// --- Positive (diagnosed) tests ---

void ctor_ftb_body_throw_leak(std::mutex& m) {
    m.lock();
    X x; // expected-warning {{mutex locked without matching unlock on exit path}}
    (void)x;
    m.unlock();
}

void ctor_ftb_init_throw_leak(std::mutex& m) {
    m.lock();
    InitThrow x; // expected-warning {{mutex locked without matching unlock on exit path}}
    (void)x;
    m.unlock();
}

void ctor_ftb_nsdmi_throw_leak(std::mutex& m) {
    m.lock();
    NsdmiThrow x; // expected-warning {{mutex locked without matching unlock on exit path}}
    (void)x;
    m.unlock();
}

void ctor_ftb_base_throw_leak(std::mutex& m) {
    m.lock();
    DerivedFTB x; // expected-warning {{mutex locked without matching unlock on exit path}}
    (void)x;
    m.unlock();
}

void ctor_ftb_throwing_noreturn_handler_leak(std::mutex& m) {
    m.lock();
    CtorThrowNoReturn x; // expected-warning {{mutex locked without matching unlock on exit path}}
    (void)x;
    m.unlock();
}

void dtor_ftb_falloff_leak(std::mutex& m) {
    m.lock();
    { DtorFTB x; (void)x; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void dtor_ftb_cond_return_leak(std::mutex& m) {
    m.lock();
    { DtorCondRet x; (void)x; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void dtor_ftb_typed_handler_falloff_leak(std::mutex& m) {
    m.lock();
    { DtorTypedFalloff x; (void)x; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void dtor_ftb_subobject_falloff_leak(std::mutex& m) {
    m.lock();
    { DtorSubFalloff x; (void)x; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void dtor_ftb_handler_throws_before_return_leak(std::mutex& m) {
    m.lock();
    { DtorHandlerThrows x; (void)x; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// --- Negative (0 FP) controls ---

struct SwallowDtor {
    ~SwallowDtor() noexcept(false) try {
        throw 42;
    } catch (...) {
        return;
    }
};

struct SwallowAllDtor {
    ~SwallowAllDtor() noexcept(false) try {
        throw 42;
    } catch (int) {
        return;
    } catch (...) {
        return;
    }
};

struct SwallowBranchDtor {
    ~SwallowBranchDtor() noexcept(false) try {
        throw 42;
    } catch (...) {
        if (g_cond) {
            return;
        } else {
            return;
        }
    }
};

struct SwallowSubDtor {
    ThrowingSub s;
    ~SwallowSubDtor() noexcept(false) try {
    } catch (...) {
        return;
    }
};

struct NoexceptDtorFTB {
    ~NoexceptDtorFTB() try {
        throw 42;
    } catch (...) {
    }
};

struct CleanCtor {
    int v;
    CleanCtor() try : v(1) {
        int a = 1;
        (void)a;
    } catch (...) {
    }
};

struct NestedTryInCtorFTB {
    NestedTryInCtorFTB() try {
        try {
            throw 42;
        } catch (...) {
        }
    } catch (...) {
    }
};

struct TerminateCtor {
    TerminateCtor() try {
        throw 42;
    } catch (...) {
        noreturn_nothrow_die();
    }
};

struct InnerTryCtor {
    InnerTryCtor() {
        try {
            throw 42;
        } catch (...) {
        }
    }
};

void ok_ftb() try {
    throw 42;
} catch (...) {
}

void fn_try_block_negative_controls_ok(std::mutex& m) {
    m.lock();
    { SwallowDtor x; (void)x; }
    { SwallowAllDtor x; (void)x; }
    { SwallowBranchDtor x; (void)x; }
    { SwallowSubDtor x; (void)x; }
    { NoexceptDtorFTB x; (void)x; }
    { CleanCtor x; (void)x; }
    { NestedTryInCtorFTB x; (void)x; }
    { TerminateCtor x; (void)x; }
    { InnerTryCtor x; (void)x; }
    ok_ftb();
    m.unlock();
}

void ctor_ftb_raii_guard_ok(std::mutex& m) {
    std::lock_guard<std::mutex> lk(m);
    X x;
    (void)x;
}

}  // namespace r57_fn_try_block_implicit_rethrow

// ============================================================================
// Round 58: Exclude discarded branches & unevaluated operands from throwing
// summaries (`if constexpr`, `if consteval`, `__builtin_choose_expr`,
// `_Generic`, unevaluated `noexcept`/`sizeof`/`decltype`/`typeid`, and
// `if constexpr` inside ctor/dtor function-try-block handlers).
// ============================================================================
namespace r58_discarded_branch_throwing_summary {

int throwing_fn() { throw 1; }

constexpr bool ce_pred(int x) {
    if (x < 0) throw 1;
    return x > 0;
}

constexpr int ce_val(int x) {
    if (x < 0) throw 1;
    return x;
}

struct BoolBox {
    constexpr operator bool() const { return false; }
};

BoolBox make_throwing_box() { throw 1; }

struct ThrowingDtor {
    ~ThrowingDtor() noexcept(false) { throw 1; }
};

// --- Negative (0 FP) cases ---

// Exact Codex reproducer
void safe() {
    if constexpr (false) {
        throw 42;
    }
}

void safe_else_discarded() {
    if constexpr (true) {
    } else {
        throw 42;
    }
}

template <bool B>
void templated_helper() {
    if constexpr (B) {
        throw 42;
    }
}

void safe_ce_cond_and_var() {
    constexpr int v = ce_val(1);
    (void)v;
    if constexpr (ce_pred(0)) {
        throw 42;
    }
}

constexpr void safe_if_consteval() {
    if consteval {
        throw 42;
    }
}

constexpr void safe_if_negated_consteval() {
    if !consteval {
    } else {
        throw 42;
    }
}

void safe_unevaluated_operands() {
    bool b = noexcept(throwing_fn());
    size_t sz = sizeof(throwing_fn());
    decltype(throwing_fn()) d = 0;
    const std::type_info& ti = typeid(throwing_fn());
    int c = __builtin_choose_expr(1, 0, throwing_fn());
    int g = _Generic(0, int: 0, double: throwing_fn());
    (void)b;
    (void)sz;
    (void)d;
    (void)ti;
    (void)c;
    (void)g;
}

struct DtorIfConstexprTrueReturn {
    ~DtorIfConstexprTrueReturn() noexcept(false) try {
        throw 1;
    } catch (...) {
        if constexpr (true) {
            return;
        } else {
        }
    }
};

struct DtorIfConstexprDiscardedThrow {
    ~DtorIfConstexprDiscardedThrow() noexcept(false) try {
        throw 1;
    } catch (...) {
        if constexpr (false) {
            throw 99;
        }
        return;
    }
};

struct DtorIfConstexprDiscardedGoto {
    ~DtorIfConstexprDiscardedGoto() noexcept(false) try {
        throw 1;
    } catch (...) {
        if constexpr (false) {
            goto out;
        }
        return;
    out:;
    }
};

void discarded_branch_negative_controls_ok(std::mutex& m) {
    m.lock();
    safe();
    safe_else_discarded();
    templated_helper<false>();
    safe_ce_cond_and_var();
    safe_if_consteval();
    safe_if_negated_consteval();
    safe_unevaluated_operands();
    (void)__builtin_choose_expr(1, 0, throwing_fn());
    (void)_Generic(0, int: 0, double: throwing_fn());
    { DtorIfConstexprTrueReturn x; (void)x; }
    { DtorIfConstexprDiscardedThrow x; (void)x; }
    { DtorIfConstexprDiscardedGoto x; (void)x; }
    m.unlock();
}

// --- Positive (0 FN) cases ---

void active_then_throws() {
    if constexpr (true) {
        throw 42;
    } else {
    }
}

void active_else_throws() {
    if constexpr (false) {
    } else {
        throw 42;
    }
}

void init_stmt_throws() {
    if constexpr (int x = throwing_fn(); false) {
        (void)x;
    }
}

void init_stmt_dtor_throws() {
    if constexpr (ThrowingDtor d; false) {
        (void)d;
    }
}

void cond_var_throws() {
    if constexpr (BoolBox b = make_throwing_box()) {
        (void)b;
    }
}

constexpr void consteval_else_throws() {
    if consteval {
    } else {
        throw 42;
    }
}

constexpr void negated_consteval_then_throws() {
    if !consteval {
        throw 42;
    }
}

void choose_expr_selected_throws() {
    int c = __builtin_choose_expr(0, 0, throwing_fn());
    (void)c;
}

void generic_selected_throws() {
    int g = _Generic(0, int: throwing_fn(), double: 0);
    (void)g;
}

struct DtorIfConstexprFalseReturn {
    ~DtorIfConstexprFalseReturn() noexcept(false) try {
        throw 1;
    } catch (...) {
        if constexpr (false) {
            return;
        } else {
        }
    }
};

struct DtorIfConstexprFalseReturnNoElse {
    ~DtorIfConstexprFalseReturnNoElse() noexcept(false) try {
        throw 1;
    } catch (...) {
        if constexpr (false) {
            return;
        }
    }
};

struct DtorIfConstexprActiveThrow {
    ~DtorIfConstexprActiveThrow() noexcept(false) try {
        throw 1;
    } catch (...) {
        if constexpr (true) {
            throw 99;
        }
        return;
    }
};

void active_then_throws_leak(std::mutex& m) {
    m.lock();
    active_then_throws(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void active_else_throws_leak(std::mutex& m) {
    m.lock();
    active_else_throws(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void templated_true_throws_leak(std::mutex& m) {
    m.lock();
    templated_helper<true>(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void init_stmt_throws_leak(std::mutex& m) {
    m.lock();
    init_stmt_throws(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void init_stmt_dtor_throws_leak(std::mutex& m) {
    m.lock();
    init_stmt_dtor_throws(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void cond_var_throws_leak(std::mutex& m) {
    m.lock();
    cond_var_throws(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void consteval_else_throws_leak(std::mutex& m) {
    m.lock();
    consteval_else_throws(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void negated_consteval_then_throws_leak(std::mutex& m) {
    m.lock();
    negated_consteval_then_throws(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void choose_expr_selected_throws_leak(std::mutex& m) {
    m.lock();
    choose_expr_selected_throws(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void generic_selected_throws_leak(std::mutex& m) {
    m.lock();
    generic_selected_throws(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void dtor_if_constexpr_false_return_leak(std::mutex& m) {
    m.lock();
    { DtorIfConstexprFalseReturn x; (void)x; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void dtor_if_constexpr_false_return_no_else_leak(std::mutex& m) {
    m.lock();
    { DtorIfConstexprFalseReturnNoElse x; (void)x; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void dtor_if_constexpr_active_throw_leak(std::mutex& m) {
    m.lock();
    { DtorIfConstexprActiveThrow x; (void)x; } // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

}  // namespace r58_discarded_branch_throwing_summary

// ============================================================================
// Round 59: std::invoke / std::invoke_r conversions and reference_wrapper::operator()
// ============================================================================
namespace r59_invoke_conversions_and_ref_wrapper_call {

struct Proxy {
    operator int() const { throw 42; }
};

struct NonThrowingProxy {
    operator int() const noexcept { return 1; }
};

struct CleanProxy {
    operator int() const { return 1; }
};

struct ThrowingDest {
    ThrowingDest(int) { throw 1; }
};

struct CleanDest {
    CleanDest(int) {}
};

struct ThrowingRetProxy {
    operator int() const { throw 1; }
};

struct CleanRetProxy {
    operator int() const { return 7; }
};

struct ThrowingArgCtor {
    ThrowingArgCtor(int) { throw 1; }
};

struct ThrowingDtorObj {
    ~ThrowingDtorObj() noexcept(false) { throw 1; }
};

struct S {
    void noexcept_mem(int) noexcept {}
    void clean_mem(int) {}
    void throwing_mem(int) { throw 1; }
    static void static_ok(int) noexcept {}
    static void static_clean(int) {}
};

struct Base {
    virtual ~Base() = default;
    virtual void v_clean(int) {}
    virtual void v_noexcept(int) noexcept {}
};

struct FinalDerived final : Base {
    void v_clean(int) override {}
};

struct ThrowingDerefPtr {
    S s;
    S& operator*() const { throw 1; }
};

struct CleanDerefPtr {
    S s;
    S& operator*() { return s; }
};

struct CleanFunctor {
    void operator()(int) const {}
};

struct ThrowingFunctor {
    void operator()(int) const { throw 1; }
};

struct NoexceptFunctor {
    void operator()(int) const noexcept {}
};

void target(int) noexcept {}
void clean_body_target(int) {}
void throwing_target(int) { throw 1; }
void throws() { throw 1; }
void noexcept_fn() noexcept {}
void clean_fn_0() {}
int noexcept_int_fn() noexcept { return 1; }
int clean_int_fn() { return 1; }
ThrowingRetProxy ret_throwing_proxy() noexcept { return {}; }
CleanRetProxy ret_clean_proxy() noexcept { return {}; }
ThrowingDtorObj ret_throwing_dtor() noexcept { return {}; }
void target_takes_ctor(ThrowingArgCtor) noexcept {}
void calls_throws_via_invoke(int x) { std::invoke(&throwing_target, x); }

// --- Positive (0 FN) cases ---

void codex_repro_invoke_throwing_proxy_leak(std::mutex& m) {
    m.lock();
    std::invoke(&target, Proxy{}); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void invoke_r_throwing_dest_leak(std::mutex& m) {
    m.lock();
    (void)std::invoke_r<ThrowingDest>(&noexcept_int_fn); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void invoke_r_throwing_ret_proxy_leak(std::mutex& m) {
    m.lock();
    (void)std::invoke_r<int>(&ret_throwing_proxy); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void invoke_r_void_throwing_dtor_leak(std::mutex& m) {
    m.lock();
    std::invoke_r<void>(&ret_throwing_dtor); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void invoke_pmf_throwing_deref_leak(std::mutex& m) {
    m.lock();
    std::invoke(&S::noexcept_mem, ThrowingDerefPtr{}, 1); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void invoke_pmf_throwing_arg_leak(std::mutex& m, S& s) {
    m.lock();
    std::invoke(&S::noexcept_mem, s, Proxy{}); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void invoke_pmf_ref_throwing_arg_leak(std::mutex& m, S& s) {
    m.lock();
    std::invoke(&S::noexcept_mem, std::ref(s), Proxy{}); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void invoke_static_member_throwing_proxy_leak(std::mutex& m) {
    m.lock();
    std::invoke(&S::static_ok, Proxy{}); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void invoke_arg_converting_ctor_leak(std::mutex& m) {
    m.lock();
    std::invoke(&target_takes_ctor, 42); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void invoke_functor_throwing_proxy_leak(std::mutex& m) {
    m.lock();
    std::invoke(NoexceptFunctor{}, Proxy{}); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void invoke_lambda_throwing_proxy_leak(std::mutex& m) {
    m.lock();
    std::invoke([](int) noexcept {}, Proxy{}); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void invoke_virtual_pmf_leak(std::mutex& m, Base& b) {
    m.lock();
    std::invoke(&Base::v_clean, b, 1); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void invoke_nested_same_specialization_throws_leak(std::mutex& m) {
    m.lock();
    std::invoke(&calls_throws_via_invoke, 1); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void codex_repro_ref_wrapper_throws_leak(std::mutex& m) {
    auto wrapped = std::ref(throws);
    m.lock();
    wrapped(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void ref_wrapper_explicit_operator_call_throws_leak(std::mutex& m) {
    auto wrapped = std::ref(throws);
    m.lock();
    wrapped.operator()(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void cref_throwing_functor_leak(std::mutex& m) {
    ThrowingFunctor tf;
    m.lock();
    std::cref(tf)(1); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void invoke_ref_throws_leak(std::mutex& m) {
    m.lock();
    std::invoke(std::ref(throws)); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void invoke_wrapped_throws_leak(std::mutex& m) {
    auto wrapped = std::ref(throws);
    m.lock();
    std::invoke(wrapped); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void ref_throwing_member_fn_leak(std::mutex& m, S& obj) {
    auto throwing_member_fn = &S::throwing_mem;
    m.lock();
    std::ref(throwing_member_fn)(obj, 1); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void ref_noexcept_with_throwing_proxy_leak(std::mutex& m) {
    auto wrapped = std::ref(target);
    m.lock();
    wrapped(Proxy{}); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// --- Negative (0 FP) cases ---

void invoke_and_ref_wrapper_negative_controls_ok(std::mutex& m, S& s, FinalDerived& fd, int& x) {
    CleanDerefPtr clean_ptr;
    CleanFunctor clean_functor;
    auto clean_lambda = [](int) {};
    auto wrapped_noexcept = std::ref(noexcept_fn);
    auto wrapped_noexcept_1 = std::ref(target);
    auto wrapped_clean_functor = std::ref(clean_functor);
    auto wrapped_clean_lambda = std::ref(clean_lambda);
    constexpr auto kCleanFn = &clean_body_target;
    constexpr auto kCleanPmf = &S::clean_mem;
    constexpr auto kNoexceptPmf = &S::noexcept_mem;

    m.lock();
    std::invoke(&target, 1);
    std::invoke(&target, NonThrowingProxy{});
    std::invoke(&target, CleanProxy{});
    std::invoke(&clean_body_target, 1);
    std::invoke(&clean_body_target, CleanProxy{});
    std::invoke(kCleanFn, CleanProxy{});
    std::invoke(&S::noexcept_mem, s, 1);
    std::invoke(&S::clean_mem, s, 1);
    std::invoke(&S::clean_mem, clean_ptr, CleanProxy{});
    std::invoke(&S::clean_mem, std::ref(s), CleanProxy{});
    std::invoke(&S::static_ok, CleanProxy{});
    std::invoke(&S::static_clean, CleanProxy{});
    std::invoke(&FinalDerived::v_clean, fd, 1);
    std::invoke(&Base::v_noexcept, fd, 1);
    (void)std::invoke_r<int>(&noexcept_int_fn);
    (void)std::invoke_r<int>(&clean_int_fn);
    (void)std::invoke_r<CleanDest>(&clean_int_fn);
    (void)std::invoke_r<int>(&ret_clean_proxy);
    std::invoke_r<void>(&clean_body_target, 1);
    std::invoke(clean_functor, CleanProxy{});
    std::invoke(clean_lambda, CleanProxy{});
    std::ref(noexcept_fn)();
    wrapped_noexcept();
    wrapped_noexcept.operator()();
    wrapped_noexcept_1(CleanProxy{});
    std::ref(clean_functor)(1);
    wrapped_clean_functor(1);
    wrapped_clean_lambda(1);
    std::ref(clean_fn_0)();
    std::ref(clean_body_target)(CleanProxy{});
    std::invoke(wrapped_noexcept);
    std::invoke(wrapped_clean_functor, 1);
    std::invoke(std::ref(clean_body_target), CleanProxy{});
    std::ref(kNoexceptPmf)(s, 1);
    std::ref(kCleanPmf)(clean_ptr, CleanProxy{});
    std::invoke(std::ref(kCleanPmf), clean_ptr, CleanProxy{});
    (void)std::ref(x).get();
    auto wx = std::ref(x);
    int& xr = wx;
    (void)xr;
    m.unlock();
}

}  // namespace r59_invoke_conversions_and_ref_wrapper_call

// ===========================================================================
// Round 60: Implicit RTTI throws (reference dynamic_cast & polymorphic typeid)
//           in signal handlers (and EH stmt_may_throw consistency)
// ===========================================================================
namespace r60_signal_handler_rtti_throws {

struct Base {
    virtual ~Base() = default;
    const std::type_info& self_typeid() const noexcept { return typeid(*this); }
};

struct OtherBase {
    virtual ~OtherBase() = default;
};

struct Derived : Base {
    int payload = 0;
};

struct FinalDerived final : Base {
    int payload = 1;
};

struct VBase {
    virtual ~VBase() = default;
};

struct VDerived : virtual VBase {
    int payload = 2;
};

struct NonPoly {
    int value = 0;
};

struct RefHolder {
    Base& r;
};

struct BaseHolder {
    Base b;
};

struct ArrHolder {
    Base arr[4];
};

struct SafeSmartPtr {
    Base* p;
    Base& operator*() const noexcept { return *p; }
};

static Base g_base;
static Derived g_derived;
static FinalDerived g_final_derived;
static VDerived g_vderived;
static NonPoly g_non_poly;
static Base g_base_arr[4];
static Base& g_base_ref = g_base;
static Base* g_base_ptr = &g_base;
static const Base* g_const_base_ptr = &g_base;
static Derived* g_derived_ptr = &g_derived;
static NonPoly* g_non_poly_ptr = &g_non_poly;
static RefHolder g_ref_holder{g_base};
static BaseHolder g_base_holder;
static BaseHolder* g_base_holder_ptr = &g_base_holder;
static ArrHolder g_arr_holder;
static ArrHolder* g_arr_holder_ptr = &g_arr_holder;
static SafeSmartPtr g_smart_ptr{&g_base};
static volatile bool g_flag = false;

static Base& get_base_ref_safe() noexcept { return g_base; }

static Derived& get_derived_unsafe() {
    puts("unsafe");
    return g_derived;
}

static Base* get_base_ptr_unsafe() {
    puts("unsafe");
    return &g_base;
}

static void helper_dynamic_cast_try() {
    try {
        (void)dynamic_cast<Derived&>(g_base);
    } catch (...) {
    }
}

static void helper_dynamic_cast_direct() {
    (void)dynamic_cast<Derived&>(g_base);
}

static void helper_typeid_deref_try() {
    try {
        (void)typeid(*g_base_ptr);
    } catch (...) {
    }
}

static void helper_typeid_deref_direct() {
    (void)typeid(*g_base_ptr);
}

static void helper_safe_rtti() {
    (void)dynamic_cast<Base&>(g_derived);
    (void)dynamic_cast<Derived&>(g_derived);
    (void)dynamic_cast<Derived*>(&g_base);
    (void)typeid(g_base);
    (void)typeid(g_base_ref);
    (void)typeid(*&g_base);
    (void)typeid(g_base_arr[0]);
    (void)g_base.self_typeid();
}

struct WithDefInitDynCastBad {
    int x = ((void)dynamic_cast<Derived&>(g_base), 0);
};

struct WithDefInitTypeidBad {
    const std::type_info* ti = &typeid(*g_base_ptr);
};

static void take_def_arg_dyncast_bad(int x = ((void)dynamic_cast<Derived&>(g_base), 0)) {
    (void)x;
}

static void take_def_arg_typeid_bad(const std::type_info* ti = &typeid(*g_base_ptr)) {
    (void)ti;
}

struct WithCtorInitDynCastBad {
    Derived& ref;
    WithCtorInitDynCastBad() : ref(dynamic_cast<Derived&>(g_base)) {}
};

struct WithDtorTypeidBad {
    ~WithDtorTypeidBad() { (void)typeid(*g_base_ptr); }
};

using DerivedRef = Derived&;

// --- Positive (0 FN) signal-handler RTTI throw cases ---

// Exact Codex reproducer: failing reference dynamic_cast caught locally in signal handler.
SAFECPP_SIGNAL_HANDLER void sig_r60_codex_repro_bad(int) {
    try {
        (void)dynamic_cast<Derived&>(g_base); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    } catch (...) {
    }
}

// Function-try-block signal handler performing failing reference dynamic_cast.
SAFECPP_SIGNAL_HANDLER void sig_r60_func_try_dyncast_bad(int) try {
    (void)dynamic_cast<Derived&>(g_base); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
} catch (...) {
}

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wpotentially-evaluated-expression"
#pragma clang diagnostic ignored "-Wunused-value"

SAFECPP_SIGNAL_HANDLER void sig_r60_rtti_throws_bad(int) {
    // Reference dynamic_cast variants (downcast, typedef alias, cross-cast,
    // always-failing cast on final class, rvalue reference downcast).
    (void)dynamic_cast<Derived&>(g_base); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)dynamic_cast<DerivedRef>(g_base); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)dynamic_cast<OtherBase&>(g_base); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)dynamic_cast<OtherBase&>(g_final_derived); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)dynamic_cast<Derived&&>(static_cast<Base&&>(g_base)); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Potentially-throwing typeid variants (direct, inside try/catch, pointer
    // subscript, comma/conditional/cast/address-of-deref wrappers, member array
    // through pointer, deref of pointer dynamic_cast, upcast/downcast of deref).
    (void)typeid(*g_base_ptr); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    try {
        (void)typeid(*g_base_ptr); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    } catch (...) {
    }
    (void)typeid(g_base_ptr[0]); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)typeid(0[g_base_ptr]); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)typeid((0, *g_base_ptr)); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)typeid(g_flag ? *g_base_ptr : g_base); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)typeid(static_cast<const Base&>(*g_base_ptr)); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)typeid(const_cast<Base&>(*g_const_base_ptr)); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)typeid(*&*g_base_ptr); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)typeid(g_arr_holder_ptr->arr[0]); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)typeid(*dynamic_cast<Derived*>(&g_base)); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)typeid(dynamic_cast<Base&>(*g_derived_ptr)); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)typeid(dynamic_cast<Derived&>(*g_base_ptr)); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Transitive helpers, lambdas, default init/arg, ctor init, dtor.
    helper_dynamic_cast_try(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    helper_dynamic_cast_direct(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    helper_typeid_deref_try(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    helper_typeid_deref_direct(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    []() { (void)dynamic_cast<Derived&>(g_base); }(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    []() { (void)typeid(*g_base_ptr); }(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto cap_bad = [&r = dynamic_cast<Derived&>(g_base)]() { (void)r; }; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)cap_bad;
    WithDefInitDynCastBad wdi_dc; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)wdi_dc;
    WithDefInitTypeidBad wdi_ti; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)wdi_ti;
    take_def_arg_dyncast_bad(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    take_def_arg_typeid_bad(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    WithCtorInitDynCastBad wci; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)wci;
    WithDtorTypeidBad wdt; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)wdt;

    // Non-throwing casts must STILL scan their sub-expressions for unsafe ops.
    (void)dynamic_cast<Base&>(get_derived_unsafe()); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)dynamic_cast<Derived*>(get_base_ptr_unsafe()); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

static void reg_signal_rtti_bad(int) {
    try {
        (void)dynamic_cast<Derived&>(g_base); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    } catch (...) {
    }
}

static void reg_sigaction_rtti_bad(int) {
    (void)typeid(*g_base_ptr); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

static void register_r60_handlers() {
    (void)signal(2, reg_signal_rtti_bad);
    struct sigaction sa{};
    sa.sa_handler = reg_sigaction_rtti_bad;
    (void)sigaction(2, &sa, nullptr);
}

template <typename Target>
SAFECPP_SIGNAL_HANDLER void sig_r60_template_dyncast_bad(int) {
    (void)dynamic_cast<Target&>(g_base); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

template <typename Target>
SAFECPP_SIGNAL_HANDLER void sig_r60_template_dyncast_ok(int) {
    (void)dynamic_cast<Target&>(g_derived);
}

template <typename Target>
SAFECPP_SIGNAL_HANDLER void sig_r60_dependent_uninstantiated_ok(int) {
    (void)dynamic_cast<Target&>(g_base);
}

static void force_r60_instantiations() {
    sig_r60_template_dyncast_bad<Derived>(0);
    sig_r60_template_dyncast_ok<Base>(0);
    sig_r60_template_dyncast_ok<Derived>(0);
}

// --- Negative (0 FP) signal-handler RTTI controls ---

SAFECPP_SIGNAL_HANDLER void sig_r60_rtti_safe_ok(int) {
    // Static upcasts and same-type reference dynamic_cast (zero runtime call).
    (void)dynamic_cast<Base&>(g_derived);
    (void)dynamic_cast<const Base&>(g_derived);
    (void)dynamic_cast<VBase&>(g_vderived);
    (void)dynamic_cast<Base&&>(static_cast<Derived&&>(g_derived));
    (void)dynamic_cast<Derived&>(g_derived);
    (void)dynamic_cast<const Base&>(g_base);

    // Pointer dynamic_cast does not throw std::bad_cast.
    (void)dynamic_cast<Derived*>(&g_base);
    (void)dynamic_cast<OtherBase*>(&g_base);
    (void)dynamic_cast<void*>(&g_base);

    // Non-throwing typeid forms (type operand, non-polymorphic, prvalue, direct
    // polymorphic object/reference, non-null address/this/array/member, smart ptr).
    (void)typeid(Derived);
    (void)typeid(int);
    (void)typeid(g_non_poly);
    (void)typeid(*g_non_poly_ptr);
    (void)typeid(Derived{});
    (void)typeid(g_base);
    (void)typeid(g_base_ref);
    (void)typeid(get_base_ref_safe());
    (void)typeid(*&g_base);
    (void)typeid(g_base_arr[0]);
    (void)typeid(*g_base_arr);
    (void)typeid(*(g_base_arr + 1));
    (void)typeid(g_arr_holder.arr[0]);
    (void)typeid(*(g_flag ? &g_base : &g_derived));
    (void)typeid(g_ref_holder.r);
    (void)typeid(g_base_holder_ptr->b);
    (void)typeid(*g_smart_ptr);
    (void)g_base.self_typeid();
    helper_safe_rtti();

    // Unevaluated operands must remain clean.
    (void)sizeof(dynamic_cast<Derived&>(g_base));
    (void)alignof(decltype(dynamic_cast<Derived&>(g_base)));
    (void)noexcept(dynamic_cast<Derived&>(g_base));
    using DcType = decltype(dynamic_cast<Derived&>(g_base));
    static_assert(sizeof(DcType) > 0);
    (void)requires { dynamic_cast<Derived&>(g_base); };
    static_assert(!noexcept(dynamic_cast<Derived&>(g_base)));
    (void)typeid((dynamic_cast<Derived&>(g_base), 0));
    (void)sizeof(typeid(*g_base_ptr));
    (void)noexcept(typeid(*g_base_ptr));
    using TiType = decltype(typeid(*g_base_ptr));
    static_assert(sizeof(TiType) > 0);
    (void)requires { typeid(*g_base_ptr); };

    // Discarded / compile-time branches and uninvoked lambdas must remain clean.
    if constexpr (false) {
        (void)dynamic_cast<Derived&>(g_base);
        (void)typeid(*g_base_ptr);
    }
    if consteval {
        (void)dynamic_cast<Derived&>(g_base);
        (void)typeid(*g_base_ptr);
    }
    auto uninvoked = []() {
        (void)dynamic_cast<Derived&>(g_base);
        (void)typeid(*g_base_ptr);
    };
    (void)uninvoked;
}

// Non-signal-handler functions are unaffected.
void non_signal_handler_rtti_ok() {
    try {
        (void)dynamic_cast<Derived&>(g_base);
        (void)typeid(*g_base_ptr);
    } catch (...) {
    }
}

// EH stmt_may_throw consistency: pointer subscript / conditional typeid throw,
// while static upcast reference dynamic_cast and non-null array typeid do not.
void eh_r60_typeid_subscript_leak_bad(std::mutex& m, Base* p) {
    m.lock();
    (void)typeid(p[0]); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void eh_r60_typeid_cond_leak_bad(std::mutex& m, bool c, Base* p) {
    m.lock();
    (void)typeid(c ? *p : g_base); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void eh_r60_upcast_dyncast_and_arr_typeid_ok(std::mutex& m, Derived& d) {
    m.lock();
    (void)dynamic_cast<Base&>(d);
    (void)dynamic_cast<Derived&>(d);
    (void)typeid(g_base_arr[0]);
    (void)typeid(*&d);
    m.unlock();
}

#pragma clang diagnostic pop

}  // namespace r60_signal_handler_rtti_throws

// ===========================================================================
// Round 61: Resolve std::reference_wrapper and std:: forwarding callable
//           wrappers in the signal-handler scanner
// ===========================================================================
namespace std {

using ::puts;

template <typename F, typename... Bound>
struct __r61_binder {
    F fn;
    tuple<typename remove_reference<Bound>::type...> bound;
    template <typename... Args>
    void operator()(Args&&...) const {}
};

template <typename F, typename... Bound>
__r61_binder<F, Bound...> bind(F&& f, Bound&&...) {
    return {static_cast<F&&>(f), {}};
}

template <typename F, typename... Bound>
__r61_binder<F, Bound...> bind_front(F&& f, Bound&&...) {
    return {static_cast<F&&>(f), {}};
}

template <typename F, typename... Bound>
__r61_binder<F, Bound...> bind_back(F&& f, Bound&&...) {
    return {static_cast<F&&>(f), {}};
}

template <typename PM>
struct __r61_mem_fn {
    PM pm;
    template <typename Obj, typename... Args>
    decltype(auto) operator()(Obj&& obj, Args&&... args) const {
        return invoke(pm, static_cast<Obj&&>(obj), static_cast<Args&&>(args)...);
    }
};

template <typename PM>
__r61_mem_fn<PM> mem_fn(PM pm) noexcept {
    return {pm};
}

template <typename F>
struct __r61_not_fn {
    F fn;
    template <typename... Args>
    bool operator()(Args&&... args) const {
        return !invoke(fn, static_cast<Args&&>(args)...);
    }
};

template <typename F>
__r61_not_fn<F> not_fn(F&& f) {
    return {static_cast<F&&>(f)};
}

template <typename F, typename Tuple>
void apply(F&&, Tuple&&) {}

}  // namespace std

namespace r61_signal_handler_ref_wrapper {

volatile int g_flag = 0;
volatile bool g_cond = false;
std::mutex g_mtx;

struct Big {
    long long a, b, c, d;
};
std::atomic<Big> g_big_atomic;
std::atomic<int> g_small_atomic;

int safe_puts(const char*) {
    g_flag = 1;
    return 0;
}

int safe_puts2(const char*) {
    g_flag = 2;
    return 0;
}

void safe_helper() {
    g_flag = 3;
}

void unsafe_helper() {
    std::puts("helper");
}

struct TargetObj {
    void unsafe_method() { std::puts("method"); }
    void safe_method() { g_flag = 4; }
};

struct UnsafeFunctor {
    void operator()() const { std::puts("functor"); }
};

struct SafeFunctor {
    void operator()() const { g_flag = 5; }
};

struct OverloadedFunctor {
    void operator()(int) const { g_flag = 6; }
    void operator()(const char* s) const { std::puts(s); }
};

void reset_cb(std::reference_wrapper<int(const char*)>&);
void inspect_cb_const(const std::reference_wrapper<int(const char*)>&);

const auto kConstPrint = std::ref(std::puts);
const auto kConstSafe = std::ref(safe_puts);
extern std::reference_wrapper<void()> g_ext_cb;
std::reference_wrapper<int(const char*)> g_mut_cb = std::ref(std::puts);

void deep_helper_2() {
    auto lam = []() { std::puts("deep"); };
    auto rlam = std::ref(lam);
    rlam();
}

void deep_helper_1() {
    auto r = std::ref(deep_helper_2);
    r();
}

struct DefaultInitBad {
    int v = std::ref(std::puts)("default_init");
};

void default_arg_bad(int = std::ref(std::puts)("default_arg")) {}

// Exact Codex reproducer.
SAFECPP_SIGNAL_HANDLER void sig_r61_codex_repro_bad(int) {
    auto print = std::ref(std::puts);
    print("unsafe"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

// Registered via std::signal().
void sig_r61_registered_handler_bad(int) {
    auto print = std::ref(std::puts);
    print("registered"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

void register_r61_handler() {
    (void)signal(2, sig_r61_registered_handler_bad);
}

// Template signal handlers: dependent uninstantiated (no crash) + instantiated (caught).
template <typename F>
SAFECPP_SIGNAL_HANDLER void sig_r61_dependent_uninstantiated_ok(int) {
    auto r = std::ref(F{});
    r();
}

template <auto& Fn>
void r61_template_nttp_invoke_helper() {
    auto r = std::ref(Fn);
    r("tpl");
}

template <typename Fn>
void r61_template_param_invoke_helper(Fn& fn) {
    auto r = std::ref(fn);
    r("tpl");
}

SAFECPP_SIGNAL_HANDLER void sig_r61_template_instantiated_bad(int) {
    r61_template_nttp_invoke_helper<std::puts>(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

SAFECPP_SIGNAL_HANDLER void sig_r61_template_instantiated_ok(int) {
    r61_template_nttp_invoke_helper<safe_puts>();
    r61_template_param_invoke_helper(safe_puts);
}

SAFECPP_SIGNAL_HANDLER void sig_r61_ref_wrapper_bad(
    int,
    std::reference_wrapper<UnsafeFunctor> param_uf) {
    // Direct invocation, explicit operator(), arrow operator(), temporary wrappers,
    // cref, explicit ctor, CTAD, nested ref/cref, .get(), and operator T&().
    auto print = std::ref(std::puts);
    print("a"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    print.operator()("b"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (&print)->operator()("c"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::ref(std::puts)("d"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cref(std::puts)("e"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::reference_wrapper<int(const char*)> rprint(std::puts);
    rprint("f"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::reference_wrapper rprint2(std::puts);
    rprint2("g"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::reference_wrapper<int(const char*)>{std::puts}("h"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::ref(std::ref(std::puts))("i"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cref(std::ref(std::puts))("j"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    print.get()("k"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    static_cast<int (&)(const char*)>(print)("l"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    int (&fn_ref)(const char*) = print;
    fn_ref("m"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // std::invoke / std::invoke_r / std::apply
    std::invoke(print, "n"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::invoke(std::ref(std::puts), "o"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::invoke_r<int>(print, "p"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)std::invoke_r<int>(std::ref(std::puts), "q"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::invoke(&decltype(print)::operator()<const char (&)[2]>, print, "r"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::apply(print, std::tuple<const char*>{"s"}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::apply(std::ref(std::puts), std::tuple<const char*>{"t"}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::apply(std::puts, std::tuple<const char*>{"u"}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Copy, move, re-wrap, and reference alias
    auto p_copy = print;
    p_copy("v"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto p_move = std::move(p_copy);
    p_move("w"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto p_rewrap = std::ref(print);
    p_rewrap("x"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto p_crew = std::cref(print);
    p_crew("y"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto& p_alias = print;
    p_alias("z"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    const auto& p_calias = print;
    p_calias("aa"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Reassignment to unsafe: direct, explicit op=, arrow op=, alias, conditional,
    // loop back-edge, swap, copy independence, inline assign, const-ref pass.
    auto p1 = std::ref(safe_puts);
    p1 = std::ref(std::puts);
    p1("r1"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto p2 = std::ref(safe_puts);
    p2.operator=(std::ref(std::puts));
    p2("r2"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto p2b = std::ref(safe_puts);
    (&p2b)->operator=(std::ref(std::puts));
    p2b("r2b"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto p3 = std::ref(safe_puts);
    auto& r3 = p3;
    r3 = std::ref(std::puts);
    p3("r3"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto p4 = std::ref(safe_puts);
    if (g_cond) {
        p4 = std::ref(std::puts);
    }
    p4("r4"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto p5 = std::ref(std::puts);
    if (g_cond) {
        p5 = std::ref(safe_puts);
    }
    p5("r5"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto p6 = std::ref(safe_puts);
    for (int i = 0; i < 2; ++i) {
        p6("r6"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
        p6 = std::ref(std::puts);
    }

    auto p7a = std::ref(safe_puts);
    auto p7b = std::ref(std::puts);
    std::swap(p7a, p7b);
    p7a("r7a"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    p7b("r7b_ok");

    auto p8 = std::ref(std::puts);
    auto p8_copy = p8;
    p8 = std::ref(safe_puts);
    p8("r8_ok");
    p8_copy("r8_bad"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto p9 = std::ref(safe_puts);
    (p9 = std::ref(std::puts))("r9"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto p10 = std::ref(std::puts);
    inspect_cb_const(p10);
    p10("r10"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Transitive user helpers, lambdas, generic lambdas, functors, overloaded functors,
    // and reference_wrapper<UnsafeFunctor> parameter.
    auto rh = std::ref(unsafe_helper);
    rh(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    deep_helper_1(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto lam = []() { std::puts("lam"); };
    auto rlam = std::ref(lam);
    rlam(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cref(lam)(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::invoke(rlam); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto glam = [](auto x) {
        if constexpr (sizeof(x) > 1) {
            std::puts("big");
        }
    };
    auto rglam = std::ref(glam);
    rglam(char{'a'});
    rglam(int{1}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    UnsafeFunctor uf;
    auto ruf = std::ref(uf);
    ruf(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::cref(uf)(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    OverloadedFunctor of;
    auto rof = std::ref(of);
    rof(1);
    rof("bad"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    param_uf(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::invoke(param_uf); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Pointer-to-member-function and function pointer wrapped in std::ref.
    TargetObj obj;
    auto pmf = &TargetObj::unsafe_method;
    auto rpmf = std::ref(pmf);
    rpmf(obj); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    rpmf(&obj); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    rpmf(std::ref(obj)); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::invoke(rpmf, obj); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto pmf2 = &TargetObj::safe_method;
    auto rpmf2 = std::ref(pmf2);
    pmf2 = &TargetObj::unsafe_method;
    rpmf2(obj); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto fp = &safe_puts;
    auto rfp = std::ref(fp);
    rfp.get() = &std::puts;
    rfp("fp"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto aload = &std::atomic<Big>::load;
    auto raload = std::ref(aload);
    (void)raload(g_big_atomic, std::memory_order_relaxed); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Const global reference_wrapper
    kConstPrint("gc"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Standard forwarding wrappers: bind, bind_front, bind_back, mem_fn, not_fn
    auto b1 = std::bind(std::puts, "b1");
    b1(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    auto rb1 = std::ref(b1);
    rb1(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::invoke(b1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto fp_snap = &std::puts;
    auto b_snap = std::bind(fp_snap, "snap");
    fp_snap = &safe_puts;
    b_snap(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto bf = std::bind_front(print, "bf");
    bf(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    std::apply(bf, std::tuple<>{}); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto bb = std::bind_back(std::puts);
    bb("bb"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto mf = std::mem_fn(&TargetObj::unsafe_method);
    mf(obj); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    auto nf = std::not_fn(std::puts);
    (void)nf("nf"); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}

    // Default member initializer and default argument using std::ref(std::puts)
    DefaultInitBad dib{}; // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)dib;
    default_arg_bad(); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

SAFECPP_SIGNAL_HANDLER void sig_r61_ref_wrapper_mutex_pmf_bad(int) {
    auto mlock = &std::mutex::lock;
    auto rml = std::ref(mlock);
    rml(g_mtx); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

SAFECPP_SIGNAL_HANDLER void sig_r61_ref_wrapper_ok(
    int,
    std::reference_wrapper<void()> param_cb) {
    // Safe function, helper, lambda, functor targets
    auto safe = std::ref(safe_helper);
    safe();
    safe.operator()();
    (&safe)->operator()();
    std::invoke(safe);
    std::apply(safe, std::tuple<>{});
    std::ref(safe_helper)();
    std::cref(safe_puts)("ok");
    kConstSafe("ok");

    auto slam = []() { g_flag = 10; };
    auto rslam = std::ref(slam);
    rslam();
    std::cref(slam)();
    std::invoke(rslam);

    SafeFunctor sf;
    auto rsf = std::ref(sf);
    rsf();

    // Non-invoking reference_wrapper operations and uninvoked wrappers
    int x = 0;
    auto rx = std::ref(x);
    (void)rx.get();
    auto unused_print = std::ref(std::puts);
    (void)unused_print.get();
    auto unused_bind = std::bind(std::puts, "never");
    (void)unused_bind;
    auto unused_mf = std::mem_fn(&TargetObj::unsafe_method);
    (void)unused_mf;
    auto unused_nf = std::not_fn(std::puts);
    (void)unused_nf;

    // Reassigned from unsafe to safe before invoking
    auto p1 = std::ref(std::puts);
    p1 = std::ref(safe_puts);
    p1("ok");

    auto p2 = std::ref(std::puts);
    p2.operator=(std::ref(safe_puts));
    p2("ok");

    auto p2b = std::ref(std::puts);
    (&p2b)->operator=(std::ref(safe_puts));
    p2b("ok");

    auto p3 = std::ref(std::puts);
    if (g_cond) {
        p3 = std::ref(safe_puts);
    } else {
        p3 = std::ref(safe_puts2);
    }
    p3("ok");

    auto p4 = std::ref(std::puts);
    auto& r4 = p4;
    r4 = std::ref(safe_puts);
    p4("ok");
    r4("ok");

    auto p5 = std::ref(std::puts);
    (p5 = std::ref(safe_puts))("ok");

    auto p6 = std::ref(std::puts);
    reset_cb(p6);
    p6("ok");

    auto p7 = std::ref(std::puts);
    auto* ptr7 = &p7;
    *ptr7 = std::ref(safe_puts);
    p7("ok");

    // std::ref(fp_var) / std::ref(pmf_var) tracks underlying variable reassignment to safe
    auto fp = &std::puts;
    auto rfp = std::ref(fp);
    fp = &safe_puts;
    rfp("ok");

    auto fp2 = &std::puts;
    auto b_ref = std::bind(std::ref(fp2), "ok");
    fp2 = &safe_puts;
    b_ref();

    auto fp3 = &std::puts;
    auto rfp3 = std::ref(fp3);
    rfp3.get() = &safe_puts;
    rfp3("ok");

    TargetObj obj;
    auto pmf = &TargetObj::unsafe_method;
    auto rpmf = std::ref(pmf);
    pmf = &TargetObj::safe_method;
    rpmf(obj);

    // Lock-free atomic PMF via std::ref and std::bind
    auto small_load = &std::atomic<int>::load;
    auto rsmall = std::ref(small_load);
    (void)rsmall(g_small_atomic, std::memory_order_relaxed);
    auto bsmall = std::bind(&std::atomic<int>::load, &g_small_atomic, std::memory_order_relaxed);
    bsmall();

    // Safe bind / bind_front / bind_back / mem_fn / not_fn
    auto sb = std::bind(safe_puts, "ok");
    sb();
    auto sbf = std::bind_front(safe_puts, "ok");
    sbf();
    auto sbb = std::bind_back(safe_puts);
    sbb("ok");
    auto smf = std::mem_fn(&TargetObj::safe_method);
    smf(obj);
    auto snf = std::not_fn(safe_puts);
    (void)snf("ok");

    // Unknown external, mutable global, and parameter reference_wrappers
    g_ext_cb();
    g_mut_cb("ok");
    param_cb();

    // Unevaluated and discarded constexpr branches
    (void)sizeof(unused_print("uneval"));
    using Ret = decltype(unused_print("uneval"));
    (void)sizeof(Ret);
    if constexpr (false) {
        unused_print("discarded");
    }
    constexpr bool kUseSafe = true;
    (kUseSafe ? std::ref(safe_puts) : std::ref(std::puts))("ok");
}

// Non-signal handlers are unaffected.
void non_signal_handler_r61_ok() {
    auto print = std::ref(std::puts);
    print("ok outside signal handler");
    std::bind(std::puts, "ok")();
}

}  // namespace r61_signal_handler_ref_wrapper

// ---------------------------------------------------------------------------
// Round 62: restrict nonthrowing whitelist for lock guards (throwing custom mutexes)
// ---------------------------------------------------------------------------
namespace r62_lock_guard_throwing_mutex {

struct CustomMutex {
    void lock() { throw 42; }
    bool try_lock() { throw 42; }
    template <typename D>
    bool try_lock_for(const D&) {
        throw 42;
    }
    template <typename TP>
    bool try_lock_until(const TP&) {
        throw 42;
    }
    void unlock() noexcept {}
};

struct ThrowingTryLockOnlyMutex {
    void lock() noexcept {}
    bool try_lock() { throw 42; }
    void unlock() noexcept {}
};

struct ThrowingUnlockMutex {
    void lock() noexcept {}
    bool try_lock() noexcept { return true; }
    void unlock() { throw 42; }
};

struct DerivedThrowingMutex : std::mutex {
    void lock() { throw 42; }
};

struct OpaqueCustomMutex {
    void lock();
    void unlock() noexcept;
};

struct CustomSharedMutex {
    void lock() { throw 42; }
    bool try_lock() { throw 42; }
    void unlock() noexcept {}
    void lock_shared() { throw 42; }
    bool try_lock_shared() { throw 42; }
    template <typename D>
    bool try_lock_shared_for(const D&) {
        throw 42;
    }
    template <typename TP>
    bool try_lock_shared_until(const TP&) {
        throw 42;
    }
    void unlock_shared() noexcept {}
};

struct NoThrowCustomMutex {
    void lock() noexcept {}
    bool try_lock() noexcept { return true; }
    void unlock() noexcept {}
};

struct CleanCustomMutex {
    bool locked = false;
    void lock() { locked = true; }
    bool try_lock() {
        locked = true;
        return true;
    }
    void unlock() { locked = false; }
};

struct NoThrowCustomSharedMutex {
    void lock_shared() noexcept {}
    bool try_lock_shared() noexcept { return true; }
    void unlock_shared() noexcept {}
};

struct CleanCustomSharedMutex {
    int readers = 0;
    void lock_shared() { ++readers; }
    bool try_lock_shared() {
        ++readers;
        return true;
    }
    void unlock_shared() { --readers; }
};

struct ThrowingMoveAssign {
    int v = 0;
    ThrowingMoveAssign& operator=(ThrowingMoveAssign&&) { throw 1; }
};

// --- Positive tests (0 FN) ---

// Exact Codex reproducer: lock_guard<CustomMutex> ctor calls throwing CustomMutex::lock().
void r62_codex_lock_guard_bad(std::mutex& m, CustomMutex& other) {
    m.lock();
    std::lock_guard<CustomMutex> guard(other); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void r62_derived_mutex_lock_guard_bad(std::mutex& m, DerivedThrowingMutex& other) {
    m.lock();
    std::lock_guard<DerivedThrowingMutex> guard(other); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void r62_opaque_custom_mutex_lock_guard_bad(std::mutex& m, OpaqueCustomMutex& other) {
    m.lock();
    std::lock_guard<OpaqueCustomMutex> guard(other); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void r62_unique_lock_ctor_bad(std::mutex& m, CustomMutex& other) {
    m.lock();
    std::unique_lock<CustomMutex> guard(other); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void r62_unique_lock_method_lock_bad(std::mutex& m, CustomMutex& other) {
    m.lock();
    std::unique_lock<CustomMutex> guard(other, std::defer_lock);
    guard.lock(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void r62_unique_lock_try_to_lock_ctor_bad(std::mutex& m, CustomMutex& other) {
    m.lock();
    std::unique_lock<CustomMutex> guard(other, std::try_to_lock); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void r62_unique_lock_timed_ctor_bad(std::mutex& m, CustomMutex& other) {
    m.lock();
    std::unique_lock<CustomMutex> guard(other, 10); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void r62_unique_lock_try_lock_methods_bad(std::mutex& m, CustomMutex& other) {
    {
        m.lock();
        std::unique_lock<CustomMutex> guard(other, std::defer_lock);
        (void)guard.try_lock(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<CustomMutex> guard(other, std::defer_lock);
        (void)guard.try_lock_for(10); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<CustomMutex> guard(other, std::defer_lock);
        (void)guard.try_lock_until(10); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
}

void r62_unique_lock_unlock_throws_bad(std::mutex& m, ThrowingUnlockMutex& other) {
    m.lock();
    std::unique_lock<ThrowingUnlockMutex> guard(other, std::adopt_lock);
    guard.unlock(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void r62_scoped_lock_single_bad(std::mutex& m, CustomMutex& other) {
    m.lock();
    std::scoped_lock<CustomMutex> guard(other); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void r62_scoped_lock_multi_bad(std::mutex& m, std::mutex& m2, CustomMutex& other) {
    {
        m.lock();
        std::scoped_lock guard(m2, other); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        m.lock();
        std::scoped_lock guard(other, m2); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
}

void r62_std_lock_and_try_lock_custom_unique_lock_bad(
    std::mutex& m, std::mutex& m2, CustomMutex& other, ThrowingTryLockOnlyMutex& tonly) {
    {
        m.lock();
        std::unique_lock<std::mutex> ul1(m2, std::defer_lock);
        std::unique_lock<CustomMutex> ul2(other, std::defer_lock);
        std::lock(ul1, ul2); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<std::mutex> ul1(m2, std::defer_lock);
        std::unique_lock<ThrowingTryLockOnlyMutex> ul2(tonly, std::defer_lock);
        (void)std::try_lock(ul1, ul2); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
}

void r62_shared_lock_bad(std::mutex& m, CustomSharedMutex& other) {
    {
        m.lock();
        std::shared_lock<CustomSharedMutex> guard(other); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        m.lock();
        std::shared_lock<CustomSharedMutex> guard(other, std::try_to_lock); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        m.lock();
        std::shared_lock<CustomSharedMutex> guard(other, std::defer_lock);
        guard.lock(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
}

void r62_nested_unique_lock_custom_bad(std::mutex& m, CustomMutex& other) {
    m.lock();
    std::unique_lock<CustomMutex> inner(other, std::defer_lock);
    std::unique_lock<std::unique_lock<CustomMutex>> outer(inner); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void r62_algo_std_move_3arg_bad(std::mutex& m, ThrowingMoveAssign* src, ThrowingMoveAssign* dst) {
    m.lock();
    std::move(src, src + 1, dst); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// --- Negative controls (0 FP) ---

void r62_nonthrowing_guard_controls_ok(
    std::mutex& m, std::mutex& m2, std::mutex& m3, std::shared_mutex& sm,
    CustomMutex& other, CustomSharedMutex& sother,
    NoThrowCustomMutex& nt, CleanCustomMutex& clean,
    NoThrowCustomSharedMutex& snt, CleanCustomSharedMutex& sclean) {
    // Non-locking ctors and non-locking observer/modifier methods on CustomMutex guards.
    {
        m.lock();
        std::lock_guard<CustomMutex> guard(other, std::adopt_lock);
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<CustomMutex> guard(other, std::defer_lock);
        (void)guard.owns_lock();
        (void)static_cast<bool>(guard);
        (void)guard.mutex();
        (void)guard.release();
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<CustomMutex> g1;
        std::unique_lock<CustomMutex> g2(other, std::defer_lock);
        g1.swap(g2);
        std::unique_lock<CustomMutex> g3(std::move(g1));
        (void)g3.owns_lock();
        m.unlock();
    }
    {
        m.lock();
        std::shared_lock<CustomSharedMutex> guard(sother, std::defer_lock);
        (void)guard.owns_lock();
        (void)static_cast<bool>(guard);
        (void)guard.mutex();
        (void)guard.release();
        m.unlock();
    }
    {
        m.lock();
        std::scoped_lock<CustomMutex, std::mutex> guard(std::adopt_lock, other, m2);
        std::scoped_lock<> empty_guard;
        (void)empty_guard;
        m.unlock();
    }
    // Nonthrowing and clean-body custom mutexes.
    {
        m.lock();
        std::lock_guard<NoThrowCustomMutex> g1(nt);
        std::lock_guard<CleanCustomMutex> g2(clean);
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<NoThrowCustomMutex> g1(nt);
        std::unique_lock<CleanCustomMutex> g2(clean);
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<NoThrowCustomMutex> g1(nt, std::try_to_lock);
        std::unique_lock<CleanCustomMutex> g2(clean, std::try_to_lock);
        m.unlock();
    }
    {
        m.lock();
        std::scoped_lock<NoThrowCustomMutex> g1(nt);
        std::scoped_lock<CleanCustomMutex> g2(clean);
        m.unlock();
    }
    {
        m.lock();
        std::shared_lock<NoThrowCustomSharedMutex> g1(snt);
        std::shared_lock<CleanCustomSharedMutex> g2(sclean);
        m.unlock();
    }
    // Standard mutex guards remain nonthrowing.
    {
        m.lock();
        std::lock_guard<std::mutex> guard(m2);
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<std::mutex> guard(m2);
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<std::mutex> guard(m2, std::defer_lock);
        guard.lock();
        guard.unlock();
        m.unlock();
    }
    {
        m.lock();
        std::scoped_lock guard(m2);
        m.unlock();
    }
    {
        m.lock();
        std::scoped_lock guard(m2, m3);
        m.unlock();
    }
    {
        m.lock();
        std::shared_lock<std::shared_mutex> guard(sm);
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<std::mutex> inner(m2, std::defer_lock);
        std::unique_lock<std::unique_lock<std::mutex>> outer(inner);
        m.unlock();
    }
    {
        m.lock();
        std::unique_lock<std::mutex> ul1(m2, std::defer_lock);
        std::unique_lock<std::mutex> ul2(m3, std::defer_lock);
        std::lock(ul1, ul2);
        m.unlock();
    }
    // Catch-all properly unlocks manual mutex if throwing guard ctor throws.
    {
        m.lock();
        try {
            std::lock_guard<CustomMutex> guard(other);
        } catch (...) {
            m.unlock();
            throw;
        }
        m.unlock();
    }
    // 1-arg std::move remains nonthrowing.
    {
        int x = 1;
        m.lock();
        int y = std::move(x);
        (void)y;
        m.unlock();
    }
}

}  // namespace r62_lock_guard_throwing_mutex

namespace r63_inherited_ctor_throws {

struct Base {
    Base(int) { throw 42; }
};
struct Derived : Base {
    using Base::Base;
};
struct GrandDerived : Derived {
    using Derived::Derived;
};

struct VThrowBase {
    VThrowBase(int) { throw 42; }
};
struct VThrowMid : virtual VThrowBase {
    using VThrowBase::VThrowBase;
};
struct VThrowDerived : VThrowMid {
    using VThrowMid::VThrowMid;
};

int throwing_init_helper() { throw 7; }

struct NoThrowBase {
    NoThrowBase(int) noexcept {}
};
struct NoThrowDerived : NoThrowBase {
    using NoThrowBase::NoThrowBase;
};

struct ThrowNsdmiDerived : NoThrowBase {
    using NoThrowBase::NoThrowBase;
    int x = throwing_init_helper();
};

struct ThrowMember {
    ThrowMember() { throw 8; }
};
struct ThrowFieldDerived : NoThrowBase {
    using NoThrowBase::NoThrowBase;
    ThrowMember member;
};

struct ExtBase {
    ExtBase(int);
};
struct ExtDerived : ExtBase {
    using ExtBase::ExtBase;
};

struct ExtNoThrowBase {
    ExtNoThrowBase(int) noexcept;
};
struct ExtNoThrowDerived : ExtNoThrowBase {
    using ExtNoThrowBase::ExtNoThrowBase;
};

int throwing_default_arg() { throw 9; }

struct DefArgBase {
    DefArgBase(int, int = throwing_default_arg()) noexcept {}
};
struct DefArgDerived : DefArgBase {
    using DefArgBase::DefArgBase;
};

struct DefArg1Base {
    DefArg1Base(int = throwing_default_arg()) {}
};
struct DefArg1Derived : DefArg1Base {
    using DefArg1Base::DefArg1Base;
};

struct CleanBase {
    int v;
    CleanBase(int x) : v(x) {}
};
struct CleanDerived : CleanBase {
    using CleanBase::CleanBase;
};
struct CleanGrandDerived : CleanDerived {
    using CleanDerived::CleanDerived;
};

struct VCleanBase {
    int v;
    VCleanBase(int x) : v(x) {}
};
struct VCleanMid : virtual VCleanBase {
    using VCleanBase::VCleanBase;
};
struct VCleanDerived : VCleanMid {
    using VCleanMid::VCleanMid;
};

// --- Positive (0 FN) cases ---

void bad_codex_repro(std::mutex& m) {
    m.lock();
    Derived d(1); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void bad_temp_object_inherited_ctor(std::mutex& m) {
    m.lock();
    (void)Derived(1); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void bad_multilevel_inherited_ctor(std::mutex& m) {
    m.lock();
    GrandDerived gd(1); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void bad_virtual_base_inherited_ctor(std::mutex& m) {
    m.lock();
    VThrowDerived vd(1); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void bad_nothrow_base_throwing_nsdmi(std::mutex& m) {
    m.lock();
    ThrowNsdmiDerived d(1); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void bad_nothrow_base_throwing_field_ctor(std::mutex& m) {
    m.lock();
    ThrowFieldDerived d(1); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void bad_external_non_noexcept_base(std::mutex& m) {
    m.lock();
    ExtDerived ed(1); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void bad_throwing_default_arg_inherited_ctor(std::mutex& m) {
    m.lock();
    DefArgDerived d(1); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void bad_throwing_default_arg_single_param(std::mutex& m) {
    m.lock();
    DefArg1Derived d; // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

// Signal-handler checks for inherited constructors.
struct SigPutsBase {
    SigPutsBase(int) { puts("bad"); }
};
struct SigPutsDerived : SigPutsBase {
    using SigPutsBase::SigPutsBase;
};
struct SigPutsGrandDerived : SigPutsDerived {
    using SigPutsDerived::SigPutsDerived;
};
struct SigLockGuardDerived : std::lock_guard<std::mutex> {
    using std::lock_guard<std::mutex>::lock_guard;
};
std::mutex g_sig_mtx;

SAFECPP_SIGNAL_HANDLER void sig_bad_inherited_ctor(int) {
    SigPutsDerived d1(1); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    SigPutsGrandDerived d2(2); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    Derived d3(3); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    SigLockGuardDerived g(g_sig_mtx); // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
}

// --- Negative (0 FP) controls ---

void ok_controls(std::mutex& m) {
    {
        m.lock();
        NoThrowDerived d(1);
        m.unlock();
    }
    {
        m.lock();
        CleanDerived d(1);
        (void)d.v;
        m.unlock();
    }
    {
        m.lock();
        CleanGrandDerived gd(1);
        (void)gd.v;
        m.unlock();
    }
    {
        m.lock();
        VCleanDerived vd(1);
        (void)vd.v;
        m.unlock();
    }
    {
        m.lock();
        ExtNoThrowDerived ed(1);
        m.unlock();
    }
    {
        m.lock();
        DefArgDerived d(1, 2);
        m.unlock();
    }
    {
        std::lock_guard<std::mutex> guard(m);
        Derived d(1);
    }
    {
        m.lock();
        try {
            Derived d(1);
        } catch (...) {
            m.unlock();
            throw;
        }
        m.unlock();
    }
}

struct SigSafeBase {
    int v;
    SigSafeBase(int x) noexcept : v(x) {}
};
struct SigSafeDerived : SigSafeBase {
    using SigSafeBase::SigSafeBase;
};
struct SigSafeGrandDerived : SigSafeDerived {
    using SigSafeDerived::SigSafeDerived;
};

SAFECPP_SIGNAL_HANDLER void sig_ok_inherited_ctor(int x) {
    SigSafeDerived d1(x);
    SigSafeGrandDerived d2(x);
    (void)d1.v;
    (void)d2.v;
}

}  // namespace r63_inherited_ctor_throws

namespace r64_dynamic_tls_init_throws {

int initialize() {
    throw 1;
}

int clean_fn() {
    return 7;
}

struct ThrowingObj {
    int v = 0;
    ThrowingObj() { throw 1; }
    void ping() noexcept {}
};

struct NoThrowObj {
    int v = 0;
    NoThrowObj() noexcept {}
    ~NoThrowObj();
};

struct CleanCtorObj {
    int v = 0;
    CleanCtorObj() : v(3) {}
};

struct TrivialConst {
    int a;
    int b;
};

struct ConstexprBranch {
    int v;
    constexpr ConstexprBranch(int x) : v(x) {
        if (x < 0) throw 1;
    }
};

struct ConstInitDtor {
    constexpr ConstInitDtor() noexcept = default;
    ~ConstInitDtor();
};

struct ArrElem {
    int x = initialize();
};

struct Pair {
    int a;
    int b;
};

Pair make_pair_throwing() {
    throw 1;
}

thread_local int value = initialize();
thread_local ThrowingObj tl_obj;
thread_local ArrElem tl_arr[2] = {};
thread_local auto [sb_a, sb_b] = make_pair_throwing();
extern thread_local int ext_tl;

struct Holder {
    static thread_local int tl_mem;
    static thread_local int tl_ext_mem;
    static constinit thread_local int tl_ext_ci_mem;
};
thread_local int Holder::tl_mem = initialize();

// Constant-initialized and non-throwing TLS controls.
thread_local int tl_const = 42;
thread_local int tl_zero;
constinit thread_local int tl_ci = 7;
extern constinit thread_local int ext_ci;
thread_local TrivialConst tl_tc{1, 2};
thread_local ConstexprBranch tl_cb_const(1);
constinit thread_local ConstInitDtor tl_cid;
thread_local int tl_clean = clean_fn();
thread_local NoThrowObj tl_nt;
thread_local CleanCtorObj tl_clean_obj;

// Cyclic TLS initializer guards.
int cycle_throw_helper();
thread_local int cyc_throw = (cycle_throw_helper(), initialize());
int cycle_throw_helper() { return cyc_throw; }

int cycle_clean_helper();
thread_local int cyc_clean = cycle_clean_helper();
int cycle_clean_helper() { return cyc_clean; }

// Helpers summarizing TLS accesses.
int read_value() { return value; }
int read_obj() { return tl_obj.v; }
int read_static_mem_qual() { return Holder::tl_mem; }
int read_static_mem_obj(Holder& h) { return h.tl_mem; }
int read_ext() { return ext_tl; }
int read_sb() { return sb_a; }
int read_arr() { return tl_arr[0].x; }

int read_const() { return tl_const; }
int read_zero() { return tl_zero; }
int read_ci() { return tl_ci; }
int read_ext_ci() { return ext_ci; }
int read_clean() { return tl_clean; }
int read_nt() { return tl_nt.v; }
int read_clean_obj() { return tl_clean_obj.v; }

// --- Positive (0 FN) cases ---

void bad_codex_repro_helper(std::mutex& m) {
    m.lock();
    (void)read_value(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void bad_direct_read(std::mutex& m) {
    m.lock();
    int x = value; // expected-warning {{mutex locked without matching unlock on exit path}}
    (void)x;
    m.unlock();
}

void bad_direct_write(std::mutex& m) {
    m.lock();
    value = 1; // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void bad_direct_addr(std::mutex& m) {
    m.lock();
    int* p = &value; // expected-warning {{mutex locked without matching unlock on exit path}}
    (void)p;
    m.unlock();
}

void bad_direct_discard(std::mutex& m) {
    m.lock();
    (void)value; // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void bad_throwing_obj_direct_and_helper(std::mutex& m) {
    {
        m.lock();
        tl_obj.ping(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        m.lock();
        (void)read_obj(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        m.lock();
        (void)read_arr(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        m.lock();
        (void)read_sb(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
}

void bad_static_member_tls(std::mutex& m, Holder& h) {
    {
        m.lock();
        int x = Holder::tl_mem; // expected-warning {{mutex locked without matching unlock on exit path}}
        (void)x;
        m.unlock();
    }
    {
        m.lock();
        int x = h.tl_mem; // expected-warning {{mutex locked without matching unlock on exit path}}
        (void)x;
        m.unlock();
    }
    {
        m.lock();
        (void)read_static_mem_qual(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        m.lock();
        (void)read_static_mem_obj(h); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        m.lock();
        int x = Holder::tl_ext_mem; // expected-warning {{mutex locked without matching unlock on exit path}}
        (void)x;
        m.unlock();
    }
    {
        m.lock();
        int x = h.tl_ext_mem; // expected-warning {{mutex locked without matching unlock on exit path}}
        (void)x;
        m.unlock();
    }
}

void bad_extern_tls(std::mutex& m) {
    {
        m.lock();
        int x = ext_tl; // expected-warning {{mutex locked without matching unlock on exit path}}
        (void)x;
        m.unlock();
    }
    {
        m.lock();
        (void)read_ext(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        extern thread_local int blk_ext_tl;
        m.lock();
        int x = blk_ext_tl; // expected-warning {{mutex locked without matching unlock on exit path}}
        (void)x;
        m.unlock();
    }
}

void bad_cyclic_throwing_tls(std::mutex& m) {
    m.lock();
    (void)cycle_throw_helper(); // expected-warning {{mutex locked without matching unlock on exit path}}
    m.unlock();
}

void bad_coinitialized_same_tu(std::mutex& m) {
    // Non-template dynamically-initialized or non-trivially-destructed TLS
    // variables alias `_ZTH` to the TU's shared `__tls_init()`, so first
    // access in a TU with any throwing ordered TLS initializer can throw.
    // Separate clean-TU 0-FP controls are tested in tests/test_check_cli.py.
    {
        m.lock();
        ConstInitDtor* p = &tl_cid; // expected-warning {{mutex locked without matching unlock on exit path}}
        (void)p;
        m.unlock();
    }
    {
        m.lock();
        int a = tl_clean; // expected-warning {{mutex locked without matching unlock on exit path}}
        int b = tl_nt.v; // expected-warning {{mutex locked without matching unlock on exit path}}
        int c = tl_clean_obj.v; // expected-warning {{mutex locked without matching unlock on exit path}}
        int d = cyc_clean; // expected-warning {{mutex locked without matching unlock on exit path}}
        (void)(a + b + c + d);
        m.unlock();
    }
    {
        m.lock();
        (void)read_clean(); // expected-warning {{mutex locked without matching unlock on exit path}}
        (void)read_nt(); // expected-warning {{mutex locked without matching unlock on exit path}}
        (void)read_clean_obj(); // expected-warning {{mutex locked without matching unlock on exit path}}
        (void)cycle_clean_helper(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
}

// --- Negative (0 FP) controls ---

void ok_controls(std::mutex& m, Holder& h) {
    {
        m.lock();
        int a = tl_const;
        int b = tl_zero;
        int c = tl_ci;
        int d = ext_ci;
        int e = Holder::tl_ext_ci_mem;
        int f = h.tl_ext_ci_mem;
        int g = tl_tc.a + tl_cb_const.v;
        (void)(a + b + c + d + e + f + g);
        m.unlock();
    }
    {
        m.lock();
        (void)read_const();
        (void)read_zero();
        (void)read_ci();
        (void)read_ext_ci();
        m.unlock();
    }
    {
        // Unevaluated contexts and discarded constexpr branch must not warn.
        m.lock();
        constexpr unsigned long sz = sizeof(value);
        constexpr bool ne = noexcept(value);
        using T = decltype(value);
        constexpr unsigned long al = alignof(T);
        if constexpr (false) {
            (void)value;
        }
        auto uncalled = []() { return value; };
        (void)sz;
        (void)ne;
        (void)al;
        (void)uncalled;
        m.unlock();
    }
    {
        // RAII lock_guard unwinds on TLS init throw.
        std::lock_guard<std::mutex> guard(m);
        (void)read_value();
        int x = value;
        (void)x;
    }
    {
        // Explicit catch-all unlocks before propagating.
        m.lock();
        try {
            (void)read_value();
            int x = value;
            (void)x;
        } catch (...) {
            m.unlock();
            throw;
        }
        m.unlock();
    }
}

}  // namespace r64_dynamic_tls_init_throws

namespace r65_coinitialized_tls_throws {

int clean_init() noexcept { return 1; }
int throwing_init() { throw 1; }

struct TrivialPOD {
    int a;
    int b;
};

struct DtorOnly {
    int v = 1;
    constexpr DtorOnly() noexcept = default;
    ~DtorOnly() noexcept;
};

// Exact Codex reproducer: `clean` and `other` share TU `__tls_init()`.
thread_local int clean = clean_init();
thread_local int other = throwing_init();

// Other TU `__tls_init()` participants.
constinit thread_local DtorOnly ci_dtor{};
extern constinit thread_local DtorOnly ext_ci_dtor;
thread_local TrivialPOD pod_noinit;
inline thread_local int inl_clean = clean_init();

// Template instantiations (independent `_ZTH`) vs explicit specialization (`__tls_init`).
template <typename T>
thread_local int tmpl_clean = clean_init();
template <>
thread_local int tmpl_clean<double> = clean_init();

template <typename T>
thread_local int tmpl_throw = throwing_init();

template <typename T>
struct TmplHolder {
    static thread_local int mem_clean;
};
template <typename T>
thread_local int TmplHolder<T>::mem_clean = clean_init();

// Constant-initialized trivial-dtor / no_destroy / GNU __thread controls (no `_ZTW`).
thread_local int const_val = 42;
thread_local int zero_val;
constinit thread_local int ci_val = 7;
extern constinit thread_local int ext_ci_val;
thread_local TrivialPOD pod_empty{};
[[clang::no_destroy]] constinit thread_local DtorOnly nd_ci_dtor{};
[[clang::no_destroy]] extern constinit thread_local DtorOnly ext_nd_ci_dtor;
__thread int gnu_tl = 5;

int read_clean() { return clean; }
int read_ci_dtor() { return ci_dtor.v; }
int read_ext_ci_dtor() { return ext_ci_dtor.v; }
int read_pod_noinit() { return pod_noinit.a; }
int read_inl_clean() { return inl_clean; }
int read_tmpl_spec_clean() { return tmpl_clean<double>; }
int read_tmpl_inst_clean() { return tmpl_clean<int>; }
int read_tmpl_holder_clean() { return TmplHolder<int>::mem_clean; }
int read_tmpl_inst_throw() { return tmpl_throw<int>; }

void bad_coinitialized_cases(std::mutex& m) {
    {
        m.lock();
        (void)read_clean(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        m.lock();
        int x = clean; // expected-warning {{mutex locked without matching unlock on exit path}}
        (void)x;
        m.unlock();
    }
    {
        m.lock();
        (void)read_ci_dtor(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        m.lock();
        (void)read_ext_ci_dtor(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        m.lock();
        (void)read_pod_noinit(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        m.lock();
        (void)read_inl_clean(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        m.lock();
        (void)read_tmpl_spec_clean(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
    {
        m.lock();
        (void)read_tmpl_inst_throw(); // expected-warning {{mutex locked without matching unlock on exit path}}
        m.unlock();
    }
}

void ok_no_wrapper_and_independent_zth(std::mutex& m) {
    m.lock();
    int s = const_val + zero_val + ci_val + ext_ci_val + pod_empty.a +
            nd_ci_dtor.v + ext_nd_ci_dtor.v + gnu_tl +
            tmpl_clean<int> + TmplHolder<int>::mem_clean +
            read_tmpl_inst_clean() + read_tmpl_holder_clean();
    (void)s;
    m.unlock();
}

}  // namespace r65_coinitialized_tls_throws

// =========================================================================
// Round 66 regressions: Check stack borrows when an async future (or
// std::jthread / std::thread) escapes its scope or outlives borrowed locals.
// =========================================================================
namespace r66_async_future_escape_stack_borrow {

static int g_val = 0;
static std::future<void> g_future;
static std::shared_future<void> g_shared_future;

void take_val(int) {}
void take_ptr(int*) {}
void take_ref(int&) {}
void sink_future_val(std::future<void>);
void sink_future_ref(std::future<void>&);
void sink_future_ptr(std::future<void>*);
void observe_const_future(const std::future<void>&);
void observe_const_shared_future(const std::shared_future<void>&);
void may_throw();

// --- Positive tests (0 FN): escaping std::async futures ---

std::future<void> bad_codex_repro_direct_return() {
    int local = 0;
    return std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
}

std::future<void> bad_default_policy_return() {
    int local = 0;
    return std::async([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
}

std::future<void> bad_deferred_policy_return() {
    int local = 0;
    return std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
}

std::future<void> bad_local_future_returned() {
    int local = 0;
    auto f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    return f;
}

std::future<void> bad_local_future_move_returned() {
    int local = 0;
    auto f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    return std::move(f);
}

void bad_stored_in_global_and_out_param(std::future<void>& out_future) {
    int local = 0;
    g_future = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    out_future = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
}

void bad_pushed_into_out_vector(std::vector<std::future<void>>& out_vec) {
    int local = 0;
    out_vec.push_back(std::async(std::launch::async, [&local] { ++local; })); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    out_vec.push_back(std::move(f));
    {
        std::vector<std::future<void>> local_vec;
        local_vec.push_back(std::async(std::launch::async, [&local] { ++local; })); // expected-warning {{stack address or local reference passed across thread boundary}}
        for (auto& elem : local_vec) {
            out_vec.push_back(std::move(elem));
        }
    }
}

struct AsyncMemberHost {
    std::future<void> member_f;

    void bad_member_escape() {
        int local = 0;
        member_f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    }

    void bad_member_inner_scope_wait_outside() {
        {
            int inner = 0;
            member_f = std::async(std::launch::async, [&inner] { ++inner; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
        member_f.wait();
    }

    void bad_member_throw_before_wait() {
        int local = 0;
        member_f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        may_throw();
        member_f.wait();
    }

    void ok_member_waited_before_exit() {
        int local = 0;
        member_f = std::async(std::launch::async, [&local] { ++local; });
        member_f.wait();
    }
};

std::shared_future<void> bad_shared_future_return_direct() {
    int local = 0;
    return std::async(std::launch::async, [&local] { ++local; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
}

std::shared_future<void> bad_shared_future_return_local() {
    int local = 0;
    auto f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto sf = f.share();
    return sf;
}

void bad_shared_future_copy_and_const_ref_escape() {
    int local = 0;
    auto sf1 = std::async(std::launch::async, [&local] { ++local; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
    g_shared_future = sf1;

    auto sf2 = std::async(std::launch::async, [&local] { ++local; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
    observe_const_shared_future(sf2);
}

void bad_sink_swap_cond_and_ref_escapes(bool cond, std::future<void>& out_future) {
    int local = 0;
    {
        auto f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        sink_future_val(std::move(f));
    }
    {
        auto f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        sink_future_ref(f);
    }
    {
        auto f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        sink_future_ptr(&f);
    }
    {
        auto f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        std::swap(f, out_future);
    }
    {
        auto&& rf = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        out_future = std::move(rf);
    }
    {
        auto f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        if (cond) {
            out_future = std::move(f);
        }
    }
}

std::future<void> bad_cond_wait_or_wait_for_then_return(bool cond) {
    int local = 0;
    if (cond) {
        auto f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        if (cond) {
            f.wait();
        }
        return f;
    }
    auto f2 = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    (void)f2.wait_for(0);
    return f2;
}

// --- Positive tests (0 FN): indirect borrows via stack-provenance pre-pass ---

std::future<void> bad_ptr_ref_and_cfg_prov_escapes(bool cond) {
    int local = 0;
    if (cond) {
        return std::async(std::launch::async, take_ptr, &local); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    if (!cond) {
        return std::async(std::launch::async, take_ref, std::ref(local)); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    int* p = &g_val;
    p = &local;
    return std::async(std::launch::async, [p] { *p = 1; }); // expected-warning {{stack address or local reference passed across thread boundary}}
}

// --- Positive tests (0 FN): non-escaping local futures outliving borrowed locals ---

void bad_decl_order_and_inner_scope_futures() {
    {
        std::future<void> f;
        int local = 0;
        f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        std::future<void> outer;
        {
            int inner = 0;
            outer = std::async(std::launch::async, [&inner] { ++inner; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
    }
    {
        std::future<void> outer;
        {
            int inner = 0;
            outer = std::async(std::launch::async, [&inner] { ++inner; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
        outer.wait();
    }
    {
        std::future<void> older;
        int local = 0;
        auto newer = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        older = std::move(newer);
    }
    {
        std::future<void> older;
        int local = 0;
        auto newer = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        std::swap(older, newer);
    }
    {
        std::future<void> f;
        int local = 0;
        f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        may_throw();
        f.wait();
    }
    {
        std::vector<std::future<void>> futs;
        int local = 0;
        futs.push_back(std::async(std::launch::async, [&local] { ++local; })); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        int data[4]{};
        std::vector<std::future<void>> futs;
        for (int i = 0; i < 4; ++i) {
            futs.push_back(std::async(std::launch::async, [&data, &i] { data[i] = 1; })); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
    }
}

// --- Positive tests (0 FN): escaping / outliving std::jthread and std::thread ---

std::jthread bad_jthread_direct_return() {
    int local = 0;
    return std::jthread([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
}

std::jthread bad_jthread_local_return() {
    int local = 0;
    std::jthread jt([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    return jt;
}

void bad_jthread_out_and_order(std::jthread& out_jt, std::thread& out_t) {
    int local = 0;
    out_jt = std::jthread([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    out_t = std::thread([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    {
        std::jthread jt;
        int inner = 0;
        jt = std::jthread([&inner] { ++inner; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        std::jthread outer;
        {
            int inner = 0;
            outer = std::jthread([&inner] { ++inner; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
    }
}

std::thread bad_thread_direct_return() {
    int local = 0;
    return std::thread([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
}

// --- Negative tests (0 FP): provably safe async futures and threads ---

void ok_temp_and_scoped_async(int param) {
    int local = 0;
    int* p_local = &local;

    // 1. Discarded / immediately-waited temporaries.
    (void)std::async(std::launch::async, [&local] { ++local; });
    std::async(std::launch::async, [&local] { ++local; }).get();
    std::async(std::launch::async, [&local] { ++local; }).wait();
    (void)std::async(std::launch::async, [&local] { ++local; }).wait_for(0);

    // 2. Local future declared AFTER borrowed locals (never escapes).
    auto f1 = std::async(std::launch::async, [&local, &param] { local += param; });
    int unrelated_after = 42;
    (void)unrelated_after;
    observe_const_future(f1);
    (void)f1.valid();

    auto f2 = std::async(std::launch::async, [p_local] { *p_local = 1; });
    f2.get();

    // 3. Moved to younger local future (still destroyed before local).
    auto f3 = std::async(std::launch::async, [&local] { ++local; });
    auto f4 = std::move(f3);
    (void)f4;

    // 4. Outer future explicitly waited before inner local dies (no throw in between).
    std::future<void> outer_f;
    {
        int inner = 0;
        outer_f = std::async(std::launch::async, [&inner] { ++inner; });
        outer_f.wait();
    }

    // 5. Outer future borrowing only outer local and parameter (which outlive outer_f).
    int outer_val = 0;
    std::future<void> outer_f2;
    {
        int inner = 0;
        outer_f2 = std::async(std::launch::async, [&outer_val, &param] { outer_val += param; });
        (void)inner;
    }

    // 6. Local vector of futures declared after data, capturing loop index by value.
    int data[4]{};
    std::vector<std::future<void>> futs;
    for (int i = 0; i < 4; ++i) {
        futs.push_back(std::async(std::launch::async, [&data, i] { data[i] = i; }));
    }
    for (auto& f : futs) {
        f.get();
    }
}

std::future<void> ok_waited_then_returned() {
    int local = 0;
    auto f = std::async(std::launch::async, [&local] { ++local; });
    f.wait();
    return f;
}

std::future<void> ok_non_borrowing_escaping_async(bool cond) {
    int local = 0;
    static int static_val = 0;
    ThreadLocalHandle handle{};
    if (cond) {
        return std::async(std::launch::async, [local] { (void)local; });
    }
    if (!cond) {
        return std::async(std::launch::async, [&r = g_val, &sr = static_val] { r += sr; });
    }
    if (g_val == 1) {
        return std::async(std::launch::async, take_val, local);
    }
    if (g_val == 2) {
        int* p = &local;
        p = &g_val;
        return std::async(std::launch::async, [p] { *p = 1; });
    }
    return std::async(std::launch::deferred, [handle] { (void)handle; });
}

std::jthread ok_jthread_by_value_return() {
    int local = 0;
    std::jthread scoped_ok([&local] { ++local; });
    return std::jthread([local] { (void)local; });
}

}  // namespace r66_async_future_escape_stack_borrow

// ---------------------------------------------------------------------------
// Regression tests (r67): shared_future completion across tracked copies
// ---------------------------------------------------------------------------
namespace r67_shared_future_copy_completion {

static std::shared_future<void> g_sf;
void opaque_mut(std::shared_future<void>&);
void may_throw();

struct Holder {
    std::shared_future<void> f;
};

// --- Negative tests (0 FP): provably completed shared_future copies ---

std::shared_future<void> ok_codex_repro_wait_then_return_copy() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    a.wait();
    return b;
}

std::shared_future<void> ok_copy_get_then_return_orig() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    b.get();
    return a;
}

std::shared_future<void> ok_wait_then_throw_caught() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    try {
        a.wait();
        may_throw();
    } catch (...) {
        return b;
    }
    return b;
}

std::shared_future<void> ok_transitive_copy_chain_and_holder() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    auto c = b;
    Holder h{b};
    c.wait();
    return h.f;
}

std::shared_future<void> ok_invoke_wait_and_get(bool cond) {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    if (cond) {
        std::invoke(&std::shared_future<void>::wait, a);
    } else {
        std::invoke(&std::shared_future<void>::get, b);
    }
    return b;
}

std::shared_future<void> ok_invoke_r_wait() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    std::invoke_r<void>(&std::shared_future<void>::wait, a);
    return b;
}

std::shared_future<void> ok_both_branches_wait_different_copies(bool cond) {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    if (cond) {
        a.wait();
    } else {
        b.wait();
    }
    return b;
}

void ok_assign_to_outer_after_copy_wait(std::shared_future<void>& out_sf) {
    std::shared_future<void> outer_local;
    {
        int x = 0;
        auto a = std::async(std::launch::async, [&] { ++x; }).share();
        auto b = a;
        a.wait();
        outer_local = b;
        out_sf = b;
        g_sf = b;
    }
    (void)outer_local;
}

std::shared_future<void> ok_unique_wait_then_share_or_return(bool cond) {
    int x = 0;
    auto f = std::async(std::launch::async, [&] { ++x; });
    if (cond) {
        f.wait();
    } else {
        std::invoke(&std::future<void>::wait, f);
    }
    auto a = f.share();
    return a;
}

std::shared_future<void> ok_pick_waited_returns_pick_only(bool cond) {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = std::async(std::launch::async, [&] { ++x; }).share();
    auto pick = cond ? a : b;
    pick.wait();
    return pick;
}

std::shared_future<void> ok_same_task_ternary_wait(bool cond) {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    (cond ? a : b).wait();
    return b;
}

std::shared_future<void> ok_swap_and_exchange_waited_holder() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    std::shared_future<void> c;
    std::swap(a, c);
    c.wait();
    return b;
}

std::shared_future<void> ok_exchange_waits_old() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    auto old = std::exchange(a, std::shared_future<void>{});
    old.wait();
    return b;
}

std::shared_future<void> ok_move_into_c_then_c_wait() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    auto c = std::move(a);
    c.wait();
    return b;
}

std::shared_future<void> ok_ref_wait_completes_copy() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share();
    auto b = a;
    auto& r = a;
    r.wait();
    return b;
}

void ok_loop_wait_each_iteration(std::shared_future<void>& out_sf) {
    for (int i = 0; i < 2; ++i) {
        int x = 0;
        auto a = std::async(std::launch::async, [&] { ++x; }).share();
        auto b = a;
        a.wait();
        out_sf = b;
    }
}

// --- Positive tests (0 FN): incomplete / uncertain waits MUST still warn ---

std::shared_future<void> bad_never_waited_copy() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto b = a;
    return b;
}

std::shared_future<void> bad_only_one_branch_waits(bool cond) {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto b = a;
    if (cond) {
        a.wait();
    }
    return b;
}

std::shared_future<void> bad_maybe_empty_wait_does_not_clear_copy(bool cond) {
    int x = 0;
    std::shared_future<void> a;
    auto b = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
    if (cond) {
        a = b;
    }
    a.wait();
    return b;
}

std::shared_future<void> bad_maybe_empty_invoke_wait(bool cond) {
    int x = 0;
    std::shared_future<void> a;
    auto b = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
    if (cond) {
        a = b;
    }
    std::invoke(&std::shared_future<void>::wait, a);
    return b;
}

std::shared_future<void> bad_pick_two_tasks_wait_returns_other(bool cond) {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto b = std::async(std::launch::async, [&] { ++x; }).share();
    auto pick = cond ? a : b;
    pick.wait();
    return a;
}

std::shared_future<void> bad_overwritten_receiver(std::shared_future<void> other_sf) {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto b = a;
    a = other_sf;
    a.wait();
    return b;
}

std::shared_future<void> bad_opaque_mut_receiver() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto b = a;
    opaque_mut(a);
    a.wait();
    return b;
}

std::shared_future<void> bad_wait_for_and_wait_until(bool cond) {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto b = a;
    if (cond) {
        (void)a.wait_for(0);
    } else {
        (void)a.wait_until(0);
    }
    return b;
}

void bad_outer_copy_throw_before_wait() {
    std::shared_future<void> outer_b;
    {
        int x = 0;
        auto a = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
        outer_b = a;
        may_throw();
        a.wait();
    }
}

std::shared_future<void> bad_catch_returns_before_wait() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto b = a;
    try {
        may_throw();
        a.wait();
    } catch (...) {
        return b;
    }
    return b;
}

std::shared_future<void> bad_moved_from_shared_future_ctor() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto b = std::move(a);
    a.wait();
    return b;
}

std::shared_future<void> bad_moved_from_shared_future_assign() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
    std::shared_future<void> b;
    b = std::move(a);
    a.wait();
    return b;
}

std::shared_future<void> bad_swap_empties_waited_slot() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto b = a;
    std::shared_future<void> empty;
    std::swap(a, empty);
    a.wait();
    return b;
}

std::shared_future<void> bad_exchange_empties_waited_slot() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto b = a;
    (void)std::exchange(a, std::shared_future<void>{});
    a.wait();
    return b;
}

std::shared_future<void> bad_cond_ref_mutation(bool cond, std::shared_future<void> other_sf) {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto b = a;
    auto& r = cond ? a : b;
    r = other_sf;
    a.wait();
    return b;
}

std::shared_future<void> bad_push_back_move_empties_waited_slot() {
    int x = 0;
    auto a = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
    auto b = a;
    std::vector<std::shared_future<void>> v;
    v.push_back(std::move(a));
    a.wait();
    return b;
}

std::shared_future<void> bad_loop_multi_instance_copy() {
    int x = 0;
    std::shared_future<void> a, b;
    for (int i = 0; i < 2; ++i) {
        a = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
        if (i == 0) {
            b = a;
        } else {
            a.wait();
        }
    }
    return b;
}

std::shared_future<void> bad_loop_stale_copy_waits_old_instance() {
    int x = 0;
    std::shared_future<void> a, b;
    for (int i = 0; i < 2; ++i) {
        if (i == 0) {
            a = std::async(std::launch::async, [&] { ++x; }).share();
            b = a;
            a.wait();
        } else {
            a = std::async(std::launch::async, [&] { ++x; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
            b.wait();
        }
    }
    return a;
}

}  // namespace r67_shared_future_copy_completion

// ---------------------------------------------------------------------------
// Regression tests (r68): Associate lifetime-end observations with the dying
// variable instead of poisoning live owners when unrelated scopes end.
// ---------------------------------------------------------------------------
namespace r68_lifetime_end_per_var {

void may_throw();
void take_ptr(int*);
void take_ref(std::reference_wrapper<int>);
void opaque_mut_ptr(int*&);

struct Guard {
    int v = 0;
    ~Guard() noexcept {}
};

struct ThrowingGuard {
    int v = 0;
    ~ThrowingGuard() noexcept(false) { may_throw(); }
};

struct MemberHost {
    std::future<void> member_f;
    std::jthread member_jt;
    std::thread member_t;

    void ok_member_future_unrelated_before_wait() {
        int local = 0;
        member_f = std::async(std::launch::async, [&local] { ++local; });
        {
            int unrelated = 0;
            (void)unrelated;
        }
        member_f.wait();
    }

    void ok_member_jthread_unrelated_before_join() {
        int local = 0;
        member_jt = std::jthread([&local] { ++local; });
        {
            Guard unrelated{1};
            (void)unrelated;
        }
        member_jt.join();
    }

    void ok_member_thread_unrelated_before_join() {
        int local = 0;
        member_t = std::thread([&local] { ++local; });
        {
            int unrelated = 0;
            (void)unrelated;
        }
        member_t.join();
    }

    void bad_member_future_inner_borrowed_before_wait() {
        {
            int inner = 0;
            member_f = std::async(std::launch::async, [&inner] { ++inner; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
        member_f.wait();
    }

    void bad_member_jthread_inner_borrowed_before_join() {
        {
            int inner = 0;
            member_jt = std::jthread([&inner] { ++inner; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
        member_jt.join();
    }

    void bad_member_thread_inner_borrowed_before_join() {
        {
            int inner = 0;
            member_t = std::thread([&inner] { ++inner; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
        member_t.join();
    }
};

// --- Negative tests (0 FP): unrelated variable dies before explicit join/wait ---

void ok_codex_repro_future_wait() {
    std::future<void> f;
    int local = 0;
    f = std::async(std::launch::async, [&local] { ++local; });
    {
        int unrelated = 0;
        (void)unrelated;
    }
    f.wait();
}

void ok_codex_repro_future_get_and_nonvoid() {
    std::future<void> f;
    int local = 0;
    f = std::async(std::launch::async, [&local] { ++local; });
    {
        int unrelated = 0;
        (void)unrelated;
    }
    f.get();

    std::future<void> f2;
    int local2 = 0;
    f2 = std::async(std::launch::async, [&local2] { ++local2; });
    {
        Guard unrelated{2};
        (void)unrelated;
    }
    f2.get();
}

void ok_jthread_and_thread_unrelated_before_join() {
    {
        std::jthread t;
        int local = 0;
        t = std::jthread([&local] { ++local; });
        {
            int unrelated = 0;
            (void)unrelated;
        }
        t.join();
    }
    {
        std::jthread t;
        int local = 0;
        t = std::jthread([&local] { ++local; });
        {
            Guard unrelated{3};
            (void)unrelated;
        }
        t.join();
    }
    {
        std::thread t;
        int local = 0;
        t = std::thread([&local] { ++local; });
        {
            int unrelated = 0;
            (void)unrelated;
        }
        t.join();
    }
}

void ok_nontrivial_unrelated_before_wait() {
    std::future<void> f;
    int local = 0;
    f = std::async(std::launch::async, [&local] { ++local; });
    {
        Guard unrelated{4};
        (void)unrelated;
    }
    f.wait();
}

void ok_in_scope_unrelated_dies_borrowing_surviving_local() {
    {
        std::future<void> f;
        int a = 0;
        {
            int b = 0;
            f = std::async(std::launch::async, [&a] { ++a; });
            (void)b;
        }
        f.wait();
    }
    {
        std::jthread t;
        int a = 0;
        {
            Guard b{5};
            t = std::jthread([&a] { ++a; });
            (void)b;
        }
        t.join();
    }
}

void ok_ptr_ref_rw_alias_unrelated_before_wait_and_join() {
    // Pointer alias with unrelated inner scope AFTER spawn.
    {
        std::future<void> f;
        int local = 0;
        int* p = &local;
        f = std::async(std::launch::async, [p] { ++*p; });
        {
            int unrelated = 0;
            (void)unrelated;
        }
        f.wait();
    }
    // Pointer, local ref, and reference_wrapper aliases with in-scope unrelated dying.
    {
        std::future<void> f;
        int local = 0;
        int* p = &local;
        int& r = local;
        auto rw = std::ref(local);
        {
            int unrelated = 0;
            f = std::async(std::launch::async, [p, &r, rw] {
                ++*p;
                ++r;
                ++rw.get();
            });
            (void)unrelated;
        }
        f.wait();
    }
    {
        std::future<void> f;
        int local = 0;
        int* p = &local;
        {
            int unrelated = 0;
            f = std::async(std::launch::async, take_ptr, p);
            (void)unrelated;
        }
        f.wait();
    }
    {
        std::future<void> f;
        int local = 0;
        auto rw = std::ref(local);
        {
            int unrelated = 0;
            f = std::async(std::launch::async, take_ref, rw);
            (void)unrelated;
        }
        f.wait();
    }
    {
        std::jthread t;
        int local = 0;
        int* p = &local;
        {
            int unrelated = 0;
            t = std::jthread([p] { ++*p; });
            (void)unrelated;
        }
        t.join();
    }
}

void ok_future_and_jthread_declared_after_local_with_unrelated_no_wait(int param) {
    {
        int local = 0;
        auto f = std::async(std::launch::async, [&local, &param] { local += param; });
        {
            int unrelated = 0;
            (void)unrelated;
        }
        (void)f;
    }
    {
        int local = 0;
        std::jthread t([&local, &param] { local += param; });
        {
            Guard unrelated{6};
            (void)unrelated;
        }
    }
    // Parameter outlives non-escaping future even when declared before other locals.
    {
        std::future<void> f;
        int unrelated = 0;
        f = std::async(std::launch::async, [&param] { (void)param; });
        (void)unrelated;
    }
}

void ok_shared_future_unrelated_before_wait() {
    {
        std::shared_future<void> sf;
        int local = 0;
        sf = std::async(std::launch::async, [&local] { ++local; }).share();
        {
            int unrelated = 0;
            (void)unrelated;
        }
        sf.wait();
    }
    {
        std::shared_future<void> sf1;
        int local = 0;
        {
            auto sf2 = std::async(std::launch::async, [&local] { ++local; }).share();
            sf1 = sf2;
        }
        sf1.wait();
    }
}

void ok_loop_unrelated_before_wait() {
    std::future<void> f;
    int local = 0;
    for (int i = 0; i < 2; ++i) {
        f = std::async(std::launch::async, [&local] { ++local; });
        {
            int unrelated = i;
            (void)unrelated;
        }
        f.wait();
    }
}

// --- Positive tests (0 FN): borrowed local dies while task is still live ---

void bad_inner_borrowed_local_dies_before_wait_or_join() {
    {
        std::future<void> f;
        {
            int local = 0;
            f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
        f.wait();
    }
    {
        std::future<void> f;
        {
            Guard local{1};
            f = std::async(std::launch::async, [&local] { ++local.v; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
        f.wait();
    }
    {
        std::shared_future<void> sf;
        {
            int local = 0;
            sf = std::async(std::launch::async, [&local] { ++local; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
        sf.wait();
    }
    {
        std::jthread t;
        {
            int local = 0;
            t = std::jthread([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
        t.join();
    }
    {
        std::thread t;
        {
            int local = 0;
            t = std::thread([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
        t.join();
    }
}

void bad_no_wait_or_join_with_unrelated_scope() {
    {
        std::future<void> f;
        int local = 0;
        f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        {
            int unrelated = 0;
            (void)unrelated;
        }
    }
    {
        std::jthread t;
        int local = 0;
        t = std::jthread([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        {
            int unrelated = 0;
            (void)unrelated;
        }
    }
    {
        std::shared_future<void> sf;
        int local = 0;
        sf = std::async(std::launch::async, [&local] { ++local; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
        {
            int unrelated = 0;
            (void)unrelated;
        }
    }
}

void bad_throw_before_wait_or_join() {
    {
        std::future<void> f;
        int local = 0;
        f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        may_throw();
        f.wait();
    }
    {
        std::jthread t;
        int local = 0;
        t = std::jthread([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        may_throw();
        t.join();
    }
    {
        std::future<void> f;
        int local = 0;
        f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        {
            ThrowingGuard tg{1};
            (void)tg;
        }
        f.wait();
    }
    {
        std::jthread t;
        int local = 0;
        t = std::jthread([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        {
            ThrowingGuard tg{2};
            (void)tg;
        }
        t.join();
    }
}

void bad_early_return_before_wait(bool cond) {
    std::future<void> f;
    int local = 0;
    f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    if (cond) return;
    f.wait();
}

void bad_early_return_before_join(bool cond) {
    std::jthread t;
    int local = 0;
    t = std::jthread([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    if (cond) return;
    t.join();
}

void bad_in_scope_borrowed_var_dies(bool cond) {
    {
        std::future<void> f;
        int a = 0;
        {
            int b = 0;
            f = std::async(std::launch::async, [&a, &b] { a += b; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
        f.wait();
    }
    // Pointer alias without wait -> warns.
    {
        std::future<void> f;
        int local = 0;
        int* p = &local;
        f = std::async(std::launch::async, [p] { ++*p; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        {
            int unrelated = 0;
            (void)unrelated;
        }
    }
    // Pointer alias to dying inner var -> warns.
    {
        std::future<void> f;
        {
            int inner = 0;
            int* p = &inner;
            f = std::async(std::launch::async, [p] { ++*p; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
        f.wait();
    }
    // Ambiguous pointer (may point to dying inner var) -> warns.
    {
        std::future<void> f;
        int outer = 0;
        {
            int inner = 0;
            int* p = cond ? &outer : &inner;
            f = std::async(std::launch::async, [p] { ++*p; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
        f.wait();
    }
    // Opaquely mutated pointer (may point to dying inner var) -> warns.
    {
        std::future<void> f;
        int outer = 0;
        {
            int inner = 0;
            int* p = &outer;
            opaque_mut_ptr(p);
            f = std::async(std::launch::async, [p] { ++*p; }); // expected-warning {{stack address or local reference passed across thread boundary}}
            (void)inner;
        }
        f.wait();
    }
}

std::future<void> bad_escaping_future_borrows_param(int param) {
    return std::async(std::launch::async, [&param] { (void)param; }); // expected-warning {{stack address or local reference passed across thread boundary}}
}

}  // namespace r68_lifetime_end_per_var

// ---------------------------------------------------------------------------
// Regression tests (r69): exempt unexecuted deferred std::async tasks from
// owner-lifetime checks while retaining checks when escaping or waited/gotten
// after a borrowed local's lifetime has ended.
// ---------------------------------------------------------------------------
namespace r69_deferred_async_unexecuted_lifetime {

static std::future<void> g_fut;
void may_throw();
void take_ref(int& r) { ++r; }
void inspect_const_future(const std::future<void>& f);

struct MemberFutureHolder {
    std::future<void> f;

    void ok_member_deferred_waited_while_alive() {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; });
        f.wait();
    }

    void bad_member_deferred_escapes_at_exit() {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    }

    void bad_member_deferred_waited_after_local_dies() {
        {
            int local = 0;
            f = std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
        f.wait();
    }
};

// --- Negative tests (0 FP): unexecuted deferred tasks & safe waits ---

void ok_codex_repro_unwaited_deferred() {
    std::future<void> f;
    {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; });
    }
}

void ok_reversed_decl_order_unwaited_deferred() {
    std::future<void> f;
    int local = 0;
    f = std::async(std::launch::deferred, [&local] { ++local; });
}

void ok_constexpr_deferred_policy_unwaited() {
    constexpr std::launch pol = std::launch::deferred;
    std::future<void> f;
    {
        int local = 0;
        f = std::async(pol, [&local] { ++local; });
    }
}

void ok_throw_before_wait_deferred() {
    std::future<void> f;
    int local = 0;
    f = std::async(std::launch::deferred, [&local] { ++local; });
    may_throw();
    f.wait();
}

void ok_early_return_before_wait_deferred(bool cond) {
    std::future<void> f;
    int local = 0;
    f = std::async(std::launch::deferred, [&local] { ++local; });
    if (cond) return;
    f.wait();
}

void ok_shared_future_copy_unwaited_deferred() {
    std::shared_future<void> sf, sf2;
    {
        int local = 0;
        sf = std::async(std::launch::deferred, [&local] { ++local; }).share();
        sf2 = sf;
    }
}

void ok_wait_for_and_wait_until_after_local_dies_deferred() {
    std::future<void> f;
    {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; });
    }
    (void)f.wait_for(0);
    (void)f.wait_until(0);
    (void)f.valid();
}

void ok_stack_prov_ptr_and_ref_unwaited_deferred() {
    std::future<void> f1, f2;
    {
        int local = 0;
        int* p = &local;
        f1 = std::async(std::launch::deferred, [p] { ++*p; });
        f2 = std::async(std::launch::deferred, take_ref, std::ref(local));
    }
}

void ok_waited_while_local_alive_deferred() {
    {
        int local = 0;
        auto f = std::async(std::launch::deferred, [&local] { ++local; });
        f.wait();
    }
}

void ok_outer_local_survives_inner_dies_before_wait_deferred() {
    int outer = 0;
    std::future<void> f;
    {
        int inner = 0;
        f = std::async(std::launch::deferred, [&outer] { ++outer; });
        (void)inner;
    }
    f.wait();
}

void ok_outer_ptr_survives_inner_dies_before_wait_deferred() {
    int outer = 0;
    int* p = &outer;
    std::future<void> f;
    {
        int inner = 0;
        f = std::async(std::launch::deferred, [p] { ++*p; });
        (void)inner;
    }
    f.wait();
}

void ok_overwrite_dead_deferred_then_wait_fresh() {
    std::future<void> f;
    {
        int local1 = 0;
        f = std::async(std::launch::deferred, [&local1] { ++local1; });
    }
    int local2 = 0;
    f = std::async(std::launch::deferred, [&local2] { ++local2; });
    f.wait();
}

void ok_loop_local_future_deferred_sometimes_waited(bool cond) {
    for (int i = 0; i < 2; ++i) {
        std::future<void> f;
        int local = i;
        f = std::async(std::launch::deferred, [&local] { ++local; });
        if (cond) f.wait();
    }
}

void ok_shared_future_waited_before_death_then_copy_waited_after() {
    std::shared_future<void> sf, sf2;
    {
        int local = 0;
        sf = std::async(std::launch::deferred, [&local] { ++local; }).share();
        sf2 = sf;
        sf.wait();
    }
    sf2.wait();
}

void ok_try_catch_unwaited_deferred() {
    std::future<void> f;
    try {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; });
        may_throw();
    } catch (...) {
    }
}

void ok_try_catch_outer_local_waited_in_catch_deferred() {
    int outer = 0;
    std::future<void> f;
    try {
        int inner = 0;
        f = std::async(std::launch::deferred, [&outer] { ++outer; });
        (void)inner;
        may_throw();
    } catch (...) {
        f.wait();
    }
}

void ok_vector_and_pair_unwaited_deferred() {
    std::vector<std::future<void>> v;
    std::pair<std::future<void>, int> p;
    {
        int local = 0;
        v.push_back(std::async(std::launch::deferred, [&local] { ++local; }));
        p.first = std::async(std::launch::deferred, [&local] { ++local; });
    }
}

void ok_const_ref_inspect_before_local_dies_deferred() {
    int local = 0;
    auto f = std::async(std::launch::deferred, [&local] { ++local; });
    inspect_const_future(f);
}

// --- Positive tests (0 FN): deferred tasks waited after expiry, escaping, or non-deferred ---

void bad_deferred_wait_after_local_dies() {
    std::future<void> f;
    {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    f.wait();
}

void bad_deferred_get_after_local_dies() {
    std::future<void> f;
    {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    f.get();
}

void bad_deferred_invoke_wait_get_cref_after_local_dies() {
    std::future<void> f1, f2, f3;
    {
        int local = 0;
        f1 = std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        f2 = std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        f3 = std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    std::invoke(&std::future<void>::wait, f1);
    std::invoke(&std::future<void>::get, f2);
    std::invoke(&std::future<void>::wait, std::cref(f3));
}

void bad_deferred_pmf_wait_after_local_dies() {
    std::future<void> f;
    {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    constexpr auto pmf = &std::future<void>::wait;
    (f.*pmf)();
}

void bad_deferred_shared_future_copy_wait_after_local_dies() {
    std::shared_future<void> sf, sf2;
    {
        int local = 0;
        sf = std::async(std::launch::deferred, [&local] { ++local; }).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
        sf2 = sf;
    }
    sf2.wait();
}

std::future<void> bad_deferred_direct_return() {
    int local = 0;
    return std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
}

std::future<void> bad_deferred_local_return() {
    int local = 0;
    auto f = std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    return f;
}

void bad_deferred_global_and_out_param(std::future<void>& out_fut) {
    int local = 0;
    g_fut = std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    out_fut = std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
}

void bad_deferred_stack_prov_ptr_waited_after_local_dies() {
    std::future<void> f;
    {
        int local = 0;
        int* p = &local;
        f = std::async(std::launch::deferred, [p] { ++*p; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    f.wait();
}

void bad_deferred_loop_reiteration_wait_after_prev_local_dies() {
    std::future<void> f;
    for (int i = 0; i < 2; ++i) {
        int local = i;
        if (i == 0) {
            f = std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
        if (i == 1) {
            f.wait();
        }
    }
}

void bad_deferred_try_catch_wait_in_catch_after_unwind() {
    std::future<void> f;
    try {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        may_throw();
    } catch (...) {
        f.wait();
    }
}

void bad_deferred_const_ref_inspect_after_local_dies() {
    std::future<void> f;
    {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    inspect_const_future(f);
}

void bad_deferred_vector_and_pair_waited_after_local_dies() {
    std::vector<std::future<void>> v;
    std::pair<std::future<void>, int> p;
    {
        int local = 0;
        v.push_back(std::async(std::launch::deferred, [&local] { ++local; })); // expected-warning {{stack address or local reference passed across thread boundary}}
        p.first = std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    v[0].wait();
    p.first.wait();
}

void bad_deferred_wait_for_then_wait_after_local_dies() {
    std::future<void> f;
    {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    (void)f.wait_for(0);
    f.wait();
}

void bad_deferred_swap_then_wait_after_local_dies() {
    std::future<void> f1, f2;
    {
        int local = 0;
        f1 = std::async(std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    std::swap(f1, f2);
    f2.wait();
}

void bad_non_deferred_policies_still_warn_unwaited() {
    {
        std::future<void> f;
        {
            int local = 0;
            f = std::async(std::launch::async, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
    }
    {
        std::future<void> f;
        {
            int local = 0;
            f = std::async([&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
    }
    {
        std::future<void> f;
        {
            int local = 0;
            f = std::async(std::launch::async | std::launch::deferred, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
    }
    {
        std::launch runtime_pol = std::launch::deferred;
        std::future<void> f;
        {
            int local = 0;
            f = std::async(runtime_pol, [&local] { ++local; }); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
    }
}

}  // namespace r69_deferred_async_unexecuted_lifetime

// ---------------------------------------------------------------------------
// Regression tests (r70): preserve destruction-time lifetime checks for
// deferred std::async tasks whose stored callable or arguments have
// non-trivial destructors, while keeping 0 FP for trivially destructible
// captures/arguments and properly scoped/released futures.
// ---------------------------------------------------------------------------
namespace r70_deferred_async_nontrivial_dtor {

static int g_global = 0;
void may_throw();
void consume_cleanup(struct Cleanup);

struct Cleanup {
    int* p;
    ~Cleanup() {
        if (p) ++*p;
    }
};

struct TrivialView {
    int* p;
};

struct TrivialRefToCleanup {
    Cleanup& ref;
};

struct NonTrivialOwned {
    int v = 0;
    ~NonTrivialOwned() {}
};

struct FunctorWithDtor {
    int& r;
    ~FunctorWithDtor() { ++r; }
    void operator()() {}
};

struct FunctorCtorWithDtor {
    int& r;
    explicit FunctorCtorWithDtor(int& x) : r(x) {}
    ~FunctorCtorWithDtor() { ++r; }
    void operator()() {}
};

template <typename F>
struct ScopeGuard {
    F fn;
    ~ScopeGuard() { fn(); }
};

struct MemberDeferredHolder {
    std::future<void> f;

    void ok_member_waited_trivial() {
        int local = 0;
        f = std::async(std::launch::deferred, [&local] { ++local; });
        f.wait();
    }

    void ok_member_get_nontrivial() {
        int local = 0;
        Cleanup c{&local};
        f = std::async(std::launch::deferred, [c] {});
        f.get();
    }

    void bad_member_waited_nontrivial_still_owned_at_exit() {
        int local = 0;
        Cleanup c{&local};
        f = std::async(std::launch::deferred, [c] {}); // expected-warning {{stack address or local reference passed across thread boundary}}
        f.wait();
    }
};

template <typename T>
void deferred_template_helper() {
    std::future<void> f;
    {
        int local = 0;
        T obj{&local};
        f = std::async(std::launch::deferred, [obj] {}); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
}

void instantiate_deferred_template() {
    deferred_template_helper<TrivialView>();
    deferred_template_helper<Cleanup>();
}

// --- Negative tests (0 FP) ---

void ok_trivial_captures_unexecuted() {
    std::future<void> f1, f2, f3, f4;
    {
        int local = 0;
        int* p = &local;
        TrivialView v{&local};
        Cleanup c{&local};
        TrivialRefToCleanup tr{c};
        f1 = std::async(std::launch::deferred, [&local] { ++local; });
        f2 = std::async(std::launch::deferred, [p] { ++*p; });
        f3 = std::async(std::launch::deferred, [v] { ++*v.p; });
        f4 = std::async(std::launch::deferred, [tr] { (void)tr.ref; });
    }
}

void ok_mixed_nontrivial_nonborrowing_and_trivial_ref_unexecuted() {
    std::future<void> f1, f2;
    {
        int local = 0;
        NonTrivialOwned owned{1};
        f1 = std::async(std::launch::deferred, [owned, &local] {
            (void)owned;
            ++local;
        });
        f2 = std::async(std::launch::deferred, [](NonTrivialOwned, int&) {}, owned,
                        std::ref(local));
    }
}

void ok_future_dies_before_local_and_temporary_future() {
    {
        int local = 0;
        Cleanup c{&local};
        auto f = std::async(std::launch::deferred, [c] {});
        (void)f;
    }
    {
        int local = 0;
        Cleanup c{&local};
        auto f = std::async(std::launch::deferred, [c] {});
        may_throw();
        f.get();
    }
    {
        int local = 0;
        Cleanup c{&local};
        (void)std::async(std::launch::deferred, [c] {});
    }
}

void ok_cleanup_borrows_global_or_overwritten_to_global() {
    std::future<void> f1, f2, f3;
    {
        int local = 0;
        Cleanup c1{&g_global};
        Cleanup c2{&local};
        c2.p = &g_global;
        f1 = std::async(std::launch::deferred, [c1] {});
        f2 = std::async(std::launch::deferred, [c2] {});
        f3 = std::async(std::launch::deferred, std::bind(consume_cleanup, c2));
    }
}

void ok_unique_future_get_or_reset_before_local_dies() {
    {
        std::future<void> f;
        {
            int local = 0;
            Cleanup c{&local};
            f = std::async(std::launch::deferred, [c] {});
            f.get();
        }
    }
    {
        std::future<void> f;
        {
            int local = 0;
            Cleanup c{&local};
            f = std::async(std::launch::deferred, [c] {});
            std::invoke(&std::future<void>::get, f);
        }
    }
    {
        std::future<void> f;
        {
            int local = 0;
            Cleanup c{&local};
            f = std::async(std::launch::deferred, [c] {});
            f = {};
        }
    }
    {
        std::optional<std::future<void>> opt;
        {
            int local = 0;
            Cleanup c{&local};
            opt.emplace(std::async(std::launch::deferred, [c] {}));
            opt.reset();
        }
    }
    {
        std::vector<std::future<void>> vec;
        {
            int local = 0;
            Cleanup c{&local};
            vec.push_back(std::async(std::launch::deferred, [c] {}));
            vec.clear();
        }
    }
    {
        std::shared_future<void> sf1, sf2;
        {
            int local = 0;
            Cleanup c{&local};
            sf1 = std::async(std::launch::deferred, [c] {}).share();
            sf2 = sf1;
            sf1 = {};
            sf2 = {};
        }
    }
}

void ok_cref_to_cleanup_and_trivial_bind_unexecuted() {
    std::future<void> f1, f2;
    {
        int local = 0;
        Cleanup c{&local};
        f1 = std::async(std::launch::deferred, [](const Cleanup&) {}, std::cref(c));
        f2 = std::async(std::launch::deferred, std::bind([](int&) {}, std::ref(local)));
    }
}

std::future<void> ok_wait_then_return_trivial_deferred() {
    int local = 0;
    auto f = std::async(std::launch::deferred, [&local] { ++local; });
    f.wait();
    return f;
}

void ok_loop_future_declared_after_local() {
    for (int i = 0; i < 2; ++i) {
        int local = i;
        Cleanup c{&local};
        auto f = std::async(std::launch::deferred, [c] {});
        (void)f;
    }
}

// --- Positive tests (0 FN) ---

void bad_codex_repro_deferred_cleanup_capture() {
    std::future<void> f;
    {
        int local = 0;
        Cleanup c{&local};
        f = std::async(std::launch::deferred, [c] {}); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
}

void bad_init_capture_and_move_capture() {
    std::future<void> f1, f2;
    {
        int local = 0;
        Cleanup c{&local};
        f1 = std::async(std::launch::deferred, [c = Cleanup{&local}] {}); // expected-warning {{stack address or local reference passed across thread boundary}}
        f2 = std::async(std::launch::deferred, [c = std::move(c)] {}); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
}

void bad_bound_nontrivial_arguments() {
    std::future<void> f1, f2, f3;
    {
        int local = 0;
        Cleanup c{&local};
        f1 = std::async(std::launch::deferred, [](Cleanup) {}, c); // expected-warning {{stack address or local reference passed across thread boundary}}
        f2 = std::async(std::launch::deferred, [](Cleanup) {}, Cleanup{&local}); // expected-warning {{stack address or local reference passed across thread boundary}}
        f3 = std::async(std::launch::deferred, [](Cleanup) {}, std::move(c)); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
}

void bad_functors_with_nontrivial_dtor() {
    std::future<void> f1, f2, f3;
    {
        int local = 0;
        FunctorWithDtor fn1{local};
        FunctorCtorWithDtor fn2(local);
        f1 = std::async(std::launch::deferred, fn1); // expected-warning {{stack address or local reference passed across thread boundary}}
        f2 = std::async(std::launch::deferred, fn2); // expected-warning {{stack address or local reference passed across thread boundary}}
        f3 = std::async(std::launch::deferred, FunctorWithDtor{local}); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
}

void bad_bind_and_std_function_nontrivial() {
    std::future<void> f1, f2, f3, f4;
    {
        int local = 0;
        Cleanup c{&local};
        auto b = std::bind([](Cleanup) {}, c);
        std::function<void()> fn_var = [c] {};
        f1 = std::async(std::launch::deferred, std::bind([](Cleanup) {}, c)); // expected-warning {{stack address or local reference passed across thread boundary}}
        f2 = std::async(std::launch::deferred, b); // expected-warning {{stack address or local reference passed across thread boundary}}
        f3 = std::async(std::launch::deferred, std::function<void()>([c] {})); // expected-warning {{stack address or local reference passed across thread boundary}}
        f4 = std::async(std::launch::deferred, fn_var); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
}

void bad_reversed_decl_order_and_unwind() {
    {
        std::future<void> f;
        int local = 0;
        Cleanup c{&local};
        f = std::async(std::launch::deferred, [c] {}); // expected-warning {{stack address or local reference passed across thread boundary}}
    }
    {
        std::future<void> f;
        {
            int local = 0;
            Cleanup c{&local};
            f = std::async(std::launch::deferred, [c] {}); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
        may_throw();
    }
    {
        std::future<void> f;
        int local = 0;
        Cleanup c{&local};
        f = std::async(std::launch::deferred, [c] {}); // expected-warning {{stack address or local reference passed across thread boundary}}
        may_throw();
        f.get();
    }
}

void bad_wait_does_not_destroy_shared_state() {
    {
        std::future<void> f;
        {
            int local = 0;
            Cleanup c{&local};
            f = std::async(std::launch::deferred, [c] {}); // expected-warning {{stack address or local reference passed across thread boundary}}
            f.wait();
        }
    }
    {
        std::future<void> f;
        {
            int local = 0;
            Cleanup c{&local};
            f = std::async(std::launch::deferred, [c] {}); // expected-warning {{stack address or local reference passed across thread boundary}}
            std::invoke(&std::future<void>::wait, f);
        }
    }
    {
        std::shared_future<void> sf1, sf2;
        {
            int local = 0;
            Cleanup c{&local};
            sf1 = std::async(std::launch::deferred, [c] {}).share(); // expected-warning {{stack address or local reference passed across thread boundary}}
            sf2 = sf1;
            sf1.get();
        }
    }
}

std::future<void> bad_wait_then_return_nontrivial_deferred() {
    int local = 0;
    Cleanup c{&local};
    auto f = std::async(std::launch::deferred, [c] {}); // expected-warning {{stack address or local reference passed across thread boundary}}
    f.wait();
    return f;
}

void bad_reset_after_local_dies_and_loop_reiteration() {
    {
        std::future<void> f;
        {
            int local = 0;
            Cleanup c{&local};
            f = std::async(std::launch::deferred, [c] {}); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
        f = {};
    }
    {
        std::future<void> f;
        for (int i = 0; i < 2; ++i) {
            int local = i;
            Cleanup c{&local};
            f = std::async(std::launch::deferred, [c] {}); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
    }
}

void bad_scope_guard_unique_ptr_deleter_and_nested_lambda() {
    {
        std::future<void> f;
        {
            int local = 0;
            auto g = ScopeGuard{[&local] { ++local; }};
            f = std::async(std::launch::deferred, [](auto) {}, g); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
    }
    {
        std::future<void> f;
        {
            int local = 0;
            auto del = [&local](int* p) {
                ++local;
                delete p;
            };
            std::unique_ptr<int, decltype(del)> up(new int(1), del);
            f = std::async(std::launch::deferred, [up = std::move(up)] {}); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
    }
    {
        std::future<void> f;
        {
            int local = 0;
            Cleanup c{&local};
            auto inner = [c] {};
            f = std::async(std::launch::deferred, inner); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
    }
    {
        std::future<void> f;
        {
            int local = 0;
            Cleanup c{&local};
            f = std::async(std::launch::deferred, [inner = [c] {}] {}); // expected-warning {{stack address or local reference passed across thread boundary}}
        }
    }
}

}  // namespace r70_deferred_async_nontrivial_dtor

// ---------------------------------------------------------------------------
// Round 71: recursive signal-handler scans account for changed callback state
// ---------------------------------------------------------------------------
namespace r71_signal_recursive_callback_cycle {

int safe(const char*) { return 0; }
int safe_alt(const char*) { return 1; }

void run_change(int (*cb)(const char*), bool again) {
    if (again)
        run_change(&puts, false);
    else
        cb("x");
}

void run_same(int (*cb)(const char*), bool again) {
    if (again)
        run_same(&safe, false);
    else
        cb("x");
}

void run_repeat_unsafe(int (*cb)(const char*), int left) {
    if (left > 0)
        run_repeat_unsafe(&puts, left - 1);
    else
        cb("x");
}

void run_swap(int (*first)(const char*), int (*second)(const char*), bool again) {
    if (again)
        run_swap(second, first, false);
    else
        first("x");
}

void run_lambda(int (*cb)(const char*), bool again) {
    auto call_cb = [cb]() { cb("x"); };
    if (again)
        run_lambda(&puts, false);
    else
        call_cb();
}

void run_set_same(int (*cb)(const char*), bool cond, bool again) {
    if (again)
        run_set_same(cond ? &safe_alt : &safe, cond, false);
    else
        cb("x");
}

void mutual_a(int (*cb)(const char*), bool again);
void mutual_b(int (*cb)(const char*), bool again) {
    if (again)
        mutual_a(&puts, false);
    else
        cb("x");
}
void mutual_a(int (*cb)(const char*), bool again) {
    if (again)
        mutual_b(cb, true);
    else
        cb("x");
}

void mutual_a_ok(int (*cb)(const char*), bool again);
void mutual_b_ok(int (*cb)(const char*), bool again) {
    if (again)
        mutual_a_ok(&safe, false);
    else
        cb("x");
}
void mutual_a_ok(int (*cb)(const char*), bool again) {
    if (again)
        mutual_b_ok(cb, true);
    else
        cb("x");
}

struct RecCtor {
    RecCtor(int (*cb)(const char*), bool again) {
        if (again) {
            RecCtor next(&puts, false);
            (void)next;
        } else {
            cb("x");
        }
    }
};

struct RecCtorOk {
    RecCtorOk(int (*cb)(const char*), bool again) {
        if (again) {
            RecCtorOk next(&safe, false);
            (void)next;
        } else {
            cb("x");
        }
    }
};

SAFECPP_SIGNAL_HANDLER void sig_recursive_callback_bad(int (*param_cb)(const char*), int) {
    run_change(&safe, true);            // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    run_repeat_unsafe(&safe, 2);        // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    mutual_a(&safe, true);              // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    run_swap(&safe, &puts, true);       // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    run_lambda(&safe, true);            // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    run_change(param_cb, true);         // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    RecCtor rec(&safe, true);           // expected-warning {{call to non-async-signal-safe operation inside signal handler}}
    (void)rec;
}

SAFECPP_SIGNAL_HANDLER void sig_recursive_callback_ok(int sig) {
    const bool cond = sig != 0;
    run_same(&safe, true);
    mutual_a_ok(&safe, true);
    run_swap(&safe, &safe_alt, true);
    run_set_same(cond ? &safe : &safe_alt, cond, true);
    RecCtorOk rec(&safe, true);
    (void)rec;
}

}  // namespace r71_signal_recursive_callback_cycle

// ---------------------------------------------------------------------------
// Round 72: invalidate custom guard cleanup on exchange, swap, and field escape
// ---------------------------------------------------------------------------
namespace r72_custom_unlocker_field_exchange_and_escape {

struct Cleanup {
    std::mutex* p;
    int tag = 0;
    ~Cleanup() {
        if (p) p->unlock();
    }
};

struct Multi {
    std::mutex* p;
    std::unique_lock<std::mutex> lk;
    ~Multi() {
        if (p) p->unlock();
    }
};

struct ResetRefCtor {
    explicit ResetRefCtor(std::mutex*& r) { r = nullptr; }
};

struct ResetPtrCtor {
    explicit ResetPtrCtor(std::mutex** pp) { *pp = nullptr; }
};

void reset_ptr_ref(std::mutex*& r) { r = nullptr; }
void reset_ptr_rval(std::mutex*&& r) { r = nullptr; }
void reset_ptr_addr(std::mutex** pp) { *pp = nullptr; }
void iter_swap_like(std::mutex** a, std::mutex** b) {
    std::mutex* tmp = *a;
    *a = *b;
    *b = tmp;
}
void read_val(std::mutex* p) { (void)p; }
void read_const_ptr(const std::mutex* p) { (void)p; }
void read_const_ref(std::mutex* const& p) { (void)p; }
void read_const_const_ref(const std::mutex* const& p) { (void)p; }
void read_const_pp(std::mutex* const* pp) { (void)pp; }
void read_const_const_pp(const std::mutex* const* pp) { (void)pp; }
void read_const_void(const void* p) { (void)p; }
void read_void(void* p) { (void)p; }

void bad_exchange_null(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    (void)std::exchange(g.p, nullptr);
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_exchange_replace(std::mutex& m, std::mutex& m2) {
    m.lock();
    Cleanup g{&m};
    (void)std::exchange(g.p, &m2);
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_exchange_parens(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    (void)std::exchange((g.p), nullptr);
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_exchange_ref_alias(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    auto& r = g;
    (void)std::exchange(r.p, nullptr);
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_swap_lhs(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    std::mutex* q = nullptr;
    std::swap(g.p, q);
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_swap_rhs(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    std::mutex* q = nullptr;
    std::swap(q, g.p);
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_call_ref(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    reset_ptr_ref(g.p);
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_call_rval(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    reset_ptr_rval(static_cast<std::mutex*&&>(g.p));
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_call_std_move(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    reset_ptr_rval(std::move(g.p));
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_call_addr(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    reset_ptr_addr(&g.p);
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_call_void(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    read_void(&g.p);
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_call_iter_swap(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    std::mutex* q = nullptr;
    iter_swap_like(&g.p, &q);
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_ctor_ref(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    ResetRefCtor r(g.p);
    (void)r;
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_ctor_addr(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    ResetPtrCtor r(&g.p);
    (void)r;
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_addr_escape(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    std::mutex** pp = &g.p;
    *pp = nullptr;
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_std_ref_escape(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    auto r = std::ref(g.p);
    r.get() = nullptr;
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_std_addressof_escape(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    auto* pp = std::addressof(g.p);
    *pp = nullptr;
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_exchange_nested_preserves_ul(std::mutex& m, std::mutex& n) {
    m.lock();
    Multi g{&m, {}};
    n.lock();
    g.lk = std::unique_lock<std::mutex>(n, std::adopt_lock);
    (void)std::exchange(g.p, nullptr);
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void good_exchange_old_unlock(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    std::mutex* old = std::exchange(g.p, nullptr);
    old->unlock();
}

void good_swap_lhs_unlock(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    std::mutex* q = nullptr;
    std::swap(g.p, q);
    q->unlock();
}

void good_swap_rhs_unlock(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    std::mutex* q = nullptr;
    std::swap(q, g.p);
    q->unlock();
}

void good_exchange_swap_non_mutex_field(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    int other = 2;
    (void)std::exchange(g.tag, 1);
    std::swap(g.tag, other);
}

void good_exchange_nested_explicit_unlock(std::mutex& m, std::mutex& n) {
    m.lock();
    Multi g{&m, {}};
    n.lock();
    g.lk = std::unique_lock<std::mutex>(n, std::adopt_lock);
    (void)std::exchange(g.p, nullptr);
    m.unlock();
}

void good_const_inspections(std::mutex& m) {
    m.lock();
    Cleanup g{&m};
    read_val(g.p);
    read_const_ptr(g.p);
    read_const_ref(g.p);
    read_const_const_ref(g.p);
    read_const_pp(&g.p);
    read_const_const_pp(&g.p);
    read_const_void(&g.p);
    read_const_pp(std::addressof(g.p));
    std::mutex* const* pp1 = &g.p;
    const auto* pp2 = std::addressof(g.p);
    auto cr = std::cref(g.p);
    (void)pp1;
    (void)pp2;
    (void)cr;
}

void good_plain_ptr_exchange(std::mutex& m) {
    m.lock();
    std::mutex* p = &m;
    std::exchange(p, nullptr)->unlock();
}

}  // namespace r72_custom_unlocker_field_exchange_and_escape

// ---------------------------------------------------------------------------
// Round 73: inspect nested early exits before granting destructor/lambda cleanup
// ---------------------------------------------------------------------------
namespace r73_unlocker_nested_early_exit {

template <typename F>
struct ScopeGuard {
    F fn;
    ~ScopeGuard() noexcept(false) { fn(); }
};
template <typename F>
ScopeGuard(F) -> ScopeGuard<F>;

struct RefNestedIfReturn {
    std::mutex& m;
    bool skip;
    ~RefNestedIfReturn() {
        {
            if (skip) return;
        }
        m.unlock();
    }
};

struct PtrNestedIfReturn {
    std::mutex* p;
    bool skip;
    ~PtrNestedIfReturn() {
        {
            if (skip) return;
        }
        if (p) p->unlock();
    }
};

struct RefRangeForReturn {
    std::mutex& m;
    ~RefRangeForReturn() {
        int arr[1] = {0};
        for (int x : arr) {
            (void)x;
            return;
        }
        m.unlock();
    }
};

struct RefNestedGoto {
    std::mutex& m;
    bool skip;
    ~RefNestedGoto() {
        {
            if (skip) goto done;
        }
        m.unlock();
    done:;
    }
};

struct RefAttributedIf {
    std::mutex& m;
    bool skip;
    ~RefAttributedIf() {
        [[likely]] if (skip) return;
        m.unlock();
    }
};

struct RefLabeledIf {
    std::mutex& m;
    bool skip;
    ~RefLabeledIf() {
    lbl:
        if (skip) return;
        (void)&&lbl;
        m.unlock();
    }
};

struct RefNestedTryCatch {
    std::mutex& m;
    ~RefNestedTryCatch() {
        {
            try {
            } catch (...) {
            }
        }
        m.unlock();
    }
};

struct PtrInitStmtExprReturn {
    std::mutex* p;
    bool skip;
    ~PtrInitStmtExprReturn() {
        if (const bool early = ({
                if (skip) return;
                true;
            });
            p) {
            (void)early;
            p->unlock();
        }
    }
};

struct RefBenignLocalLambda {
    std::mutex& m;
    ~RefBenignLocalLambda() {
        auto f = []() noexcept { return; };
        f();
        m.unlock();
    }
};

struct RefBenignNestedBlock {
    std::mutex& m;
    ~RefBenignNestedBlock() {
        {
            int x = 1;
            (void)x;
        }
        m.unlock();
    }
};

struct PtrStandardIf {
    std::mutex* p;
    ~PtrStandardIf() {
        if (p) {
            p->unlock();
        }
    }
};

void bad_ref_nested_if_return(std::mutex& m) {
    m.lock();
    { RefNestedIfReturn g{m, true}; }
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_ptr_nested_if_return(std::mutex& m) {
    m.lock();
    { PtrNestedIfReturn g{&m, true}; }
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_ref_range_for_return(std::mutex& m) {
    m.lock();
    { RefRangeForReturn g{m}; }
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_ref_nested_goto(std::mutex& m) {
    m.lock();
    { RefNestedGoto g{m, true}; }
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_ref_attributed_if(std::mutex& m) {
    m.lock();
    { RefAttributedIf g{m, true}; }
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_ref_labeled_if(std::mutex& m) {
    m.lock();
    { RefLabeledIf g{m, true}; }
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_ref_nested_try_catch(std::mutex& m) {
    m.lock();
    { RefNestedTryCatch g{m}; }
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_ptr_init_stmtexpr_return(std::mutex& m) {
    m.lock();
    { PtrInitStmtExprReturn g{&m, true}; }
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void bad_scope_guard_nested_if_return(std::mutex& m, bool skip) {
    m.lock();
    ScopeGuard g{[&]() {
        {
            if (skip) return;
        }
        m.unlock();
    }};
}  // expected-warning {{mutex locked without matching unlock on exit path}}

void good_ref_benign_local_lambda(std::mutex& m) {
    m.lock();
    { RefBenignLocalLambda g{m}; }
}

void good_ref_benign_nested_block(std::mutex& m) {
    m.lock();
    { RefBenignNestedBlock g{m}; }
}

void good_ptr_standard_if(std::mutex& m) {
    m.lock();
    { PtrStandardIf g{&m}; }
}

void good_scope_guard_benign_lambda_and_block(std::mutex& m) {
    m.lock();
    ScopeGuard g{[&]() noexcept {
        {
            auto helper = []() noexcept { return; };
            helper();
            int x = 1;
            (void)x;
        }
        m.unlock();
    }};
}

}  // namespace r73_unlocker_nested_early_exit

#pragma clang diagnostic pop
