// Regression tests for safecpp-extra-safety-gate when the TU defines a
// replacement global `operator new(std::size_t)` (and does NOT replace
// `operator delete`).

#include <cstddef>
#include <cstdlib>
#include <deque>
#include <forward_list>
#include <functional>
#include <list>
#include <map>
#include <new>
#include <optional>
#include <set>
#include <stack>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

static std::optional<int> g_opt;

// Defined BEFORE `operator new` in the TU to verify whole-TU detection.
int bad_vector_reserve_before_replacement_def() {
    std::vector<int> v;
    g_opt.emplace(1);
    v.reserve(8);
    return *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

void* operator new(std::size_t n) {
    g_opt.reset();
    return std::malloc(n ? n : 1);
}

// --- Positive cases (must warn) ---

int bad_vector_push_back(std::vector<int>& v) {
    g_opt.emplace(1);
    v.push_back(42);
    return *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_vector_emplace_back(std::vector<int>& v) {
    g_opt.emplace(1);
    v.emplace_back(42);
    return *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_vector_resize(std::vector<int>& v) {
    g_opt.emplace(1);
    v.resize(16);
    return *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_vector_shrink_to_fit(std::vector<int>& v) {
    g_opt.emplace(1);
    v.shrink_to_fit();
    return *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_string_mutators_and_substr(std::string& s) {
    g_opt.emplace(1);
    s.reserve(64);
    int a = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(2);
    s.push_back('x');
    int b = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(3);
    s.resize(64);
    int c = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(4);
    s.shrink_to_fit();
    int d = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(5);
    auto sub = s.substr(0, 32);
    (void)sub;
    int e = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    return a + b + c + d + e;
}

int bad_deque_list_forward_list_mutators(std::deque<int>& d,
                                         std::list<int>& l,
                                         std::forward_list<int>& fl) {
    g_opt.emplace(1);
    d.push_back(1);
    int a = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(2);
    d.shrink_to_fit();
    int b = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(3);
    l.push_back(1);
    int c = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(4);
    l.emplace_back(2);
    int e = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(5);
    fl.resize(4);
    int f = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    return a + b + c + e + f;
}

int bad_container_allocating_ctors(const std::vector<int>& src_v, const std::string& src_s) {
    g_opt.emplace(1);
    std::vector<int> v1(8);
    (void)v1;
    int a = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(2);
    std::vector<int> v2(src_v);
    (void)v2;
    int b = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(3);
    std::string s1(64, 'a');
    (void)s1;
    int c = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(4);
    std::string s2(src_s);
    (void)s2;
    int d = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(5);
    std::deque<int> dq;
    (void)dq;
    int e = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(6);
    std::set<int> st{1, 2, 3};
    (void)st;
    int f = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    return a + b + c + d + e + f;
}

int bad_optional_holding_vector(std::optional<std::vector<int>>& ov1,
                                const std::optional<std::vector<int>>& ov2) {
    g_opt.emplace(1);
    ov1.emplace(8);
    int a = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(2);
    ov1 = ov2;
    int b = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    return a + b;
}

struct BigTrivialCallable {
    int payload[16];
    void operator()() const {}
};

int bad_std_function_allocating_ctor() {
    g_opt.emplace(1);
    std::function<void()> fn = BigTrivialCallable{};
    (void)fn;
    return *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_explicit_new_and_forwarding_overloads() {
    g_opt.emplace(1);
    int* p1 = new int(1);
    (void)p1;
    int a = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(2);
    int* p2 = new int[4];
    (void)p2;
    int b = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(3);
    int* p3 = new (std::nothrow) int(2);
    (void)p3;
    int c = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    return a + b + c;
}

// --- Negative cases (must NOT warn) ---

int good_non_allocating_observers_stay_pure(const std::vector<int>& v,
                                            const std::vector<int>& v2,
                                            const std::string& s,
                                            const std::string& s2,
                                            std::string_view sv,
                                            const std::deque<int>& d,
                                            const std::list<int>& l,
                                            const std::map<int, int>& m,
                                            const std::stack<int>& st) {
    g_opt.emplace(42);
    (void)v.size();
    (void)v.empty();
    (void)v.capacity();
    (void)v.max_size();
    (void)v.data();
    (void)v.begin();
    (void)v.end();
    (void)v.front();
    (void)v.back();
    (void)v[0];
    (void)v.at(0);
    (void)(v == v2);
    (void)s.size();
    (void)s.length();
    (void)s.empty();
    (void)s.capacity();
    (void)s.max_size();
    (void)s.data();
    (void)s.c_str();
    (void)s.front();
    (void)s.back();
    (void)s[0];
    (void)s.at(0);
    (void)s.find("a");
    (void)(s == s2);
    (void)sv.substr(0, 2);
    (void)d.size();
    (void)d.empty();
    (void)l.size();
    (void)l.empty();
    (void)m.size();
    (void)m.empty();
    (void)m.find(1);
    (void)m.contains(1);
    (void)st.size();
    (void)st.empty();
    (void)st.top();
    return *g_opt;
}

int good_non_allocating_mutators_dtors_and_placement_new(std::vector<int>& v,
                                                         std::string& s,
                                                         std::deque<int>& d,
                                                         std::list<int>& l,
                                                         int* p) {
    alignas(int) char storage[sizeof(int)];
    g_opt.emplace(42);
    v.pop_back();
    v.clear();
    s.pop_back();
    s.clear();
    // Only operator new is replaced (not operator delete): deallocating-only
    // operations, destructors, delete, and placement new do not call operator new.
    d.pop_back();
    d.clear();
    l.pop_back();
    l.clear();
    {
        std::vector<int> empty_v;
        std::vector<int> moved_v(std::move(empty_v));
        std::string empty_s;
        std::string moved_s(std::move(empty_s));
        (void)moved_v;
        (void)moved_s;
    }
    delete p;
    int* placed = new (storage) int(7);
    (void)placed;
    return *g_opt;
}
