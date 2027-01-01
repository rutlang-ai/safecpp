// Regression tests for safecpp-extra-safety-gate when the TU defines a
// replacement global `operator delete(void*) noexcept` (and does NOT replace
// `operator new`).

#include <cstddef>
#include <cstdlib>
#include <deque>
#include <forward_list>
#include <list>
#include <map>
#include <new>
#include <optional>
#include <string>
#include <utility>
#include <vector>

static std::optional<int> g_opt;

void operator delete(void* p) noexcept {
    g_opt.reset();
    std::free(p);
}

// --- Positive cases (must warn) ---

int bad_vector_dtor_deallocates(std::vector<int> param) {
    g_opt.emplace(1);
    {
        std::vector<int> local = std::move(param);
        (void)local;
    }
    return *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_string_and_node_container_dtors(std::string s,
                                        std::list<int> l,
                                        std::map<int, int> m) {
    g_opt.emplace(1);
    {
        std::string local_s = std::move(s);
        (void)local_s;
    }
    int a = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(2);
    {
        std::list<int> local_l = std::move(l);
        (void)local_l;
    }
    int b = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(3);
    {
        std::map<int, int> local_m = std::move(m);
        (void)local_m;
    }
    int c = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    return a + b + c;
}

int bad_optional_vector_reset(std::optional<std::vector<int>>& ov) {
    g_opt.emplace(1);
    ov.reset();
    return *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_reallocating_and_node_deallocating_mutators(std::vector<int>& v,
                                                    std::string& s,
                                                    std::deque<int>& d,
                                                    std::list<int>& l,
                                                    std::forward_list<int>& fl) {
    g_opt.emplace(1);
    v.reserve(64);
    int a = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(2);
    v.push_back(1);
    int b = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(3);
    v.shrink_to_fit();
    int c = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(4);
    s.reserve(64);
    int e = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(5);
    d.pop_back();
    int f = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(6);
    d.clear();
    int g = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(7);
    l.pop_back();
    int h = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(8);
    l.clear();
    int i = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(9);
    fl.clear();
    int j = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    return a + b + c + e + f + g + h + i + j;
}

struct VecWrapper {
    std::vector<int> v;
};

int bad_swap_wrapper_containing_vector(VecWrapper& a, VecWrapper& b) {
    g_opt.emplace(1);
    std::swap(a, b);
    return *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_explicit_delete_and_array_delete(int* p, int* arr) {
    g_opt.emplace(1);
    delete p;
    int a = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(2);
    delete[] arr;
    int b = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    return a + b;
}

// --- Negative cases (must NOT warn) ---

int good_non_deallocating_ops_stay_pure(const std::vector<int>& cv,
                                        std::vector<int>& v,
                                        std::string& s,
                                        std::list<int>& l) {
    g_opt.emplace(42);
    (void)cv.size();
    (void)cv.empty();
    (void)cv.capacity();
    (void)cv.max_size();
    (void)cv.data();
    (void)cv.begin();
    (void)cv.end();
    (void)cv.front();
    (void)cv.back();
    (void)cv[0];
    (void)cv.at(0);
    (void)v.size();
    (void)v.empty();
    (void)v.data();
    (void)v.begin();
    (void)v.end();
    // vector/string clear and pop_back never deallocate storage.
    v.pop_back();
    v.clear();
    s.pop_back();
    s.clear();
    // list push_back/emplace_back on trivial scalar allocates only (never deallocates).
    l.push_back(1);
    l.emplace_back(2);
    // Only operator delete is replaced (not operator new).
    int* p = new int(7);
    (void)p;
    return *g_opt;
}
