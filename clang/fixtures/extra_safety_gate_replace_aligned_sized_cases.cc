// Regression tests for safecpp-extra-safety-gate when the TU defines
// replacement aligned `operator new(std::size_t, std::align_val_t)` and
// sized `operator delete(void*, std::size_t) noexcept` inside `extern "C++"`.

#include <cstddef>
#include <cstdlib>
#include <new>
#include <optional>
#include <utility>
#include <vector>

static std::optional<int> g_opt;

extern "C++" {
void* operator new(std::size_t n, std::align_val_t) {
    g_opt.reset();
    return std::malloc(n ? n : 1);
}

void operator delete(void* p, std::size_t) noexcept {
    g_opt.reset();
    std::free(p);
}
}

struct alignas(64) Aligned64 {
    int x = 0;
};

// --- Positive cases (must warn) ---

int bad_aligned_vector_reserve() {
    std::vector<Aligned64> v;
    g_opt.emplace(1);
    v.reserve(4);
    return *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_scalar_vector_reserve_and_dtor(std::vector<int>& v, std::vector<int> param) {
    g_opt.emplace(1);
    v.reserve(8);
    int a = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(2);
    {
        std::vector<int> local = std::move(param);
        (void)local;
    }
    int b = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    return a + b;
}

int bad_explicit_aligned_new_and_sized_delete(int* p) {
    g_opt.emplace(1);
    auto* a = new Aligned64{};
    (void)a;
    int x = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    g_opt.emplace(2);
    delete p;
    int y = *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}

    return x + y;
}

// --- Negative cases (must NOT warn) ---

int good_non_allocating_queries_and_clear_pop_back(const std::vector<int>& cv,
                                                   std::vector<int>& v) {
    g_opt.emplace(42);
    (void)cv.size();
    (void)cv.empty();
    (void)cv.capacity();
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
    v.pop_back();
    v.clear();
    return *g_opt;
}
