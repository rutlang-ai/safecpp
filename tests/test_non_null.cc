#include <stdio.h>

#include "safecpp/non_null.h"

namespace {

int failures = 0;

#define EXPECT(cond)                                                              \
    do {                                                                          \
        if (!(cond)) {                                                            \
            fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond);       \
            ++failures;                                                           \
        }                                                                         \
    } while (0)

struct Base {
    int tag = 10;
};

struct Derived : Base {
    int extra = 20;
};

struct OverloadedAddrOf {
    int value = 77;
    OverloadedAddrOf* operator&() = delete;
    const OverloadedAddrOf* operator&() const = delete;
};

}  // namespace

int main() {
    using safecpp::make_non_null;
    using safecpp::non_null;
    using safecpp::nullable_ptr;

    // 1. Constexpr non_null construction from reference & array (including overloaded operator&)
    int x = 42;
    auto nn_x = non_null<int*>::from_ref(x);
    EXPECT(nn_x.get() == &x);
    EXPECT(*nn_x == 42);
    *nn_x = 99;
    EXPECT(x == 99);
    EXPECT(nn_x.ref() == 99);

    auto nn_x2 = make_non_null(x);
    EXPECT(nn_x == nn_x2);

    int arr[4] = {1, 2, 3, 4};
    auto nn_arr = non_null<int*>::from_array(arr);
    EXPECT(nn_arr.get() == arr);
    EXPECT(*nn_arr == 1);
    EXPECT(nn_arr != nn_x);

    OverloadedAddrOf evil{};
    auto nn_evil = non_null<OverloadedAddrOf*>::from_ref(evil);
    EXPECT(nn_evil->value == 77);

    // 2. Converting constructors (const qualification, Derived -> Base, T* -> void*)
    non_null<const int*> nn_cx = nn_x;
    EXPECT(*nn_cx == 99);

    Derived d{};
    d.tag = 11;
    d.extra = 22;
    non_null<Derived*> nn_d = non_null<Derived*>::from_ref(d);
    non_null<Base*> nn_b = nn_d;
    EXPECT(nn_b->tag == 11);

    non_null<void*> nn_void = nn_d;
    non_null<const void*> nn_cvoid = nn_void;
    EXPECT(nn_void.get() == static_cast<void*>(&d));
    EXPECT(nn_cvoid.get() == static_cast<const void*>(&d));

    // 3. assume_non_null on valid pointer
    auto nn_assumed = non_null<int*>::assume_non_null(&x);
    EXPECT(*nn_assumed == 99);

    // 4. nullable_ptr empty & populated paths
    nullable_ptr<int*> empty;
    EXPECT(empty.is_null());
    EXPECT(!empty.has_value());
    EXPECT(!static_cast<bool>(empty));
    EXPECT(empty.try_get() == nullptr);

    int fallback_val = 7;
    auto fallback = non_null<int*>::from_ref(fallback_val);
    EXPECT(*empty.value_or(fallback) == 7);

    int* out = &x;
    EXPECT(!empty.try_unwrap(&out));
    EXPECT(out == &x);

    int applied = 0;
    EXPECT(!empty.try_apply([&](non_null<int*> p) noexcept { applied = *p; }));
    EXPECT(applied == 0);

    nullable_ptr<int*> present(nn_x);
    EXPECT(!present.is_null());
    EXPECT(present.has_value());
    EXPECT(static_cast<bool>(present));
    EXPECT(present.try_get() == &x);
    EXPECT(*present.value_or(fallback) == 99);
    EXPECT(*present.unwrap_or_trap() == 99);

    int* unwrapped = nullptr;
    EXPECT(!present.try_unwrap(nullptr));
    EXPECT(present.try_unwrap(&unwrapped));
    EXPECT(unwrapped == &x);

    EXPECT(present.try_apply([&](non_null<int*> p) noexcept {
        *p = 123;
        applied = *p;
    }));
    EXPECT(applied == 123);
    EXPECT(x == 123);

    // Converting nullable_ptr<Derived*> -> nullable_ptr<Base*>
    nullable_ptr<Derived*> nd(&d);
    nullable_ptr<Base*> nb = nd;
    EXPECT(nb.has_value());
    EXPECT(nb.unwrap_or_trap()->tag == 11);

    present.reset();
    EXPECT(present.is_null());

    // 5. Constexpr checks
    static constexpr int kVal = 55;
    static constexpr auto kNn = non_null<const int*>::from_ref(kVal);
    static_assert(*kNn == 55, "constexpr non_null deref");
    static constexpr nullable_ptr<const int*> kNull{};
    static_assert(kNull.is_null(), "constexpr nullable_ptr default null");
    static_assert(*kNull.value_or(kNn) == 55, "constexpr value_or");

    return failures == 0 ? 0 : 1;
}
