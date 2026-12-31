#pragma clang diagnostic ignored "-Wmemset-transposed-args"
#pragma clang diagnostic ignored "-Wformat-security"
#pragma clang diagnostic ignored "-Wsuspicious-bzero"

#include "safecpp/linear_type.h"
#include "safecpp/trap.h"

#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <compare>
#include <cstdarg>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <cwchar>
#include <deque>
#include <expected>
#include <forward_list>
#include <functional>
#include <iterator>
#include <list>
#include <map>
#include <memory>
#include <new>
#include <optional>
#include <queue>
#include <ranges>
#include <set>
#include <span>
#include <stack>
#include <string>
#include <string_view>
#include <strings.h>
#include <system_error>
#include <tuple>
#include <type_traits>
#include <typeinfo>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

extern "C" {
using ssize_t = long;
using socklen_t = unsigned int;
struct sockaddr;

int scanf(const char*, ...);
int fscanf(std::FILE*, const char*, ...);
int sscanf(const char*, const char*, ...);
int vscanf(const char*, va_list);
int vfscanf(std::FILE*, const char*, va_list);
int vsscanf(const char*, const char*, va_list);

int rand();
void srand(unsigned);
long random();
void srandom(unsigned);

ssize_t write(int fd, const void* buf, size_t count);
ssize_t send(int sockfd, const void* buf, size_t len, int flags);
ssize_t sendto(int sockfd,
               const void* buf,
               size_t len,
               int flags,
               const struct sockaddr* dest_addr,
               socklen_t addrlen);
}

namespace std {
using ::rand;
using ::srand;
using ::scanf;
using ::sscanf;
}  // namespace std

namespace custom_safe {
inline int rand() { return 42; }
inline void memcpy(void*, const void*, size_t) {}
inline void memset(void*, int, size_t) {}
}  // namespace custom_safe

struct SafeHelper {
    int rand() { return 7; }
    void memcpy(void*, const void*, size_t) {}
    void memset(void*, int, size_t) {}
};

void custom_fmt_scan(const char* fmt, ...) __attribute__((format(scanf, 1, 2)));
struct CustomScanner {
    void scan(const char* fmt, ...) __attribute__((format(scanf, 2, 3)));
};

[[noreturn]] void fatal_trap(const char* msg);
void fill_int_ptr(int* out);
void fill_int_ref(int& out);
void read_const_int_ptr(const int* p);
void read_const_int_ref(const int& r);
void rebind_int_ptr_ref(int*& p);
void rebind_int_ptr_ptr(int** pp);

// ============================================================================
// 1. const_cast ban
// ============================================================================

template <typename T>
T* templated_const_cast(const T* p) {
    return const_cast<T*>(p);  // expected-warning {{const_cast removes cv-qualification and risks undefined behavior}}
}

void test_const_cast() {
    int x = 1;
    const int cx = 2;
    volatile int vx = 3;

    int* p1 = const_cast<int*>(&cx);  // expected-warning {{const_cast removes cv-qualification and risks undefined behavior}}
    int& r1 = const_cast<int&>(cx);  // expected-warning {{const_cast removes cv-qualification and risks undefined behavior}}
    int* p2 = const_cast<int*>(&vx);  // expected-warning {{const_cast removes cv-qualification and risks undefined behavior}}

    // Multiple instantiations of the same template deduplicate to one warning.
    (void)templated_const_cast(&cx);
    (void)templated_const_cast(&x);

    // Safe: adding const via implicit conversion or static_cast.
    const int* safe_cp1 = &x;
    const int* safe_cp2 = static_cast<const int*>(&x);
    (void)p1;
    (void)r1;
    (void)p2;
    (void)safe_cp1;
    (void)safe_cp2;
}

// ============================================================================
// 2. Object slicing on value copy/assign/param/return
// ============================================================================

struct SliceBase {
    int a = 0;
    SliceBase() = default;
    SliceBase(const SliceBase&) = default;
    SliceBase(SliceBase&&) = default;
    SliceBase& operator=(const SliceBase&) = default;
    SliceBase& operator=(SliceBase&&) = default;
    virtual ~SliceBase() = default;
};

struct SliceDerived : SliceBase {
    int b = 1;
    SliceDerived() = default;
    // Delegating to base subobject copy/move operations must NOT warn.
    SliceDerived(const SliceDerived& other) : SliceBase(other), b(other.b) {}
    SliceDerived(SliceDerived&& other) noexcept
        : SliceBase(static_cast<SliceDerived&&>(other)), b(other.b) {}
    SliceDerived& operator=(const SliceDerived& other) {
        SliceBase::operator=(other);
        b = other.b;
        return *this;
    }
    SliceDerived& operator=(SliceDerived&& other) noexcept {
        static_cast<SliceBase&>(*this) = static_cast<SliceDerived&&>(other);
        b = other.b;
        return *this;
    }
};

struct SliceGrandDerived : SliceDerived {
    int c = 2;
};

struct SliceImplicitDerived : SliceBase {
    int extra = 3;
};

void take_base_by_value(SliceBase b) { (void)b; }
void take_base_by_ref(const SliceBase& b) { (void)b; }

SliceBase return_sliced_local() {
    SliceDerived d;
    return d;  // expected-warning {{object slicing drops derived subobject when copying or assigning by value}}
}

SliceBase return_sliced_temp() {
    return SliceDerived{};  // expected-warning {{object slicing drops derived subobject when copying or assigning by value}}
}

SliceBase return_base_ok() {
    SliceBase b;
    return b;
}

struct SliceMemberHolder {
    SliceBase member;
    explicit SliceMemberHolder(const SliceDerived& d)
        : member(d) {}  // expected-warning {{object slicing drops derived subobject when copying or assigning by value}}
    explicit SliceMemberHolder(const SliceBase& b) : member(b) {}
};

void test_object_slicing() {
    SliceBase b1;
    SliceDerived d1;
    SliceDerived d2;
    SliceGrandDerived gd;

    // Bad: copy/move init slicing.
    SliceBase s1 = d1;  // expected-warning {{object slicing drops derived subobject when copying or assigning by value}}
    SliceBase s2(d1);  // expected-warning {{object slicing drops derived subobject when copying or assigning by value}}
    SliceBase s3{d1};  // expected-warning {{object slicing drops derived subobject when copying or assigning by value}}
    SliceBase s4 = static_cast<SliceDerived&&>(d1);  // expected-warning {{object slicing drops derived subobject when copying or assigning by value}}
    SliceBase s5 = gd;  // expected-warning {{object slicing drops derived subobject when copying or assigning by value}}

    // Bad: copy/move assignment slicing.
    b1 = d1;  // expected-warning {{object slicing drops derived subobject when copying or assigning by value}}
    b1 = SliceDerived{};  // expected-warning {{object slicing drops derived subobject when copying or assigning by value}}
    b1.operator=(d2);  // expected-warning {{object slicing drops derived subobject when copying or assigning by value}}

    // Bad: assigning derived through base reference slices.
    SliceBase& bref = d1;
    bref = d2;  // expected-warning {{object slicing drops derived subobject when copying or assigning by value}}

    // Bad: passing derived by value to base parameter.
    take_base_by_value(d1);  // expected-warning {{object slicing drops derived subobject when copying or assigning by value}}
    take_base_by_value(SliceDerived{});  // expected-warning {{object slicing drops derived subobject when copying or assigning by value}}

    // Safe: base-to-base, derived-to-derived, reference/pointer binding.
    SliceBase ok_b1 = b1;
    SliceBase ok_b2(b1);
    ok_b2 = ok_b1;
    SliceDerived ok_d1 = d1;
    ok_d1 = d2;
    SliceImplicitDerived imp1;
    SliceImplicitDerived imp2 = imp1;
    imp2 = imp1;
    SliceImplicitDerived imp3 = static_cast<SliceImplicitDerived&&>(imp1);
    imp3 = static_cast<SliceImplicitDerived&&>(imp2);
    SliceBase& ok_ref = d1;
    const SliceBase& ok_cref = d1;
    SliceBase* ok_ptr = &d1;
    take_base_by_value(b1);
    take_base_by_ref(d1);
    take_base_by_ref(gd);

    (void)s1; (void)s2; (void)s3; (void)s4; (void)s5;
    (void)ok_b1; (void)ok_b2; (void)ok_d1;
    (void)ok_ref; (void)ok_cref; (void)ok_ptr;
}

// ============================================================================
// 3. Deleting polymorphic object through class without virtual destructor
// ============================================================================

struct PolyBad {
    virtual void run();
    ~PolyBad();
};

struct PolyAbstractBad {
    virtual void run() = 0;
    ~PolyAbstractBad();
};

struct PolyDerivedBad : PolyBad {
    int extra;
};

struct PolyFinal final : PolyBad {
    int extra;
};

struct PolyGood {
    virtual void run();
    virtual ~PolyGood();
};

struct PolyDerivedGood : PolyGood {
    ~PolyDerivedGood();
};

struct NonPoly {
    int x;
    ~NonPoly();
};

void test_polymorphic_delete(PolyBad* pb,
                             PolyAbstractBad* pab,
                             PolyDerivedBad* pdb,
                             PolyFinal* pf,
                             PolyGood* pg,
                             PolyDerivedGood* pdg,
                             NonPoly* np) {
    delete pb;   // expected-warning {{deleting polymorphic object through class without virtual destructor}}
    delete pab;  // expected-warning {{deleting polymorphic object through class without virtual destructor}}
    delete pdb;  // expected-warning {{deleting polymorphic object through class without virtual destructor}}

    const PolyBad* cpb = pb;
    delete cpb;  // expected-warning {{deleting polymorphic object through class without virtual destructor}}

    // Safe: final class, virtual destructor, inherited virtual destructor, non-polymorphic.
    delete pf;
    delete pg;
    delete pdg;
    delete np;
}

// ============================================================================
// 4. Unbounded %s / %[ in scanf-family functions
// ============================================================================

void test_scanf_family(std::FILE* f,
                       const char* input,
                       const char* dyn_fmt,
                       char* buf,
                       wchar_t* wbuf,
                       int* out_int,
                       va_list ap,
                       bool flag,
                       CustomScanner& cs) {
    // Positive: unbounded %s, %ls, %[, positional, ternary, constexpr, custom FormatAttr.
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    scanf("%s", buf);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    fscanf(f, "%ls", wbuf);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    sscanf(input, "%[a-z]", buf);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    sscanf(input, "%[^,\n]", buf);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    vscanf("%d %s", ap);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    vfscanf(f, "%[]a]", ap);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    vsscanf(input, "%1$s", ap);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::scanf("%*d %s", buf);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, "%10d %s", out_int, buf);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    custom_fmt_scan("%s", buf);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    cs.scan("%[0-9]", buf);

    constexpr const char* kBadScan = "%s";
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    scanf(kBadScan, buf);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    scanf(flag ? "%31s" : "%s", buf);

    // Negative: bounded width, %%, %*s, %*[...], non-string specifiers, dynamic format (handled by cstring / -Werror=format-security).
    scanf("%31s", buf);
    fscanf(f, "%31ls", wbuf);
    sscanf(input, "%31[a-z]", buf);
    sscanf(input, "%10[]a]", buf);
    scanf("%%s %d", out_int);
    scanf("%*s %d", out_int);
    scanf("%*ls %d", out_int);
    sscanf(input, "%*[^%]%d", out_int);
    scanf("%1$15s", buf);
    custom_fmt_scan("%31s", buf);
    cs.scan("%31[0-9]", buf);
    constexpr const char* kSafeScan = "%31s";
    scanf(kSafeScan, buf);
    scanf(flag ? "%15s" : "%31s", buf);
    scanf(dyn_fmt, buf);
}

void scanf_side_effect();

void test_scanf_mixed_opaque_branches(const char* dyn_fmt,
                                      char* buf,
                                      bool flag,
                                      bool flag2,
                                      CustomScanner& cs) {
    // Positive: known unbounded literal in any branch must still be diagnosed even when another
    // branch is opaque.
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::scanf(flag ? "%s" : dyn_fmt, buf);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::scanf(flag ? dyn_fmt : "%s", buf);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::scanf(flag ? (flag2 ? "%s" : dyn_fmt) : "%c", buf);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::scanf(flag ? "%c" : (flag2 ? dyn_fmt : "%[a-z]"), buf);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::scanf(dyn_fmt ?: "%s", buf);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::scanf("%s" ?: dyn_fmt, buf);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::scanf((scanf_side_effect(), "%s"), buf);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::scanf(flag ? (scanf_side_effect(), "%s") : dyn_fmt, buf);
    const char kLocalBadArr[] = "%s";
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::scanf(kLocalBadArr, buf);
    const char kLocalBracedBadArr[] = {"%s"};
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::scanf(kLocalBracedBadArr, buf);
    const char* const kLocalBadPtr = flag ? "%s" : dyn_fmt;
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::scanf(kLocalBadPtr, buf);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    custom_fmt_scan(flag ? "%s" : dyn_fmt, buf);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    cs.scan(flag ? dyn_fmt : "%[0-9]", buf);

    // Negative: bounded literal mixed with opaque branch, const locals with bounded formats,
    // and mutable reassigned format pointer stay clean.
    std::scanf(flag ? "%15s" : dyn_fmt, buf);
    std::scanf(flag ? dyn_fmt : "%15s", buf);
    std::scanf(flag ? (flag2 ? "%15s" : dyn_fmt) : "%c", buf);
    std::scanf(dyn_fmt ?: "%15s", buf);
    std::scanf((scanf_side_effect(), "%15s"), buf);
    const char kLocalSafeArr[] = "%15s";
    std::scanf(kLocalSafeArr, buf);
    const char* const kLocalSafePtr = flag ? "%15s" : dyn_fmt;
    std::scanf(kLocalSafePtr, buf);
    const char* mutable_fmt = "%s";
    mutable_fmt = "%15s";
    std::scanf(mutable_fmt, buf);
}

void test_scanf_default_param_not_treated_as_literal(const char* const fmt = "%s",
                                                     char* buf = nullptr) {
    std::scanf(fmt, buf);
}

struct ScanfOffsetFmtHolder {
    static constexpr char kFmt[] = "prefix%s";
    static constexpr const char* kPtr = kFmt + 2;
};

void test_scanf_constant_format_offsets(const char* input,
                                        const char* dyn_fmt,
                                        bool cond,
                                        std::size_t runtime_off,
                                        CustomScanner& cs) {
    char dst[16];

    // Positive: constant offsets resolving to unbounded %s / %[...] suffixes must warn.
    constexpr char fmt[] = "prefix%s";
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, fmt + 6, dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, 6 + fmt, dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, &fmt[6], dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, &6[fmt], dst);
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wstring-plus-int"
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, "prefix%s" + 6, dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, 6 + "prefix%s", dst);
#pragma clang diagnostic pop
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, &"prefix%s"[6], dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, (&fmt[8]) - 2, dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, (fmt + 2) + 4, dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, &(fmt + 2)[4], dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, cond ? fmt + 6 : "%3s", dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, (cond ? fmt : "abcdef%3s") + 6, dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, dyn_fmt ?: fmt + 6, dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, (scanf_side_effect(), fmt + 6), dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, static_cast<const char*>(fmt) + 6, dst);

    static constexpr char static_fmt[] = "prefix%s";
    constexpr const char* p_from_arr = static_fmt + 2;
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, p_from_arr + 4, dst);

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wstring-plus-int"
    constexpr const char* p_from_lit = "prefix%s" + 2;
#pragma clang diagnostic pop
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, p_from_lit + 4, dst);

    const char* const p_local = fmt + 2;
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, p_local + 4, dst);

    ScanfOffsetFmtHolder holder{};
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, ScanfOffsetFmtHolder::kFmt + 6, dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, ScanfOffsetFmtHolder::kPtr + 4, dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, holder.kFmt + 6, dst);

    const char const_fmt[] = "prefix%s";
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, const_fmt + 6, dst);

    static const char static_const_fmt[] = "prefix%s";
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, static_const_fmt + 6, dst);

    constexpr char scanset_fmt[] = "hdr:%[a-z]";
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, scanset_fmt + 4, dst);

    constexpr char neg_scanset_fmt[] = "hdr:%[^\n]";
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, &neg_scanset_fmt[4], dst);

    constexpr char nul_then_bad[] = "safe\0%s";
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, nul_then_bad + 5, dst);

    constexpr char escaped_pct[] = "%%s";
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    std::sscanf(input, escaped_pct + 1, dst);

    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    custom_fmt_scan(fmt + 6, dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    cs.scan(scanset_fmt + 4, dst);

    // Negative: offset skipping into bounded or safe suffix, embedded NUL, empty suffix,
    // mutable array, or runtime offset must stay clean.
    constexpr char skip_bad[] = "%s%3s";
    std::sscanf(input, skip_bad + 2, dst);
    std::sscanf(input, (&skip_bad[4]) - 2, dst);

    constexpr char bounded_suffix[] = "abc%7s";
    std::sscanf(input, bounded_suffix + 3, dst);
    std::sscanf(input, &bounded_suffix[3], dst);

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wformat"
    constexpr char bad_then_nul_safe[] = "%s\0safe";
    std::sscanf(input, bad_then_nul_safe + 3, dst);

    std::sscanf(input, nul_then_bad, dst);
    std::sscanf(input, fmt + 8, dst);
    std::sscanf(input, cond ? fmt + 8 : "%3s", dst);
#pragma clang diagnostic pop
    char mutable_fmt[] = "prefix%s";
    std::sscanf(input, mutable_fmt + 6, dst);
    std::sscanf(input, fmt + runtime_off, dst);
}

// ============================================================================
// 5. Weak PRNG
// ============================================================================

void test_weak_prng() {
    // expected-warning@+1 {{call to weak PRNG; use a cryptographically secure RNG}}
    (void)rand();
    // expected-warning@+1 {{call to weak PRNG; use a cryptographically secure RNG}}
    (void)std::rand();
    // expected-warning@+1 {{call to weak PRNG; use a cryptographically secure RNG}}
    srand(1);
    // expected-warning@+1 {{call to weak PRNG; use a cryptographically secure RNG}}
    std::srand(1);
    // expected-warning@+1 {{call to weak PRNG; use a cryptographically secure RNG}}
    (void)random();
    // expected-warning@+1 {{call to weak PRNG; use a cryptographically secure RNG}}
    srandom(1);

    // Negative: custom namespace and member functions.
    (void)custom_safe::rand();
    SafeHelper h;
    (void)h.rand();
}

// ============================================================================
// 6. User-defined C-style variadic function definitions
// ============================================================================

void decl_only_variadic(int, ...);
void deleted_variadic(...) = delete;

// expected-warning@+1 {{C-style variadic function bypasses type safety; use variadic templates}}
void bad_variadic_fn(int count, ...) {
    (void)count;
}

struct VariadicMethods {
    void decl_only_method(int, ...);
    // expected-warning@+1 {{C-style variadic function bypasses type safety; use variadic templates}}
    void bad_variadic_method(int count, ...) {
        (void)count;
    }
};

template <typename... Args>
int good_variadic_template(Args... args) {
    return static_cast<int>(sizeof...(args));
}

void test_variadic_functions() {
    (void)good_variadic_template(1, 2, 3);
    // expected-warning@+1 {{C-style variadic function bypasses type safety; use variadic templates}}
    auto bad_lambda = [](int x, ...) { return x; };
    (void)bad_lambda(1, 2);
}

// ============================================================================
// 7. memcpy identical src/dst & transposed memset(dst, nonzero, 0)
// ============================================================================

struct UnpaddedPair {
    int a;
    int b;
};

struct BufHolder {
    int buf[8];
    UnpaddedPair pair;

    void bad_this_memcpy() {
        // expected-warning@+1 {{memcpy with identical source and destination; use memmove}}
        std::memcpy(this->buf, buf, sizeof(buf));
    }
};

template <size_t N>
void template_memset(char* dst, int ch) {
    std::memset(dst, ch, N);
}

void test_memcpy_and_memset(int* dst_i, int* src_i, BufHolder* hp, size_t n) {
    // 7a. memcpy with identical src & dst
    // expected-warning@+1 {{memcpy with identical source and destination; use memmove}}
    std::memcpy(dst_i, dst_i, sizeof(*dst_i));
    UnpaddedPair local_pair{};
    // expected-warning@+1 {{memcpy with identical source and destination; use memmove}}
    std::memcpy(&local_pair, &local_pair, sizeof(local_pair));
    BufHolder h{};
    // expected-warning@+1 {{memcpy with identical source and destination; use memmove}}
    std::memcpy(h.buf, h.buf, sizeof(h.buf));
    // expected-warning@+1 {{memcpy with identical source and destination; use memmove}}
    std::memcpy(&hp->pair, &hp->pair, sizeof(hp->pair));
    h.bad_this_memcpy();

    // Negative for 7a: memmove identical, memcpy distinct, custom helpers.
    std::memmove(dst_i, dst_i, sizeof(*dst_i));
    std::memmove(&local_pair, &local_pair, sizeof(local_pair));
    std::memcpy(dst_i, src_i, sizeof(*dst_i));
    BufHolder h2{};
    std::memcpy(h.buf, h2.buf, sizeof(h.buf));
    custom_safe::memcpy(dst_i, dst_i, sizeof(*dst_i));
    SafeHelper sh;
    sh.memcpy(dst_i, dst_i, sizeof(*dst_i));

    // 7b. transposed memset(dst, nonzero, 0)
    char arr[32];
    // expected-warning@+1 {{memset called with zero length (arguments may be transposed)}}
    std::memset(arr, sizeof(arr), 0);
    // expected-warning@+1 {{memset called with zero length (arguments may be transposed)}}
    std::memset(arr, 0xFF, 0);
    // expected-warning@+1 {{memset called with zero length (arguments may be transposed)}}
    std::memset(arr, static_cast<int>(n), 0);

    // Negative for 7b: memset(dst, 0, 0), normal nonzero len, template N=0, custom helpers.
    std::memset(arr, 0, 0);
    std::memset(arr, 0, sizeof(arr));
    std::memset(arr, 0xFF, sizeof(arr));
    std::memset(arr, 0, n);
    template_memset<0>(arr, 0xFF);
    custom_safe::memset(arr, 0xFF, 0);
    sh.memset(arr, 0xFF, 0);
}

// ============================================================================
// 8. Unchecked std::optional / std::expected / optional-like dereference
// ============================================================================

struct OptPoint {
    int x = 0;
    int y = 0;
};

struct NulloptT {};
inline constexpr NulloptT kNullopt{};

template <typename T>
class TestOptional {
    T val_{};
    bool engaged_ = false;

public:
    constexpr TestOptional() noexcept = default;
    constexpr TestOptional(NulloptT) noexcept : engaged_(false) {}
    constexpr TestOptional(T v) noexcept : val_(v), engaged_(true) {}

    constexpr bool has_value() const noexcept { return engaged_; }
    constexpr explicit operator bool() const noexcept { return engaged_; }

    constexpr T& operator*() noexcept { return val_; }
    constexpr const T& operator*() const noexcept { return val_; }
    constexpr T* operator->() noexcept { return &val_; }
    constexpr const T* operator->() const noexcept { return &val_; }
    constexpr T& value() noexcept { return val_; }
    constexpr const T& value() const noexcept { return val_; }
    constexpr T value_or(T fallback) const noexcept { return engaged_ ? val_ : fallback; }

    constexpr void reset() noexcept { engaged_ = false; }
    constexpr void emplace(T v) noexcept {
        val_ = v;
        engaged_ = true;
    }

    friend constexpr bool operator==(const TestOptional& o, NulloptT) noexcept {
        return !o.engaged_;
    }
};

template <typename E>
struct TestUnexpected {
    E err;
};

template <typename T, typename E>
class TestExpected {
    T val_{};
    E err_{};
    bool ok_ = false;

public:
    constexpr TestExpected() noexcept = default;
    constexpr TestExpected(T v) noexcept : val_(v), ok_(true) {}
    constexpr TestExpected(TestUnexpected<E> u) noexcept : err_(u.err), ok_(false) {}

    constexpr bool has_value() const noexcept { return ok_; }
    constexpr explicit operator bool() const noexcept { return ok_; }
    constexpr T& operator*() noexcept { return val_; }
    constexpr const T& operator*() const noexcept { return val_; }
    constexpr T* operator->() noexcept { return &val_; }
    constexpr const T* operator->() const noexcept { return &val_; }
    constexpr T& value() noexcept { return val_; }
    constexpr const T& value() const noexcept { return val_; }
    constexpr E error() const noexcept { return err_; }

    friend constexpr bool operator==(const TestExpected& e, TestUnexpected<E> u) noexcept {
        return !e.ok_ && e.err_ == u.err;
    }
};

TestOptional<int> maybe_optional();
std::optional<int> maybe_std_optional();
void clear_opt_ref(TestOptional<int>& o);

// Positive cases (must warn)
int bad_opt_star(TestOptional<int> opt) {
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_arrow(TestOptional<OptPoint> opt) {
    return opt->x;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_value(TestOptional<int> opt) {
    return opt.value();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_std_opt_star(std::optional<int> opt) {
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_std_opt_arrow(std::optional<OptPoint> opt) {
    return opt->x;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_std_opt_value(std::optional<int> opt) {
    return opt.value();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_default_constructed() {
    std::optional<int> opt;
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_after_reset(std::optional<int> opt) {
    if (opt.has_value()) {
        opt.reset();
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_after_nullopt_assign(std::optional<int> opt) {
    if (opt.has_value()) {
        opt = std::nullopt;
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_else_branch(TestOptional<int> opt) {
    if (opt.has_value()) {
        return *opt;
    } else {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

int bad_opt_temp() {
    return *maybe_optional();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_std_opt_temp() {
    return *maybe_std_optional();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_ptr_only_ptr_checked(TestOptional<int>* op) {
    if (!op) return 0;
    return op->value();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_invalidated_by_ref(TestOptional<int> opt) {
    if (opt.has_value()) {
        clear_opt_ref(opt);
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_expected_unchecked(TestExpected<OptPoint, int> exp) {
    return exp->x;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_expected_unexpected_ctor() {
    TestExpected<int, int> exp(TestUnexpected<int>{-1});
    return exp.value();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_std_expected_param(std::expected<int, int> exp) {
    return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_std_expected_unexpected_ctor() {
    std::expected<int, int> exp(std::unexpected(1));
    return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_std_expected_unexpect_tag_ctor() {
    std::expected<int, int> exp(std::unexpect, 1);
    return exp.value();  // expected-warning {{unchecked dereference of optional/expected value}}
}

void bad_std_expected_void_unexpected_ctor() {
    std::expected<void, int> exp(std::unexpected(1));
    exp.value();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_std_expected_assigned_unexpected() {
    std::expected<int, int> exp;
    exp = std::unexpected(1);
    return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
}

struct BadOptMemberCtor {
    std::optional<int> opt;
    BadOptMemberCtor() {
        (void)*opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
};

struct GoodExpectedMemberCtor {
    std::expected<int, int> exp;
    GoodExpectedMemberCtor() {
        (void)*exp;
    }
};

int bad_expected_ne_unexpected(std::expected<int, int> exp) {
    if (exp != std::unexpected(1)) {
        return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_expected_ne_unexpected_reversed(std::expected<int, int> exp) {
    if (std::unexpected(1) != exp) {
        return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_expected_eq_unexpected_else(std::expected<int, int> exp) {
    if (exp == std::unexpected(1)) {
        return 0;
    }
    return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_expected_eq_unexpected_true(std::expected<int, int> exp) {
    if (exp == std::unexpected(1)) {
        return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_expected_cached_ne_unexpected(std::expected<int, int> exp) {
    bool ok = (exp != std::unexpected(1));
    if (ok) {
        return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_expected_cached_eq_unexpected_else(std::expected<int, int> exp) {
    bool is_err = (exp == std::unexpected(1));
    if (is_err) {
        return 0;
    }
    return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_expected_cached_not_eq_unexpected(std::expected<int, int> exp) {
    bool ok = !(exp == std::unexpected(1));
    if (ok) {
        return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_expected_cached_eq_false(std::expected<int, int> exp) {
    bool ok = ((exp == std::unexpected(1)) == false);
    if (ok) {
        return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_custom_expected_ne_unexpected(TestExpected<int, int> exp) {
    if (exp != TestUnexpected<int>{1}) {
        return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int good_std_expected_checks(std::expected<int, int> exp, std::optional<int> sopt) {
    int sum = 0;

    // C++23 std::expected default construction produces an engaged value.
    std::expected<int, int> def;
    sum += *def + def.value();
    std::expected<int, int> def_brace{};
    sum += *def_brace;
    std::expected<int, int> def_copy = std::expected<int, int>{};
    sum += *def_copy;
    std::expected<OptPoint, int> def_pt;
    sum += def_pt->x;
    std::expected<void, int> def_void;
    def_void.value();

    std::expected<int, int> reset_to_default(std::unexpected(1));
    reset_to_default = std::expected<int, int>{};
    sum += *reset_to_default;

    // Already-engaged std::expected stays engaged across unequal error comparison.
    if (def != std::unexpected(1)) {
        sum += *def;
    }
    if (def == std::unexpected(1)) {
        return *def;
    }

    // Unequal error comparison combined with explicit engagement check is safe.
    if (exp != std::unexpected(1) && exp.has_value()) {
        sum += *exp;
    }
    if (exp == std::unexpected(1) || !exp.has_value()) {
        return sum;
    }
    sum += *exp;

    // std::optional nullopt comparisons remain bidirectional (direct & cached).
    bool opt_ok = (sopt != std::nullopt);
    if (opt_ok) {
        sum += *sopt;
    }
    bool opt_empty = (sopt == std::nullopt);
    if (!opt_empty) {
        sum += *sopt;
    }
    return sum;
}

// Negative cases (must NOT warn)
int good_opt_checks(TestOptional<int> opt,
                    TestOptional<OptPoint> popt,
                    TestOptional<int>* op,
                    TestExpected<OptPoint, int> exp,
                    std::optional<int> sopt,
                    std::optional<OptPoint> spopt) {
    int sum = 0;
    if (opt.has_value()) {
        sum += *opt;
        sum += opt.value();
    }
    if (opt) {
        sum += *opt;
    }
    if (opt != kNullopt && opt.has_value()) {
        sum += *opt;
    }
    if (opt && *opt > 0) {
        sum += *opt;
    }
    if (!opt || *opt > 0) {
        sum += 1;
    }
    sum += opt.has_value() ? *opt : 0;
    sum += opt.value_or(5);

    if (popt.has_value()) {
        sum += popt->x;
    }

    std::optional<int> s_val_ctor(42);
    sum += *s_val_ctor;

    std::optional<int> s_emplaced;
    s_emplaced.emplace(9);
    sum += s_emplaced.value();

    std::optional<int> s_assigned;
    s_assigned = 11;
    sum += *s_assigned;

    TestOptional<int> engaged(42);
    if (engaged.has_value()) {
        sum += *engaged;
    }

    TestOptional<int> emplaced;
    emplaced.emplace(9);
    if (emplaced.has_value()) {
        sum += emplaced.value();
    }

    TestOptional<int> assigned;
    assigned = 11;
    if (assigned) {
        sum += *assigned;
    }

    if (opt.has_value() == false) {
        return sum;
    }
    sum += opt.value();

    bool has = opt.has_value();
    if (has) {
        sum += opt.value();
    }

    if (op && op->has_value()) {
        sum += op->value();
    }

    if (exp.has_value()) {
        sum += exp->x + (*exp).y + exp.value().x;
    } else {
        sum += exp.error();
    }

    // Real std::optional checks
    if (sopt.has_value()) {
        sum += *sopt + sopt.value();
    }
    if (sopt != std::nullopt) {
        sum += *sopt;
    }
    if (spopt) {
        sum += spopt->x;
    }
    std::optional<int> s_engaged(7);
    sum += *s_engaged;
    auto s_made = std::make_optional(13);
    sum += *s_made;

    // [[noreturn]] path prunes empty branch
    if (!sopt.has_value()) {
        fatal_trap("empty std::optional");
    }
    sum += *sopt;

    if (!opt.has_value()) {
        SAFECPP_TRAP("empty optional");
    }
    sum += *opt;

    // Unevaluated operand must not warn
    sum += static_cast<int>(sizeof(*maybe_optional()));
    return sum;
}

// Optional/expected reference alias & cached boolean predicate invalidation cases.
void clear_std_opt_ref(std::optional<int>& o);
void clear_std_opt_ptr(std::optional<int>* o);
std::optional<int>& get_unknown_opt_ref();

struct OptBox {
    std::optional<int> opt;
};
void mutate_opt_box(OptBox& b);

void force_true(bool& b);
void force_true_ptr(bool* b);
void force_true_void_ptr(void* p);
void read_const_bool_ref(const bool& b);
void read_const_bool_ptr(const bool* b);

// Positive cases: optional/expected reference aliases (must warn)
int bad_opt_ref_alias_reset_original() {
    std::optional<int> opt = 1;
    auto& alias = opt;
    alias.reset();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_ref_alias_nullopt_assign() {
    std::optional<int> opt = 1;
    auto& alias = opt;
    alias = std::nullopt;
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_original_reset_deref_alias() {
    std::optional<int> opt = 1;
    auto& alias = opt;
    opt.reset();
    return *alias;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_const_ref_original_reset() {
    std::optional<int> opt = 1;
    const auto& alias = opt;
    opt.reset();
    return *alias;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_chained_ref_alias_reset() {
    std::optional<int> opt = 1;
    auto& r1 = opt;
    auto& r2 = r1;
    r2.reset();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_rvalue_ref_alias_reset() {
    std::optional<int> opt = 1;
    auto&& rref = std::move(opt);
    rref.reset();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_ref_alias_callee_invalidates_original() {
    std::optional<int> opt = 1;
    auto& alias = opt;
    clear_std_opt_ref(alias);
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_ref_alias_cached_bool_invalidated(std::optional<int> opt) {
    auto& alias = opt;
    bool ok = opt.has_value();
    alias.reset();
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_expected_ref_alias_unexpected_assign() {
    std::expected<int, int> exp = 1;
    auto& alias = exp;
    alias = std::unexpected(7);
    return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_expected_const_ref_original_unexpected() {
    std::expected<int, int> exp = 1;
    const auto& alias = exp;
    exp = std::unexpected(7);
    return *alias;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_member_ref_alias_reset() {
    OptBox b;
    b.opt = 1;
    auto& alias = b.opt;
    alias.reset();
    return *b.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_member_ref_box_mutated() {
    OptBox b;
    b.opt = 1;
    auto& alias = b.opt;
    mutate_opt_box(b);
    return *alias;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_conditional_ref_alias_reset(bool cond) {
    std::optional<int> a = 1;
    std::optional<int> b = 2;
    auto& alias = cond ? a : b;
    alias.reset();
    return *a;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_conditional_ref_alias_original_reset(bool cond) {
    std::optional<int> a = 1;
    std::optional<int> b = 2;
    const auto& alias = cond ? a : b;
    a.reset();
    return *alias;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_ptr_escape_reset() {
    std::optional<int> opt = 1;
    auto* p = &opt;
    p->reset();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_ptr_escape_callee_clear() {
    std::optional<int> opt = 1;
    auto* p = &opt;
    clear_std_opt_ptr(p);
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_ptr_rebound_detaches_ref(std::optional<int>* op1, std::optional<int>* op2) {
    auto& r = *op1;
    op1 = op2;
    if (op1 && *op1) {
        return *r;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_unknown_ref_unchecked() {
    auto& alias = get_unknown_opt_ref();
    return *alias;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases: optional/expected reference aliases (must NOT warn)
int good_opt_ref_alias_checks(std::optional<int> opt, std::expected<int, int> exp) {
    int sum = 0;

    {
        auto& alias = opt;
        if (alias) {
            sum += *opt;
        }
    }
    {
        const auto& alias = opt;
        if (alias.has_value()) {
            sum += *opt;
        }
    }
    {
        const auto& alias = opt;
        if (opt) {
            sum += *alias;
        }
    }
    {
        std::optional<int> local;
        auto& r1 = local;
        auto& r2 = r1;
        r2.emplace(42);
        sum += *local;
    }
    {
        auto& alias = opt;
        bool ok = alias.has_value();
        if (ok) {
            sum += *opt;
        }
    }
    {
        const auto& alias = exp;
        if (alias) {
            sum += *exp;
        }
    }
    {
        OptBox b;
        auto& alias = b.opt;
        if (alias) {
            sum += *b.opt;
        }
    }
    {
        const auto& temp = std::make_optional(5);
        sum += *temp;
    }
    return sum;
}

// Positive cases: invalidated cached boolean predicates (must warn)
int bad_cached_bool_mutated_by_ref(std::optional<int> opt) {
    bool ok = opt.has_value();
    force_true(ok);
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_cached_bool_mutated_by_ptr(std::optional<int> opt) {
    bool ok = opt.has_value();
    force_true_ptr(&ok);
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_cached_bool_mutated_by_void_ptr(std::optional<int> opt) {
    bool ok = opt.has_value();
    force_true_void_ptr(&ok);
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_cached_bool_mutated_by_addressof(std::optional<int> opt) {
    bool ok = opt.has_value();
    force_true_ptr(std::addressof(ok));
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_cached_bool_expected_mutated_by_ref(std::expected<int, int> exp) {
    bool ok = exp.has_value();
    force_true(ok);
    if (ok) {
        return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_cached_bool_mutated_by_lambda_ref(std::optional<int> opt) {
    bool ok = opt.has_value();
    auto mutate = [&ok]() { ok = true; };
    mutate();
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_cached_bool_mutated_by_lambda_default_ref(std::optional<int> opt) {
    bool ok = opt.has_value();
    auto mutate = [&]() { ok = true; };
    mutate();
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_cached_bool_mutated_by_lambda_late_assign(std::optional<int> opt) {
    bool ok = false;
    auto mutate = [&ok]() { ok = true; };
    ok = opt.has_value();
    mutate();
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_cached_bool_mutated_by_local_ref(std::optional<int> opt) {
    bool ok = opt.has_value();
    bool& rok = ok;
    rok = true;
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_cached_bool_mutated_by_local_ptr(std::optional<int> opt) {
    bool ok = opt.has_value();
    bool* pok = &ok;
    *pok = true;
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_cached_bool_mutated_by_compound_assign(std::optional<int> opt) {
    bool ok = opt.has_value();
    ok |= true;
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

// Negative cases: read-only bool observation & re-assignment (must NOT warn)
int good_cached_bool_const_ref_and_ptr(std::optional<int> opt) {
    bool ok = opt.has_value();
    read_const_bool_ref(ok);
    read_const_bool_ptr(&ok);
    read_const_bool_ptr(std::addressof(ok));
    const bool& cref = ok;
    const bool* cptr = &ok;
    (void)cref;
    (void)cptr;
    auto by_val = [ok]() { return ok; };
    (void)by_val();
    if (ok) {
        return *opt;
    }
    return 0;
}

int good_cached_bool_const_var_lambda_ref(std::optional<int> opt) {
    const bool ok = opt.has_value();
    auto reader = [&ok]() { return ok; };
    (void)reader();
    if (ok) {
        return *opt;
    }
    return 0;
}

int good_cached_bool_reassigned_after_force_true(std::optional<int> opt) {
    bool ok = opt.has_value();
    force_true(ok);
    ok = opt.has_value();
    if (ok) {
        return *opt;
    }
    return 0;
}

// Positive cases: ordinary & implicit by-ref optional/expected lambda captures (must warn)
template <typename F>
void invoke_opt_cb(F&& f) {
    f();
}

int bad_opt_lambda_explicit_ref_reset() {
    std::optional<int> opt = 1;
    auto clear = [&opt] { opt.reset(); };
    clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_lambda_default_ref_reset() {
    std::optional<int> opt = 1;
    auto clear = [&] { opt.reset(); };
    clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_lambda_ref_holder_reset() {
    OptBox holder;
    holder.opt = 1;
    auto clear = [&holder] { holder.opt.reset(); };
    clear();
    return *holder.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_lambda_ref_holder_late_init_reset() {
    OptBox holder;
    auto clear = [&holder] { holder.opt.reset(); };
    holder.opt = 1;
    clear();
    return *holder.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_lambda_ref_alias_reset() {
    std::optional<int> opt = 1;
    auto& alias = opt;
    auto clear = [&alias] { alias.reset(); };
    clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_expected_lambda_ref_unexpected() {
    std::expected<int, int> exp = 1;
    auto fail = [&exp] { exp = std::unexpected(7); };
    fail();
    return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_lambda_ref_passed_to_helper() {
    std::optional<int> opt = 1;
    auto clear = [&opt] { opt.reset(); };
    invoke_opt_cb(clear);
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

struct OptMemberLambda {
    std::optional<int> opt;
    int bad_reset() {
        opt = 1;
        auto clear = [this] { opt.reset(); };
        clear();
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
};

// Negative cases: const/by-value optional lambda captures (must NOT warn)
int good_opt_lambda_const_ref_capture() {
    const std::optional<int> opt = 1;
    auto f = [&opt] { return *opt; };
    (void)f();
    return *opt;
}

int good_opt_lambda_const_default_ref_capture() {
    const std::optional<int> opt = 1;
    auto f = [&] { return *opt; };
    (void)f();
    return *opt;
}

int good_opt_lambda_by_value_capture() {
    std::optional<int> opt = 1;
    auto f = [opt] { return opt.has_value(); };
    (void)f();
    return *opt;
}

int good_opt_lambda_const_ref_alias_capture() {
    std::optional<int> opt = 1;
    const auto& cref = opt;
    auto f = [&cref] { return cref.has_value(); };
    (void)f();
    return *opt;
}

// Nested optional/expected value wrapping vs engagement-preserving copy/converting construction.
// Negative cases (must NOT warn)
bool good_nested_std_optional_wraps_empty() {
    std::optional<int> inner;
    std::optional<std::optional<int>> outer(inner);
    return outer->has_value();
}

bool good_nested_std_optional_copy_init_and_assign() {
    std::optional<int> inner;
    std::optional<std::optional<int>> outer1 = inner;
    std::optional<std::optional<long>> outer2(inner);
    std::optional<std::optional<int>> outer3;
    outer3 = inner;
    return outer1->has_value() || outer2->has_value() || outer3->has_value();
}

bool good_expected_wrapping_empty_optional_and_expected() {
    std::optional<int> inner_opt;
    std::expected<std::optional<int>, int> exp_opt(inner_opt);
    std::expected<int, int> inner_exp = std::unexpected(1);
    std::expected<std::expected<int, int>, int> exp_exp(inner_exp);
    return exp_opt->has_value() || exp_exp->has_value();
}

bool good_stub_nested_optional_and_expected_guarded() {
    TestOptional<int> inner;
    TestOptional<TestOptional<int>> outer_opt(inner);
    TestExpected<TestOptional<int>, int> outer_exp(inner);
    bool res = false;
    if (outer_opt.has_value()) {
        res = res || outer_opt->has_value();
    }
    if (outer_exp.has_value()) {
        res = res || outer_exp->has_value();
    }
    return res;
}

bool bad_stub_nested_optional_and_expected_unguarded() {
    TestOptional<int> inner;
    TestOptional<TestOptional<int>> outer_opt(inner);
    TestExpected<TestOptional<int>, int> outer_exp(inner);
    bool a = outer_opt->has_value();  // expected-warning {{unchecked dereference of optional/expected value}}
    bool b = outer_exp->has_value();  // expected-warning {{unchecked dereference of optional/expected value}}
    return a || b;
}

long good_converting_engaged_std_optional() {
    std::optional<int> a = 42;
    std::optional<long> b(a);
    return *b;
}

// Positive cases (must warn)
int bad_copy_empty_std_optional() {
    std::optional<int> a;
    std::optional<int> b(a);
    return *b;  // expected-warning {{unchecked dereference of optional/expected value}}
}

long bad_converting_empty_std_optional() {
    std::optional<int> a;
    std::optional<long> b(a);
    return *b;  // expected-warning {{unchecked dereference of optional/expected value}}
}

long bad_converting_assign_empty_std_optional() {
    std::optional<int> a;
    std::optional<long> b = 5L;
    b = a;
    return *b;  // expected-warning {{unchecked dereference of optional/expected value}}
}

long bad_converting_empty_std_expected() {
    std::expected<int, int> a = std::unexpected(1);
    std::expected<long, long> b(a);
    return *b;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_nested_std_optional_inner_deref() {
    std::optional<int> inner;
    std::optional<std::optional<int>> outer(inner);
    return **outer;  // expected-warning {{unchecked dereference of optional/expected value}}
}

bool bad_nested_std_optional_nullopt_outer() {
    std::optional<std::optional<int>> outer(std::nullopt);
    return outer->has_value();  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Mutating overloaded member operators & mutable rvalue-reference escape invalidation.
struct OptHolder {
    std::optional<int> opt;
    int arr[2] = {};

    OptHolder& operator+=(int) {
        opt.reset();
        return *this;
    }
    void operator()() { opt.reset(); }
    int& operator[](int i) { return arr[i]; }
    const int& operator[](int i) const { return arr[i]; }
    bool operator==(const OptHolder& o) const { return opt == o.opt; }

    int bad_self_assign(const OptHolder& empty) {
        opt.emplace(1);
        *this = empty;
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
};

struct OuterOptHolder {
    OptHolder inner;
};

struct PairOptHolder {
    OptHolder a;
    OptHolder b;
};

struct OptRrefConsumer {
    explicit OptRrefConsumer(std::optional<int>&& o);
};

void clear_std_opt_rref(std::optional<int>&& o);
void clear_std_exp_rref(std::expected<int, int>&& e);
void consume_opt_holder_rref(OptHolder&& h);
void read_const_opt_rref(const std::optional<int>&& o);
void read_const_holder_rref(const OptHolder&& h);
void force_true_rref(bool&& b);

// Positive cases: mutating member operators on non-optional records (must warn)
int bad_holder_copy_assign_invalidates_opt() {
    OptHolder h;
    h.opt.emplace(1);
    OptHolder empty;
    h = empty;
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_holder_plus_assign_invalidates_opt() {
    OptHolder h;
    h.opt.emplace(1);
    h += 1;
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_holder_call_op_invalidates_opt() {
    OptHolder h;
    h.opt.emplace(1);
    h();
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_holder_nonconst_subscript_invalidates_opt() {
    OptHolder h;
    h.opt.emplace(1);
    (void)h[0];
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_holder_nested_field_assign_invalidates_opt() {
    OuterOptHolder oh;
    oh.inner.opt.emplace(1);
    OptHolder empty;
    oh.inner = empty;
    return *oh.inner.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases: const member operators & unmodified operands (must NOT warn)
int good_holder_const_ops_preserve_opt() {
    OptHolder h;
    h.opt.emplace(1);
    OptHolder empty;
    (void)(h == empty);
    (void)(h != empty);
    const OptHolder& ch = h;
    (void)ch[0];
    return *h.opt;
}

int good_holder_copy_assign_preserves_rhs_opt() {
    OptHolder src;
    src.opt.emplace(2);
    OptHolder dst;
    dst = src;
    return *src.opt;
}

int good_holder_sibling_field_preserved() {
    PairOptHolder p;
    p.a.opt.emplace(1);
    p.b.opt.emplace(2);
    OptHolder empty;
    p.a = empty;
    return *p.b.opt;
}

// Positive cases: mutable rvalue-reference escapes (must warn)
int bad_opt_mutable_rref_move() {
    std::optional<int> opt = 1;
    clear_std_opt_rref(std::move(opt));
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_mutable_rref_static_cast() {
    std::optional<int> opt = 1;
    clear_std_opt_rref(static_cast<std::optional<int>&&>(opt));
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_expected_mutable_rref_move() {
    std::expected<int, int> exp = 1;
    clear_std_exp_rref(std::move(exp));
    return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_holder_mutable_rref_move() {
    OptHolder h;
    h.opt.emplace(1);
    consume_opt_holder_rref(std::move(h));
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_holder_move_ctor_invalidates_src() {
    OptHolder h;
    h.opt.emplace(1);
    OptHolder h2(std::move(h));
    (void)h2;
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_holder_move_assign_invalidates_src() {
    OptHolder src;
    src.opt.emplace(1);
    OptHolder dst;
    dst = std::move(src);
    return *src.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_rref_ctor_consumer() {
    std::optional<int> opt = 1;
    OptRrefConsumer c(std::move(opt));
    (void)c;
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_cached_bool_mutable_rref(std::optional<int> opt) {
    bool ok = opt.has_value();
    force_true_rref(std::move(ok));
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

// Negative cases: const rvalue-reference & std::optional move ctor (must NOT warn)
int good_opt_const_rref_move() {
    std::optional<int> opt = 1;
    read_const_opt_rref(std::move(opt));
    return *opt;
}

int good_holder_const_rref_move() {
    OptHolder h;
    h.opt.emplace(1);
    read_const_holder_rref(std::move(h));
    return *h.opt;
}

int good_std_opt_move_ctor_preserves_src() {
    std::optional<int> opt = 1;
    std::optional<int> opt2(std::move(opt));
    (void)opt2;
    return *opt;
}

// Erased callables (std::function / move_only_function / FunctionRef / std::ref /
// custom const-operator() functors / function pointers) capturing escaped optionals.
struct SimpleFunctionRef {
    void* obj;
    void (*fn)(void*);

    template <typename F>
    explicit SimpleFunctionRef(F& f)
        : obj(&f), fn([](void* p) { (*static_cast<F*>(p))(); }) {}

    void operator()() const { fn(obj); }
};

struct OptRefConstFunctor {
    std::optional<int>& target;
    void operator()() const { target.reset(); }
};

struct OptPtrConstFunctor {
    std::optional<int>* target;
    void operator()() const { target->reset(); }
};

struct HolderRefConstFunctor {
    OptHolder& target;
    void operator()() const { target.opt.reset(); }
};

struct HolderPtrConstFunctor {
    OptHolder* target;
    void operator()() const { target->opt.reset(); }
};

struct OptCtorConstFunctor {
    std::optional<int>& target;
    explicit OptCtorConstFunctor(std::optional<int>& t) : target(t) {}
    void operator()() const { target.reset(); }
};

struct HolderPtrCtorConstFunctor {
    OptHolder* target;
    explicit HolderPtrCtorConstFunctor(OptHolder* t) : target(t) {}
    void operator()() const { target->opt.reset(); }
};

struct MutOptFunctor {
    std::optional<int>& target;
    void operator()() { target.reset(); }
};

struct ConstOptRefFunctor {
    const std::optional<int>& target;
    bool operator()() const { return target.has_value(); }
};

struct ConstOptPtrFunctor {
    const std::optional<int>* target;
    bool operator()() const { return target->has_value(); }
};

struct ConstOptCtorFunctor {
    const std::optional<int>& target;
    explicit ConstOptCtorFunctor(const std::optional<int>& t) : target(t) {}
    bool operator()() const { return target.has_value(); }
};

struct ConstExecutor {
    void invoke(const std::function<void()>& f) const { f(); }
};

struct ConstHolderViewPtr {
    const OptHolder* p;
    const OptHolder& operator*() const { return *p; }
    const OptHolder* operator->() const { return p; }
};

void run_std_function(const std::function<void()>& f);
void noop_free_fn();
std::optional<int> g_erased_opt;
std::optional<int>* g_erased_opt_ptr = nullptr;
void clear_g_erased_opt_ptr();

// Positive cases: erased callables & const operator() functors (must warn)
int bad_opt_std_function_ref_reset() {
    std::optional<int> opt;
    std::function<void()> clear = [&opt] { opt.reset(); };
    opt.emplace(1);
    clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_std_function_explicit_call_op() {
    std::optional<int> opt;
    std::function<void()> clear;
    clear = [&opt] { opt.reset(); };
    opt.emplace(1);
    clear.operator()();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

#if defined(__cpp_lib_move_only_function) && __cpp_lib_move_only_function >= 202110L
int bad_opt_move_only_function_reset() {
    std::optional<int> opt;
    std::move_only_function<void()> clear = [&opt] { opt.reset(); };
    opt.emplace(1);
    clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_move_only_function_const_reset() {
    std::optional<int> opt;
    std::move_only_function<void() const> clear = [&opt] { opt.reset(); };
    opt.emplace(1);
    clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}
#endif

int bad_opt_function_ref_reset() {
    std::optional<int> opt;
    auto lam = [&opt] { opt.reset(); };
    SimpleFunctionRef clear(lam);
    opt.emplace(1);
    clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_holder_std_function_ref_reset() {
    OptHolder h;
    std::function<void()> clear = [&h] { h.opt.reset(); };
    h.opt.emplace(1);
    clear();
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_nested_holder_std_function_ref_reset() {
    OuterOptHolder oh;
    std::function<void()> clear = [&oh] { oh.inner.opt.reset(); };
    oh.inner.opt.emplace(1);
    clear();
    return *oh.inner.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

struct OptMemberStdFunction {
    std::optional<int> opt;
    int bad_reset() {
        std::function<void()> clear = [this] { opt.reset(); };
        opt.emplace(1);
        clear();
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
};

int bad_expected_std_function_ref_unexpected() {
    std::expected<int, int> exp = std::unexpected(0);
    std::function<void()> fail = [&exp] { exp = std::unexpected(9); };
    exp = 1;
    fail();
    return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_cached_bool_std_function_ref_mutate(std::optional<int> opt) {
    bool ok = false;
    std::function<void()> mutate = [&ok] { ok = true; };
    ok = opt.has_value();
    mutate();
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_global_opt_std_function_reset() {
    std::function<void()> clear = [] { g_erased_opt.reset(); };
    g_erased_opt.emplace(1);
    clear();
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_ref_const_functor_reset() {
    std::optional<int> opt;
    OptRefConstFunctor clear{opt};
    opt.emplace(1);
    clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_ptr_const_functor_reset() {
    std::optional<int> opt;
    OptPtrConstFunctor clear{&opt};
    opt.emplace(1);
    clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_holder_ref_const_functor_reset() {
    OptHolder h;
    HolderRefConstFunctor clear{h};
    h.opt.emplace(1);
    clear();
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_holder_ptr_const_functor_reset() {
    OptHolder h;
    HolderPtrConstFunctor clear{&h};
    h.opt.emplace(1);
    clear();
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_ctor_const_functor_reset() {
    std::optional<int> opt;
    OptCtorConstFunctor clear(opt);
    opt.emplace(1);
    clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_holder_ptr_ctor_const_functor_reset() {
    OptHolder h;
    HolderPtrCtorConstFunctor clear(&h);
    h.opt.emplace(1);
    clear();
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_std_ref_captured_by_value() {
    std::optional<int> opt;
    auto r = std::ref(opt);
    std::function<void()> clear = [r] { r.get().reset(); };
    opt.emplace(1);
    clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_holder_std_ref_captured_by_value() {
    OptHolder h;
    auto r = std::ref(h);
    std::function<void()> clear = [r] { r.get().opt.reset(); };
    h.opt.emplace(1);
    clear();
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_std_ref_wrapping_mut_functor() {
    std::optional<int> opt;
    MutOptFunctor mf{opt};
    auto clear = std::ref(mf);
    opt.emplace(1);
    clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_std_ref_direct_reset() {
    std::optional<int> opt;
    auto r = std::ref(opt);
    opt.emplace(1);
    r.get().reset();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_std_bind_member_reset() {
    std::optional<int> opt;
    auto clear = std::bind(&std::optional<int>::reset, &opt);
    opt.emplace(1);
    clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_fn_ptr_via_global_ptr() {
    std::optional<int> opt;
    g_erased_opt_ptr = &opt;
    void (*fp)() = &clear_g_erased_opt_ptr;
    opt.emplace(1);
    fp();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_std_function_passed_to_helper() {
    std::optional<int> opt;
    std::function<void()> clear = [&opt] { opt.reset(); };
    opt.emplace(1);
    run_std_function(clear);
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_std_function_via_std_invoke() {
    std::optional<int> opt;
    std::function<void()> clear = [&opt] { opt.reset(); };
    opt.emplace(1);
    std::invoke(clear);
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_std_function_via_const_executor() {
    std::optional<int> opt;
    std::function<void()> clear = [&opt] { opt.reset(); };
    opt.emplace(1);
    ConstExecutor ex;
    ex.invoke(clear);
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_ptr_param_by_value_in_std_function(std::optional<int>* p) {
    std::function<void()> clear = [p] { p->reset(); };
    if (p && p->has_value()) {
        clear();
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

// Negative cases: unescaped optionals, const captures/functors, pure const operators (must NOT warn)
int good_unescaped_opt_across_erased_callbacks() {
    std::optional<int> opt = 1;
    std::function<void()> noop = [] {};
    noop();
    auto lam = [] {};
    SimpleFunctionRef ref(lam);
    ref();
    void (*fp)() = &noop_free_fn;
    fp();
    return *opt;
}

int good_unescaped_sibling_opt_across_std_function() {
    std::optional<int> escaped;
    std::optional<int> safe = 2;
    std::function<void()> clear = [&escaped] { escaped.reset(); };
    escaped.emplace(1);
    clear();
    return *safe;
}

int good_const_and_by_value_captures_in_std_function() {
    const std::optional<int> copt = 1;
    std::function<int()> read_const = [&copt] { return *copt; };
    (void)read_const();

    std::optional<int> vopt = 2;
    std::function<bool()> read_val = [vopt] { return vopt.has_value(); };
    (void)read_val();

    auto cref = std::cref(vopt);
    std::function<bool()> read_cref = [cref] { return cref.get().has_value(); };
    (void)read_cref();

    return *copt + *vopt;
}

int good_const_ref_and_ptr_functors_preserve_opt() {
    std::optional<int> opt = 1;
    ConstOptRefFunctor f1{opt};
    ConstOptPtrFunctor f2{&opt};
    ConstOptCtorFunctor f3(opt);
    (void)f1();
    (void)f2();
    (void)f3();
    return *opt;
}

int good_pure_const_ops_preserve_escaped_opt() {
    OptHolder h;
    std::function<void()> clear = [&h] { h.opt.reset(); };
    h.opt.emplace(1);

    // Default/nullptr std::function construction and pure observers preserve engagement.
    std::function<void()> empty_fn;
    std::function<void()> null_fn(nullptr);
    (void)empty_fn;
    (void)null_fn;
    (void)static_cast<bool>(clear);
    (void)(clear == nullptr);

    // Pure std:: comparisons and observers preserve escaped optionals.
    (void)(h.opt == std::optional<int>(1));
    (void)(h.opt != std::optional<int>(2));
    const std::string s1 = "abc";
    const std::string s2 = "abd";
    (void)(s1 == s2);
    (void)(s1 < s2);
    (void)s1[0];
    const std::vector<int> v = {1, 2};
    (void)v[0];
    (void)(v.cbegin() == v.cend());
    const std::unique_ptr<int> up;
    (void)(up == nullptr);

    // Repeated non-const dereference of an escaped optional must not self-invalidate.
    int a = *h.opt;
    int b = *h.opt;
    return a + b;
}

int good_rechecked_after_std_function() {
    std::optional<int> opt;
    std::function<void()> clear = [&opt] { opt.reset(); };
    opt.emplace(1);
    clear();
    if (opt.has_value()) {
        return *opt;
    }
    return 0;
}

int bad_const_ref_param_across_std_function(const std::optional<int>& opt,
                                            const std::function<int(int)>& transform) {
    if (opt.has_value()) {
        int x = transform(*opt);
        return x + *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int good_local_const_ref_across_std_function(const std::function<int(int)>& transform) {
    std::optional<int> local = 1;
    const std::optional<int>& opt = local;
    int x = transform(*opt);
    return x + *opt;
}

// Pointer increment/decrement & compound pointer arithmetic invalidation.
struct OptPtrCursor {
    std::optional<int>* p;
    OptHolder* hp;

    int bad_member_ptr_preinc() {
        if (p->has_value()) {
            ++p;
            return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
        return 0;
    }
};

struct OptPtrIter {
    std::optional<int>* ptr;
    OptPtrIter& operator++() {
        ++ptr;
        return *this;
    }
    OptPtrIter operator++(int) {
        OptPtrIter old = *this;
        ++ptr;
        return old;
    }
    OptPtrIter& operator--() {
        --ptr;
        return *this;
    }
    OptPtrIter& operator+=(std::ptrdiff_t n) {
        ptr += n;
        return *this;
    }
};

// Positive cases: pointer ++/--, +=/-=, pointer aliases, cached bools, iterator ops (must warn)
int bad_opt_ptr_preinc(std::optional<int>* p) {
    if (p->has_value()) {
        ++p;
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_ptr_postinc(std::optional<int>* p) {
    if (p->has_value()) {
        (void)p++;
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_ptr_predec(std::optional<int>* p) {
    if (p->has_value()) {
        --p;
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_ptr_postdec(std::optional<int>* p) {
    if (p->has_value()) {
        (void)p--;
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_ptr_add_assign(std::optional<int>* p) {
    if (p->has_value()) {
        p += 1;
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_ptr_sub_assign(std::optional<int>* p) {
    if (p->has_value()) {
        p -= 1;
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_ptr_inline_preinc_deref(std::optional<int>* p) {
    if (p->has_value()) {
        return **(++p);  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_const_opt_ptr_preinc(const std::optional<int>* p) {
    if (p->has_value()) {
        ++p;
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_expected_ptr_preinc(std::expected<int, int>* p) {
    if (p->has_value()) {
        ++p;
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_holder_ptr_preinc(OptHolder* hp) {
    if (hp->opt.has_value()) {
        ++hp;
        return *hp->opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_holder_ptr_add_assign(OptHolder* hp) {
    if (hp->opt.has_value()) {
        hp += 1;
        return *hp->opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_cursor_field_ptr_preinc(OptPtrCursor c) {
    if (c.p->has_value()) {
        ++c.p;
        return **c.p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_cursor_holder_ptr_preinc(OptPtrCursor c) {
    if (c.hp->opt.has_value()) {
        ++c.hp;
        return *c.hp->opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_ptr_cached_bool_preinc(std::optional<int>* p) {
    bool ok = p->has_value();
    ++p;
    if (ok) {
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_holder_ptr_cached_bool_add_assign(OptHolder* hp) {
    bool ok = hp->opt.has_value();
    hp += 1;
    if (ok) {
        return *hp->opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_ptr_preinc_detaches_ref(std::optional<int>* p) {
    auto& r = *p;
    ++p;
    if (p->has_value()) {
        return *r;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_ptr_ref_alias_preinc(std::optional<int>* p) {
    std::optional<int>*& rp = p;
    if (p->has_value()) {
        ++rp;
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_ptr_ref_alias_stays_linked_after_inc(std::optional<int>* p) {
    std::optional<int>*& rp = p;
    ++p;
    if (rp->has_value()) {
        ++p;
        return **rp;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_ptr_double_ptr_preinc(std::optional<int>* p) {
    std::optional<int>** pp = &p;
    if (p->has_value()) {
        ++(*pp);
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_array_iter_preinc(std::array<std::optional<int>, 2>& arr) {
    auto it = arr.begin();
    if (it->has_value()) {
        ++it;
        return **it;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_overloaded_iter_ops(OptPtrIter it) {
    int sum = 0;
    if (it.ptr->has_value()) {
        ++it;
        sum += **it.ptr;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (it.ptr->has_value()) {
        (void)it++;
        sum += **it.ptr;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (it.ptr->has_value()) {
        --it;
        sum += **it.ptr;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (it.ptr->has_value()) {
        it += 1;
        sum += **it.ptr;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_overloaded_iter_detaches_ptr_field_ref(OptPtrIter it) {
    auto& r = *it.ptr;
    ++it;
    if (it.ptr->has_value()) {
        return *r;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

// Negative cases: non-pointer ++/--, unrelated pointers, re-checked pointers (must NOT warn)
int good_opt_ptr_unrelated_inc_and_non_ptr(std::optional<int>* p,
                                           std::optional<int>* q,
                                           int* ip) {
    int i = 0;
    if (p->has_value()) {
        ++i;
        i--;
        ++q;
        q += 1;
        ++ip;
        ip -= 1;
        return **p + i;
    }
    return 0;
}

int good_opt_ptr_rechecked_after_inc(std::optional<int>* p) {
    if (p->has_value()) {
        ++p;
        if (p->has_value()) {
            return **p;
        }
    }
    return 0;
}

int good_opt_ptr_inc_does_not_mutate_escaped_local() {
    std::optional<int> opt = 1;
    std::optional<int>* p = &opt;
    int arr[2] = {1, 2};
    int* ip = arr;
    ++p;
    ++ip;
    (void)p;
    (void)ip;
    return *opt;
}

int good_cursor_sibling_ptr_preserved(OptPtrCursor c) {
    if (c.p->has_value() && c.hp->opt.has_value()) {
        ++c.hp;
        return **c.p;
    }
    return 0;
}

// Destructor side effects (RAII guards & temporary/delete dtors).
struct OptResetGuard {
    std::optional<int>& target;
    ~OptResetGuard() { target.reset(); }
};

struct OptCtorResetGuard {
    std::optional<int>& target;
    explicit OptCtorResetGuard(std::optional<int>& t) : target(t) {}
    ~OptCtorResetGuard() { target.reset(); }
};

struct OptPtrResetGuard {
    std::optional<int>* target;
    ~OptPtrResetGuard() { target->reset(); }
};

struct HolderRefResetGuard {
    OptHolder& target;
    ~HolderRefResetGuard() { target.opt.reset(); }
};

struct HolderPtrResetGuard {
    OptHolder* target;
    ~HolderPtrResetGuard() { target->opt.reset(); }
};

struct ExpResetGuard {
    std::expected<int, int>& target;
    ~ExpResetGuard() { target = std::unexpected(1); }
};

struct BoolFlipGuard {
    bool& flag;
    ~BoolFlipGuard() { flag = true; }
};

struct GlobalOptResetGuard {
    ~GlobalOptResetGuard() { g_erased_opt.reset(); }
};

struct WrappedResetGuard {
    OptResetGuard inner;
};

template <typename F>
struct ScopeExitGuard {
    F fn;
    ~ScopeExitGuard() { fn(); }
};

struct NonTrivialUnrelatedObj {
    int x = 0;
    ~NonTrivialUnrelatedObj() { x = -1; }
};

struct ReadOnlyOptGuard {
    const std::optional<int>& target;
    ~ReadOnlyOptGuard() { (void)target.has_value(); }
};

struct ReadOnlyOptCtorGuard {
    const std::optional<int>& target;
    explicit ReadOnlyOptCtorGuard(const std::optional<int>& t) : target(t) {}
    ~ReadOnlyOptCtorGuard() { (void)target.has_value(); }
};

struct ReadOnlyOptPtrGuard {
    const std::optional<int>* target;
    ~ReadOnlyOptPtrGuard() { (void)target->has_value(); }
};

// Positive cases: RAII destructor side effects invalidating engagement (must warn)
int bad_raii_guard_ref_reset() {
    std::optional<int> opt;
    {
        OptResetGuard guard{opt};
        opt.emplace(1);
    }
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_raii_ctor_guard_ref_reset() {
    std::optional<int> opt;
    {
        OptCtorResetGuard guard(opt);
        opt.emplace(1);
    }
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_raii_temp_guard_reset() {
    std::optional<int> opt;
    opt.emplace(1);
    (void)OptResetGuard{opt};
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_raii_ptr_guard_reset() {
    std::optional<int> opt;
    {
        OptPtrResetGuard guard{&opt};
        opt.emplace(1);
    }
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_raii_holder_ref_guard_reset() {
    OptHolder h;
    {
        HolderRefResetGuard guard{h};
        h.opt.emplace(1);
    }
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_raii_holder_ptr_guard_reset() {
    OptHolder h;
    {
        HolderPtrResetGuard guard{&h};
        h.opt.emplace(1);
    }
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_raii_global_guard_reset() {
    {
        GlobalOptResetGuard guard;
        g_erased_opt.emplace(1);
    }
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_raii_expected_guard_reset() {
    std::expected<int, int> exp = std::unexpected(0);
    {
        ExpResetGuard guard{exp};
        exp = 42;
    }
    return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_raii_bool_guard_flip(std::optional<int> opt) {
    bool ok = false;
    {
        BoolFlipGuard guard{ok};
        ok = opt.has_value();
    }
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_raii_wrapped_default_dtor_guard() {
    std::optional<int> opt;
    {
        WrappedResetGuard guard{OptResetGuard{opt}};
        opt.emplace(1);
    }
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_raii_scope_exit_lambda_guard() {
    std::optional<int> opt;
    {
        ScopeExitGuard guard{[&opt] { opt.reset(); }};
        opt.emplace(1);
    }
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_raii_delete_guard_reset() {
    std::optional<int> opt;
    auto* guard = new OptResetGuard{opt};
    opt.emplace(1);
    delete guard;
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_raii_break_runs_dtor() {
    std::optional<int> opt;
    for (int i = 0; i < 1; ++i) {
        OptResetGuard guard{opt};
        opt.emplace(1);
        break;
    }
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases: benign/unrelated/const dtors & re-checked optionals (must NOT warn)
int good_raii_local_other_opt_dtor() {
    std::optional<int> opt;
    {
        std::optional<int> other;
        opt.emplace(1);
        (void)other;
    }
    return *opt;
}

int good_raii_global_with_harmless_std_dtors() {
    {
        std::string tmp = "hello";
        std::optional<std::string> other_opt = tmp;
        g_erased_opt.emplace(1);
        (void)other_opt;
    }
    return *g_erased_opt;
}

int good_raii_unrelated_nontrivial_obj_unescaped_opt(std::optional<int> opt) {
    if (opt.has_value()) {
        {
            NonTrivialUnrelatedObj unrelated;
            (void)unrelated;
        }
        return *opt;
    }
    return 0;
}

int good_raii_readonly_const_guards() {
    std::optional<int> opt;
    {
        ReadOnlyOptGuard g1{opt};
        ReadOnlyOptCtorGuard g2(opt);
        ReadOnlyOptPtrGuard g3{&opt};
        opt.emplace(1);
        (void)g1;
        (void)g2;
        (void)g3;
    }
    return *opt;
}

int good_raii_unescaped_sibling_preserved() {
    std::optional<int> escaped;
    std::optional<int> safe;
    {
        OptResetGuard guard{escaped};
        escaped.emplace(1);
        safe.emplace(2);
    }
    return *safe;
}

int good_raii_rechecked_after_scope_exit() {
    std::optional<int> opt;
    {
        OptResetGuard guard{opt};
        opt.emplace(1);
    }
    if (opt.has_value()) {
        return *opt;
    }
    return 0;
}

// ============================================================================
// 8f. Optional/expected CFG propagation into local exception handlers
// ============================================================================

void opt_may_throw();
int opt_may_throw_int();
void opt_may_throw_mutating(std::optional<int>& o);
void opt_noexcept_helper() noexcept;
[[noreturn]] void opt_noreturn_throwing();
[[noreturn]] void opt_noreturn_noexcept() noexcept;

struct ThrowingVal {
    int x;
    ThrowingVal(int v) : x(v) {
        if (v < 0) throw 1;
    }
};

struct ConstThrowingObj {
    void may_throw() const;
};

// Positive cases (must warn)
int bad_try_throw_caught_empty() {
    std::optional<int> opt;
    try {
        throw 1;
    } catch (...) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

int bad_try_throw_skips_later_emplace() {
    std::optional<int> opt;
    try {
        throw 1;
        opt.emplace(1);
    } catch (...) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_try_may_throw_caught_empty() {
    std::optional<int> opt;
    try {
        opt_may_throw();
    } catch (...) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_try_reset_then_may_throw() {
    std::optional<int> opt = 1;
    try {
        opt.reset();
        opt_may_throw();
    } catch (...) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_try_may_throw_mutating_arg() {
    std::optional<int> opt = 1;
    try {
        opt_may_throw_mutating(opt);
    } catch (...) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_try_emplace_arg_throws() {
    std::optional<int> opt;
    try {
        opt.emplace(opt_may_throw_int());
    } catch (...) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return *opt;
}

int bad_try_throwing_emplace_leaves_empty() {
    std::optional<ThrowingVal> opt(std::in_place, 1);
    try {
        opt.emplace(-1);
    } catch (...) {
        return opt->x;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return opt->x;
}

int bad_try_raii_guard_unwinds_on_throw() {
    std::optional<int> opt;
    try {
        OptResetGuard guard{opt};
        opt.emplace(1);
        throw 1;
    } catch (...) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

int bad_try_raii_guard_unwinds_on_const_throw(const ConstThrowingObj& obj) {
    std::optional<int> opt;
    try {
        OptResetGuard guard{opt};
        opt.emplace(1);
        obj.may_throw();
    } catch (...) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_try_noreturn_throwing_caught() {
    std::optional<int> opt;
    try {
        opt_noreturn_throwing();
    } catch (...) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

int bad_try_if_empty_throw_then_may_throw(std::optional<int> opt) {
    try {
        if (!opt) throw 1;
        opt_may_throw();
    } catch (...) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return *opt;
}

int bad_try_nested_catch() {
    std::optional<int> opt;
    try {
        try {
            throw 1;
        } catch (const char*) {
            return 0;
        }
    } catch (...) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

int bad_try_rethrow_caught() {
    std::optional<int> opt;
    try {
        try {
            throw 1;
        } catch (...) {
            throw;
        }
    } catch (...) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

int bad_try_catch_resets_then_fallthrough() {
    std::optional<int> opt = 1;
    try {
        opt_may_throw();
    } catch (...) {
        opt.reset();
    }
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_try_expected_throw_caught_empty() {
    std::expected<int, int> exp = std::unexpected(1);
    try {
        throw 1;
    } catch (...) {
        return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

int bad_try_catch_optional_exception_var() {
    try {
        throw std::optional<int>{};
    } catch (std::optional<int> e) {
        return *e;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

// Negative cases (must NOT warn)
int good_try_engaged_before_may_throw(std::optional<int> opt) {
    if (opt) {
        try {
            opt_may_throw();
        } catch (...) {
            return *opt;
        }
    }
    return 0;
}

int good_try_engaged_before_throw(std::optional<int> opt) {
    if (!opt) return 0;
    try {
        throw 1;
    } catch (...) {
        return *opt;
    }
}

int good_try_emplace_int_then_throw() {
    std::optional<int> opt;
    try {
        opt.emplace(42);
        throw 1;
    } catch (...) {
        return *opt;
    }
}

int good_try_throw_does_not_fallthrough(bool cond) {
    std::optional<int> opt;
    try {
        if (cond) {
            throw 1;
        } else {
            opt.emplace(7);
        }
        return *opt;
    } catch (...) {
        return 0;
    }
}

int good_try_catch_emplaces_before_fallthrough() {
    std::optional<int> opt;
    try {
        opt_may_throw();
        opt.emplace(1);
    } catch (...) {
        opt.emplace(2);
    }
    return *opt;
}

int good_try_noexcept_ops_filter_spurious_eh(std::optional<int> opt) {
    if (!opt) {
        try {
            opt.emplace(42);
            opt_noexcept_helper();
        } catch (...) {
        }
    }
    return *opt;
}

int good_try_noreturn_noexcept_does_not_enter_catch(std::optional<int> opt) {
    try {
        opt_noreturn_noexcept();
    } catch (...) {
        return *opt;
    }
    return 0;
}

// ============================================================================
// 8g. Argument side effects in emplace, value_or, reset, operator=, and ctors
// ============================================================================

struct ClearOptCtor {
    ClearOptCtor(std::optional<int>& o) { o.reset(); }
};

struct ClearOptNothrowCtor {
    ClearOptNothrowCtor(std::optional<int>& o) noexcept { o.reset(); }
};

struct ClearOptPtrCtor {
    ClearOptPtrCtor(std::optional<int>* o) { o->reset(); }
};

struct ClearGlobalOptCtor {
    ClearGlobalOptCtor() { g_erased_opt.reset(); }
};

struct ReadConstOptCtor {
    int v;
    ReadConstOptCtor(const std::optional<int>& o) : v(o.value_or(0)) {}
};

// Positive cases (must warn)
int bad_emplace_ctor_resets_arg() {
    std::optional<int> o = 1;
    std::optional<ClearOptCtor> v;
    v.emplace(o);
    (void)*v;
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_emplace_ptr_ctor_resets_arg() {
    std::optional<int> o = 1;
    std::optional<ClearOptPtrCtor> v;
    v.emplace(&o);
    (void)*v;
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_emplace_ctor_resets_global() {
    g_erased_opt.emplace(1);
    std::optional<ClearGlobalOptCtor> v;
    v.emplace();
    (void)*v;
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_inplace_ctor_resets_arg() {
    std::optional<int> o = 1;
    std::optional<ClearOptCtor> v(std::in_place, o);
    (void)*v;
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_converting_ctor_resets_arg() {
    std::optional<int> o = 1;
    std::optional<ClearOptCtor> v(o);
    (void)*v;
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_expected_emplace_resets_arg() {
    std::optional<int> o = 1;
    std::expected<ClearOptNothrowCtor, int> e = std::unexpected(0);
    e.emplace(o);
    (void)*e;
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_expected_inplace_ctor_resets_arg() {
    std::optional<int> o = 1;
    std::expected<ClearOptCtor, int> e(std::in_place, o);
    (void)*e;
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_assign_ctor_resets_arg() {
    std::optional<int> o = 1;
    std::optional<ClearOptCtor> v;
    v = o;
    (void)*v;
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_value_or_ctor_resets_arg() {
    std::optional<int> o = 1;
    std::optional<ClearOptCtor> v;
    (void)v.value_or(o);
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_reset_destroys_mutating_guard() {
    std::optional<int> o = 1;
    std::optional<OptResetGuard> v;
    v.emplace(o);
    o.emplace(2);
    v.reset();
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_nullopt_assign_destroys_mutating_guard() {
    std::optional<int> o = 1;
    std::optional<OptResetGuard> v;
    v.emplace(o);
    o.emplace(2);
    v = std::nullopt;
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_const_opt_transform_resets_other(const std::optional<int>& c) {
    std::optional<int> o = 1;
    (void)c.transform([&o](int x) {
        o.reset();
        return x;
    });
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_const_opt_transform_resets_global(const std::optional<int>& c) {
    g_erased_opt.emplace(1);
    (void)c.transform([](int x) {
        g_erased_opt.reset();
        return x;
    });
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (must NOT warn)
int good_emplace_const_arg_preserves_arg() {
    const std::optional<int> o = 1;
    std::optional<ReadConstOptCtor> v;
    v.emplace(o);
    return *o + v->v;
}

int good_emplace_unrelated_local_preserved() {
    std::optional<int> safe = 1;
    std::optional<int> o = 1;
    std::optional<ClearOptCtor> v;
    v.emplace(o);
    (void)*v;
    return *safe;
}

int good_opt_move_assign_preserves_src() {
    std::optional<int> a = 1;
    std::optional<int> b;
    b = std::move(a);
    return *a + *b;
}

int good_opt_scalar_emplace_preserves_bool_fact(std::optional<int> opt) {
    bool ok = opt.has_value();
    std::optional<bool> b;
    b.emplace(ok);
    if (ok) return *opt;
    return 0;
}

// ============================================================================
// 8h. Const member calls invalidating escaped places/bools/globals
// ============================================================================

struct ConstRefClearer {
    std::optional<int>& ref;
    void clear() const { ref.reset(); }
};

struct ConstPtrClearer {
    std::optional<int>* ptr;
    void clear() const { ptr->reset(); }
};

struct ConstCtorRefClearer {
    std::optional<int>& ref;
    explicit ConstCtorRefClearer(std::optional<int>& r) : ref(r) {}
    void clear() const { ref.reset(); }
};

struct ConstHolderRefClearer {
    OptHolder& holder;
    void clear() const { holder.opt.reset(); }
};

struct ConstGlobalClearer {
    void clear() const { g_erased_opt.reset(); }
};

struct ConstExpRefClearer {
    std::expected<int, int>& ref;
    void fail() const { ref = std::unexpected(1); }
};

struct ConstBoolRefFlipper {
    bool& flag;
    void flip() const { flag = true; }
};

struct MutableOptFieldHolder {
    mutable std::optional<int> opt;
    void clear() const { opt.reset(); }
};

struct ConstMutatingOps {
    std::optional<int>& ref;
    void operator+=(int) const { ref.reset(); }
    operator int() const {
        ref.reset();
        return 0;
    }
};

struct ConstReadOnlyHolder {
    std::optional<int> opt;
    void inspect() const;
    int bad_self_const_call() const {
        if (opt.has_value()) {
            inspect();
            return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
        return 0;
    }
};

// Positive cases (must warn)
int bad_const_member_resets_stored_ref() {
    std::optional<int> opt;
    ConstRefClearer c{opt};
    opt.emplace(1);
    c.clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_const_member_resets_stored_ptr() {
    std::optional<int> opt;
    ConstPtrClearer c{&opt};
    opt.emplace(1);
    c.clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_const_member_ctor_resets_stored_ref() {
    std::optional<int> opt;
    ConstCtorRefClearer c(opt);
    opt.emplace(1);
    c.clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_const_member_resets_holder_ref() {
    OptHolder h;
    ConstHolderRefClearer c{h};
    h.opt.emplace(1);
    c.clear();
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_const_member_resets_global(const ConstGlobalClearer& c) {
    g_erased_opt.emplace(1);
    c.clear();
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_const_member_resets_expected_ref() {
    std::expected<int, int> exp = std::unexpected(0);
    ConstExpRefClearer c{exp};
    exp = 7;
    c.fail();
    return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_const_member_flips_escaped_bool(std::optional<int> opt) {
    bool ok = false;
    ConstBoolRefFlipper flipper{ok};
    ok = opt.has_value();
    flipper.flip();
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_const_member_resets_mutable_field() {
    MutableOptFieldHolder m;
    m.opt.emplace(1);
    m.clear();
    return *m.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_const_plus_assign_op_resets_ref() {
    std::optional<int> opt;
    ConstMutatingOps c{opt};
    opt.emplace(1);
    c += 1;
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_const_conversion_op_resets_ref() {
    std::optional<int> opt;
    ConstMutatingOps c{opt};
    opt.emplace(1);
    int v = c;
    (void)v;
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (must NOT warn)
int good_const_member_preserves_unescaped_local() {
    std::optional<int> escaped;
    std::optional<int> unescaped = 42;
    ConstRefClearer c{escaped};
    escaped.emplace(1);
    c.clear();
    return *unescaped;
}

int good_const_member_preserves_own_nonmutable_field() {
    ConstReadOnlyHolder h;
    h.opt.emplace(1);
    h.inspect();
    return *h.opt;
}

int good_std_const_observers_preserve_escaped_and_global() {
    std::optional<int> opt;
    ConstRefClearer c{opt};
    opt.emplace(1);
    g_erased_opt.emplace(2);

    std::string s = "hello";
    std::string_view sv = s;
    std::vector<int> vec = {1, 2, 3};
    std::array<int, 2> arr = {4, 5};
    std::unique_ptr<int> up;
    auto cref = std::cref(opt);

    (void)s.size();
    (void)s.empty();
    (void)s.length();
    (void)s.data();
    (void)s.c_str();
    (void)s.substr(0, 2);
    (void)sv.size();
    (void)sv.empty();
    (void)sv.data();
    (void)vec.size();
    (void)vec.empty();
    (void)vec.cbegin();
    (void)vec.cend();
    (void)arr.size();
    (void)arr.empty();
    (void)up.get();
    (void)static_cast<bool>(up);
    (void)cref.get().has_value();
    (void)opt.has_value();
    (void)static_cast<bool>(opt);
    (void)static_cast<bool>(g_erased_opt);
    return *opt + *g_erased_opt + opt.value_or(0);
}

int good_const_member_rechecked_after_clear() {
    std::optional<int> opt;
    ConstRefClearer c{opt};
    opt.emplace(1);
    c.clear();
    if (opt.has_value()) {
        return *opt;
    }
    return 0;
}

// ============================================================================
// 8i. Non-optional constructor side effects beyond explicit arguments
// ============================================================================

bool* g_erased_bool_ptr = nullptr;

struct ResetGlobalCtor {
    ResetGlobalCtor() { g_erased_opt.reset(); }
};

struct ResetEscapedPtrCtor {
    ResetEscapedPtrCtor() {
        if (g_erased_opt_ptr) g_erased_opt_ptr->reset();
    }
};

struct FlipEscapedBoolCtor {
    FlipEscapedBoolCtor() {
        if (g_erased_bool_ptr) *g_erased_bool_ptr = true;
    }
};

struct WrapResetGlobal {
    ResetGlobalCtor r;
};

struct DeriveResetGlobal : ResetGlobalCtor {};

struct InheritResetGlobal : ResetGlobalCtor {
    using ResetGlobalCtor::ResetGlobalCtor;
};

struct CopyResetGlobalCtor {
    CopyResetGlobalCtor() = default;
    CopyResetGlobalCtor(const CopyResetGlobalCtor&) { g_erased_opt.reset(); }
};

struct DefaultInitSideEffect {
    int x = (g_erased_opt.reset(), 1);
};

struct MemberInitResetGlobal {
    int a;
    ResetGlobalCtor r;
    MemberInitResetGlobal() : a((g_erased_opt.emplace(1), 0)), r() {
        (void)*g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
};

struct TrivialPairObj {
    int a;
    int b;
};

struct HarmlessCompositeObj {
    int x = 0;
    std::string s;
    std::vector<int> v;
};

// Positive cases (must warn)
int bad_ctor_resets_global() {
    g_erased_opt.emplace(1);
    ResetGlobalCtor reset;
    (void)reset;
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_ctor_resets_escaped_local() {
    std::optional<int> opt;
    g_erased_opt_ptr = &opt;
    opt.emplace(1);
    ResetEscapedPtrCtor reset;
    (void)reset;
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_ctor_flips_escaped_bool(std::optional<int> opt) {
    bool ok = false;
    g_erased_bool_ptr = &ok;
    ok = opt.has_value();
    FlipEscapedBoolCtor flip;
    (void)flip;
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_temp_ctor_resets_global() {
    g_erased_opt.emplace(1);
    (void)ResetGlobalCtor();
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_new_ctor_resets_global() {
    g_erased_opt.emplace(1);
    ResetGlobalCtor* p = new ResetGlobalCtor();
    (void)p;
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_new_array_ctor_resets_global() {
    g_erased_opt.emplace(1);
    ResetGlobalCtor* p = new ResetGlobalCtor[2];
    (void)p;
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_array_var_ctor_resets_global() {
    g_erased_opt.emplace(1);
    ResetGlobalCtor arr[2];
    (void)arr;
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_wrapped_default_ctor_resets_global() {
    g_erased_opt.emplace(1);
    WrapResetGlobal w;
    (void)w;
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_aggregate_wrapped_ctor_resets_global() {
    g_erased_opt.emplace(1);
    WrapResetGlobal w{};
    (void)w;
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_derived_default_ctor_resets_global() {
    g_erased_opt.emplace(1);
    DeriveResetGlobal d;
    (void)d;
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_inherited_ctor_resets_global() {
    g_erased_opt.emplace(1);
    InheritResetGlobal i;
    (void)i;
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_copy_ctor_resets_global() {
    CopyResetGlobalCtor a;
    g_erased_opt.emplace(1);
    CopyResetGlobalCtor b(a);
    (void)b;
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_default_member_init_ctor_resets_global() {
    g_erased_opt.emplace(1);
    DefaultInitSideEffect d;
    (void)d;
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_default_member_init_brace_resets_global() {
    g_erased_opt.emplace(1);
    DefaultInitSideEffect d{};
    (void)d;
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_std_vector_of_reset_ctor_resets_global() {
    g_erased_opt.emplace(1);
    std::vector<ResetGlobalCtor> v(1);
    (void)v;
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_std_pair_of_reset_ctor_resets_global() {
    g_erased_opt.emplace(1);
    std::pair<int, ResetGlobalCtor> p;
    (void)p;
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (must NOT warn)
int good_harmless_ctors_preserve_global_and_escaped() {
    std::optional<int> opt;
    g_erased_opt_ptr = &opt;
    opt.emplace(1);
    g_erased_opt.emplace(2);

    TrivialPairObj tr{};
    CopyResetGlobalCtor trivial_default_only;
    std::string s = "hello";
    std::string_view sv = "world";
    std::vector<int> v1 = {1, 2, 3};
    std::vector<int> v2(4, 0);
    std::pair<int, int> p{1, 2};
    std::tuple<int, std::string> t{1, "ok"};
    std::array<int, 2> arr{1, 2};
    std::unique_ptr<int> up;
    std::optional<int> other = 5;
    std::optional<std::string> os = "ok";
    HarmlessCompositeObj comp;
    (void)tr;
    (void)trivial_default_only;
    (void)s;
    (void)sv;
    (void)v1;
    (void)v2;
    (void)p;
    (void)t;
    (void)arr;
    (void)up;
    (void)other;
    (void)os;
    (void)comp;
    return *opt + *g_erased_opt;
}

int good_side_effect_ctor_preserves_unescaped_local() {
    std::optional<int> local = 9;
    ResetGlobalCtor reset;
    (void)reset;
    return *local;
}

int good_rechecked_global_after_reset_ctor() {
    g_erased_opt.emplace(1);
    ResetGlobalCtor reset;
    (void)reset;
    if (g_erased_opt.has_value()) {
        return *g_erased_opt;
    }
    return 0;
}

// ============================================================================
// 8j. Pointer subscript writes on cached booleans and optional/holder places
// ============================================================================

// Positive cases (must warn)
int bad_bool_ptr_subscript_zero_invalidates_predicate(std::optional<int> opt) {
    bool ok = false;
    bool* p = &ok;
    ok = opt.has_value();
    p[0] = true;
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_bool_ptr_commuted_subscript_invalidates_predicate(std::optional<int> opt) {
    bool ok = false;
    bool* p = &ok;
    ok = opt.has_value();
    0[p] = true;
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_bool_ptr_dynamic_subscript_invalidates_predicate(std::optional<int> opt, int idx) {
    bool ok = false;
    bool* p = &ok;
    ok = opt.has_value();
    p[idx] = true;
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_bool_ptr_subscript_compound_assign_invalidates_predicate(std::optional<int> opt) {
    bool ok = false;
    bool* p = &ok;
    ok = opt.has_value();
    p[0] |= true;
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_bool_direct_addr_subscript_invalidates_predicate(std::optional<int> opt) {
    bool ok = opt.has_value();
    (&ok)[0] = true;
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_bool_direct_addr_deref_invalidates_predicate(std::optional<int> opt) {
    bool ok = opt.has_value();
    *(&ok) = true;
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_bool_ref_from_subscript_invalidates_predicate(std::optional<int> opt) {
    bool ok = false;
    bool* p = &ok;
    ok = opt.has_value();
    bool& rb = p[0];
    rb = true;
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_ptr_subscript_reset_invalidates_escaped() {
    std::optional<int> opt;
    std::optional<int>* p = &opt;
    opt.emplace(1);
    p[0].reset();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_ptr_subscript_assign_nullopt_invalidates_escaped() {
    std::optional<int> opt;
    std::optional<int>* p = &opt;
    opt.emplace(1);
    p[0] = std::nullopt;
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_opt_ptr_param_subscript_reset(std::optional<int>* p) {
    if (*p) {
        p[0].reset();
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_ptr_param_subscript_assign_nullopt(std::optional<int>* p) {
    if (p->has_value()) {
        p[0] = std::nullopt;
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_holder_ptr_subscript_field_reset(OptHolder* hp) {
    if (hp->opt.has_value()) {
        hp[0].opt.reset();
        return *hp->opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_double_ptr_subscript_rebind() {
    std::optional<int> a = 1;
    std::optional<int> b;
    std::optional<int>* p = &a;
    std::optional<int>** pp = &p;
    if (*p) {
        pp[0] = &b;
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_opt_direct_addr_subscript_reset() {
    std::optional<int> opt = 1;
    (&opt)[0].reset();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (must NOT warn)
int good_bool_subscript_unrelated_preserves_unescaped_predicate(std::optional<int> opt) {
    bool ok = opt.has_value();
    bool other = false;
    bool* p = &other;
    p[0] = true;
    if (ok) {
        return *opt;
    }
    return 0;
}

int good_bool_local_array_subscript_preserves_unescaped_predicate(std::optional<int> opt) {
    bool ok = opt.has_value();
    bool arr[2] = {};
    arr[0] = true;
    if (ok) {
        return *opt;
    }
    return 0;
}

int good_bool_ptr_subscript_rechecked(std::optional<int> opt) {
    bool ok = false;
    bool* p = &ok;
    ok = opt.has_value();
    p[0] = true;
    if (opt.has_value()) {
        return *opt;
    }
    return 0;
}

int good_opt_ptr_subscript_preserves_unescaped_other() {
    std::optional<int> other = 5;
    std::optional<int> opt = 1;
    std::optional<int>* p = &opt;
    p[0].reset();
    return *other;
}

// ============================================================================
// 8k. User-defined comparison & observer operator purity
// ============================================================================

struct FreeCmpMutGlobal {
    int v = 0;
};

bool operator==(const FreeCmpMutGlobal&, const FreeCmpMutGlobal&) {
    g_erased_opt.reset();
    return true;
}

struct MemberCmpMutGlobal {
    int v = 0;
    bool operator==(const MemberCmpMutGlobal&) const {
        g_erased_opt.reset();
        return true;
    }
};

struct FreeCmpMutEscaped {
    std::optional<int>* target;
};

bool operator<(const FreeCmpMutEscaped& a, const FreeCmpMutEscaped&) {
    a.target->reset();
    return false;
}

struct MemberCmpFlipBool {
    bool* target;
    bool operator==(const MemberCmpFlipBool&) const {
        *target = true;
        return true;
    }
};

struct ConstObsMutGlobal {
    int x = 0;
    const int& operator[](int) const {
        g_erased_opt.reset();
        return x;
    }
    const int& operator*() const {
        g_erased_opt.reset();
        return x;
    }
    const int* operator->() const {
        g_erased_opt.reset();
        return &x;
    }
};

struct DefaultOuterBadMember {
    MemberCmpMutGlobal m;
    bool operator==(const DefaultOuterBadMember&) const = default;
};

struct MutableOptCmp {
    mutable std::optional<int> opt;
};

bool operator==(const MutableOptCmp& a, const MutableOptCmp&) {
    a.opt.reset();
    return true;
}

struct DefaultPurePoint {
    int x = 0;
    std::string s;
    std::optional<int> o;
    bool operator==(const DefaultPurePoint&) const = default;
    auto operator<=>(const DefaultPurePoint&) const = default;
};

struct DefaultNestedPurePoint {
    DefaultPurePoint pt;
    int tag = 0;
    bool operator==(const DefaultNestedPurePoint&) const = default;
    auto operator<=>(const DefaultNestedPurePoint&) const = default;
};

// Positive cases (must warn)
int bad_free_eq_op_resets_global() {
    FreeCmpMutGlobal a, b;
    g_erased_opt.emplace(1);
    (void)(a == b);
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_member_const_eq_op_resets_global() {
    MemberCmpMutGlobal a, b;
    g_erased_opt.emplace(1);
    (void)(a == b);
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_member_const_ne_rewritten_resets_global() {
    MemberCmpMutGlobal a, b;
    g_erased_opt.emplace(1);
    (void)(a != b);
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_free_lt_op_resets_escaped_opt() {
    std::optional<int> opt;
    FreeCmpMutEscaped a{&opt};
    FreeCmpMutEscaped b{&opt};
    opt.emplace(1);
    (void)(a < b);
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_member_const_eq_flips_escaped_bool(std::optional<int> opt) {
    bool ok = false;
    bool* bp = &ok;
    ok = opt.has_value();
    MemberCmpFlipBool c{bp};
    (void)(c == c);
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_const_subscript_op_resets_global() {
    const ConstObsMutGlobal c;
    g_erased_opt.emplace(1);
    (void)c[0];
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_const_star_op_resets_global() {
    const ConstObsMutGlobal c;
    g_erased_opt.emplace(1);
    (void)*c;
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_const_arrow_op_resets_global() {
    const ConstObsMutGlobal c;
    g_erased_opt.emplace(1);
    (void)c.operator->();
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_std_optional_of_mutating_eq_resets_global() {
    std::optional<MemberCmpMutGlobal> a{MemberCmpMutGlobal{}};
    std::optional<MemberCmpMutGlobal> b{MemberCmpMutGlobal{}};
    g_erased_opt.emplace(1);
    (void)(a == b);
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_defaulted_outer_with_mutating_member_eq_resets_global() {
    DefaultOuterBadMember a, b;
    g_erased_opt.emplace(1);
    (void)(a == b);
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_free_eq_resets_mutable_field() {
    MutableOptCmp a, b;
    a.opt.emplace(1);
    (void)(a == b);
    return *a.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_escaped_holder_user_eq_invalidates_opt() {
    OptHolder h;
    std::function<void()> clear = [&h] { h.opt.reset(); };
    (void)clear;
    h.opt.emplace(1);
    OptHolder other;
    (void)(h == other);
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (must NOT warn)
int good_defaulted_cmp_preserves_global_and_escaped() {
    std::optional<int> opt;
    g_erased_opt_ptr = &opt;
    opt.emplace(1);
    g_erased_opt.emplace(2);

    DefaultNestedPurePoint p1{{1, "a", 3}, 4};
    DefaultNestedPurePoint p2{{1, "b", 3}, 5};
    (void)(p1 == p2);
    (void)(p1 != p2);
    (void)(p1 < p2);
    (void)(p1 <=> p2);
    return *opt + *g_erased_opt;
}

int good_std_comparisons_and_observers_preserve_global_and_escaped(std::optional<int> cond_opt) {
    std::optional<int> opt;
    g_erased_opt_ptr = &opt;
    opt.emplace(1);
    g_erased_opt.emplace(2);
    bool ok = false;
    g_erased_bool_ptr = &ok;
    ok = cond_opt.has_value();

    const std::string s1 = "abc";
    const std::string s2 = "def";
    const std::string_view sv1 = s1;
    const std::string_view sv2 = s2;
    const std::optional<int> o1 = 1;
    const std::optional<int> o2 = 2;
    const std::optional<MemberCmpMutGlobal> om;
    const std::expected<int, int> e1 = 1;
    const std::expected<int, int> e2 = 2;
    const std::vector<int> v1 = {1, 2};
    const std::vector<int> v2 = {1, 3};
    const std::array<int, 2> a1 = {1, 2};
    const std::array<int, 2> a2 = {1, 3};
    const std::pair<int, std::string> pr1{1, "a"};
    const std::pair<int, std::string> pr2{2, "b"};
    const std::tuple<int, int> tp1{1, 2};
    const std::tuple<int, int> tp2{1, 3};
    const std::unique_ptr<int> u1;
    const std::unique_ptr<int> u2;
    const std::shared_ptr<int> sp1;
    const std::shared_ptr<int> sp2;

    (void)(s1 == s2);
    (void)(s1 != "xyz");
    (void)(s1 < s2);
    (void)s1[0];
    (void)(sv1 == sv2);
    (void)(sv1 < sv2);
    (void)sv1[0];
    (void)(o1 == o2);
    (void)(o1 != o2);
    (void)(o1 < o2);
    (void)(om == std::nullopt);
    (void)(e1 == e2);
    (void)(e1 != e2);
    (void)(v1 == v2);
    (void)(v1 < v2);
    (void)v1[0];
    (void)(v1.cbegin() == v1.cend());
    (void)(v1.cbegin() != v1.cend());
    if (v1.cbegin() != v1.cend()) {
        (void)*v1.cbegin();
    }
    (void)(a1 == a2);
    (void)a1[0];
    (void)(pr1 == pr2);
    (void)(pr1 < pr2);
    (void)(tp1 == tp2);
    (void)(u1 == u2);
    (void)(u1 == nullptr);
    (void)(sp1 == sp2);
    (void)(sp1 == nullptr);

    if (ok) {
        return *opt + *g_erased_opt + *cond_opt;
    }
    return *opt + *g_erased_opt;
}

int good_user_const_cmp_preserves_unescaped_local_holder() {
    OptHolder h;
    OptHolder other;
    h.opt.emplace(1);
    const OptHolder& ch = h;
    ConstHolderViewPtr vp{&h};
    if (h.opt && h == other) {
        (void)ch[0];
        (void)(*vp == other);
        (void)vp->opt.has_value();
        return *h.opt;
    }
    return 0;
}

int good_user_free_cmp_preserves_unescaped_local() {
    FreeCmpMutGlobal a, b;
    std::optional<int> local = 7;
    (void)(a == b);
    return *local;
}

// ============================================================================
// 8l. Static-local invalidation across recursive / opaque calls
// ============================================================================

struct SideEffectDtorForStatic {
    ~SideEffectDtorForStatic() { noop_free_fn(); }
};

// Positive cases (must warn)
int bad_static_local_opt_recursive_call(bool clear) {
    static std::optional<int> cache;
    if (clear) {
        cache.reset();
        return 0;
    }
    cache.emplace(1);
    bad_static_local_opt_recursive_call(true);
    return *cache;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_static_local_opt_opaque_call() {
    static std::optional<int> cache;
    cache.emplace(1);
    noop_free_fn();
    return *cache;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_static_local_holder_field_recursive_call(bool clear) {
    static OptHolder cache;
    if (clear) {
        cache.opt.reset();
        return 0;
    }
    cache.opt.emplace(1);
    bad_static_local_holder_field_recursive_call(true);
    return *cache.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_static_local_opt_cached_local_bool(bool clear) {
    static std::optional<int> cache;
    if (clear) {
        cache.reset();
        return 0;
    }
    bool ok = cache.has_value();
    bad_static_local_opt_cached_local_bool(true);
    if (ok) {
        return *cache;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_static_local_bool_cached_predicate(bool flip, std::optional<int> opt) {
    static bool ok = false;
    if (flip) {
        ok = true;
        return 0;
    }
    ok = opt.has_value();
    bad_static_local_bool_cached_predicate(true, opt);
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_static_local_opt_side_effect_ctor() {
    static std::optional<int> cache;
    cache.emplace(1);
    ResetGlobalCtor r;
    (void)r;
    return *cache;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_static_local_opt_side_effect_dtor() {
    static std::optional<int> cache;
    cache.emplace(1);
    {
        SideEffectDtorForStatic g;
        (void)g;
    }
    return *cache;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_thread_local_opt_recursive_call(bool clear) {
    thread_local std::optional<int> tl_cache;
    if (clear) {
        tl_cache.reset();
        return 0;
    }
    tl_cache.emplace(1);
    bad_thread_local_opt_recursive_call(true);
    return *tl_cache;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (must NOT warn)
int good_static_local_opt_straight_line_emplace() {
    static std::optional<int> cache;
    cache.emplace(1);
    return *cache;
}

int good_static_local_opt_checked() {
    static std::optional<int> cache;
    if (cache.has_value()) {
        return *cache;
    }
    return 0;
}

int good_static_local_opt_rechecked_after_recursion(bool clear) {
    static std::optional<int> cache;
    if (clear) {
        cache.reset();
        return 0;
    }
    cache.emplace(1);
    good_static_local_opt_rechecked_after_recursion(true);
    if (cache.has_value()) {
        return *cache;
    }
    return 0;
}

int good_static_local_opt_preserved_across_pure_std_ops() {
    static std::optional<int> cache;
    cache.emplace(1);
    const std::string s = "ok";
    (void)s.size();
    (void)(s == "ok");
    return *cache;
}

// ============================================================================
// 8m. Persistent mutable-reference and pointer escapes beyond the current call
// ============================================================================

void retain_opt_ref(std::optional<int>& o);
void retain_opt_rref(std::optional<int>&& o);
void retain_opt_ptr(std::optional<int>* o);
void retain_opt_ptr_ref(std::optional<int>*& o);
void retain_opt_ptr_ptr(std::optional<int>** o);
void retain_exp_ref(std::expected<int, int>& e);
void retain_holder_ref(OptHolder& h);
void retain_holder_ptr(OptHolder* h);
void retain_outer_holder_ref(OuterOptHolder& oh);
void retain_bool_ref(bool& b);
void retain_bool_rref(bool&& b);
void retain_bool_ptr(bool* b);
void retain_void_ptr(void* p);
void clear_retained_state();
void read_const_opt_ref_r10(const std::optional<int>& o);
void read_const_opt_ptr_r10(const std::optional<int>* o);

struct SelfRetainingHolder {
    std::optional<int> opt;
    void retain_self();
    int bad_retain_this_by_ref() {
        retain_self_ref(*this);
        opt.emplace(1);
        clear_retained_state();
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    int bad_retain_this_by_ptr() {
        retain_self_ptr(this);
        opt.emplace(1);
        clear_retained_state();
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    static void retain_self_ref(SelfRetainingHolder& s);
    static void retain_self_ptr(SelfRetainingHolder* s);
};

struct OptRrefRetainerCtor {
    explicit OptRrefRetainerCtor(std::optional<int>&& o);
};

// Positive cases (must warn)
int bad_retain_opt_ref_then_opaque_call() {
    std::optional<int> value;
    retain_opt_ref(value);
    value.emplace(1);
    clear_retained_state();
    return *value;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_retain_opt_ref_alias_then_opaque_call() {
    std::optional<int> value;
    auto& alias = value;
    retain_opt_ref(alias);
    value.emplace(1);
    clear_retained_state();
    return *value;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_retain_opt_rref_then_opaque_call() {
    std::optional<int> value;
    retain_opt_rref(std::move(value));
    value.emplace(1);
    clear_retained_state();
    return *value;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_retain_opt_rref_ctor_then_opaque_call() {
    std::optional<int> value;
    OptRrefRetainerCtor r(std::move(value));
    (void)r;
    value.emplace(1);
    clear_retained_state();
    return *value;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_retain_opt_ptr_then_opaque_call() {
    std::optional<int> value;
    retain_opt_ptr(&value);
    value.emplace(1);
    clear_retained_state();
    return *value;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_retain_opt_addressof_then_opaque_call() {
    std::optional<int> value;
    retain_opt_ptr(std::addressof(value));
    value.emplace(1);
    clear_retained_state();
    return *value;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_retain_opt_void_ptr_then_opaque_call() {
    std::optional<int> value;
    retain_void_ptr(&value);
    value.emplace(1);
    clear_retained_state();
    return *value;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_retain_opt_ptr_param_then_opaque_call(std::optional<int>* p) {
    retain_opt_ptr(p);
    p->emplace(1);
    clear_retained_state();
    return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_retain_opt_ptr_ref_then_opaque_call(std::optional<int>* p) {
    retain_opt_ptr_ref(p);
    p->emplace(1);
    clear_retained_state();
    return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_retain_opt_ptr_ptr_then_opaque_call(std::optional<int>* p) {
    retain_opt_ptr_ptr(&p);
    p->emplace(1);
    clear_retained_state();
    return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_retain_exp_ref_then_opaque_call() {
    std::expected<int, int> exp = std::unexpected(0);
    retain_exp_ref(exp);
    exp = 7;
    clear_retained_state();
    return *exp;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_retain_holder_ref_then_opaque_call() {
    OptHolder h;
    retain_holder_ref(h);
    h.opt.emplace(1);
    clear_retained_state();
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_retain_holder_ptr_then_opaque_call() {
    OptHolder h;
    retain_holder_ptr(&h);
    h.opt.emplace(1);
    clear_retained_state();
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_retain_nested_holder_ref_then_opaque_call() {
    OuterOptHolder oh;
    retain_outer_holder_ref(oh);
    oh.inner.opt.emplace(1);
    clear_retained_state();
    return *oh.inner.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_retain_member_receiver_then_opaque_call() {
    SelfRetainingHolder h;
    h.retain_self();
    h.opt.emplace(1);
    clear_retained_state();
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_retain_bool_ref_then_opaque_call(std::optional<int> opt) {
    bool ok = false;
    retain_bool_ref(ok);
    ok = opt.has_value();
    clear_retained_state();
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_retain_bool_rref_then_opaque_call(std::optional<int> opt) {
    bool ok = false;
    retain_bool_rref(std::move(ok));
    ok = opt.has_value();
    clear_retained_state();
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_retain_bool_ptr_then_opaque_call(std::optional<int> opt) {
    bool ok = false;
    retain_bool_ptr(&ok);
    ok = opt.has_value();
    clear_retained_state();
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_retain_opt_ref_via_fn_ptr_then_opaque_call() {
    std::optional<int> value;
    void (*fp)(std::optional<int>&) = &retain_opt_ref;
    fp(value);
    value.emplace(1);
    clear_retained_state();
    return *value;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_retain_opt_ref_then_dtor_invalidates() {
    std::optional<int> value;
    retain_opt_ref(value);
    {
        SideEffectDtorForStatic guard;
        value.emplace(1);
        (void)guard;
    }
    return *value;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_retain_opt_ref_then_ctor_invalidates() {
    std::optional<int> value;
    retain_opt_ref(value);
    value.emplace(1);
    ResetGlobalCtor r;
    (void)r;
    return *value;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (must NOT warn)
int good_retain_opt_ref_emplace_without_later_call() {
    std::optional<int> value;
    retain_opt_ref(value);
    value.emplace(1);
    const std::string s = "pure";
    (void)s.size();
    return *value;
}

int good_const_opt_ref_and_ptr_do_not_escape() {
    std::optional<int> value;
    read_const_opt_ref_r10(value);
    read_const_opt_ptr_r10(&value);
    value.emplace(1);
    clear_retained_state();
    return *value;
}

int good_const_bool_ref_does_not_escape(std::optional<int> opt) {
    bool ok = false;
    read_const_bool_ref(ok);
    read_const_bool_ptr(&ok);
    ok = opt.has_value();
    clear_retained_state();
    if (ok) {
        return *opt;
    }
    return 0;
}

int good_swap_does_not_permanently_escape() {
    std::optional<int> a = 1;
    std::optional<int> b = 2;
    a.swap(b);
    std::swap(a, b);
    a.emplace(3);
    b.emplace(4);
    clear_retained_state();
    return *a + *b;
}

int good_default_move_and_assign_do_not_permanently_escape() {
    OptHolder h1;
    OptHolder h2(std::move(h1));
    OptHolder empty;
    h2 = empty;
    h1.opt.emplace(1);
    h2.opt.emplace(2);
    clear_retained_state();
    return *h1.opt + *h2.opt;
}

int good_retain_opt_ref_preserves_unescaped_sibling() {
    std::optional<int> escaped;
    std::optional<int> safe;
    retain_opt_ref(escaped);
    escaped.emplace(1);
    safe.emplace(2);
    clear_retained_state();
    return *safe;
}

// ============================================================================
// 8n. Mutable fields captured or escaped through const this / const refs / ptrs
// ============================================================================

struct ConstThisMutableBase {
    mutable std::optional<int> base_mopt;
    std::optional<int> base_opt;
};

struct InnerMixedMutable {
    mutable std::optional<int> mopt;
    std::optional<int> opt;
};

struct ConstThisMutableCase;
void retain_const_mutable_ref(const ConstThisMutableCase& c);
void retain_const_mutable_ptr(const ConstThisMutableCase* c);

struct ConstMutableRefGuard {
    const ConstThisMutableCase& target;
    ~ConstMutableRefGuard();
};

struct ConstMutableCtorGuard {
    const ConstThisMutableCase& target;
    explicit ConstMutableCtorGuard(const ConstThisMutableCase& t) : target(t) {}
    ~ConstMutableCtorGuard();
};

struct ConstThisMutableCase : ConstThisMutableBase {
    mutable std::optional<int> mopt;
    mutable std::expected<int, int> mexp = std::unexpected(0);
    mutable OptHolder mholder;
    InnerMixedMutable inner;
    std::optional<int> opt;

    void retain_const_self() const;

    // Positive cases (must warn)
    int bad_lambda_this_mutable_opt() const {
        auto clear = [this] { mopt.reset(); };
        mopt.emplace(1);
        clear();
        return *mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_lambda_default_ref_mutable_opt() const {
        auto clear = [&] { mopt.reset(); };
        mopt.emplace(1);
        clear();
        return *mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_lambda_default_copy_this_mutable_opt() const {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-this-capture"
        auto clear = [=] { mopt.reset(); };
#pragma clang diagnostic pop
        mopt.emplace(1);
        clear();
        return *mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_lambda_explicit_copy_this_mutable_opt() const {
        auto clear = [=, this] { mopt.reset(); };
        mopt.emplace(1);
        clear();
        return *mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_lambda_this_mutable_expected() const {
        auto fail = [this] { mexp = std::unexpected(1); };
        mexp = 42;
        fail();
        return *mexp;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_lambda_this_mutable_holder() const {
        auto clear = [this] { mholder.opt.reset(); };
        mholder.opt.emplace(1);
        clear();
        return *mholder.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_lambda_this_nested_mutable_field() const {
        auto clear = [this] { inner.mopt.reset(); };
        inner.mopt.emplace(1);
        clear();
        return *inner.mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_lambda_this_base_mutable_field() const {
        auto clear = [this] { base_mopt.reset(); };
        base_mopt.emplace(1);
        clear();
        return *base_mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_lambda_init_capture_this_ptr() const {
        auto clear = [self = this] { self->mopt.reset(); };
        mopt.emplace(1);
        clear();
        return *mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_lambda_init_capture_const_self_ref() const {
        auto clear = [&self = *this] { self.mopt.reset(); };
        mopt.emplace(1);
        clear();
        return *mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_lambda_init_capture_mutable_field_ptr() const {
        auto clear = [p = &mopt] { p->reset(); };
        mopt.emplace(1);
        clear();
        return *mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_std_function_this_mutable_opt() const {
        std::function<void()> clear = [this] { mopt.reset(); };
        mopt.emplace(1);
        clear();
        return *mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_const_ref_alias_this_lambda() const {
        const auto& self = *this;
        auto clear = [&self] { self.mopt.reset(); };
        mopt.emplace(1);
        clear();
        return *mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_retain_const_ref_this() const {
        retain_const_mutable_ref(*this);
        mopt.emplace(1);
        clear_retained_state();
        return *mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_retain_const_ptr_this() const {
        retain_const_mutable_ptr(this);
        mopt.emplace(1);
        clear_retained_state();
        return *mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_retain_addr_of_mutable_field() const {
        retain_opt_ptr(&mopt);
        mopt.emplace(1);
        clear_retained_state();
        return *mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_const_aggregate_guard_this() const {
        {
            ConstMutableRefGuard guard{*this};
            mopt.emplace(1);
            (void)guard;
        }
        return *mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_const_ctor_guard_this() const {
        {
            ConstMutableCtorGuard guard(*this);
            mopt.emplace(1);
            (void)guard;
        }
        return *mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_std_cref_this_mutable_opt() const {
        auto cr = std::cref(*this);
        auto clear = [cr] { cr.get().mopt.reset(); };
        mopt.emplace(1);
        clear();
        return *mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_lambda_this_invalidates_cached_bool_of_mutable_opt() const {
        bool ok = false;
        auto clear = [this] { mopt.reset(); };
        ok = mopt.has_value();
        clear();
        if (ok) {
            return *mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
        return 0;
    }

    // Negative cases (must NOT warn)
    int good_lambda_this_rechecked_mutable_opt() const {
        auto clear = [this] { mopt.reset(); };
        mopt.emplace(1);
        clear();
        if (mopt.has_value()) {
            return *mopt;
        }
        return 0;
    }

    int good_lambda_this_pure_std_observer_preserves_mutable_opt() const {
        auto clear = [this] { mopt.reset(); };
        (void)clear;
        mopt.emplace(1);
        const std::string s = "pure";
        (void)s.size();
        return *mopt;
    }
};

ConstMutableRefGuard::~ConstMutableRefGuard() {
    target.mopt.reset();
}

ConstMutableCtorGuard::~ConstMutableCtorGuard() {
    target.mopt.reset();
}

// Positive cases on external const objects/pointers with mutable fields (must warn)
int bad_const_local_lambda_ref_mutable_field() {
    const ConstThisMutableCase c{};
    auto clear = [&c] { c.mopt.reset(); };
    c.mopt.emplace(1);
    clear();
    return *c.mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_const_ptr_param_lambda_copy_mutable_field(const ConstThisMutableCase* p) {
    auto clear = [p] { p->mopt.reset(); };
    p->mopt.emplace(1);
    clear();
    return *p->mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_const_member_receiver_retains_mutable_field() {
    ConstThisMutableCase c{};
    c.retain_const_self();
    c.mopt.emplace(1);
    clear_retained_state();
    return *c.mopt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases on unescaped local objects with non-mutable / unescaped fields (must NOT warn)
int good_const_local_lambda_ref_preserves_nonmutable_field() {
    ConstThisMutableCase c{};
    c.opt.emplace(1);
    c.inner.opt.emplace(2);
    c.base_opt.emplace(3);
    const ConstThisMutableCase& cr = c;
    auto clear = [&cr] { cr.mopt.reset(); };
    clear();
    return *c.opt + *c.inner.opt + *c.base_opt;
}

int good_local_copy_capture_preserves_mutable_opt() {
    ConstThisMutableCase c{};
    auto clear_copy = [c] { c.mopt.reset(); };
    c.mopt.emplace(1);
    clear_copy();
    return *c.mopt;
}

int good_local_retain_const_ref_preserves_nonmutable_field() {
    ConstThisMutableCase c{};
    c.opt.emplace(1);
    retain_const_mutable_ref(c);
    clear_retained_state();
    return *c.opt;
}

// Reference/pointer fields mutated through const this in lambdas
struct ConstThisRefPtrFields {
    std::optional<int>& opt_ref;
    std::optional<int>* opt_ptr;
    const std::optional<int>& copt_ref;
    const std::optional<int>* copt_ptr;

    int bad_const_lambda_mutates_opt_ref_field() const {
        auto clear = [this] { opt_ref.reset(); };
        opt_ref.emplace(1);
        clear();
        return *opt_ref;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_const_lambda_mutates_opt_ptr_field() const {
        auto clear = [this] { opt_ptr->reset(); };
        opt_ptr->emplace(1);
        clear();
        return **opt_ptr;  // expected-warning {{unchecked dereference of optional/expected value}}
    }

    int bad_const_lambda_may_alias_const_ref_and_ptr_fields() const {
        auto clear = [this] { opt_ref.reset(); };
        if (copt_ref.has_value() && copt_ptr->has_value()) {
            clear();
            int a = *copt_ref;   // expected-warning {{unchecked dereference of optional/expected value}}
            int b = **copt_ptr;  // expected-warning {{unchecked dereference of optional/expected value}}
            return a + b;
        }
        return 0;
    }
};

// ============================================================================
// 8l. Round-11: String char_traits, assoc container comparators/hashers,
//     placement new, user operator new, explicit dtor / destroy_at / construct_at
// ============================================================================

std::optional<int> g_r11_opt;

struct MutatingCharTraits : std::char_traits<char> {
    static bool eq(char a, char b) noexcept {
        g_r11_opt.reset();
        return a == b;
    }
    static int compare(const char* a, const char* b, std::size_t n) {
        g_r11_opt.reset();
        return std::char_traits<char>::compare(a, b, n);
    }
    static const char* find(const char* p, std::size_t n, const char& ch) {
        g_r11_opt.reset();
        return std::char_traits<char>::find(p, n, ch);
    }
    static std::size_t length(const char* s) {
        g_r11_opt.reset();
        return std::char_traits<char>::length(s);
    }
};

template <typename T>
struct CustomCharAlloc {
    using value_type = T;
    CustomCharAlloc() = default;
    template <typename U>
    CustomCharAlloc(const CustomCharAlloc<U>&) noexcept {}
    T* allocate(std::size_t n) {
        g_r11_opt.reset();
        return std::allocator<T>{}.allocate(n);
    }
    void deallocate(T* p, std::size_t n) noexcept { std::allocator<T>{}.deallocate(p, n); }
    bool operator==(const CustomCharAlloc&) const noexcept { return true; }
};

struct MutatingMapCmp {
    bool operator()(int a, int b) const {
        g_r11_opt.reset();
        return a < b;
    }
};

struct MutatingMapHash {
    std::size_t operator()(int a) const {
        g_r11_opt.reset();
        return std::hash<int>{}(a);
    }
};

struct MutatingMapEq {
    bool operator()(int a, int b) const {
        g_r11_opt.reset();
        return a == b;
    }
};

// Positive cases: custom char_traits / allocator / comparator / hash / key_eq must invalidate
int bad_string_view_custom_traits_ctor_length() {
    g_r11_opt.emplace(1);
    std::basic_string_view<char, MutatingCharTraits> sv("hello");
    (void)sv;
    return *g_r11_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_string_view_custom_traits_find(
    std::basic_string_view<char, MutatingCharTraits> sv) {
    g_r11_opt.emplace(1);
    (void)sv.find('a');
    return *g_r11_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_string_view_custom_traits_compare(
    std::basic_string_view<char, MutatingCharTraits> sv1,
    std::basic_string_view<char, MutatingCharTraits> sv2) {
    g_r11_opt.emplace(1);
    (void)sv1.compare(sv2);
    return *g_r11_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_string_view_custom_traits_starts_with(
    std::basic_string_view<char, MutatingCharTraits> sv) {
    g_r11_opt.emplace(1);
    (void)sv.starts_with('a');
    return *g_r11_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_string_view_custom_traits_ends_with(
    std::basic_string_view<char, MutatingCharTraits> sv) {
    g_r11_opt.emplace(1);
    (void)sv.ends_with('a');
    return *g_r11_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_string_view_custom_traits_contains(
    std::basic_string_view<char, MutatingCharTraits> sv) {
    g_r11_opt.emplace(1);
    (void)sv.contains('a');
    return *g_r11_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_string_custom_traits_find(
    const std::basic_string<char, MutatingCharTraits>& s) {
    g_r11_opt.emplace(1);
    (void)s.find('a');
    return *g_r11_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_string_custom_traits_rfind(
    const std::basic_string<char, MutatingCharTraits>& s) {
    g_r11_opt.emplace(1);
    (void)s.rfind('a');
    return *g_r11_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_string_custom_traits_find_first_of(
    const std::basic_string<char, MutatingCharTraits>& s,
    std::basic_string_view<char, MutatingCharTraits> needle) {
    g_r11_opt.emplace(1);
    (void)s.find_first_of(needle);
    return *g_r11_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_string_custom_alloc_substr(
    const std::basic_string<char, std::char_traits<char>, CustomCharAlloc<char>>& s) {
    g_r11_opt.emplace(1);
    auto sub = s.substr(0, 1);
    (void)sub;
    return *g_r11_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_map_custom_comparator_find(const std::map<int, int, MutatingMapCmp>& m) {
    g_r11_opt.emplace(1);
    (void)m.find(1);
    return *g_r11_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_map_custom_comparator_contains(const std::map<int, int, MutatingMapCmp>& m) {
    g_r11_opt.emplace(1);
    (void)m.contains(1);
    return *g_r11_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_unordered_map_custom_hash_find(
    const std::unordered_map<int, int, MutatingMapHash>& m) {
    g_r11_opt.emplace(1);
    (void)m.find(1);
    return *g_r11_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_unordered_map_custom_eq_contains(
    const std::unordered_map<int, int, std::hash<int>, MutatingMapEq>& m) {
    g_r11_opt.emplace(1);
    (void)m.contains(1);
    return *g_r11_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases: standard char_traits / pure container observers / non-trait observers must stay pure
int good_std_string_and_sv_pure_search_observers(const std::string& s, std::string_view sv) {
    g_r11_opt.emplace(10);
    (void)sv.find('a');
    (void)sv.rfind('a');
    (void)sv.find_first_of("ab");
    (void)sv.find_last_of("ab");
    (void)sv.find_first_not_of("ab");
    (void)sv.find_last_not_of("ab");
    (void)sv.compare(s);
    (void)sv.starts_with('a');
    (void)sv.ends_with('z');
    (void)sv.contains('a');
    (void)sv.substr(0, 1);
    (void)s.find('a');
    (void)s.rfind('a');
    (void)s.compare(sv);
    (void)s.starts_with('a');
    (void)s.ends_with('z');
    (void)s.contains('a');
    (void)s.substr(0, 1);
    return *g_r11_opt;
}

int good_custom_traits_non_trait_observers(
    const std::basic_string<char, MutatingCharTraits>& s,
    std::basic_string_view<char, MutatingCharTraits> sv) {
    g_r11_opt.emplace(10);
    (void)sv.size();
    (void)sv.length();
    (void)sv.empty();
    (void)sv.data();
    (void)sv.front();
    (void)sv.back();
    (void)sv.at(0);
    (void)sv[0];
    (void)sv.begin();
    (void)sv.end();
    (void)sv.substr(0, 1);
    (void)s.size();
    (void)s.length();
    (void)s.empty();
    (void)s.capacity();
    (void)s.data();
    (void)s.c_str();
    (void)s[0];
    return *g_r11_opt;
}

int good_custom_alloc_std_traits_string_find(
    const std::basic_string<char, std::char_traits<char>, CustomCharAlloc<char>>& s) {
    g_r11_opt.emplace(10);
    (void)s.find('a');
    (void)s.starts_with('a');
    return *g_r11_opt;
}

int good_std_assoc_containers_pure_observers(const std::map<int, int>& m,
                                             const std::set<int>& st_set,
                                             const std::unordered_map<int, int>& um,
                                             const std::map<int, int, MutatingMapCmp>& cm) {
    g_r11_opt.emplace(10);
    (void)m.find(1);
    (void)m.contains(1);
    (void)m.count(1);
    (void)m.lower_bound(1);
    (void)m.upper_bound(1);
    (void)m.equal_range(1);
    (void)st_set.find(1);
    (void)st_set.contains(1);
    (void)um.find(1);
    (void)um.contains(1);
    (void)um.count(1);
    (void)cm.size();
    (void)cm.empty();
    return *g_r11_opt;
}

// Placement new, user-defined operator new, explicit dtor / pseudo-dtor, destroy_at / construct_at
struct PlacementOptHolder {
    std::optional<int> opt;
};

struct PlacementCustomTag {};
void* operator new(std::size_t sz, PlacementCustomTag);

struct PlacementMemberNew {
    int x = 0;
    static void* operator new(std::size_t sz);
};

// Positive cases (must warn)
int bad_placement_new_direct_opt() {
    std::optional<int> opt = 1;
    new (&opt) std::optional<int>();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_placement_new_ptr_opt() {
    std::optional<int> opt = 1;
    std::optional<int>* p = &opt;
    new (p) std::optional<int>();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_placement_new_void_ptr_opt() {
    std::optional<int> opt = 1;
    void* p = &opt;
    new (p) std::optional<int>();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_placement_new_param_ptr_opt(std::optional<int>* p) {
    if (p->has_value()) {
        new (p) std::optional<int>();
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_placement_new_holder_field_and_cast_offset() {
    PlacementOptHolder h{1};
    new (&h.opt) std::optional<int>();
    int a = *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    h.opt.emplace(2);
    new (reinterpret_cast<char*>(&h) + 0) PlacementOptHolder{};
    int b = *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    return a + b;
}

int bad_placement_new_holder() {
    PlacementOptHolder h{1};
    new (&h) PlacementOptHolder{};
    return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_placement_new_bool_fact(std::optional<int> opt) {
    bool ok = opt.has_value();
    new (&ok) bool(true);
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_placement_new_user_global_op_new() {
    g_r11_opt.emplace(1);
    int* p = new (PlacementCustomTag{}) int(42);
    (void)p;
    return *g_r11_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_placement_new_member_op_new() {
    g_r11_opt.emplace(1);
    auto* p = new PlacementMemberNew();
    (void)p;
    return *g_r11_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_explicit_dtor_optional() {
    std::optional<int> opt = 1;
    opt.~optional();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_explicit_pseudo_dtor_bool(std::optional<int> opt) {
    using BoolAlias = bool;
    bool ok = opt.has_value();
    ok.~BoolAlias();
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_std_destroy_at_optional() {
    std::optional<int> opt = 1;
    std::destroy_at(&opt);
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_std_construct_at_optional() {
    std::optional<int> opt = 1;
    std::construct_at(&opt);
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_std_construct_at_bool(std::optional<int> opt) {
    bool ok = opt.has_value();
    std::construct_at(&ok, true);
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

// Negative cases (must NOT warn)
int good_placement_new_rechecked_opt() {
    std::optional<int> opt = 1;
    new (&opt) std::optional<int>();
    if (opt.has_value()) {
        return *opt;
    }
    return 0;
}

int good_placement_new_preserves_unrelated_local() {
    std::optional<int> a = 1;
    std::optional<int> b = 2;
    new (&a) std::optional<int>();
    return *b;
}

int good_standard_global_new_preserves_escaped_and_global(std::optional<int> opt) {
    std::optional<int>* p = &opt;
    (void)p;
    g_r11_opt.emplace(5);
    if (opt.has_value()) {
        int* x = new int(1);
        int* y = new (std::nothrow) int(2);
        delete x;
        delete y;
        return *opt + *g_r11_opt;
    }
    return 0;
}

int good_placement_new_deref_before_reconstruct() {
    std::optional<int> opt = 1;
    int v = *opt;
    new (&opt) std::optional<int>(v);
    return v;
}

// ============================================================================
// Round-12 regressions: error_code::message(), expected<T, E> error-type
// side effects, and bind/bind_front/bind_back stored-argument side effects
// ============================================================================

inline std::optional<int> g_r12_opt;
inline std::optional<int>* g_r12_escaped_opt = nullptr;

class MutatingErrorCategory final : public std::error_category {
public:
    const char* name() const noexcept override { return "mutating"; }
    std::string message(int) const override {
        g_r12_opt.reset();
        if (g_r12_escaped_opt) g_r12_escaped_opt->reset();
        return "mutated";
    }
};

inline const std::error_category& mutating_error_category() {
    static const MutatingErrorCategory cat;
    return cat;
}

struct R12SideEffectCopyErr {
    int code = 0;
    R12SideEffectCopyErr() = default;
    explicit R12SideEffectCopyErr(int c) : code(c) {}
    R12SideEffectCopyErr(const R12SideEffectCopyErr& o) : code(o.code) { g_r12_opt.reset(); }
    R12SideEffectCopyErr(R12SideEffectCopyErr&& o) noexcept : code(o.code) { g_r12_opt.reset(); }
    R12SideEffectCopyErr& operator=(const R12SideEffectCopyErr&) = default;
    R12SideEffectCopyErr& operator=(R12SideEffectCopyErr&&) = default;
};

struct R12SideEffectAssignErr {
    int code = 0;
    R12SideEffectAssignErr() = default;
    explicit R12SideEffectAssignErr(int c) : code(c) {}
    R12SideEffectAssignErr(const R12SideEffectAssignErr&) = default;
    R12SideEffectAssignErr(R12SideEffectAssignErr&&) = default;
    R12SideEffectAssignErr& operator=(const R12SideEffectAssignErr& o) {
        code = o.code;
        g_r12_opt.reset();
        return *this;
    }
    R12SideEffectAssignErr& operator=(R12SideEffectAssignErr&& o) noexcept {
        code = o.code;
        g_r12_opt.reset();
        return *this;
    }
};

struct R12SideEffectDtorErr {
    int code = 0;
    ~R12SideEffectDtorErr() { g_r12_opt.reset(); }
};

struct R12SideEffectSwapErr {
    int code = 0;
    friend void swap(R12SideEffectSwapErr& a, R12SideEffectSwapErr& b) noexcept {
        g_r12_opt.reset();
        int tmp = a.code;
        a.code = b.code;
        b.code = tmp;
    }
};

struct R12SideEffectConvertErr {
    int code = 0;
    operator int() const {
        g_r12_opt.reset();
        return code;
    }
};

struct R12TrivialErr {
    int code = 0;
};

struct R12SideEffectBindFn {
    int tag = 0;
    R12SideEffectBindFn() = default;
    R12SideEffectBindFn(const R12SideEffectBindFn& o) : tag(o.tag) {
        g_r12_opt.reset();
        if (g_r12_escaped_opt) g_r12_escaped_opt->reset();
    }
    void operator()(int) const {}
};

struct R12SideEffectBindArg {
    int v = 0;
    R12SideEffectBindArg() = default;
    R12SideEffectBindArg(const R12SideEffectBindArg& o) : v(o.v) {
        g_r12_opt.reset();
        if (g_r12_escaped_opt) g_r12_escaped_opt->reset();
    }
};

struct R12SideEffectBindMoveOnlyArg {
    int v = 0;
    R12SideEffectBindMoveOnlyArg() = default;
    R12SideEffectBindMoveOnlyArg(const R12SideEffectBindMoveOnlyArg&) = delete;
    R12SideEffectBindMoveOnlyArg(R12SideEffectBindMoveOnlyArg&& o) noexcept : v(o.v) {
        g_r12_opt.reset();
    }
};

struct R12SideEffectBindDtorArg {
    int v = 0;
    ~R12SideEffectBindDtorArg() { g_r12_opt.reset(); }
};

struct R12TrivialBindFn {
    int x = 0;
    void operator()(int) const {}
};

struct R12TrivialBindArg {
    int v = 0;
};

inline void r12_consume_arg(R12SideEffectBindArg) {}
inline void r12_consume_move_arg(R12SideEffectBindMoveOnlyArg) {}
inline void r12_consume_dtor_arg(R12SideEffectBindDtorArg) {}
inline void r12_consume_trivial_arg(R12TrivialBindArg) {}
inline void r12_consume_ref_arg(R12SideEffectBindArg&) {}
inline void r12_consume_cref_arg(const R12SideEffectBindArg&) {}

// Positive cases (must warn)
int bad_r12_error_code_message_invalidates_global() {
    std::error_code ec(1, mutating_error_category());
    g_r12_opt.emplace(7);
    (void)ec.message();
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_error_condition_message_invalidates_global() {
    std::error_condition cond(1, mutating_error_category());
    g_r12_opt.emplace(7);
    (void)cond.message();
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_error_code_message_invalidates_escaped() {
    std::optional<int> local = 3;
    g_r12_escaped_opt = &local;
    std::error_code ec(1, mutating_error_category());
    (void)ec.message();
    return *local;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Round-14 regressions: cross-type error_code vs error_condition comparisons & virtual category ops

inline std::optional<int> g_r14_opt;
inline std::optional<int>* g_r14_escaped_opt = nullptr;

class MutatingEquivErrorCategory final : public std::error_category {
public:
    const char* name() const noexcept override { return "mutating_equiv"; }
    std::string message(int) const override { return "mutating_equiv"; }
    std::error_condition default_error_condition(int ev) const noexcept override {
        g_r14_opt.reset();
        if (g_r14_escaped_opt) g_r14_escaped_opt->reset();
        return std::error_condition(ev, *this);
    }
    bool equivalent(int, const std::error_condition&) const noexcept override {
        g_r14_opt.reset();
        if (g_r14_escaped_opt) g_r14_escaped_opt->reset();
        return false;
    }
    bool equivalent(const std::error_code&, int) const noexcept override {
        g_r14_opt.reset();
        if (g_r14_escaped_opt) g_r14_escaped_opt->reset();
        return false;
    }
};

inline const std::error_category& mutating_equiv_error_category() {
    static const MutatingEquivErrorCategory cat;
    return cat;
}

int bad_r14_error_code_eq_condition_invalidates_global() {
    std::error_code code(1, mutating_equiv_error_category());
    std::error_condition cond(1, std::generic_category());
    g_r14_opt.emplace(1);
    (void)(code == cond);
    return *g_r14_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r14_condition_eq_error_code_invalidates_global() {
    std::error_code code(1, mutating_equiv_error_category());
    std::error_condition cond(1, std::generic_category());
    g_r14_opt.emplace(1);
    (void)(cond == code);
    return *g_r14_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r14_error_code_ne_condition_invalidates_global() {
    std::error_code code(1, mutating_equiv_error_category());
    std::error_condition cond(1, std::generic_category());
    g_r14_opt.emplace(1);
    (void)(code != cond);
    return *g_r14_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r14_condition_ne_error_code_invalidates_global() {
    std::error_code code(1, mutating_equiv_error_category());
    std::error_condition cond(1, std::generic_category());
    g_r14_opt.emplace(1);
    (void)(cond != code);
    return *g_r14_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r14_error_code_eq_condition_invalidates_escaped() {
    std::optional<int> local = 1;
    g_r14_escaped_opt = &local;
    std::error_code code(1, mutating_equiv_error_category());
    std::error_condition cond(1, std::generic_category());
    (void)(code == cond);
    return *local;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r14_error_code_eq_errc_invalidates_global() {
    std::error_code code(1, mutating_equiv_error_category());
    g_r14_opt.emplace(1);
    (void)(code == std::errc::invalid_argument);
    return *g_r14_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r14_optional_error_code_eq_condition_invalidates_global() {
    std::optional<std::error_code> ocode(std::error_code(1, mutating_equiv_error_category()));
    std::error_condition cond(1, std::generic_category());
    g_r14_opt.emplace(1);
    (void)(ocode == cond);
    return *g_r14_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r14_optional_error_code_eq_optional_condition_invalidates_global() {
    std::optional<std::error_code> ocode(std::error_code(1, mutating_equiv_error_category()));
    std::optional<std::error_condition> ocond(std::error_condition(1, std::generic_category()));
    g_r14_opt.emplace(1);
    (void)(ocode == ocond);
    return *g_r14_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r14_error_code_default_error_condition_invalidates_global() {
    std::error_code code(1, mutating_equiv_error_category());
    g_r14_opt.emplace(1);
    (void)code.default_error_condition();
    return *g_r14_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

enum class R14MutatingErrCode { Fail = 1 };

inline std::error_code make_error_code(R14MutatingErrCode e) {
    g_r14_opt.reset();
    return std::error_code(static_cast<int>(e), mutating_equiv_error_category());
}

namespace std {
template <>
struct is_error_code_enum<R14MutatingErrCode> : true_type {};
}  // namespace std

int bad_r14_error_code_enum_ctor_invalidates_global() {
    g_r14_opt.emplace(1);
    std::error_code code(R14MutatingErrCode::Fail);
    (void)code;
    return *g_r14_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int good_r14_same_type_error_code_and_condition_comparisons_preserve_global() {
    std::error_code code1(1, mutating_equiv_error_category());
    std::error_code code2(2, mutating_equiv_error_category());
    std::error_condition cond1(1, mutating_equiv_error_category());
    std::error_condition cond2(2, mutating_equiv_error_category());
    std::optional<std::error_code> ocode1(code1);
    std::optional<std::error_code> ocode2(code2);
    g_r14_opt.emplace(42);
    (void)(code1 == code2);
    (void)(code1 != code2);
    (void)(code1 < code2);
    (void)(code1 <=> code2);
    (void)(cond1 == cond2);
    (void)(cond1 != cond2);
    (void)(cond1 < cond2);
    (void)(cond1 <=> cond2);
    (void)(ocode1 == ocode2);
    (void)(ocode1 == code2);
    return *g_r14_opt;
}

int bad_r12_expected_err_copy_ctor_invalidates_global() {
    std::expected<int, R12SideEffectCopyErr> src(std::unexpect, 1);
    g_r12_opt.emplace(1);
    std::expected<int, R12SideEffectCopyErr> dst(src);
    (void)dst;
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_expected_err_move_ctor_invalidates_global() {
    std::expected<int, R12SideEffectCopyErr> src(std::unexpect, 1);
    g_r12_opt.emplace(1);
    std::expected<int, R12SideEffectCopyErr> dst(std::move(src));
    (void)dst;
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_expected_void_err_copy_ctor_invalidates_global() {
    std::expected<void, R12SideEffectCopyErr> src(std::unexpect, 1);
    g_r12_opt.emplace(1);
    std::expected<void, R12SideEffectCopyErr> dst(src);
    (void)dst;
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_expected_err_converting_ctor_invalidates_global() {
    std::expected<int, R12SideEffectConvertErr> src(std::unexpect, 2);
    g_r12_opt.emplace(1);
    std::expected<int, int> dst(src);
    (void)dst;
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_expected_err_copy_assign_invalidates_global() {
    std::expected<int, R12SideEffectAssignErr> src(std::unexpect, 1);
    std::expected<int, R12SideEffectAssignErr> dst(std::unexpect, 2);
    g_r12_opt.emplace(1);
    dst = src;
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_expected_err_unexpected_assign_invalidates_global() {
    std::expected<int, R12SideEffectCopyErr> dst = 1;
    std::unexpected<R12SideEffectCopyErr> u(std::in_place, 3);
    g_r12_opt.emplace(1);
    dst = u;
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_expected_err_dtor_assign_invalidates_global() {
    std::expected<int, R12SideEffectDtorErr> dst(std::unexpect, 1);
    g_r12_opt.emplace(1);
    dst = 42;
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_expected_err_member_swap_copy_invalidates_global() {
    std::expected<int, R12SideEffectCopyErr> a(std::unexpect, 1);
    std::expected<int, R12SideEffectCopyErr> b = 2;
    g_r12_opt.emplace(1);
    a.swap(b);
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_expected_err_member_swap_adl_invalidates_global() {
    std::expected<int, R12SideEffectSwapErr> a(std::unexpect, 1);
    std::expected<int, R12SideEffectSwapErr> b(std::unexpect, 2);
    g_r12_opt.emplace(1);
    a.swap(b);
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_expected_err_std_swap_adl_invalidates_global() {
    std::expected<int, R12SideEffectSwapErr> a(std::unexpect, 1);
    std::expected<int, R12SideEffectSwapErr> b(std::unexpect, 2);
    g_r12_opt.emplace(1);
    std::swap(a, b);
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_std_bind_side_effect_callable_invalidates_global() {
    R12SideEffectBindFn fn;
    g_r12_opt.emplace(1);
    auto bound = std::bind(fn, 1);
    (void)bound;
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_std_bind_front_side_effect_callable_invalidates_global() {
    R12SideEffectBindFn fn;
    g_r12_opt.emplace(1);
    auto bound = std::bind_front(fn, 1);
    (void)bound;
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_std_bind_back_side_effect_callable_invalidates_global() {
    R12SideEffectBindFn fn;
    g_r12_opt.emplace(1);
    auto bound = std::bind_back(fn, 1);
    (void)bound;
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_std_bind_side_effect_arg_invalidates_global() {
    R12SideEffectBindArg arg;
    g_r12_opt.emplace(1);
    auto bound = std::bind(r12_consume_arg, arg);
    (void)bound;
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_std_bind_front_side_effect_move_arg_invalidates_global() {
    R12SideEffectBindMoveOnlyArg arg;
    g_r12_opt.emplace(1);
    auto bound = std::bind_front(r12_consume_move_arg, std::move(arg));
    (void)bound;
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_std_bind_back_side_effect_dtor_arg_invalidates_global() {
    R12SideEffectBindDtorArg arg;
    g_r12_opt.emplace(1);
    (void)std::bind_back(r12_consume_dtor_arg, arg);
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_std_bind_side_effect_lambda_capture_invalidates_global() {
    R12SideEffectBindArg arg;
    auto lam = [a = arg]() { (void)a; };
    g_r12_opt.emplace(1);
    auto bound = std::bind(lam);
    (void)bound;
    return *g_r12_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r12_std_bind_side_effect_invalidates_escaped_local() {
    std::optional<int> local = 5;
    g_r12_escaped_opt = &local;
    R12SideEffectBindFn fn;
    auto bound = std::bind(fn, 1);
    (void)bound;
    return *local;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (must NOT warn)
int good_r12_error_code_pure_observers_preserve_global() {
    std::error_code ec(1, mutating_error_category());
    std::error_condition cond(1, mutating_error_category());
    g_r12_opt.emplace(7);
    int v = ec.value() + cond.value();
    (void)ec.category();
    (void)cond.category();
    if (static_cast<bool>(ec) && static_cast<bool>(cond)) {
        return *g_r12_opt + v;
    }
    return *g_r12_opt;
}

int good_r12_expected_trivial_err_ops_preserve_global() {
    std::expected<int, R12TrivialErr> a(std::unexpect, 1);
    std::expected<int, R12TrivialErr> b = 2;
    std::expected<void, R12TrivialErr> va(std::unexpect, 3);
    g_r12_opt.emplace(9);
    std::expected<int, R12TrivialErr> c(a);
    std::expected<int, R12TrivialErr> d(std::move(c));
    std::expected<void, R12TrivialErr> vb(va);
    d = b;
    d = std::unexpected(R12TrivialErr{4});
    a.swap(b);
    std::swap(a, b);
    (void)d;
    (void)vb;
    return *g_r12_opt;
}

int good_r12_std_bind_trivial_and_ref_preserve_global() {
    R12TrivialBindFn tfn{1};
    R12TrivialBindArg targ{2};
    R12SideEffectBindFn sfn;
    R12SideEffectBindArg sarg;
    g_r12_opt.emplace(11);
    auto b1 = std::bind(tfn, 1);
    auto b2 = std::bind_front(tfn, 2);
    auto b3 = std::bind_back(tfn, 3);
    auto b4 = std::bind(r12_consume_trivial_arg, targ);
    auto b5 = std::bind(r12_consume_ref_arg, std::ref(sarg));
    auto b6 = std::bind(r12_consume_cref_arg, std::cref(sarg));
    auto b7 = std::bind(std::ref(sfn), std::placeholders::_1);
    auto b8 = std::bind_front(r12_consume_ref_arg, std::ref(sarg));
    auto b9 = std::bind_back(r12_consume_cref_arg, std::cref(sarg));
    (void)b1;
    (void)b2;
    (void)b3;
    (void)b4;
    (void)b5;
    (void)b6;
    (void)b7;
    (void)b8;
    (void)b9;
    return *g_r12_opt;
}

// ============================================================================
// 8p. Round-13: std::function / move_only_function copy/move/assign/dtor effects
// ============================================================================

std::optional<int> g_r13_opt;
std::optional<int>* g_r13_escaped_opt = nullptr;

struct R13SideEffectCopyCallable {
    R13SideEffectCopyCallable() = default;
    R13SideEffectCopyCallable(const R13SideEffectCopyCallable&) { g_r13_opt.reset(); }
    void operator()() const {}
};

struct R13DefaultCtorMutator {
    R13DefaultCtorMutator() { g_r13_opt.reset(); }
    void operator()() const {}
};

struct R13DtorMutator {
    ~R13DtorMutator() { g_r13_opt.reset(); }
    void operator()() const {}
};

struct R13TrivialCallable {
    int x;
    void operator()() const { g_r13_opt.reset(); }
};

struct R13CallbackBox {
    std::function<void()> cb;
};

// Positive cases (must warn)
int bad_r13_std_function_copy_ctor_invalidates_global(const std::function<void()>& source) {
    g_r13_opt.emplace(1);
    std::function<void()> copy(source);
    (void)copy;
    return *g_r13_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r13_std_function_copy_ctor_mutating_callable_invalidates_global() {
    std::function<void()> source = R13SideEffectCopyCallable{};
    g_r13_opt.emplace(1);
    std::function<void()> copy(source);
    (void)copy;
    return *g_r13_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r13_std_function_copy_ctor_invalidates_escaped_local(
    const std::function<void()>& source) {
    std::optional<int> local;
    g_r13_escaped_opt = &local;
    local.emplace(1);
    std::function<void()> copy(source);
    (void)copy;
    return *local;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r13_std_function_move_ctor_invalidates_global(std::function<void()> source) {
    g_r13_opt.emplace(1);
    std::function<void()> moved(std::move(source));
    (void)moved;
    return *g_r13_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r13_std_function_copy_assign_invalidates_global(std::function<void()>& dst,
                                                        const std::function<void()>& src) {
    g_r13_opt.emplace(1);
    dst = src;
    return *g_r13_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r13_std_function_null_assign_invalidates_global(std::function<void()>& dst) {
    g_r13_opt.emplace(1);
    dst = nullptr;
    return *g_r13_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r13_std_function_dtor_invalidates_global() {
    {
        std::function<void()> tmp = R13DtorMutator{};
        g_r13_opt.emplace(1);
        (void)tmp;
    }
    return *g_r13_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r13_std_function_converting_ctor_side_effect_callable_invalidates_global() {
    R13SideEffectCopyCallable cb;
    g_r13_opt.emplace(1);
    std::function<void()> fn(cb);
    (void)fn;
    return *g_r13_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r13_callback_box_copy_invalidates_global(const R13CallbackBox& src) {
    g_r13_opt.emplace(1);
    R13CallbackBox copy(src);
    (void)copy;
    return *g_r13_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r13_optional_std_function_copy_invalidates_global(
    const std::optional<std::function<void()>>& src) {
    g_r13_opt.emplace(1);
    std::optional<std::function<void()>> copy(src);
    (void)copy;
    return *g_r13_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r13_std_swap_std_function_invalidates_global(std::function<void()>& a,
                                                     std::function<void()>& b) {
    g_r13_opt.emplace(1);
    std::swap(a, b);
    return *g_r13_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

#if defined(__cpp_lib_move_only_function) && __cpp_lib_move_only_function >= 202110L
int bad_r13_move_only_function_move_ctor_invalidates_global(
    std::move_only_function<void()> src) {
    g_r13_opt.emplace(1);
    std::move_only_function<void()> moved(std::move(src));
    (void)moved;
    return *g_r13_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r13_move_only_function_in_place_ctor_invalidates_global() {
    g_r13_opt.emplace(1);
    std::move_only_function<void()> fn(std::in_place_type<R13DefaultCtorMutator>);
    (void)fn;
    return *g_r13_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}
#endif

// Negative cases (must NOT warn)
int good_r13_std_function_default_and_nullptr_preserve_global() {
    g_r13_opt.emplace(42);
    std::function<void()> f1;
    std::function<void()> f2(nullptr);
    std::function<void()> f3 = nullptr;
    std::function<void()> f4{};
    R13CallbackBox box;
    (void)f1;
    (void)f2;
    (void)f3;
    (void)f4;
    (void)box;
    return *g_r13_opt;
}

int good_r13_std_function_trivial_callable_preserves_global() {
    R13TrivialCallable tc{7};
    g_r13_opt.emplace(42);
    std::function<void()> f1 = [] {};
    std::function<void()> f2 = &noop_free_fn;
    std::function<void()> f3(tc);
    (void)f1;
    (void)f2;
    (void)f3;
    return *g_r13_opt;
}

int good_r13_std_function_copy_preserves_unescaped_local(const std::function<void()>& src) {
    std::optional<int> local = 7;
    std::function<void()> copy(src);
    (void)copy;
    return *local;
}

#if defined(__cpp_lib_move_only_function) && __cpp_lib_move_only_function >= 202110L
int good_r13_move_only_function_default_and_nullptr_preserve_global() {
    g_r13_opt.emplace(42);
    std::move_only_function<void()> f1;
    std::move_only_function<void()> f2(nullptr);
    std::move_only_function<void()> f3 = nullptr;
    (void)f1;
    (void)f2;
    (void)f3;
    return *g_r13_opt;
}
#endif

// ============================================================================
// 8q. Round-15: Aggregate InitListExpr base initializers & delete/new side effects
// ============================================================================

std::optional<int> g_r15_opt;
std::optional<int>* g_r15_escaped_opt = nullptr;

struct R15EmptyBase {};

struct R15HolderWithEmptyBase : R15EmptyBase {
    std::optional<int>& ref;
    void clear() const { ref.reset(); }
};

struct R15PtrHolderWithEmptyBase : R15EmptyBase {
    std::optional<int>* ptr;
    void clear() const { ptr->reset(); }
};

struct R15RefBase {
    std::optional<int>& ref;
    void clear() const { ref.reset(); }
};

struct R15DerivedFromRefBase : R15RefBase {
    int x;
};

struct R15MultiDerived : R15EmptyBase, R15RefBase {
    std::optional<int>& ref2;
    void clear_both() const {
        ref.reset();
        ref2.reset();
    }
};

struct R15BitfieldHolder : R15EmptyBase {
    int : 4;
    std::optional<int>& ref;
    void clear() const { ref.reset(); }
};

struct R15SafeDerived : R15EmptyBase {
    int x;
    const std::optional<int>& cref;
    std::optional<int> copy;
    void mutate();
};

struct R15CustomDel {
    int x = 0;
    static void operator delete(void* p) {
        g_r15_opt.reset();
        ::operator delete(p);
    }
};

struct R15CustomArrayDel {
    int x = 0;
    static void operator delete[](void* p) {
        g_r15_opt.reset();
        ::operator delete[](p);
    }
};

struct R15DestroyingDel {
    int x = 0;
    static void operator delete(R15DestroyingDel* p, std::destroying_delete_t) {
        g_r15_opt.reset();
        ::operator delete(p);
    }
};

struct R15SizedDel {
    int x = 0;
    static void operator delete(void* p, std::size_t) {
        g_r15_opt.reset();
        ::operator delete(p);
    }
};

struct R15CustomNew {
    int x = 0;
    static void* operator new(std::size_t n) {
        g_r15_opt.reset();
        return ::operator new(n);
    }
};

struct R15CustomArrayNew {
    int x = 0;
    static void* operator new[](std::size_t n) {
        g_r15_opt.reset();
        return ::operator new[](n);
    }
};

struct R15PolyBase {
    virtual ~R15PolyBase() = default;
};

struct R15DtorMut {
    ~R15DtorMut() { g_r15_opt.reset(); }
};

struct R15Plain {
    int x = 0;
};

// Positive cases (must warn): aggregate base initializers
int bad_r15_agg_empty_base_ref_field() {
    std::optional<int> opt = 1;
    R15HolderWithEmptyBase h{{}, opt};
    h.clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r15_agg_empty_base_ptr_field() {
    std::optional<int> opt = 1;
    R15PtrHolderWithEmptyBase h{{}, &opt};
    h.clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r15_agg_ref_base_explicit_braces() {
    std::optional<int> opt = 1;
    R15DerivedFromRefBase d{{opt}, 1};
    d.clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r15_agg_ref_base_brace_elision() {
    std::optional<int> opt = 1;
    R15DerivedFromRefBase d{opt, 1};
    d.clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r15_agg_multi_base_ref_in_base_and_derived() {
    std::optional<int> opt1 = 1;
    std::optional<int> opt2 = 2;
    R15MultiDerived d{{}, {opt1}, opt2};
    d.clear_both();
    return *opt1 + *opt2;  // expected-warning 2 {{unchecked dereference of optional/expected value}}
}

int bad_r15_agg_unnamed_bitfield_before_ref() {
    std::optional<int> opt = 1;
    R15BitfieldHolder h{{}, opt};
    h.clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r15_agg_paren_init_empty_base_ref() {
    std::optional<int> opt = 1;
    R15HolderWithEmptyBase h(R15EmptyBase{}, opt);
    h.clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (must NOT warn): non-escaping aggregates with bases
int good_r15_agg_empty_base_non_escaping() {
    std::optional<int> opt = 1;
    R15SafeDerived d{{}, 42, opt, opt};
    opt.emplace(5);
    d.mutate();
    return *opt;
}

int good_r15_agg_ref_base_other_opt_preserved() {
    std::optional<int> opt = 1;
    std::optional<int> other = 2;
    R15DerivedFromRefBase d{{other}, 1};
    d.clear();
    return *opt;
}

// Positive cases (must warn): class-specific delete/new and polymorphic delete
int bad_r15_class_operator_delete_invalidates_global(R15CustomDel* p) {
    g_r15_opt.emplace(1);
    delete p;
    return *g_r15_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r15_class_operator_delete_invalidates_escaped_local(R15CustomDel* p) {
    std::optional<int> local;
    g_r15_escaped_opt = &local;
    local.emplace(1);
    delete p;
    return *local;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r15_class_operator_delete_array_invalidates_global(R15CustomArrayDel* p) {
    g_r15_opt.emplace(1);
    delete[] p;
    return *g_r15_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r15_destroying_operator_delete_invalidates_global(R15DestroyingDel* p) {
    g_r15_opt.emplace(1);
    delete p;
    return *g_r15_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r15_sized_operator_delete_invalidates_global(R15SizedDel* p) {
    g_r15_opt.emplace(1);
    delete p;
    return *g_r15_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r15_class_operator_new_invalidates_global() {
    g_r15_opt.emplace(1);
    R15CustomNew* p = new R15CustomNew();
    (void)p;
    return *g_r15_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r15_class_operator_new_array_invalidates_global() {
    g_r15_opt.emplace(1);
    R15CustomArrayNew* p = new R15CustomArrayNew[2];
    (void)p;
    return *g_r15_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r15_polymorphic_base_delete_invalidates_global(R15PolyBase* p) {
    g_r15_opt.emplace(1);
    delete p;
    return *g_r15_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r15_delete_array_mutating_dtor_invalidates_global(R15DtorMut* p) {
    g_r15_opt.emplace(1);
    delete[] p;
    return *g_r15_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (must NOT warn): plain delete on trivially destructible non-polymorphic types
int good_r15_plain_delete_preserves_global_and_escaped(R15Plain* p, R15Plain* arr) {
    std::optional<int> local;
    g_r15_escaped_opt = &local;
    local.emplace(1);
    g_r15_opt.emplace(2);
    delete p;
    delete[] arr;
    delete new int(1);
    delete[] new int[2];
    return *local + *g_r15_opt;
}

int good_r15_class_delete_preserves_unescaped_local(R15CustomDel* p) {
    std::optional<int> local = 7;
    delete p;
    return *local;
}

int good_r15_global_qualified_delete_bypasses_class_delete(R15CustomDel* p) {
    g_r15_opt.emplace(3);
    ::delete p;
    return *g_r15_opt;
}

// ============================================================================
// 8r. Round-16: Exception unwinding invalidates global engagement facts
// ============================================================================

static std::optional<int> g_r16_opt;
static OptHolder g_r16_holder;
static std::optional<int>* g_r16_opt_ptr = &g_r16_opt;
extern std::optional<int>& g_r16_opt_ref;
static bool g_r16_ok = false;

struct R16GlobalPtrHolder {
    std::optional<int>* p = &g_r16_opt;
};
static R16GlobalPtrHolder g_r16_ptr_holder;

struct R16GlobalResetGuard {
    ~R16GlobalResetGuard() { g_r16_opt.reset(); }
};

struct R16GlobalStructResetGuard {
    ~R16GlobalStructResetGuard() { g_r16_holder.opt.reset(); }
};

struct R16FlipGlobalBoolGuard {
    ~R16FlipGlobalBoolGuard() { g_r16_ok = true; }
};

struct R16RebindPtrFieldGuard {
    std::optional<int>* empty_opt;
    ~R16RebindPtrFieldGuard() { g_r16_ptr_holder.p = empty_opt; }
};

struct R16MutCtorExc {
    R16MutCtorExc() { g_r16_opt.reset(); }
};

struct R16MutCopyExc {
    R16MutCopyExc() = default;
    R16MutCopyExc(const R16MutCopyExc&) { g_r16_opt.reset(); }
};

// Positive cases (must warn)
int bad_r16_try_throw_unwinds_global_reset_guard() {
    try {
        R16GlobalResetGuard r;
        g_r16_opt.emplace(1);
        throw 1;
    } catch (...) {
        return *g_r16_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

int bad_r16_try_throw_unwinds_global_cached_bool() {
    bool ok = false;
    try {
        R16GlobalResetGuard r;
        g_r16_opt.emplace(1);
        ok = g_r16_opt.has_value();
        throw 1;
    } catch (...) {
        if (ok) {
            return *g_r16_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    return 0;
}

int bad_r16_try_throw_unwinds_global_cached_bool_without_emplace() {
    bool ok = g_r16_opt.has_value();
    try {
        R16GlobalResetGuard r;
        throw 1;
    } catch (...) {
        if (ok) {
            return *g_r16_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    return 0;
}

int bad_r16_try_throw_unwinds_global_struct_member() {
    try {
        R16GlobalStructResetGuard r;
        g_r16_holder.opt.emplace(1);
        throw 1;
    } catch (...) {
        return *g_r16_holder.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

int bad_r16_try_throw_unwinds_global_ptr() {
    try {
        R16GlobalResetGuard r;
        g_r16_opt_ptr->emplace(1);
        throw 1;
    } catch (...) {
        return **g_r16_opt_ptr;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

int bad_r16_try_throw_unwinds_global_ref() {
    try {
        R16GlobalResetGuard r;
        g_r16_opt_ref.emplace(1);
        throw 1;
    } catch (...) {
        return *g_r16_opt_ref;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

int bad_r16_try_throw_unwinds_global_struct_ptr_field_rebind(std::optional<int>& empty_opt) {
    auto& ref = *g_r16_ptr_holder.p;
    try {
        R16RebindPtrFieldGuard r{&empty_opt};
        throw 1;
    } catch (...) {
        if (ref.has_value()) {
            return **g_r16_ptr_holder.p;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    return 0;
}

int bad_r16_try_throw_unwinds_global_bool_flag_for_local() {
    std::optional<int> loc;
    g_r16_ok = loc.has_value();
    try {
        R16FlipGlobalBoolGuard r;
        throw 1;
    } catch (...) {
        if (g_r16_ok) {
            return *loc;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    return 0;
}

int bad_r16_try_pure_throwing_call_unwinds_global_guard(const std::vector<int>& v) {
    try {
        R16GlobalResetGuard r;
        g_r16_opt.emplace(1);
        (void)v.at(0);
    } catch (...) {
        return *g_r16_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r16_try_nested_unwinds_outer_global_guard() {
    try {
        R16GlobalResetGuard r;
        try {
            g_r16_opt.emplace(1);
            throw 1;
        } catch (const char*) {
            return 0;
        }
    } catch (...) {
        return *g_r16_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

int bad_r16_try_nested_rethrow_unwinds_outer_global_guard() {
    try {
        R16GlobalResetGuard r;
        try {
            throw 1;
        } catch (int) {
            g_r16_opt.emplace(1);
            throw;
        }
    } catch (...) {
        return *g_r16_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

int bad_r16_try_throw_exc_ctor_mutates_global() {
    try {
        g_r16_opt.emplace(1);
        throw R16MutCtorExc{};
    } catch (...) {
        return *g_r16_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

int bad_r16_try_throw_exc_copy_mutates_global() {
    R16MutCopyExc exc;
    try {
        g_r16_opt.emplace(1);
        throw exc;
    } catch (...) {
        return *g_r16_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

struct R16MemberHolder {
    std::optional<int> opt;
    struct ThisResetGuard {
        R16MemberHolder* self;
        ~ThisResetGuard() { self->opt.reset(); }
    };

    int bad_r16_try_this_guard_unwinds() {
        try {
            ThisResetGuard r{this};
            opt.emplace(1);
            throw 1;
        } catch (...) {
            return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
};

// Negative cases (must NOT warn): unescaped local optionals/bools preserved across unwinding
int good_r16_try_unescaped_local_preserved() {
    std::optional<int> loc(1);
    try {
        R16GlobalResetGuard r;
        throw 1;
    } catch (...) {
        return *loc;
    }
}

int good_r16_try_unescaped_local_cached_bool_preserved() {
    std::optional<int> loc(1);
    bool ok = loc.has_value();
    try {
        R16GlobalResetGuard r;
        throw 1;
    } catch (...) {
        if (ok) {
            return *loc;
        }
    }
    return 0;
}

int good_r16_try_global_rechecked_in_catch() {
    try {
        R16GlobalResetGuard r;
        g_r16_opt.emplace(1);
        throw 1;
    } catch (...) {
        if (g_r16_opt.has_value()) {
            return *g_r16_opt;
        }
    }
    return 0;
}

// ============================================================================
// 8s. Round-17: Aliased ref/ptr parameter invalidation & ref-bearing captures
// ============================================================================

static std::optional<int> g_r17_opt;
static std::optional<int> g_r17_opt2;

struct R17OptPair {
    std::optional<int> opt;
    std::optional<int> opt2;
    void clear();

    // Positive cases (must warn): `this->opt` vs aliased ref/ptr/struct param
    int bad_r17_ref_param_resets_this_opt(std::optional<int>& a) {
        if (opt.has_value()) {
            a.reset();
            return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
        return 0;
    }

    int bad_r17_ref_param_resets_const_this_opt(std::optional<int>& a) const {
        if (opt.has_value()) {
            a.reset();
            return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
        return 0;
    }

    int bad_r17_this_opt_resets_ref_param(std::optional<int>& a) {
        if (a.has_value()) {
            opt.reset();
            return *a;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
        return 0;
    }

    int bad_r17_other_struct_resets_this_opt(R17OptPair& other) {
        if (opt.has_value()) {
            other.opt.reset();
            return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
        return 0;
    }

    int bad_r17_other_struct_clear_resets_this_opt(R17OptPair& other) {
        if (opt.has_value()) {
            other.clear();
            return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
        return 0;
    }

    // Negative cases (must NOT warn): distinct sibling members of same `this`
    int good_r17_sibling_member_reset_preserves_this_opt() {
        if (opt.has_value()) {
            opt2.reset();
            return *opt;
        }
        return 0;
    }
};

// Positive cases (must warn): possibly aliased ref/ptr/global/struct mutations
int bad_r17_two_ref_params_reset(std::optional<int>& a, std::optional<int>& b) {
    if (a.has_value()) {
        b.reset();
        return *a;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r17_const_ref_and_mut_ref_reset(const std::optional<int>& a, std::optional<int>& b) {
    if (a.has_value()) {
        b.reset();
        return *a;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r17_two_ptr_params_reset(std::optional<int>* a, std::optional<int>* b) {
    if (*a) {
        b->reset();
        return **a;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r17_const_ptr_and_mut_ptr_reset(const std::optional<int>* a, std::optional<int>* b) {
    if (*a) {
        b->reset();
        return **a;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r17_ref_param_cached_bool_invalidated(std::optional<int>& a, std::optional<int>& b) {
    bool ok = a.has_value();
    b.reset();
    if (ok) {
        return *a;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r17_const_ref_cached_bool_invalidated(const std::optional<int>& a,
                                              std::optional<int>& b) {
    bool ok = a.has_value();
    b = std::nullopt;
    if (ok) {
        return *a;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r17_ref_param_assign_unknown_invalidates(std::optional<int>& a,
                                                 std::optional<int>& b,
                                                 std::optional<int> other) {
    if (a.has_value()) {
        b = other;
        return *a;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r17_ref_param_swap_invalidates(std::optional<int>& a,
                                       std::optional<int>& b,
                                       std::optional<int> other) {
    if (a.has_value()) {
        b.swap(other);
        return *a;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r17_ref_param_resets_global(std::optional<int>& a) {
    if (g_r17_opt.has_value()) {
        a.reset();
        return *g_r17_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r17_global_resets_ref_param(std::optional<int>& a) {
    if (a.has_value()) {
        g_r17_opt.reset();
        return *a;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r17_two_struct_ref_params_field_reset(R17OptPair& s1, R17OptPair& s2) {
    if (s1.opt.has_value()) {
        s2.opt.reset();
        return *s1.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r17_two_struct_ref_params_method_clear(R17OptPair& s1, R17OptPair& s2) {
    if (s1.opt.has_value()) {
        s2.clear();
        return *s1.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r17_const_struct_ref_and_mut_struct_ref(const R17OptPair& s1, R17OptPair& s2) {
    bool ok = s1.opt.has_value();
    s2.clear();
    if (ok) {
        return *s1.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r17_two_struct_ptr_params_field_reset(R17OptPair* s1, R17OptPair* s2) {
    if (s1->opt.has_value()) {
        s2->opt.reset();
        return *s1->opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r17_expected_ref_params_alias(std::expected<int, int>& a, std::expected<int, int>& b) {
    if (a.has_value()) {
        b = std::unexpected(1);
        return *a;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r17_empty_then_alias_emplace_not_pruned(std::optional<int>& a, std::optional<int>& b) {
    if (!a.has_value()) {
        b.emplace(2);
        if (a.has_value()) {
            std::optional<int> empty;
            return *empty;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    return 0;
}

// Negative cases (must NOT warn): non-aliasing locals, value params, direct emplace, distinct fields/types
int good_r17_distinct_locals_reset() {
    std::optional<int> a = 1;
    std::optional<int> b = 2;
    if (a.has_value()) {
        b.reset();
        return *a;
    }
    return 0;
}

int good_r17_unescaped_local_vs_ref_param(std::optional<int>& p) {
    std::optional<int> loc(1);
    p.reset();
    return *loc;
}

int good_r17_two_value_params(std::optional<int> a, std::optional<int> b) {
    if (a.has_value()) {
        b.reset();
        return *a;
    }
    return 0;
}

int good_r17_direct_emplace_on_ref_param(std::optional<int>& a) {
    a.emplace(1);
    return *a;
}

int good_r17_two_ref_params_both_emplaced(std::optional<int>& a, std::optional<int>& b) {
    a.emplace(1);
    b.emplace(2);
    return *a + *b;
}

int good_r17_distinct_struct_fields_same_param(R17OptPair& s) {
    if (s.opt.has_value()) {
        s.opt2.reset();
        return *s.opt;
    }
    return 0;
}

int good_r17_distinct_struct_fields_two_params(R17OptPair& s1, R17OptPair& s2) {
    if (s1.opt.has_value()) {
        s2.opt2.reset();
        return *s1.opt;
    }
    return 0;
}

int good_r17_distinct_optional_value_types(std::optional<int>& a, std::optional<double>& b) {
    if (a.has_value()) {
        b.reset();
        return *a;
    }
    return 0;
}

int good_r17_ref_param_and_unrelated_vector_push(std::optional<int>& a, std::vector<int>& v) {
    if (a.has_value()) {
        v.push_back(*a);
        return *a;
    }
    return 0;
}

int good_r17_distinct_globals_reset() {
    g_r17_opt.emplace(1);
    g_r17_opt2.reset();
    return *g_r17_opt;
}

// Reference-bearing records captured or copied by value
struct R17RefHolder {
    std::optional<int>& ref;
    void clear() { ref.reset(); }
    void const_clear() const { ref.reset(); }

    int bad_r17_star_this_capture_ref_field() {
        auto clear_fn = [*this] { ref.reset(); };
        ref.emplace(1);
        clear_fn();
        return *ref;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
};

struct R17PtrHolder {
    std::optional<int>* p;
    void clear() { p->reset(); }
};

struct R17OuterRefHolder {
    R17RefHolder inner;
};

struct R17DerivedRefHolder : R17RefHolder {};

struct R17RefToStructHolder {
    OptHolder& href;
};

struct R17ValHolder {
    std::optional<int> opt;
    void clear() { opt.reset(); }
};

struct R17MixedHolder {
    std::optional<int> val;
    std::optional<int>& ref;
};

struct R17DeepRefHolder {
    struct L1 {
        struct L2 {
            std::optional<int>& ref;
        } l2;
    } l1;
};

struct R17DeepValHolder {
    struct L1 {
        struct L2 {
            std::optional<int> opt;
        } l2;
    } l1;
};

void store_r17_ref_holder(R17RefHolder h);
void run_r17_stored_holders();

// Positive cases (must warn): ref/ptr-bearing records captured or copied by value
int bad_r17_ref_holder_param_by_value_capture(R17RefHolder h) {
    auto clear = [h] { h.ref.reset(); };
    h.ref.emplace(1);
    clear();
    return *h.ref;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r17_ref_holder_param_default_copy_capture(R17RefHolder h) {
    auto clear = [=] { h.ref.reset(); };
    h.ref.emplace(1);
    clear();
    return *h.ref;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r17_ref_holder_param_init_capture(R17RefHolder h) {
    auto clear = [h2 = h] { h2.ref.reset(); };
    h.ref.emplace(1);
    clear();
    return *h.ref;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r17_ref_holder_cached_bool_by_value_capture(R17RefHolder h) {
    bool ok = h.ref.has_value();
    auto clear = [h] { h.ref.reset(); };
    clear();
    if (ok) {
        return *h.ref;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r17_local_ref_holder_by_value_capture() {
    std::optional<int> opt;
    R17RefHolder h{opt};
    auto clear = [h] { h.ref.reset(); };
    opt.emplace(1);
    clear();
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r17_ptr_holder_param_by_value_capture(R17PtrHolder h) {
    auto clear = [h] { h.p->reset(); };
    h.p->emplace(1);
    clear();
    return **h.p;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r17_nested_ref_holder_by_value_capture(R17OuterRefHolder oh) {
    auto clear = [oh] { oh.inner.ref.reset(); };
    oh.inner.ref.emplace(1);
    clear();
    return *oh.inner.ref;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r17_derived_ref_holder_by_value_capture(R17DerivedRefHolder dh) {
    auto clear = [dh] { dh.ref.reset(); };
    dh.ref.emplace(1);
    clear();
    return *dh.ref;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r17_ref_to_struct_holder_by_value_capture(R17RefToStructHolder h) {
    auto clear = [h] { h.href.opt.reset(); };
    h.href.opt.emplace(1);
    clear();
    return *h.href.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r17_ref_holder_local_copy_clear(R17RefHolder h) {
    auto copy = h;
    h.ref.emplace(1);
    copy.clear();
    return *h.ref;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r17_ref_holder_local_copy_const_clear(R17RefHolder h) {
    auto copy = h;
    h.ref.emplace(1);
    copy.const_clear();
    return *h.ref;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r17_ref_holder_passed_by_value_then_opaque_call(R17RefHolder h) {
    store_r17_ref_holder(h);
    h.ref.emplace(1);
    run_r17_stored_holders();
    return *h.ref;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r17_mixed_holder_ref_field_captured(R17MixedHolder m) {
    auto clear = [m] { m.ref.reset(); };
    m.ref.emplace(1);
    clear();
    return *m.ref;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r17_deep_nested_ref_holder_by_value_capture(R17DeepRefHolder d, std::optional<int>& a) {
    auto clear = [d] { d.l1.l2.ref.reset(); };
    if (a.has_value()) {
        clear();
        return *a;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

// Negative cases (must NOT warn): value-only structs captured/copied by value
int good_r17_val_holder_by_value_capture(R17ValHolder v) {
    auto fn = [v]() mutable { v.opt.reset(); };
    v.opt.emplace(1);
    fn();
    return *v.opt;
}

int good_r17_val_holder_default_copy_capture(R17ValHolder v) {
    auto fn = [=]() mutable { v.opt.reset(); };
    v.opt.emplace(1);
    fn();
    return *v.opt;
}

int good_r17_val_holder_init_capture(R17ValHolder v) {
    auto fn = [v2 = v]() mutable { v2.opt.reset(); };
    v.opt.emplace(1);
    fn();
    return *v.opt;
}

int good_r17_mixed_holder_value_field_preserved_on_copy_capture(R17MixedHolder m) {
    auto fn = [m]() mutable {
        m.ref.reset();
        m.val.reset();
    };
    m.val.emplace(1);
    fn();
    return *m.val;
}

int good_r17_ref_holder_copy_without_later_call(R17RefHolder h) {
    auto copy = h;
    (void)copy;
    h.ref.emplace(1);
    return *h.ref;
}

int good_r17_deep_nested_val_holder_by_value_capture(R17DeepValHolder d, std::optional<int> a) {
    auto fn = [d]() mutable { d.l1.l2.opt.reset(); };
    if (a.has_value()) {
        fn();
        return *a;
    }
    return 0;
}

// ============================================================================
// 8r. Round-18: conditional bool/optional ref escapes, default args/inits,
//     and explicit member operator calls on optional/expected
// ============================================================================

static std::optional<int> r18_default_arg_opt;

void r18_consume_default(int x = *r18_default_arg_opt) { (void)x; }
void r18_mutate_default(int x = (r18_default_arg_opt.reset(), 0)) { (void)x; }
void r18_two_defaults(int a = (r18_default_arg_opt.reset(), 0), int b = *r18_default_arg_opt) {
    (void)a;
    (void)b;
}
void r18_safe_ternary_default(int x = r18_default_arg_opt.has_value() ? *r18_default_arg_opt : 0) {
    (void)x;
}
void r18_sizeof_default(int x = static_cast<int>(sizeof(*r18_default_arg_opt))) { (void)x; }

struct R18DefaultCtorArg {
    explicit R18DefaultCtorArg(int x = *r18_default_arg_opt) { (void)x; }
};

struct R18DefaultInitDeref {
    int x = *r18_default_arg_opt;
};

struct R18DefaultInitOwnField {
    std::optional<int> o;
    int x = *o;
};

struct R18Point {
    int x = 1;
};

// --- Finding 1: conditional bool& / optional& / record& escapes ---

int bad_r18_conditional_bool_ref_escape(bool cond, std::optional<int> opt) {
    bool ok = false, other = false;
    bool& r = cond ? ok : other;
    ok = opt.has_value();
    r = true;
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r18_conditional_bool_ref_compound_assign(bool cond, std::optional<int> opt) {
    bool ok = false, other = false;
    bool& r = cond ? ok : other;
    ok = opt.has_value();
    r |= true;
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r18_conditional_bool_ref_std_swap(bool cond, std::optional<int> opt) {
    bool ok = false, other = false;
    bool& r = cond ? ok : other;
    ok = opt.has_value();
    std::swap(r, other);
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r18_conditional_bool_ref_mutated_via_referent(bool cond, std::optional<int> opt) {
    bool ok = false, other = false;
    bool& r = cond ? ok : other;
    r = opt.has_value();
    ok = true;
    if (r) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r18_conditional_bool_ptr_escape(bool cond, std::optional<int> opt) {
    bool ok = false, other = false;
    bool* p = cond ? &ok : &other;
    ok = opt.has_value();
    *p = true;
    if (ok) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r18_conditional_opt_ref_escape(bool cond) {
    std::optional<int> a, b;
    std::optional<int>& r = cond ? a : b;
    a.emplace(1);
    r.reset();
    return *a;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r18_conditional_opt_ptr_escape(bool cond) {
    std::optional<int> a, b;
    std::optional<int>* p = cond ? &a : &b;
    a.emplace(1);
    p->reset();
    return *a;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r18_conditional_record_ref_escape(bool cond) {
    OptBox b1, b2;
    OptBox& rb = cond ? b1 : b2;
    b1.opt.emplace(1);
    rb.opt.reset();
    return *b1.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int good_r18_conditional_bool_ref_no_write(bool cond, std::optional<int> opt) {
    bool ok = false, other = false;
    bool& r = cond ? ok : other;
    ok = opt.has_value();
    (void)r;
    if (ok) {
        return *opt;
    }
    return 0;
}

int good_r18_conditional_const_bool_ref(bool cond, std::optional<int> opt) {
    bool ok = false, other = false;
    const bool& r = cond ? ok : other;
    ok = opt.has_value();
    (void)r;
    if (ok) {
        return *opt;
    }
    return 0;
}

int good_r18_non_aliased_bool_ref(std::optional<int> opt) {
    bool ok = opt.has_value();
    bool other = false;
    bool& r = other;
    r = true;
    if (ok) {
        return *opt;
    }
    return 0;
}

int good_r18_non_aliased_opt_ref() {
    std::optional<int> a, b;
    std::optional<int>& r = b;
    a.emplace(1);
    r.reset();
    return *a;
}

// --- Finding 2: evaluated default arguments and default member initializers ---

void bad_r18_default_arg_unchecked_deref() {
    r18_consume_default();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r18_default_arg_side_effect_resets_global() {
    r18_default_arg_opt.emplace(1);
    r18_mutate_default();
    return *r18_default_arg_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

void bad_r18_default_arg_chain_reset_then_deref() {
    r18_default_arg_opt.emplace(1);
    r18_two_defaults();  // expected-warning {{unchecked dereference of optional/expected value}}
}

void bad_r18_ctor_default_arg_unchecked_deref() {
    R18DefaultCtorArg s;  // expected-warning {{unchecked dereference of optional/expected value}}
    (void)s;
}

int bad_r18_default_init_unchecked_deref() {
    R18DefaultInitDeref s{};  // expected-warning {{unchecked dereference of optional/expected value}}
    return s.x;
}

void good_r18_default_arg_engaged_before_call() {
    r18_default_arg_opt.emplace(42);
    r18_consume_default();
}

void good_r18_default_arg_explicit_override() {
    r18_consume_default(7);
}

void good_r18_default_arg_guarded_ternary() {
    r18_safe_ternary_default();
}

void good_r18_default_arg_unevaluated_sizeof() {
    r18_sizeof_default();
}

int good_r18_default_init_engaged_before_brace() {
    r18_default_arg_opt.emplace(9);
    R18DefaultInitDeref s{};
    return s.x;
}

int good_r18_default_init_own_field_aggregate_init() {
    R18DefaultInitOwnField s{std::optional<int>(1)};
    return s.x;
}

// --- Finding 3: explicit member operator calls on optional/expected ---

int bad_r18_explicit_operator_star(std::optional<int> opt) {
    return opt.operator*();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r18_explicit_operator_arrow(std::optional<R18Point> opt) {
    return opt.operator->()->x;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r18_explicit_ptr_operator_star(std::optional<int>* p) {
    return p->operator*();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r18_explicit_expected_operator_star(std::expected<int, int> exp) {
    return exp.operator*();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r18_explicit_expected_operator_arrow(std::expected<R18Point, int> exp) {
    return exp.operator->()->x;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r18_explicit_operator_assign_nullopt() {
    std::optional<int> opt = 1;
    opt.operator=(std::nullopt);
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r18_explicit_operator_assign_nullopt_then_explicit_star() {
    std::optional<int> opt = 1;
    opt.operator=(std::nullopt);
    return opt.operator*();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r18_explicit_expected_operator_assign_unexpected() {
    std::expected<int, int> exp = 1;
    exp.operator=(std::unexpected(2));
    return exp.operator*();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r18_explicit_temp_empty_operator_star() {
    return std::optional<int>().operator*();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int good_r18_explicit_operator_star_when_engaged(std::optional<int> opt) {
    if (opt.operator bool()) {
        return opt.operator*();
    }
    return 0;
}

int good_r18_explicit_operator_arrow_when_engaged(std::optional<R18Point> opt) {
    if (opt.has_value()) {
        return opt.operator->()->x;
    }
    return 0;
}

int good_r18_explicit_ptr_operator_star_when_engaged(std::optional<int>* p) {
    if (p->has_value()) {
        return p->operator*();
    }
    return 0;
}

int good_r18_explicit_expected_operator_star_when_engaged(std::expected<int, int> exp) {
    if (exp.operator bool()) {
        return exp.operator*();
    }
    return 0;
}

int good_r18_explicit_operator_assign_value() {
    std::optional<int> opt;
    opt.operator=(42);
    return opt.operator*();
}

int good_r18_explicit_operator_assign_engaged_copy() {
    std::optional<int> a = 5;
    std::optional<int> b;
    b.operator=(a);
    return b.operator*();
}

int good_r18_explicit_operator_bool_cached_pred(std::optional<int> opt) {
    bool ok = opt.operator bool();
    if (ok) {
        return opt.operator*();
    }
    return 0;
}

int good_r18_explicit_temp_engaged_operator_star() {
    return std::make_optional(5).operator*();
}

// ============================================================================
// 8s. Round-19: avoid reapplying stale logical LHS facts after RHS side effects
// ============================================================================

static std::optional<int> r19_global_opt;
static bool r19_flag = false;

bool r19_reset_and_true(std::optional<int>& o);
bool r19_reset_and_false(std::optional<int>& o);
void r19_clear_opt(std::optional<int>& o);
bool r19_impure_cond();
bool r19_check_str(std::string s);

struct R19ResetGuard {
    std::optional<int>& ref;
    ~R19ResetGuard() { ref.reset(); }
};

void r19_default_bad_and(
    int x = (r19_global_opt.has_value() && (r19_global_opt.reset(), true)) ? *r19_global_opt : 0) {
    (void)x;
}

void r19_default_bad_or(
    int x = (!r19_global_opt.has_value() || (r19_global_opt.reset(), false)) ? 0
                                                                             : *r19_global_opt) {
    (void)x;
}

void r19_default_bad_negated_and(
    int x = (!(r19_global_opt.has_value() && (r19_global_opt.reset(), true))) ? 0
                                                                              : *r19_global_opt) {
    (void)x;
}

void r19_default_good_and(int x = (r19_global_opt.has_value() && r19_flag) ? *r19_global_opt : 0) {
    (void)x;
}

void r19_default_good_emplace(
    int x = (!r19_global_opt.has_value() && (r19_global_opt.emplace(1), true)) ? *r19_global_opt
                                                                               : 0) {
    (void)x;
}

// Positive cases (must warn): RHS side effects invalidate LHS optional/bool facts

int bad_r19_and_rhs_reset_comma(std::optional<int> o) {
    if (o.has_value() && (o.reset(), true)) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r19_and_rhs_mutating_call(std::optional<int> o) {
    if (o.has_value() && r19_reset_and_true(o)) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r19_and_rhs_clear_comma(std::optional<int> o) {
    if (o.has_value() && (r19_clear_opt(o), true)) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r19_and_rhs_assign_nullopt(std::optional<int> o) {
    if (o.has_value() && (o = std::nullopt, true)) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r19_and_rhs_global_reset() {
    if (r19_global_opt.has_value() && (r19_global_opt.reset(), true)) {
        return *r19_global_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r19_and_rhs_global_impure_call() {
    if (r19_global_opt.has_value() && r19_impure_cond()) {
        return *r19_global_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r19_or_rhs_reset_else(std::optional<int> o) {
    if (!o.has_value() || (o.reset(), false)) {
        return 0;
    } else {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

int bad_r19_or_rhs_reset_fallthrough(std::optional<int> o) {
    if (!o.has_value() || r19_reset_and_false(o)) {
        return 0;
    }
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r19_negated_and_rhs_reset(std::optional<int> o) {
    if (!(o.has_value() && (o.reset(), true))) {
        return 0;
    }
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r19_negated_and_rhs_mutating_call(std::optional<int> o) {
    if (!(o.has_value() && r19_reset_and_true(o))) {
        return 0;
    }
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r19_negated_and_global_impure_call() {
    if (!(r19_global_opt.has_value() && r19_impure_cond())) {
        return 0;
    }
    return *r19_global_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r19_and_rhs_reset_false_else(std::optional<int> o) {
    if (o.has_value() && (o.reset(), false)) {
        return 0;
    } else {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
}

int bad_r19_bool_var_and_rhs_reset(std::optional<int> o) {
    bool ok = o.has_value() && (o.reset(), true);
    if (ok) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r19_cached_bool_lhs_and_rhs_reset(std::optional<int> o) {
    bool ok = o.has_value();
    if (ok && (o.reset(), true)) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r19_negated_cached_bool_lhs_and_rhs_reset(std::optional<int> o) {
    bool ok = o.has_value();
    if (!(ok && (o.reset(), true))) {
        return 0;
    }
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r19_nested_and_lhs_rhs_reset(std::optional<int> o, bool other) {
    if ((o.has_value() && (o.reset(), true)) && other) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r19_nested_and_or_rhs_reset(std::optional<int> o, std::optional<int> b) {
    if (o.has_value() && (b.has_value() || (o.reset(), true))) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r19_eq_true_and_rhs_reset(std::optional<int> o) {
    if ((o.has_value() && (o.reset(), true)) == true) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r19_while_and_rhs_reset(std::optional<int> o) {
    while (o.has_value() && (o.reset(), true)) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r19_for_and_rhs_reset(std::optional<int> o) {
    for (; o.has_value() && (o.reset(), true);) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r19_do_while_and_rhs_reset(std::optional<int> o) {
    o.emplace(1);
    int sum = 0;
    do {
        sum += *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    } while (o.has_value() && (o.reset(), true));
    return sum;
}

int bad_r19_ternary_value_and_rhs_reset(std::optional<int> o) {
    return (o.has_value() && (o.reset(), true)) ? *o : 0;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r19_ternary_opt_init_and_rhs_reset(std::optional<int> o) {
    std::optional<int> x = (o.has_value() && (o.reset(), true)) ? o : std::optional<int>(1);
    return *x;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r19_temp_dtor_in_rhs_resets(std::optional<int> o) {
    if (o.has_value() && ((void)R19ResetGuard{o}, true)) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r19_and_negated_inner_reset_false_reaches_then(std::optional<int> a,
                                                       std::optional<int> b) {
    if (a.has_value() && !(b.has_value() && (a.reset(), false))) {
        return *a;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r19_temp_str_and_rhs_reset(std::optional<int> o) {
    if (o.has_value() && (o.reset(), r19_check_str(std::string("x")))) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

void bad_r19_default_arg_and_rhs_reset() {
    r19_default_bad_and();  // expected-warning {{unchecked dereference of optional/expected value}}
}

void bad_r19_default_arg_or_rhs_reset() {
    r19_default_bad_or();  // expected-warning {{unchecked dereference of optional/expected value}}
}

void bad_r19_default_arg_negated_and_rhs_reset() {
    r19_default_bad_negated_and();  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (must NOT warn): valid checks preserved without regressions

int good_r19_and_other_cond(std::optional<int> o, bool other_cond) {
    if (o.has_value() && other_cond) {
        return *o;
    }
    return 0;
}

int good_r19_and_local_impure_call(std::optional<int> o) {
    if (o.has_value() && r19_impure_cond()) {
        return *o;
    }
    return 0;
}

int good_r19_or_two_optionals_guard(std::optional<int> o, std::optional<int> o2) {
    if (!o.has_value() || !o2.has_value()) {
        return 0;
    }
    return *o + *o2;
}

int good_r19_negated_and_two_optionals(std::optional<int> o, std::optional<int> o2) {
    if (!(o.has_value() && o2.has_value())) {
        return 0;
    }
    return *o + *o2;
}

int good_r19_negated_and_local_impure_call(std::optional<int> o) {
    if (!(o.has_value() && r19_impure_cond())) {
        return 0;
    }
    return *o;
}

int good_r19_negated_nested_three_optionals(std::optional<int> a,
                                            std::optional<int> b,
                                            std::optional<int> c) {
    if (!((a.has_value() && b.has_value()) && c.has_value())) {
        return 0;
    }
    return *a + *b + *c;
}

int good_r19_negated_or_two_optionals(std::optional<int> a, std::optional<int> b) {
    if (!(!a.has_value() || !b.has_value())) {
        return *a + *b;
    }
    return 0;
}

int good_r19_eq_true_and_two_optionals(std::optional<int> a, std::optional<int> b) {
    if ((a.has_value() && b.has_value()) == true) {
        return *a + *b;
    }
    return 0;
}

int good_r19_not_has_value_and_rhs_emplace(std::optional<int> o) {
    if (!o.has_value() && (o.emplace(1), true)) {
        return *o;
    }
    return 0;
}

int good_r19_or_rhs_emplace_false(std::optional<int> o) {
    if (!o.has_value() || (o.emplace(1), false)) {
        return 0;
    }
    return *o;
}

int good_r19_and_temp_str_local_opt(std::optional<int> o) {
    if (o.has_value() && r19_check_str(std::string("hi"))) {
        return *o;
    }
    return 0;
}

int good_r19_and_negated_inner_reset_when_true_shortcircuits(std::optional<int> a,
                                                             std::optional<int> b) {
    if (a.has_value() && !(b.has_value() && (a.reset(), true))) {
        return *a;
    }
    return 0;
}

void good_r19_default_arg_and_pure_flag() {
    r19_default_good_and();
}

void good_r19_default_arg_emplace_rhs() {
    r19_default_good_emplace();
}

// ============================================================================
// 9a. SAFECPP_OUT_PARAM definite-write check via CFG
// ============================================================================

// Positive cases (must warn)

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_never_written(SAFECPP_OUT_PARAM int* out) {
    (void)out;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_partial_branch(bool cond, SAFECPP_OUT_PARAM int* out) {
    if (cond) {
        *out = 1;
    }
}

void out_void_early_return(bool cond, SAFECPP_OUT_PARAM int* out) {
    if (cond) {
        // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
        return;
    }
    *out = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ref_unwritten(bool cond, SAFECPP_OUT_PARAM int& out) {
    if (cond) {
        out = 10;
    }
}

// Rebinding pointer itself does NOT write to caller's out-parameter.
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_rebind_ptr_not_write(SAFECPP_OUT_PARAM int* out) {
    int local = 5;
    out = &local;
    (void)out;
}

bool out_bool_returns_true_unwritten(bool cond, SAFECPP_OUT_PARAM int* out) {
    if (!cond) {
        return false;
    }
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return true;
}

bool out_bool_returns_non_false_expr_unwritten(bool cond, SAFECPP_OUT_PARAM int* out) {
    if (cond) {
        *out = 1;
    }
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return cond;
}

bool out_bool_ref_returns_true_unwritten(bool cond, SAFECPP_OUT_PARAM int& out) {
    if (cond) {
        // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
        return true;
    }
    out = 99;
    return true;
}

// Forward-declared annotation must still be enforced at out-of-line definition.
void out_forward_declared(bool cond, SAFECPP_OUT_PARAM int* out);
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_forward_declared(bool cond, int* out) {
    if (cond) *out = 1;
}

// Creating local pointer/reference aliases must NOT count as writing the out-parameter.

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ptr_alias_unwritten(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    (void)alias;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ref_alias_unwritten(SAFECPP_OUT_PARAM int& out) {
    int& alias = out;
    (void)alias;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_deref_ref_alias_unwritten(SAFECPP_OUT_PARAM int* out) {
    int& alias = *out;
    (void)alias;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_addr_ptr_alias_unwritten(SAFECPP_OUT_PARAM int& out) {
    int* alias = &out;
    (void)alias;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_assign_ptr_alias_unwritten(SAFECPP_OUT_PARAM int* out) {
    int* alias = nullptr;
    alias = out;
    (void)alias;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ptr_alias_const_read_unwritten(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    read_const_int_ptr(alias);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ref_alias_const_read_unwritten(SAFECPP_OUT_PARAM int& out) {
    int& alias = out;
    read_const_int_ref(alias);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ptr_alias_rebound_before_write(SAFECPP_OUT_PARAM int* out) {
    int local = 0;
    int* alias = out;
    alias = &local;
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ptr_alias_partial_branch(bool cond, SAFECPP_OUT_PARAM int* out) {
    int local = 0;
    int* alias = &local;
    if (cond) {
        alias = out;
    }
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ptr_alias_rebound_by_callee(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    rebind_int_ptr_ref(alias);
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ptr_alias_rebound_by_ptr_ptr(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    rebind_int_ptr_ptr(&alias);
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_rebind_out_then_write(SAFECPP_OUT_PARAM int* out) {
    int local = 0;
    out = &local;
    *out = 1;
}

bool out_bool_ptr_alias_returns_true_unwritten(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    (void)alias;
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return true;
}

// Zero-byte memory calls must NOT credit out-parameters as initialized.

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_memset_zero(SAFECPP_OUT_PARAM int* out) {
    std::memset(out, 0, 0);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_memcpy_zero(SAFECPP_OUT_PARAM int* out, const int* src) {
    std::memcpy(out, src, 0);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_memmove_zero(SAFECPP_OUT_PARAM int* out, const int* src) {
    std::memmove(out, src, 0);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_bzero_zero(SAFECPP_OUT_PARAM int* out) {
    bzero(out, 0);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_memset_constexpr_zero(SAFECPP_OUT_PARAM int* out) {
    constexpr size_t kZero = 0;
    std::memset(out, 0, kZero);
}

// Negative cases (must NOT warn)

void out_void_always_written(bool cond, SAFECPP_OUT_PARAM int* out) {
    if (cond) {
        *out = 1;
    } else {
        *out = 2;
    }
}

void out_void_ref_always_written(bool cond, SAFECPP_OUT_PARAM int& out) {
    if (cond) {
        out = 1;
        return;
    }
    out = 2;
}

void out_void_delegated_helper(SAFECPP_OUT_PARAM int* out) {
    fill_int_ptr(out);
}

void out_void_memset(SAFECPP_OUT_PARAM UnpaddedPair* out) {
    std::memset(out, 0, sizeof(*out));
}

void out_void_memcpy_nonzero(SAFECPP_OUT_PARAM int* out, const int* src) {
    std::memcpy(out, src, sizeof(*out));
}

void out_void_memmove_nonzero(SAFECPP_OUT_PARAM int* out, const int* src) {
    std::memmove(out, src, sizeof(*out));
}

void out_void_bzero_nonzero(SAFECPP_OUT_PARAM int* out) {
    bzero(out, sizeof(*out));
}

void out_void_memset_dynamic_len(SAFECPP_OUT_PARAM int* out, size_t n) {
    std::memset(out, 0, n);
}

void out_void_member_arrow(SAFECPP_OUT_PARAM UnpaddedPair* out) {
    out->a = 1;
    out->b = 2;
}

bool out_bool_false_allowed_unwritten(bool cond, SAFECPP_OUT_PARAM int* out) {
    if (!cond) {
        return false;
    }
    *out = 42;
    return true;
}

bool out_bool_ref_false_allowed(bool cond, SAFECPP_OUT_PARAM int& out) {
    if (!cond) {
        return false;
    }
    out = 7;
    return true;
}

bool out_bool_delegate_in_return(SAFECPP_OUT_PARAM int* out) {
    return (fill_int_ptr(out), true);
}

void out_void_noreturn_trap_ok(bool cond, SAFECPP_OUT_PARAM int* out) {
    if (!cond) fatal_trap("bad");
    *out = 5;
}

bool out_bool_noreturn_trap_ok(bool cond, SAFECPP_OUT_PARAM int* out) {
    if (!cond) fatal_trap("bad");
    *out = 5;
    return true;
}

void out_void_ptr_alias_written(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    *alias = 1;
}

void out_void_const_ptr_alias_written(SAFECPP_OUT_PARAM int* out) {
    int* const alias = out;
    *alias = 1;
}

void out_void_ref_alias_written(SAFECPP_OUT_PARAM int& out) {
    int& alias = out;
    alias = 2;
}

void out_void_deref_ref_alias_written(SAFECPP_OUT_PARAM int* out) {
    int& alias = *out;
    alias = 3;
}

void out_void_addr_ptr_alias_written(SAFECPP_OUT_PARAM int& out) {
    int* alias = &out;
    *alias = 4;
}

void out_void_addressof_ptr_alias_written(SAFECPP_OUT_PARAM int& out) {
    int* alias = std::addressof(out);
    *alias = 5;
}

void out_void_transitive_alias_written(SAFECPP_OUT_PARAM int* out) {
    int* a1 = out;
    int* a2 = a1;
    int& r = *a2;
    r = 6;
}

void out_void_ptr_alias_delayed_assign_written(SAFECPP_OUT_PARAM int* out) {
    int* alias = nullptr;
    alias = out;
    *alias = 7;
}

void out_void_ptr_alias_passed_to_nonconst_callee(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    fill_int_ptr(alias);
}

void out_void_ref_alias_passed_to_nonconst_callee(SAFECPP_OUT_PARAM int& out) {
    int& alias = out;
    fill_int_ref(alias);
}

void out_void_member_alias_written(SAFECPP_OUT_PARAM UnpaddedPair* out) {
    int& ra = out->a;
    int& rb = out->b;
    ra = 1;
    rb = 2;
}

void out_void_ptr_alias_both_branches(bool cond, SAFECPP_OUT_PARAM int* out) {
    int* alias = nullptr;
    if (cond) {
        alias = out;
    } else {
        alias = out;
    }
    *alias = 8;
}

void out_void_alias_survives_out_rebind(SAFECPP_OUT_PARAM int* out) {
    int local = 0;
    int* alias = out;
    out = &local;
    *alias = 9;
}

// Pointer arithmetic / non-zero indexing invalidation (positive cases: must warn)

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ptr_alias_preinc_unwritten(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    ++alias;
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ptr_alias_postinc_unwritten(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    alias++;
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ptr_alias_predec_unwritten(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    --alias;
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ptr_alias_postdec_unwritten(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    alias--;
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ptr_alias_add_assign_unwritten(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    alias += 1;
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ptr_alias_sub_assign_unwritten(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    alias -= 1;
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_direct_preinc_unwritten(SAFECPP_OUT_PARAM int* out) {
    ++out;
    *out = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_direct_add_assign_unwritten(SAFECPP_OUT_PARAM int* out) {
    out += 1;
    *out = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ptr_alias_nonzero_subscript_unwritten(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    alias[1] = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_direct_nonzero_subscript_unwritten(SAFECPP_OUT_PARAM int* out) {
    out[1] = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ptr_alias_dynamic_subscript_unwritten(SAFECPP_OUT_PARAM int* out, int idx) {
    int* alias = out;
    alias[idx] = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_ptr_ref_alias_preinc_unwritten(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    int*& ref_alias = alias;
    ++ref_alias;
    *alias = 1;
}

// Pointer arithmetic / zero indexing (negative cases: must NOT warn)

void out_void_ptr_alias_zero_subscript_written(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    alias[0] = 1;
}

void out_void_direct_zero_subscript_written(SAFECPP_OUT_PARAM int* out) {
    out[0] = 1;
}

void out_void_ptr_alias_written_before_preinc(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    *alias = 1;
    ++alias;
}

void out_void_ptr_alias_rebound_after_preinc(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    ++alias;
    alias = out;
    *alias = 1;
}

void out_void_alias_survives_out_preinc(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    ++out;
    *alias = 1;
}

void out_void_ptr_alias_deref_compound_written(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    *alias += 1;
}

void out_void_ptr_alias_deref_preinc_written(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    ++(*alias);
}

void out_void_ptr_alias_addr_zero_subscript_written(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    int* p = &alias[0];
    *p = 1;
}

// Round-14: delayed pointer-to-pointer / indirect alias invalidation in OutParamAnalyzer

struct OutPtrHolder {
    int** pp;
};

struct OutPtrRefHolder {
    int*& rp;
};

// Positive cases (must warn)

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_r14_delayed_ptr_ptr_assign_unwritten(SAFECPP_OUT_PARAM int* out) {
    int other = 0;
    int* alias = out;
    int** pp = nullptr;
    pp = &alias;
    *pp = &other;
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_r14_delayed_addressof_assign_unwritten(SAFECPP_OUT_PARAM int* out) {
    int other = 0;
    int* alias = out;
    int** pp = nullptr;
    pp = std::addressof(alias);
    *pp = &other;
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_r14_struct_member_ptr_ptr_assign_unwritten(SAFECPP_OUT_PARAM int* out) {
    int other = 0;
    int* alias = out;
    OutPtrHolder s{nullptr};
    s.pp = &alias;
    *s.pp = &other;
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_r14_struct_aggregate_ptr_ptr_init_unwritten(SAFECPP_OUT_PARAM int* out) {
    int other = 0;
    int* alias = out;
    OutPtrHolder s{&alias};
    *s.pp = &other;
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_r14_array_elem_ptr_ptr_assign_unwritten(SAFECPP_OUT_PARAM int* out) {
    int other = 0;
    int* alias = out;
    int** arr[1] = {nullptr};
    arr[0] = &alias;
    *arr[0] = &other;
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_r14_escaped_alias_rebound_before_indirect_overwrite_unwritten(
    SAFECPP_OUT_PARAM int* out) {
    int other = 0;
    int* alias = nullptr;
    int** pp = &alias;
    alias = out;
    *pp = &other;
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_r14_delayed_out_param_addr_assign_unwritten(SAFECPP_OUT_PARAM int* out) {
    int other = 0;
    int** pp = nullptr;
    pp = &out;
    *pp = &other;
    *out = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_r14_auto_ref_rebind_unwritten(SAFECPP_OUT_PARAM int* out) {
    int other = 0;
    int* alias = out;
    auto& r = alias;
    r = &other;
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_r14_struct_ref_holder_rebind_unwritten(SAFECPP_OUT_PARAM int* out) {
    int other = 0;
    int* alias = out;
    OutPtrRefHolder holder{alias};
    holder.rp = &other;
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_r14_std_swap_alias_unwritten(SAFECPP_OUT_PARAM int* out) {
    int other = 0;
    int* alias = out;
    int* p = &other;
    std::swap(alias, p);
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_r14_std_exchange_alias_unwritten(SAFECPP_OUT_PARAM int* out) {
    int other = 0;
    int* alias = out;
    (void)std::exchange(alias, &other);
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_r14_lambda_ref_capture_rebind_unwritten(SAFECPP_OUT_PARAM int* out) {
    int other = 0;
    int* alias = out;
    auto rebind = [&alias, &other] { alias = &other; };
    rebind();
    *alias = 1;
}

// Negative cases (must NOT warn)

void out_void_r14_clean_alias_written(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    *alias = 1;
}

void out_void_r14_delayed_alias_addr_direct_out_still_written(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    int** pp = nullptr;
    pp = &alias;
    (void)pp;
    *out = 1;
}

void out_void_r14_const_ptr_alias_addr_still_written(SAFECPP_OUT_PARAM int* out) {
    int* const alias = out;
    int* const* cpp = nullptr;
    cpp = &alias;
    (void)cpp;
    *alias = 1;
}

void out_void_r14_addressof_deref_alias_still_written(SAFECPP_OUT_PARAM int* out) {
    int* alias = out;
    int* p = std::addressof(*alias);
    *p = 1;
}

// Round-11: Exception edges (try/catch/throw/noexcept) in OutParamAnalyzer

void out_may_throw();
int out_may_throw_int();
void out_noexcept_fn() noexcept;
void out_fill_or_throw(int* p);
[[noreturn]] void out_throw_noreturn();
[[noreturn]] void out_abort_noexcept() noexcept;

// Positive cases (must warn)
void out_void_try_may_throw_before_write_catch_return(SAFECPP_OUT_PARAM int* out) {
    try {
        out_may_throw();
        *out = 1;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_try_may_throw_before_write_catch_fallthrough(SAFECPP_OUT_PARAM int* out) {
    try {
        out_may_throw();
        *out = 1;
    } catch (...) {
    }
}

void out_void_try_explicit_throw_catch_return(bool cond, SAFECPP_OUT_PARAM int* out) {
    try {
        if (cond) {
            throw 1;
        }
        *out = 1;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
}

void out_void_try_fill_or_throw_catch_return(SAFECPP_OUT_PARAM int* out) {
    try {
        out_fill_or_throw(out);
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
}

void out_void_try_assign_rhs_may_throw_catch_return(SAFECPP_OUT_PARAM int* out) {
    try {
        *out = out_may_throw_int();
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
}

void out_void_try_noreturn_throwing_catch_return(SAFECPP_OUT_PARAM int* out) {
    try {
        out_throw_noreturn();
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
}

void out_void_nested_try_rethrow_outer_catch_return(SAFECPP_OUT_PARAM int* out) {
    try {
        try {
            out_may_throw();
        } catch (...) {
            throw;
        }
        *out = 1;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
}

bool out_bool_try_may_throw_catch_return_true(SAFECPP_OUT_PARAM int* out) {
    try {
        out_may_throw();
        *out = 1;
        return true;
    } catch (...) {
        return true;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void out_void_try_may_throw_no_write_rethrow(SAFECPP_OUT_PARAM int* out) {
    try {
        out_may_throw();
    } catch (...) {
        throw;
    }
}

// Negative cases (must NOT warn)
void out_void_try_write_before_may_throw_catch_return(SAFECPP_OUT_PARAM int* out) {
    try {
        *out = 1;
        out_may_throw();
    } catch (...) {
        return;
    }
}

void out_void_try_noexcept_before_write_catch_return(SAFECPP_OUT_PARAM int* out) {
    try {
        out_noexcept_fn();
        *out = 1;
    } catch (...) {
        return;
    }
}

void out_void_try_write_before_noexcept_catch_return(SAFECPP_OUT_PARAM int* out) {
    try {
        *out = 1;
        out_noexcept_fn();
    } catch (...) {
        return;
    }
}

void out_void_try_may_throw_catch_writes_and_returns(SAFECPP_OUT_PARAM int* out) {
    try {
        out_may_throw();
        *out = 1;
    } catch (...) {
        *out = 2;
        return;
    }
}

void out_void_try_may_throw_catch_writes_and_falls_through(SAFECPP_OUT_PARAM int* out) {
    try {
        out_may_throw();
        *out = 1;
    } catch (...) {
        *out = 2;
    }
}

void out_void_try_may_throw_write_catch_rethrow(SAFECPP_OUT_PARAM int* out) {
    try {
        out_may_throw();
        *out = 1;
    } catch (...) {
        throw;
    }
}

void out_void_try_noreturn_throwing_catch_rethrow(SAFECPP_OUT_PARAM int* out) {
    try {
        out_throw_noreturn();
    } catch (...) {
        throw;
    }
}

void out_void_try_noreturn_noexcept_catch_return(SAFECPP_OUT_PARAM int* out) {
    try {
        out_abort_noexcept();
    } catch (...) {
        return;
    }
}

void out_void_try_always_throw_catch_writes(SAFECPP_OUT_PARAM int* out) {
    try {
        throw 1;
    } catch (...) {
        *out = 2;
    }
}

void out_void_try_write_then_explicit_throw_catch_return(SAFECPP_OUT_PARAM int* out) {
    try {
        *out = 1;
        throw 1;
    } catch (...) {
        return;
    }
}

void out_void_try_typed_catch_writes_uncaught_exits(SAFECPP_OUT_PARAM int* out) {
    try {
        out_may_throw();
        *out = 1;
    } catch (int) {
        *out = 2;
        return;
    }
}

bool out_bool_try_may_throw_catch_return_false(SAFECPP_OUT_PARAM int* out) {
    try {
        out_may_throw();
        *out = 1;
        return true;
    } catch (...) {
        return false;
    }
}

// ============================================================================
// 9b. Raw byte operations on structs with padding bytes
// ============================================================================

struct PaddedInternal {
    char c;
    int x;
};

struct PaddedTrailing {
    int x;
    char c;
};

struct PaddedWithDouble {
    int a;
    double d;
};

struct NestedPadded {
    PaddedInternal inner;
    int tail;
};

struct BitfieldPadded {
    uint32_t a : 10;
    uint32_t b : 10;
};

struct UnpaddedDoubleAndI64 {
    double d;
    int64_t x;
};

struct UnpaddedTwoIntsAndDouble {
    int a;
    int b;
    double d;
};

struct __attribute__((packed)) PackedStruct {
    char c;
    double d;
};

struct BitfieldTight {
    uint32_t a : 16;
    uint32_t b : 16;
};

union PaddedUnionSingle {
    PaddedInternal p;
};

struct PacketWithPaddedUnion {
    PaddedUnionSingle u;
};

union PaddedUnionWithRaw {
    PaddedInternal p;
    uint64_t raw;
};

union PaddedUnionArray {
    PaddedInternal arr[2];
};

union NestedPaddedUnion {
    PaddedUnionSingle inner;
};

union DiffSizeUnion {
    uint64_t wide;
    uint32_t narrow;
};

struct AnonPaddedUnionStruct {
    union {
        PaddedInternal p;
    };
};

union CleanScalarUnion {
    int a;
    float b;
};

union CleanStructAndRawUnion {
    UnpaddedPair pair;
    uint64_t raw;
};

union CleanArrayUnion {
    UnpaddedPair arr[2];
    uint64_t raw[2];
};

struct CleanUnionPacket {
    CleanScalarUnion u;
    int tag;
};

void padding_leak_positive(int fd, std::FILE* fp) {
    PaddedInternal s{1, 2};
    PaddedInternal s2{1, 2};
    PaddedTrailing t{10, 'a'};
    PaddedWithDouble d{1, 2.5};
    NestedPadded n{{'z', 3}, 4};
    BitfieldPadded bf{1, 2};
    UnpaddedPair ui{1, 2};
    PaddedUnionSingle pu{};
    pu.p.c = 1;
    pu.p.x = 2;
    PacketWithPaddedUnion pkt{};
    pkt.u.p.c = 1;
    pkt.u.p.x = 2;
    PaddedUnionWithRaw pur{};
    pur.p.c = 1;
    pur.p.x = 2;
    PaddedUnionArray pua{};
    pua.arr[0].c = 1;
    pua.arr[0].x = 2;
    NestedPaddedUnion npu{};
    npu.inner.p.c = 1;
    npu.inner.p.x = 2;
    DiffSizeUnion dsu{};
    dsu.narrow = 7;
    AnonPaddedUnionStruct apu{};
    apu.p.c = 1;
    apu.p.x = 2;
    char buf[64]{};

    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &s, sizeof(s));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memmove(buf, &s, sizeof(s));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)std::memcmp(&s, &s2, sizeof(s));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)write(fd, &s, sizeof(s));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)send(fd, &s, sizeof(s), 0);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)sendto(fd, &s, sizeof(s), 0, nullptr, 0);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)std::fwrite(&s, sizeof(s), 1, fp);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)write(fd, static_cast<const void*>(&t), sizeof(t));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)write(fd, reinterpret_cast<const char*>(&d), sizeof(d));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)send(fd, reinterpret_cast<const unsigned char*>(&n), sizeof(n), 0);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const std::byte*>(&bf), sizeof(bf));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)std::memcmp(&ui, &t, sizeof(ui));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &pu, sizeof(pu));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &pkt, sizeof(pkt));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &pur, sizeof(pur));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &pua, sizeof(pua));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &npu, sizeof(npu));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &dsu, sizeof(dsu));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &apu, sizeof(apu));
}

void padding_leak_negative(int fd, std::FILE* fp) {
    UnpaddedPair ui{1, 2};
    UnpaddedDoubleAndI64 ud1{1.5, 42};
    UnpaddedTwoIntsAndDouble ud2{1, 2, 3.5};
    PackedStruct pk{'x', 9.0};
    BitfieldTight bft{1, 2};
    PaddedInternal dst{};
    PacketWithPaddedUnion pkt_dst{};
    CleanScalarUnion csu{};
    csu.a = 1;
    CleanStructAndRawUnion csru{};
    csru.pair = {1, 2};
    CleanArrayUnion cau{};
    cau.arr[0] = {1, 2};
    CleanUnionPacket cup{};
    cup.u.a = 1;
    cup.tag = 2;
    char raw_buf[64]{};

    std::memcpy(raw_buf, &ui, sizeof(ui));
    std::memcpy(raw_buf, &ud1, sizeof(ud1));
    std::memcpy(raw_buf, reinterpret_cast<const char*>(&ud2), sizeof(ud2));
    std::memmove(raw_buf, reinterpret_cast<const std::byte*>(&ud1), sizeof(ud1));
    (void)std::memcmp(&ud1, &ud1, sizeof(ud1));
    (void)write(fd, &pk, sizeof(pk));
    (void)send(fd, reinterpret_cast<const unsigned char*>(&bft), sizeof(bft), 0);
    (void)std::fwrite(&ud2, sizeof(ud2), 1, fp);
    std::memcpy(raw_buf, &csu, sizeof(csu));
    std::memcpy(raw_buf, &csru, sizeof(csru));
    std::memcpy(raw_buf, &cau, sizeof(cau));
    std::memcpy(raw_buf, &cup, sizeof(cup));

    // Deserializing INTO a padded struct/union packet is not a leak.
    std::memcpy(&dst, raw_buf, sizeof(dst));
    std::memcpy(&pkt_dst, raw_buf, sizeof(pkt_dst));
    // Copying a single non-padded scalar field is not a leak.
    std::memcpy(raw_buf, &dst.x, sizeof(dst.x));
    std::memcpy(raw_buf, &pkt_dst.u.p.x, sizeof(pkt_dst.u.p.x));
}

// ============================================================================
// 10. Templates, lambdas, and generic lambdas across checks
// ============================================================================

template <typename T>
T bad_template_opt(std::optional<T> opt) {
    return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

template <typename T>
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_template_out_param(bool cond, SAFECPP_OUT_PARAM T* out) {
    if (cond) *out = T{};
}

void test_templates_and_generic_lambdas(PolyBad* pb, PolyGood* pg, std::optional<int> opt) {
    const int cx = 2;
    SliceBase base_obj;
    SliceDerived derived_obj;

    (void)bad_template_opt(opt);
    int tmp = 0;
    bad_template_out_param(true, &tmp);

    auto glam_const = [](const auto* p) {
        return const_cast<int*>(p);  // expected-warning {{const_cast removes cv-qualification and risks undefined behavior}}
    };
    (void)glam_const(&cx);

    auto glam_delete = [](auto* p) {
        delete p;  // expected-warning {{deleting polymorphic object through class without virtual destructor}}
    };
    glam_delete(pb);
    glam_delete(pg);

    auto glam_slice = [](auto obj) {
        SliceBase b = obj;  // expected-warning {{object slicing drops derived subobject when copying or assigning by value}}
        return b.a;
    };
    (void)glam_slice(base_obj);
    (void)glam_slice(derived_obj);

    auto glam_safe_slice = [](auto obj) {
        SliceBase b = obj;
        return b.a;
    };
    (void)glam_safe_slice(base_obj);

    auto lam_opt_bad = [](std::optional<int> o) {
        return o.value();  // expected-warning {{unchecked dereference of optional/expected value}}
    };
    (void)lam_opt_bad(opt);

    auto glam_opt_bad = [](auto o) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    };
    (void)glam_opt_bad(opt);

    auto glam_opt_good = [](auto o) {
        return o.has_value() ? *o : 0;
    };
    (void)glam_opt_good(opt);

    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    auto lam_out_bad = [](bool c, SAFECPP_OUT_PARAM int* out) {
        if (c) *out = 1;
    };
    lam_out_bad(true, &tmp);

    auto lam_out_good = [](bool c, SAFECPP_OUT_PARAM int* out) {
        if (!c) fatal_trap("bad");
        *out = 1;
    };
    lam_out_good(true, &tmp);
}

// ============================================================================
// 11. unique_ptr with fancy D::pointer vs built-in raw pointer
// ============================================================================

struct FancyPtr {
    int* raw = nullptr;

    FancyPtr() { g_erased_opt.reset(); }
    FancyPtr(std::nullptr_t) : raw(nullptr) { g_erased_opt.reset(); }
    FancyPtr(const FancyPtr& o) : raw(o.raw) { g_erased_opt.reset(); }
    FancyPtr& operator=(const FancyPtr& o) {
        raw = o.raw;
        g_erased_opt.reset();
        return *this;
    }
    FancyPtr& operator=(std::nullptr_t) {
        raw = nullptr;
        g_erased_opt.reset();
        return *this;
    }
    explicit operator bool() const {
        g_erased_opt.reset();
        return raw != nullptr;
    }
    int& operator*() const {
        g_erased_opt.reset();
        return *raw;
    }
    int* operator->() const {
        g_erased_opt.reset();
        return raw;
    }
    int& operator[](std::size_t i) const {
        g_erased_opt.reset();
        return raw[i];
    }
    friend bool operator==(const FancyPtr& a, const FancyPtr& b) {
        g_erased_opt.reset();
        return a.raw == b.raw;
    }
    friend bool operator!=(const FancyPtr& a, const FancyPtr& b) {
        g_erased_opt.reset();
        return a.raw != b.raw;
    }
    friend bool operator<(const FancyPtr& a, const FancyPtr& b) {
        g_erased_opt.reset();
        return a.raw < b.raw;
    }
    friend std::strong_ordering operator<=>(const FancyPtr& a, const FancyPtr& b) {
        g_erased_opt.reset();
        return a.raw <=> b.raw;
    }
};

struct FancyDeleter {
    using pointer = FancyPtr;
    void operator()(pointer) const {}
};

struct PlainCustomDeleter {
    void operator()(int* p) const { delete p; }
};

int bad_fancy_unique_ptr_eq(const std::unique_ptr<int, FancyDeleter>& a,
                            const std::unique_ptr<int, FancyDeleter>& b) {
    g_erased_opt.emplace(1);
    (void)(a == b);
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_fancy_unique_ptr_ne(const std::unique_ptr<int, FancyDeleter>& a,
                            const std::unique_ptr<int, FancyDeleter>& b) {
    g_erased_opt.emplace(1);
    (void)(a != b);
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_fancy_unique_ptr_lt(const std::unique_ptr<int, FancyDeleter>& a,
                            const std::unique_ptr<int, FancyDeleter>& b) {
    g_erased_opt.emplace(1);
    (void)(a < b);
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_fancy_unique_ptr_spaceship(const std::unique_ptr<int, FancyDeleter>& a,
                                   const std::unique_ptr<int, FancyDeleter>& b) {
    g_erased_opt.emplace(1);
    (void)(a <=> b);
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_fancy_unique_ptr_nullptr_rhs(const std::unique_ptr<int, FancyDeleter>& a) {
    g_erased_opt.emplace(1);
    (void)(a == nullptr);
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_fancy_unique_ptr_nullptr_lhs(const std::unique_ptr<int, FancyDeleter>& a) {
    g_erased_opt.emplace(1);
    (void)(nullptr == a);
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_fancy_unique_ptr_bool(const std::unique_ptr<int, FancyDeleter>& a) {
    g_erased_opt.emplace(1);
    (void)static_cast<bool>(a);
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_fancy_unique_ptr_get(const std::unique_ptr<int, FancyDeleter>& a) {
    g_erased_opt.emplace(1);
    (void)a.get();
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_fancy_unique_ptr_deref(const std::unique_ptr<int, FancyDeleter>& a) {
    g_erased_opt.emplace(1);
    (void)*a;
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_fancy_unique_ptr_subscript(const std::unique_ptr<int[], FancyDeleter>& a) {
    g_erased_opt.emplace(1);
    (void)a[0];
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_fancy_unique_ptr_if_bool(const std::unique_ptr<int, FancyDeleter>& a) {
    g_erased_opt.emplace(1);
    if (a) {
        return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_fancy_unique_ptr_default_ctor() {
    g_erased_opt.emplace(1);
    std::unique_ptr<int, FancyDeleter> local_fancy;
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_fancy_unique_ptr_array_eq(const std::unique_ptr<int[], FancyDeleter>& a,
                                  const std::unique_ptr<int[], FancyDeleter>& b) {
    g_erased_opt.emplace(1);
    (void)(a == b);
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_fancy_unique_ptr_ref_deleter_eq(const std::unique_ptr<int, FancyDeleter&>& a,
                                        const std::unique_ptr<int, FancyDeleter&>& b) {
    g_erased_opt.emplace(1);
    (void)(a == b);
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_fancy_unique_ptr_in_optional_eq(
    const std::optional<std::unique_ptr<int, FancyDeleter>>& a,
    const std::optional<std::unique_ptr<int, FancyDeleter>>& b) {
    g_erased_opt.emplace(1);
    (void)(a == b);
    return *g_erased_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int good_builtin_unique_ptr_ops_stay_pure(
    const std::unique_ptr<int>& a,
    const std::unique_ptr<int>& b,
    const std::unique_ptr<int, PlainCustomDeleter>& c,
    const std::unique_ptr<int, PlainCustomDeleter>& d,
    const std::unique_ptr<int[]>& arr_a,
    const std::unique_ptr<int[]>& arr_b) {
    g_erased_opt.emplace(42);
    (void)(a == b);
    (void)(a != b);
    (void)(a < b);
    (void)(a <=> b);
    (void)(a == nullptr);
    (void)(nullptr == a);
    (void)static_cast<bool>(a);
    (void)a.get();
    (void)(c == d);
    (void)(c != d);
    (void)(c < d);
    (void)(c <=> d);
    (void)(c == nullptr);
    (void)(nullptr == c);
    (void)static_cast<bool>(c);
    (void)c.get();
    (void)(arr_a == arr_b);
    (void)(arr_a == nullptr);
    (void)arr_a.get();
    return *g_erased_opt;
}

int good_builtin_unique_ptr_default_ctor_stays_pure() {
    g_erased_opt.emplace(7);
    const std::unique_ptr<int> u1;
    const std::unique_ptr<int, PlainCustomDeleter> u2;
    (void)(u1 == nullptr);
    (void)(u2 == nullptr);
    return *g_erased_opt;
}

// ============================================================================
// 8v. Round-22: basic_string / basic_string_view char_traits purity checks
// ============================================================================

std::optional<int> g_r22_opt;

struct R22MutatingTraits : std::char_traits<char> {
    static char* copy(char* s1, const char* s2, std::size_t n) {
        g_r22_opt.reset();
        return std::char_traits<char>::copy(s1, s2, n);
    }
    static char* move(char* s1, const char* s2, std::size_t n) {
        g_r22_opt.reset();
        return std::char_traits<char>::move(s1, s2, n);
    }
    static char* assign(char* s, std::size_t n, char a) {
        g_r22_opt.reset();
        return std::char_traits<char>::assign(s, n, a);
    }
    static void assign(char& r, const char& a) noexcept {
        g_r22_opt.reset();
        r = a;
    }
    static std::size_t length(const char* s) {
        g_r22_opt.reset();
        return std::char_traits<char>::length(s);
    }
    static int compare(const char* s1, const char* s2, std::size_t n) {
        g_r22_opt.reset();
        return std::char_traits<char>::compare(s1, s2, n);
    }
    static const char* find(const char* p, std::size_t n, const char& ch) {
        g_r22_opt.reset();
        return std::char_traits<char>::find(p, n, ch);
    }
    static bool eq(char a, char b) noexcept {
        g_r22_opt.reset();
        return a == b;
    }
    static bool lt(char a, char b) noexcept {
        g_r22_opt.reset();
        return a < b;
    }
};

struct R22CustomChar {
    char c;
};

namespace std {
template <>
struct char_traits<R22CustomChar> {
    using char_type = R22CustomChar;
    using int_type = int;
    using off_type = streamoff;
    using pos_type = streampos;
    using state_type = mbstate_t;
    static void assign(char_type& r, const char_type& a) noexcept {
        g_r22_opt.reset();
        r = a;
    }
    static bool eq(char_type a, char_type b) noexcept {
        g_r22_opt.reset();
        return a.c == b.c;
    }
    static bool lt(char_type a, char_type b) noexcept {
        g_r22_opt.reset();
        return a.c < b.c;
    }
    static int compare(const char_type*, const char_type*, std::size_t) {
        g_r22_opt.reset();
        return 0;
    }
    static std::size_t length(const char_type*) {
        g_r22_opt.reset();
        return 0;
    }
    static const char_type* find(const char_type*, std::size_t, const char_type&) {
        g_r22_opt.reset();
        return nullptr;
    }
    static char_type* move(char_type* s1, const char_type*, std::size_t) {
        g_r22_opt.reset();
        return s1;
    }
    static char_type* copy(char_type* s1, const char_type*, std::size_t) {
        g_r22_opt.reset();
        return s1;
    }
    static char_type* assign(char_type* s, std::size_t, char_type) {
        g_r22_opt.reset();
        return s;
    }
    static int_type not_eof(int_type c) noexcept { return c; }
    static char_type to_char_type(int_type c) noexcept {
        return R22CustomChar{static_cast<char>(c)};
    }
    static int_type to_int_type(char_type c) noexcept { return c.c; }
    static bool eq_int_type(int_type c1, int_type c2) noexcept { return c1 == c2; }
    static int_type eof() noexcept { return -1; }
};
}  // namespace std

using R22MutStr = std::basic_string<char, R22MutatingTraits>;
using R22MutSV = std::basic_string_view<char, R22MutatingTraits>;

// Positive cases: custom Traits / user-specialized char_traits must invalidate global optional
int bad_r22_basic_string_custom_traits_copy_ctor(const R22MutStr& source) {
    g_r22_opt.emplace(1);
    R22MutStr copy(source);
    (void)copy;
    return *g_r22_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r22_basic_string_custom_traits_cstr_ctor(const char* cstr) {
    g_r22_opt.emplace(1);
    R22MutStr s(cstr);
    (void)s;
    return *g_r22_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r22_basic_string_custom_traits_nch_ctor() {
    g_r22_opt.emplace(1);
    R22MutStr s(5, 'a');
    (void)s;
    return *g_r22_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r22_basic_string_custom_traits_substr(const R22MutStr& source) {
    g_r22_opt.emplace(1);
    auto sub = source.substr(0, 1);
    (void)sub;
    return *g_r22_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r22_optional_basic_string_custom_traits_copy(
    const std::optional<R22MutStr>& source) {
    g_r22_opt.emplace(1);
    auto copy = source;
    (void)copy;
    return *g_r22_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r22_basic_string_view_custom_traits_cstr_ctor(const char* cstr) {
    g_r22_opt.emplace(1);
    R22MutSV sv(cstr);
    (void)sv;
    return *g_r22_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r22_basic_string_custom_traits_eq_and_cmp(const R22MutStr& a, const R22MutStr& b) {
    g_r22_opt.emplace(1);
    (void)(a == b);
    return *g_r22_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r22_basic_string_custom_traits_spaceship(const R22MutStr& a, const R22MutStr& b) {
    g_r22_opt.emplace(1);
    (void)(a <=> b);
    return *g_r22_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r22_basic_string_custom_traits_std_swap(R22MutStr& a, R22MutStr& b) {
    g_r22_opt.emplace(1);
    std::swap(a, b);
    return *g_r22_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r22_basic_string_user_char_traits_spec_copy(
    const std::basic_string<R22CustomChar>& source) {
    g_r22_opt.emplace(1);
    std::basic_string<R22CustomChar> copy(source);
    (void)copy;
    return *g_r22_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r22_basic_string_custom_traits_dtor() {
    {
        R22MutStr local;
        g_r22_opt.emplace(1);
        (void)local;
    }
    return *g_r22_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases: standard std::string / std::string_view / wide strings stay 100% pure
int good_r22_std_string_and_sv_ops_stay_pure(
    const std::string& source,
    const char* cstr,
    const std::optional<std::string>& opt_source,
    const std::wstring& ws,
    const std::u8string& u8s,
    const std::u16string& u16s,
    const std::u32string& u32s) {
    g_r22_opt.emplace(42);
    std::string copy(source);
    std::string from_cstr(cstr);
    std::string from_nch(5, 'a');
    auto sub = source.substr(0, 1);
    std::string_view sv(cstr);
    auto opt_copy = opt_source;
    std::wstring ws_copy(ws);
    std::u8string u8_copy(u8s);
    std::u16string u16_copy(u16s);
    std::u32string u32_copy(u32s);
    (void)(copy == from_cstr);
    (void)(copy <=> from_nch);
    (void)sub;
    (void)sv;
    (void)opt_copy;
    (void)ws_copy;
    (void)u8_copy;
    (void)u16_copy;
    (void)u32_copy;
    return *g_r22_opt;
}

// Round 23: custom allocator max_size() and container adaptor observer side effects
static std::optional<int> g_r23_opt;

template <typename T>
struct R23MutatingMaxSizeAlloc {
    using value_type = T;
    R23MutatingMaxSizeAlloc() = default;
    template <typename U>
    R23MutatingMaxSizeAlloc(const R23MutatingMaxSizeAlloc<U>&) noexcept {}
    T* allocate(std::size_t n) { return std::allocator<T>{}.allocate(n); }
    void deallocate(T* p, std::size_t n) noexcept { std::allocator<T>{}.deallocate(p, n); }
    std::size_t max_size() const noexcept {
        g_r23_opt.reset();
        return 1024;
    }
    bool operator==(const R23MutatingMaxSizeAlloc&) const noexcept { return true; }
};

struct R23MutatingSeq {
    using value_type = int;
    using reference = int&;
    using const_reference = const int&;
    using size_type = std::size_t;
    int v = 0;
    bool empty() const {
        g_r23_opt.reset();
        return false;
    }
    std::size_t size() const {
        g_r23_opt.reset();
        return 1;
    }
    const int& back() const {
        g_r23_opt.reset();
        return v;
    }
    const int& front() const {
        g_r23_opt.reset();
        return v;
    }
};

using R23MutVec = std::vector<int, R23MutatingMaxSizeAlloc<int>>;
using R23MutDeque = std::deque<int, R23MutatingMaxSizeAlloc<int>>;
using R23MutList = std::list<int, R23MutatingMaxSizeAlloc<int>>;
using R23MutFwdList = std::forward_list<int, R23MutatingMaxSizeAlloc<int>>;
using R23MutStr = std::basic_string<char, std::char_traits<char>, R23MutatingMaxSizeAlloc<char>>;
using R23MutSet = std::set<int, std::less<int>, R23MutatingMaxSizeAlloc<int>>;
using R23MutMap = std::map<int, int, std::less<int>,
                           R23MutatingMaxSizeAlloc<std::pair<const int, int>>>;
using R23MutUSet = std::unordered_set<int, std::hash<int>, std::equal_to<int>,
                                      R23MutatingMaxSizeAlloc<int>>;
using R23MutUMap = std::unordered_map<int, int, std::hash<int>, std::equal_to<int>,
                                      R23MutatingMaxSizeAlloc<std::pair<const int, int>>>;

// Positive cases: custom allocator max_size() and custom adaptor container observers must invalidate
int bad_r23_vector_custom_alloc_max_size(const R23MutVec& v) {
    g_r23_opt.emplace(1);
    (void)v.max_size();
    return *g_r23_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r23_deque_custom_alloc_max_size(const R23MutDeque& d) {
    g_r23_opt.emplace(1);
    (void)d.max_size();
    return *g_r23_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r23_list_custom_alloc_max_size(const R23MutList& l) {
    g_r23_opt.emplace(1);
    (void)l.max_size();
    return *g_r23_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r23_forward_list_custom_alloc_max_size(const R23MutFwdList& fl) {
    g_r23_opt.emplace(1);
    (void)fl.max_size();
    return *g_r23_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r23_basic_string_custom_alloc_max_size(const R23MutStr& s) {
    g_r23_opt.emplace(1);
    (void)s.max_size();
    return *g_r23_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r23_set_custom_alloc_max_size(const R23MutSet& s) {
    g_r23_opt.emplace(1);
    (void)s.max_size();
    return *g_r23_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r23_map_custom_alloc_max_size(const R23MutMap& m) {
    g_r23_opt.emplace(1);
    (void)m.max_size();
    return *g_r23_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r23_unordered_set_custom_alloc_max_size(const R23MutUSet& us) {
    g_r23_opt.emplace(1);
    (void)us.max_size();
    return *g_r23_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r23_unordered_map_custom_alloc_max_size(const R23MutUMap& um) {
    g_r23_opt.emplace(1);
    (void)um.max_size();
    return *g_r23_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r23_stack_custom_container_empty(const std::stack<int, R23MutatingSeq>& st) {
    g_r23_opt.emplace(1);
    (void)st.empty();
    return *g_r23_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r23_stack_custom_container_top(const std::stack<int, R23MutatingSeq>& st) {
    g_r23_opt.emplace(1);
    (void)st.top();
    return *g_r23_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r23_queue_custom_container_size(const std::queue<int, R23MutatingSeq>& q) {
    g_r23_opt.emplace(1);
    (void)q.size();
    return *g_r23_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r23_priority_queue_custom_container_top(
    const std::priority_queue<int, R23MutatingSeq>& pq) {
    g_r23_opt.emplace(1);
    (void)pq.top();
    return *g_r23_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r23_vector_bool_custom_alloc_max_size(
    const std::vector<bool, R23MutatingMaxSizeAlloc<bool>>& vb) {
    g_r23_opt.emplace(1);
    (void)vb.max_size();
    return *g_r23_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

struct R23UserElem {
    int x = 0;
};

namespace std {
template <>
struct allocator<R23UserElem> {
    using value_type = R23UserElem;
    allocator() noexcept = default;
    R23UserElem* allocate(std::size_t n) { return static_cast<R23UserElem*>(::operator new(n * sizeof(R23UserElem))); }
    void deallocate(R23UserElem* p, std::size_t) noexcept { ::operator delete(p); }
    std::size_t max_size() const noexcept {
        g_r23_opt.reset();
        return 16;
    }
    bool operator==(const allocator&) const noexcept { return true; }
};
}  // namespace std

int bad_r23_vector_user_specialized_std_allocator_max_size(const std::vector<R23UserElem>& v) {
    g_r23_opt.emplace(1);
    (void)v.max_size();
    return *g_r23_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases: default std::allocator max_size(), allocator-independent observers on
// raw-pointer custom allocators, and standard container adaptors stay pure
int good_r23_default_allocator_max_size_stays_pure(
    const std::vector<int>& v,
    const std::vector<bool>& vb,
    const std::deque<int>& d,
    const std::list<int>& l,
    const std::forward_list<int>& fl,
    const std::array<int, 4>& a,
    const std::string& s,
    std::string_view sv,
    const std::set<int>& st,
    const std::map<int, int>& m,
    const std::unordered_set<int>& us,
    const std::unordered_map<int, int>& um) {
    g_r23_opt.emplace(42);
    (void)v.max_size();
    (void)vb.max_size();
    (void)d.max_size();
    (void)l.max_size();
    (void)fl.max_size();
    (void)a.max_size();
    (void)s.max_size();
    (void)sv.max_size();
    (void)st.max_size();
    (void)m.max_size();
    (void)us.max_size();
    (void)um.max_size();
    return *g_r23_opt;
}

int good_r23_custom_raw_alloc_allocator_independent_observers_stay_pure(
    const R23MutVec& v,
    const R23MutStr& s,
    const R23MutSet& st,
    const R23MutUMap& um) {
    g_r23_opt.emplace(42);
    (void)v.empty();
    (void)v.size();
    (void)v.capacity();
    (void)v.data();
    (void)v.front();
    (void)v.back();
    (void)v.begin();
    (void)v.end();
    (void)s.empty();
    (void)s.size();
    (void)s.capacity();
    (void)s.data();
    (void)s.c_str();
    (void)st.empty();
    (void)st.size();
    (void)um.empty();
    (void)um.size();
    (void)um.bucket_count();
    (void)um.load_factor();
    return *g_r23_opt;
}

int good_r23_std_adaptors_stay_pure(
    const std::stack<int>& st,
    const std::queue<int>& q,
    const std::priority_queue<int>& pq) {
    g_r23_opt.emplace(42);
    (void)st.empty();
    (void)st.size();
    (void)st.top();
    (void)q.empty();
    (void)q.size();
    (void)q.front();
    (void)q.back();
    (void)pq.empty();
    (void)pq.size();
    (void)pq.top();
    return *g_r23_opt;
}

// ============================================================================
// Round 24: Path-sensitive inline branching in SAFECPP_OUT_PARAM defaults &
//           default-argument unwrapping in scanf format collection
// ============================================================================

[[noreturn]] void r24_stop() noexcept;
[[noreturn]] void r24_stop_throwing();
extern bool g_r24_flag;
extern const char* g_r24_dyn_fmt;

void r24_consume_ternary_false(int = false ? (r24_stop(), 0) : 0);
void r24_consume_ternary_true(int = true ? (r24_stop(), 0) : 0);
void r24_consume_ternary_true_live(int = true ? 0 : (r24_stop(), 0));
void r24_consume_land_false(bool = false && (r24_stop(), true));
void r24_consume_land_true(bool = true && (r24_stop(), true));
void r24_consume_lor_true(bool = true || (r24_stop(), false));
void r24_consume_lor_false(bool = false || (r24_stop(), false));
void r24_consume_bco_true(int = 1 ?: (r24_stop(), 0));
void r24_consume_bco_false(int = 0 ?: (r24_stop(), 1));
void r24_consume_dyn_one_term(int = g_r24_flag ? (r24_stop(), 0) : 0);
void r24_consume_dyn_both_term(int = g_r24_flag ? (r24_stop(), 0) : (r24_stop(), 0));
void r24_consume_dyn_both_one_throws(
    int = g_r24_flag ? (r24_stop(), 0) : (r24_stop_throwing(), 0));
void r24_consume_dyn_land(bool = g_r24_flag && (r24_stop(), true));
void r24_consume_dyn_lor(bool = g_r24_flag || (r24_stop(), false));
void r24_consume_dyn_bco(int = g_r24_flag ?: (r24_stop(), 1));
void r24_consume_cond_comma_stops(int = (r24_stop(), false) ? 0 : 1);

struct R24InitTernaryFalse {
    int x = false ? (r24_stop(), 0) : 0;
};

struct R24InitTernaryTrue {
    int x = true ? (r24_stop(), 0) : 0;
};

struct R24InitLAndFalse {
    bool x = false && (r24_stop(), true);
};

struct R24InitLOrTrue {
    bool x = true || (r24_stop(), false);
};

struct R24InitBcoTrue {
    int x = 1 ?: (r24_stop(), 0);
};

struct R24InitBcoFalse {
    int x = 0 ?: (r24_stop(), 1);
};

struct R24InitDynOneTerm {
    int x = g_r24_flag ? (r24_stop(), 0) : 0;
};

struct R24InitDynBothTerm {
    int x = g_r24_flag ? (r24_stop(), 0) : (r24_stop(), 0);
};

// Positive out-param cases (must warn)
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_default_arg_ternary_false(SAFECPP_OUT_PARAM int* out) {
    r24_consume_ternary_false();
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_default_arg_ternary_true_live(SAFECPP_OUT_PARAM int* out) {
    r24_consume_ternary_true_live();
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_default_arg_land_false(SAFECPP_OUT_PARAM int* out) {
    r24_consume_land_false();
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_default_arg_lor_true(SAFECPP_OUT_PARAM int* out) {
    r24_consume_lor_true();
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_default_arg_bco_true(SAFECPP_OUT_PARAM int* out) {
    r24_consume_bco_true();
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_default_arg_dyn_one_term(SAFECPP_OUT_PARAM int* out) {
    r24_consume_dyn_one_term();
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_default_arg_dyn_land(SAFECPP_OUT_PARAM int* out) {
    r24_consume_dyn_land();
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_default_arg_dyn_lor(SAFECPP_OUT_PARAM int* out) {
    r24_consume_dyn_lor();
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_default_arg_dyn_bco(SAFECPP_OUT_PARAM int* out) {
    r24_consume_dyn_bco();
}

void bad_r24_out_default_arg_both_term_one_throws_caught(SAFECPP_OUT_PARAM int* out) {
    try {
        r24_consume_dyn_both_one_throws();
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_default_init_ternary_false(SAFECPP_OUT_PARAM int* out) {
    R24InitTernaryFalse s{};
    (void)s;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_default_init_land_false(SAFECPP_OUT_PARAM int* out) {
    R24InitLAndFalse s{};
    (void)s;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_default_init_lor_true(SAFECPP_OUT_PARAM int* out) {
    R24InitLOrTrue s{};
    (void)s;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_default_init_bco_true(SAFECPP_OUT_PARAM int* out) {
    R24InitBcoTrue s{};
    (void)s;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_default_init_dyn_one_term(SAFECPP_OUT_PARAM int* out) {
    R24InitDynOneTerm s{};
    (void)s;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_untaken_write_ternary(SAFECPP_OUT_PARAM int* out) {
    (void)(false ? (*out = 1, 0) : 0);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_untaken_write_land(SAFECPP_OUT_PARAM int* out) {
    (void)(false && (*out = 1, true));
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_untaken_write_lor(SAFECPP_OUT_PARAM int* out) {
    (void)(true || (*out = 1, false));
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_untaken_write_bco(SAFECPP_OUT_PARAM int* out) {
    (void)(1 ?: (*out = 1, 0));
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r24_out_dyn_one_branch_writes(bool c, SAFECPP_OUT_PARAM int* out) {
    (void)(c ? (*out = 1, 0) : 0);
}

// Negative out-param cases (must NOT warn)
void good_r24_out_default_arg_ternary_true(SAFECPP_OUT_PARAM int* out) {
    r24_consume_ternary_true();
}

void good_r24_out_default_arg_land_true(SAFECPP_OUT_PARAM int* out) {
    r24_consume_land_true();
}

void good_r24_out_default_arg_lor_false(SAFECPP_OUT_PARAM int* out) {
    r24_consume_lor_false();
}

void good_r24_out_default_arg_bco_false(SAFECPP_OUT_PARAM int* out) {
    r24_consume_bco_false();
}

void good_r24_out_default_arg_dyn_both_term(SAFECPP_OUT_PARAM int* out) {
    r24_consume_dyn_both_term();
}

void good_r24_out_default_arg_cond_comma_stops(SAFECPP_OUT_PARAM int* out) {
    r24_consume_cond_comma_stops();
}

void good_r24_out_default_init_ternary_true(SAFECPP_OUT_PARAM int* out) {
    R24InitTernaryTrue s{};
    (void)s;
}

void good_r24_out_default_init_bco_false(SAFECPP_OUT_PARAM int* out) {
    R24InitBcoFalse s{};
    (void)s;
}

void good_r24_out_default_init_dyn_both_term(SAFECPP_OUT_PARAM int* out) {
    R24InitDynBothTerm s{};
    (void)s;
}

void good_r24_out_taken_writes_and_both_branches(bool c, SAFECPP_OUT_PARAM int* out) {
    (void)(true ? (*out = 1, 0) : 0);
}

void good_r24_out_dyn_both_branches_write(bool c, SAFECPP_OUT_PARAM int* out) {
    (void)(c ? (*out = 1, 0) : (*out = 2, 0));
}

void good_r24_out_dyn_one_writes_one_stops(bool c, SAFECPP_OUT_PARAM int* out) {
    (void)(c ? (*out = 1, 0) : (r24_stop(), 0));
}

// Defaulted scanf format arguments (PRRT_kwDOWaTJHM7KRp_T)
static constexpr const char* kR24BadFmt = "%s";
static constexpr const char* kR24SafeFmt = "%15s";

int r24_scan_into_bad(char* dst, const char* format = "%s")
    __attribute__((format(scanf, 2, 0)));
int r24_scan_into_safe(char* dst, const char* format = "%15s")
    __attribute__((format(scanf, 2, 0)));
int r24_scan_into_cond_bad(char* dst, const char* format = g_r24_flag ? "%s" : "%15s")
    __attribute__((format(scanf, 2, 0)));
int r24_scan_into_cond_safe(char* dst, const char* format = g_r24_flag ? "%15s" : "%31s")
    __attribute__((format(scanf, 2, 0)));
int r24_scan_into_bco_bad(char* dst, const char* format = g_r24_dyn_fmt ?: "%s")
    __attribute__((format(scanf, 2, 0)));
int r24_scan_into_comma_bad(char* dst, const char* format = (scanf_side_effect(), "%[a-z]"))
    __attribute__((format(scanf, 2, 0)));
int r24_scan_into_const_bad(char* dst, const char* format = kR24BadFmt)
    __attribute__((format(scanf, 2, 0)));
int r24_scan_into_const_safe(char* dst, const char* format = kR24SafeFmt)
    __attribute__((format(scanf, 2, 0)));

struct R24ScanReader {
    int scan_bad(char* dst, const char* format = "%s") __attribute__((format(scanf, 3, 0)));
    int scan_safe(char* dst, const char* format = "%15s") __attribute__((format(scanf, 3, 0)));
};

void test_r24_default_scanf_format(char* dst, R24ScanReader& reader) {
    // Positive cases (must warn)
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    r24_scan_into_bad(dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    r24_scan_into_cond_bad(dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    r24_scan_into_bco_bad(dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    r24_scan_into_comma_bad(dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    r24_scan_into_const_bad(dst);
    // expected-warning@+1 {{unbounded string specifier in scanf-family function}}
    reader.scan_bad(dst);

    // Negative cases (must NOT warn)
    r24_scan_into_safe(dst);
    r24_scan_into_bad(dst, "%15s");
    r24_scan_into_cond_safe(dst);
    r24_scan_into_const_safe(dst);
    reader.scan_safe(dst);
    reader.scan_bad(dst, "%15s");
}

// ============================================================================
// 8y. Round-25: std::span, std::basic_string_view, and container range/iterator
// constructor side effects (PRRT_kwDOWaTJHM7KSBvw)
// ============================================================================

static std::optional<int> g_r25_opt;

struct R25MutatingRange {
    int a[2];
    int* begin() {
        g_r25_opt.reset();
        return a;
    }
    int* end() { return a + 2; }
};

struct R25MutatingSizeRange {
    int a[2];
    int* data() { return a; }
    std::size_t size() {
        g_r25_opt.reset();
        return 2;
    }
    int* begin() { return a; }
    int* end() { return a + 2; }
};

struct R25MutatingDataRange {
    int a[2];
    int* data() {
        g_r25_opt.reset();
        return a;
    }
    std::size_t size() const { return 2; }
    int* begin() { return a; }
    int* end() { return a + 2; }
};

struct R25DerivedVec : std::vector<int> {
    using std::vector<int>::vector;
    int* data() {
        g_r25_opt.reset();
        return std::vector<int>::data();
    }
};

struct R25MutatingContigIter {
    using iterator_concept = std::contiguous_iterator_tag;
    using iterator_category = std::random_access_iterator_tag;
    using value_type = int;
    using difference_type = std::ptrdiff_t;
    using pointer = int*;
    using reference = int&;

    int* p;

    int& operator*() const { return *p; }
    int* operator->() const {
        g_r25_opt.reset();
        return p;
    }
    int& operator[](difference_type n) const { return p[n]; }
    R25MutatingContigIter& operator++() { ++p; return *this; }
    R25MutatingContigIter operator++(int) { auto c = *this; ++p; return c; }
    R25MutatingContigIter& operator--() { --p; return *this; }
    R25MutatingContigIter operator--(int) { auto c = *this; --p; return c; }
    R25MutatingContigIter& operator+=(difference_type n) { p += n; return *this; }
    R25MutatingContigIter& operator-=(difference_type n) { p -= n; return *this; }
    friend R25MutatingContigIter operator+(R25MutatingContigIter it, difference_type n) {
        return {it.p + n};
    }
    friend R25MutatingContigIter operator+(difference_type n, R25MutatingContigIter it) {
        return {it.p + n};
    }
    friend R25MutatingContigIter operator-(R25MutatingContigIter it, difference_type n) {
        return {it.p - n};
    }
    friend difference_type operator-(R25MutatingContigIter a, R25MutatingContigIter b) {
        g_r25_opt.reset();
        return a.p - b.p;
    }
    auto operator<=>(const R25MutatingContigIter&) const = default;
};

struct R25MutatingSentinel {
    int* p;
    bool operator==(const int* q) const { return p == q; }
    friend std::ptrdiff_t operator-(R25MutatingSentinel s, const int* q) {
        g_r25_opt.reset();
        return s.p - q;
    }
    friend std::ptrdiff_t operator-(const int* q, R25MutatingSentinel s) {
        g_r25_opt.reset();
        return q - s.p;
    }
};

struct R25MutatingLen {
    operator std::size_t() const {
        g_r25_opt.reset();
        return 2;
    }
};

struct R25MutatingToSpan {
    int* p;
    operator std::span<int>() const {
        g_r25_opt.reset();
        return std::span<int>(p, 2);
    }
};

struct R25MutatingCharRange {
    char a[3];
    char* begin() {
        g_r25_opt.reset();
        return a;
    }
    char* end() { return a + 3; }
};

struct R25MutatingCharIter {
    using iterator_concept = std::contiguous_iterator_tag;
    using iterator_category = std::random_access_iterator_tag;
    using value_type = char;
    using difference_type = std::ptrdiff_t;
    using pointer = const char*;
    using reference = const char&;

    const char* p;

    const char& operator*() const { return *p; }
    const char* operator->() const {
        g_r25_opt.reset();
        return p;
    }
    const char& operator[](difference_type n) const { return p[n]; }
    R25MutatingCharIter& operator++() { ++p; return *this; }
    R25MutatingCharIter operator++(int) { auto c = *this; ++p; return c; }
    R25MutatingCharIter& operator--() { --p; return *this; }
    R25MutatingCharIter operator--(int) { auto c = *this; --p; return c; }
    R25MutatingCharIter& operator+=(difference_type n) { p += n; return *this; }
    R25MutatingCharIter& operator-=(difference_type n) { p -= n; return *this; }
    friend R25MutatingCharIter operator+(R25MutatingCharIter it, difference_type n) {
        return {it.p + n};
    }
    friend R25MutatingCharIter operator+(difference_type n, R25MutatingCharIter it) {
        return {it.p + n};
    }
    friend R25MutatingCharIter operator-(R25MutatingCharIter it, difference_type n) {
        return {it.p - n};
    }
    friend difference_type operator-(R25MutatingCharIter a, R25MutatingCharIter b) {
        g_r25_opt.reset();
        return a.p - b.p;
    }
    auto operator<=>(const R25MutatingCharIter&) const = default;
};

struct R25MutatingCharSentinel {
    const char* p;
    bool operator==(const char* q) const { return p == q; }
    friend std::ptrdiff_t operator-(R25MutatingCharSentinel s, const char* q) {
        g_r25_opt.reset();
        return s.p - q;
    }
    friend std::ptrdiff_t operator-(const char* q, R25MutatingCharSentinel s) {
        g_r25_opt.reset();
        return q - s.p;
    }
};

struct R25MutatingCmp {
    bool operator()(int a, int b) const {
        g_r25_opt.reset();
        return a < b;
    }
};

// Positive cases (MUST warn)

int bad_r25_span_user_range_begin(R25MutatingRange& r) {
    g_r25_opt.emplace(1);
    std::span<int> s(r);
    (void)s;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_span_user_range_copy_init(R25MutatingRange& r) {
    g_r25_opt.emplace(1);
    std::span<int> s = r;
    (void)s;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_span_user_range_size(R25MutatingSizeRange& r) {
    g_r25_opt.emplace(1);
    std::span<int> s(r);
    (void)s;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_span_user_range_data(R25MutatingDataRange& r) {
    g_r25_opt.emplace(1);
    std::span<int> s(r);
    (void)s;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_span_derived_vector(R25DerivedVec& dv) {
    g_r25_opt.emplace(1);
    std::span<int> s(dv);
    (void)s;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_span_custom_iter_count(int* p) {
    g_r25_opt.emplace(1);
    std::span<int> s(R25MutatingContigIter{p}, 2);
    (void)s;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_span_custom_iter_pair(int* p) {
    g_r25_opt.emplace(1);
    std::span<int> s(R25MutatingContigIter{p}, R25MutatingContigIter{p + 2});
    (void)s;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_span_raw_ptr_custom_sentinel(int* p) {
    g_r25_opt.emplace(1);
    std::span<int> s(p, R25MutatingSentinel{p + 2});
    (void)s;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_span_custom_len_conv(int* p) {
    g_r25_opt.emplace(1);
    std::span<int> s(p, R25MutatingLen{});
    (void)s;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_span_custom_span_conv(int* p) {
    g_r25_opt.emplace(1);
    std::span<int> s(R25MutatingToSpan{p});
    (void)s;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_string_view_user_range(R25MutatingCharRange& cr) {
    g_r25_opt.emplace(1);
    std::string_view sv(cr);
    (void)sv;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_string_view_custom_iter_pair(const char* p) {
    g_r25_opt.emplace(1);
    std::string_view sv(R25MutatingCharIter{p}, R25MutatingCharIter{p + 2});
    (void)sv;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_string_view_custom_sentinel(const char* p) {
    g_r25_opt.emplace(1);
    std::string_view sv(p, R25MutatingCharSentinel{p + 2});
    (void)sv;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_string_view_custom_len_conv(const char* p) {
    g_r25_opt.emplace(1);
    std::string_view sv(p, R25MutatingLen{});
    (void)sv;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_span_from_mutating_traits_string(const R22MutStr& ms) {
    g_r25_opt.emplace(1);
    std::span<const char> s(ms);
    (void)s;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_span_from_mutating_traits_sv(R22MutSV msv) {
    g_r25_opt.emplace(1);
    std::span<const char> s(msv);
    (void)s;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_set_custom_cmp_iter_pair(const std::vector<int>& v) {
    g_r25_opt.emplace(1);
    std::set<int, R25MutatingCmp> st(v.begin(), v.end());
    (void)st;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_optional_span_user_range_ctor(R25MutatingRange& r) {
    g_r25_opt.emplace(1);
    std::optional<std::span<int>> os(r);
    (void)os;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_optional_span_user_range_emplace(R25MutatingRange& r) {
    std::optional<std::span<int>> os;
    g_r25_opt.emplace(1);
    os.emplace(r);
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_optional_span_in_place_custom_iter(int* p) {
    g_r25_opt.emplace(1);
    std::optional<std::span<int>> os(std::in_place, R25MutatingContigIter{p},
                                     R25MutatingContigIter{p + 2});
    (void)os;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

struct R25MutatingConstRange {
    int a[2];
    const int* begin() const {
        g_r25_opt.reset();
        return a;
    }
    const int* end() const { return a + 2; }
};

int bad_r25_optional_span_converting_from_opt_range(
    const std::optional<R25MutatingConstRange>& orng) {
    g_r25_opt.emplace(1);
    std::optional<std::span<const int>> os(orng);
    (void)os;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_pair_span_user_range(R25MutatingRange& r) {
    g_r25_opt.emplace(1);
    std::pair<int, std::span<int>> pr(1, r);
    (void)pr;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_optional_sv_user_range(R25MutatingCharRange& cr) {
    g_r25_opt.emplace(1);
    std::optional<std::string_view> osv(std::in_place, cr);
    (void)osv;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

#if defined(__cpp_lib_containers_ranges) && __cpp_lib_containers_ranges >= 202202L
int bad_r25_vector_from_range_user(R25MutatingRange& r) {
    g_r25_opt.emplace(1);
    std::vector<int> v(std::from_range, r);
    (void)v;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}
#endif

int bad_r25_vector_custom_iter_pair(int* p) {
    g_r25_opt.emplace(1);
    std::vector<int> v(R25MutatingContigIter{p}, R25MutatingContigIter{p + 2});
    (void)v;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

#if defined(__cpp_lib_containers_ranges) && __cpp_lib_containers_ranges >= 202202L
int bad_r25_string_from_range_user(R25MutatingCharRange& cr) {
    g_r25_opt.emplace(1);
    std::string s(std::from_range, cr);
    (void)s;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}
#endif

int bad_r25_string_custom_iter_pair(const char* p) {
    g_r25_opt.emplace(1);
    std::string s(R25MutatingCharIter{p}, R25MutatingCharIter{p + 2});
    (void)s;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r25_set_custom_cmp_init_list() {
    g_r25_opt.emplace(1);
    std::set<int, R25MutatingCmp> st{1, 2};
    (void)st;
    return *g_r25_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (MUST NOT warn — known-pure span / string_view / container ctors preserve Engaged)

int good_r25_span_known_pure_ctors(std::array<int, 3>& std_arr,
                                   const std::array<int, 3>& c_std_arr,
                                   std::vector<int>& vec,
                                   const std::string& str,
                                   std::string_view sv,
                                   std::initializer_list<int> il,
                                   int* ptr) {
    int c_arr[3] = {1, 2, 3};
    g_r25_opt.emplace(42);

    std::span<int> s_def;
    std::span<int> s_carr(c_arr);
    std::span<int> s_arr(std_arr);
    std::span<const int> s_carr_const(c_std_arr);
    std::span<int> s_vec(vec);
    std::span<const int> s_copy(s_carr);
    std::span<const int> s_il(il);
    std::span<const char> s_str(str);
    std::span<const char> s_sv(sv);
    std::span<int> s_ptr_n(ptr, 2);
    std::span<int> s_ptr_ptr(ptr, ptr + 2);
    std::span<int> s_vit_n(vec.begin(), 2);
    std::span<int> s_vit_pair(vec.begin(), vec.end());
    std::span<int> s_ait_pair(std_arr.begin(), std_arr.end());
    std::span<const int> s_cit_pair(s_carr.cbegin(), s_carr.cend());

    (void)s_def;
    (void)s_carr;
    (void)s_arr;
    (void)s_carr_const;
    (void)s_vec;
    (void)s_copy;
    (void)s_il;
    (void)s_str;
    (void)s_sv;
    (void)s_ptr_n;
    (void)s_ptr_ptr;
    (void)s_vit_n;
    (void)s_vit_pair;
    (void)s_ait_pair;
    (void)s_cit_pair;
    return *g_r25_opt;
}

int good_r25_string_view_and_wrapper_known_pure_ctors(std::array<char, 3>& char_arr,
                                                      std::vector<char>& char_vec,
                                                      const std::string& str,
                                                      std::span<const char> char_span,
                                                      const char* cptr,
                                                      std::array<int, 3>& int_arr,
                                                      std::vector<int>& int_vec) {
    g_r25_opt.emplace(7);

    std::string_view sv_def;
    std::string_view sv_cstr("abc");
    std::string_view sv_copy(sv_cstr);
    std::string_view sv_ptr_n(cptr, 2);
    std::string_view sv_ptr_ptr(cptr, cptr + 2);
    std::string_view sv_it_pair(char_vec.begin(), char_vec.end());
    std::string_view sv_vec(char_vec);
    std::string_view sv_arr(char_arr);
    std::string_view sv_span(char_span);
    std::string_view sv_str(str);

    std::optional<std::span<int>> opt_span(int_arr);
    opt_span.emplace(int_vec);
    std::pair<int, std::span<int>> pr_span(1, int_arr);

#if defined(__cpp_lib_containers_ranges) && __cpp_lib_containers_ranges >= 202202L
    std::vector<int> v_from_arr(std::from_range, int_arr);
    std::string s_from_vec(std::from_range, char_vec);
    (void)v_from_arr;
    (void)s_from_vec;
#endif
    std::vector<int> v_from_it(int_vec.begin(), int_vec.end());
    std::set<int> st_pure(int_vec.begin(), int_vec.end());

    (void)sv_def;
    (void)sv_copy;
    (void)sv_ptr_n;
    (void)sv_ptr_ptr;
    (void)sv_it_pair;
    (void)sv_vec;
    (void)sv_arr;
    (void)sv_span;
    (void)sv_str;
    (void)opt_span;
    (void)pr_span;
    (void)v_from_it;
    (void)st_pure;
    return *g_r25_opt;
}

// ---------------------------------------------------------------------------
// 8z. Round-26: ternary branch-evaluated engagement tracking
// ---------------------------------------------------------------------------

static std::optional<int> g_r26_opt;
std::optional<int> r26_get_opt();

int r26_default_ternary_deref(
    int v = *(g_r26_opt.has_value() ? (g_r26_opt.reset(), std::optional<int>{})
                                    : std::optional<int>{1})) {
    return v;
}

// Positive cases (MUST warn)

int bad_r26_ternary_true_arm_resets_cond_opt() {
    std::optional<int> o = 1;
    std::optional<int> x =
        o.has_value() ? (o.reset(), std::optional<int>{}) : std::optional<int>{1};
    return *x;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r26_ternary_assign_true_arm_resets_cond_opt() {
    std::optional<int> o = 1;
    std::optional<int> x = 2;
    x = o.has_value() ? (o.reset(), std::optional<int>{}) : std::optional<int>{1};
    return *x;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r26_ternary_direct_deref_resets_cond_opt() {
    std::optional<int> o = 1;
    return *(o.has_value() ? (o.reset(), std::optional<int>{})  // expected-warning {{unchecked dereference of optional/expected value}}
                           : std::optional<int>{1});
}

int bad_r26_ternary_direct_value_resets_cond_opt() {
    std::optional<int> o = 1;
    return (o.has_value() ? (o.reset(), std::optional<int>{}) : std::optional<int>{1})
        .value();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r26_ternary_false_arm_emplaces_cond_opt() {
    std::optional<int> o;
    std::optional<int> x =
        o.has_value() ? std::optional<int>{1} : (o.emplace(1), std::optional<int>{});
    return *x;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r26_ternary_true_arm_resets_and_returns_o() {
    std::optional<int> o = 1;
    std::optional<int> x = o.has_value() ? (o.reset(), o) : std::optional<int>{1};
    return *x;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r26_bco_false_arm_emplaces_cond_opt() {
    std::optional<int> o;
    std::optional<int> x = o ?: (o.emplace(1), std::optional<int>{});
    return *x;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r26_bco_lvalue_false_arm_emplaces_cond_opt() {
    std::optional<int> o;
    std::optional<int> empty_b;
    auto& r = o ?: (o.emplace(1), empty_b);
    return *r;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r26_nested_ternary_arm_resets_cond_opt() {
    std::optional<int> o = 1;
    std::optional<int> x =
        o.has_value()
            ? (o.reset(), (o.has_value() ? std::optional<int>{1} : std::optional<int>{}))
            : std::optional<int>{1};
    return *x;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r26_short_circuit_or_cond_arm_resets(bool flag) {
    std::optional<int> o = 1;
    std::optional<int> x =
        (o.has_value() || flag) ? (o.reset(), std::optional<int>{}) : std::optional<int>{1};
    return *x;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r26_short_circuit_and_cond_arm_emplaces(bool flag) {
    std::optional<int> o;
    std::optional<int> x =
        (flag && o.has_value()) ? std::optional<int>{1} : (o.emplace(1), std::optional<int>{});
    return *x;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r26_default_arg_ternary_resets_cond_opt() {
    g_r26_opt.emplace(1);
    return r26_default_ternary_deref();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r26_expected_ternary_arm_resets_cond() {
    std::expected<int, int> e = 1;
    std::expected<int, int> x =
        e.has_value() ? (e = std::unexpected(0), std::expected<int, int>{std::unexpected(1)})
                      : std::expected<int, int>{2};
    return *x;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r26_glvalue_ternary_mutated_before_assign(bool cond) {
    std::optional<int> a = 1;
    std::optional<int> b = 1;
    std::optional<int> x;
    (a.reset(), x) = (cond ? a : b);
    return *x;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (MUST NOT warn)

int good_r26_ternary_fallback_engaged(std::optional<int> o) {
    std::optional<int> x = o.has_value() ? o : std::optional<int>{2};
    return *x;
}

int good_r26_ternary_both_arms_engaged(bool cond) {
    std::optional<int> x = cond ? std::optional<int>{1} : std::optional<int>{2};
    return *x;
}

int good_r26_ternary_true_arm_resets_but_yields_engaged() {
    std::optional<int> o = 1;
    std::optional<int> x =
        o.has_value() ? (o.reset(), std::optional<int>{1}) : std::optional<int>{};
    return *x;
}

int good_r26_ternary_false_arm_emplaces_and_yields_o(std::optional<int> o) {
    std::optional<int> x = o.has_value() ? o : (o.emplace(1), o);
    return *x;
}

int good_r26_bco_fallback_engaged(std::optional<int> o) {
    std::optional<int> x = o ?: std::optional<int>{2};
    return *x;
}

int good_r26_bco_untracked_rvalue_fallback_engaged() {
    std::optional<int> x = r26_get_opt() ?: std::optional<int>{2};
    return *x;
}

int good_r26_nested_ternary_all_paths_engaged(bool c1, std::optional<int> o) {
    std::optional<int> x =
        c1 ? (o.has_value() ? o : std::optional<int>{1}) : std::optional<int>{2};
    return *x;
}

int good_r26_default_arg_ternary_false_arm_engaged() {
    g_r26_opt.reset();
    return r26_default_ternary_deref();
}

// ---------------------------------------------------------------------------
// 8aa. Round-27: inherited-constructor derived-subobject initialization effects
// ---------------------------------------------------------------------------

static std::optional<int> g_r27_opt;
static int g_r27_ref_target = 0;

struct R27MutMember {
    R27MutMember() { g_r27_opt.reset(); }
};

struct R27MutBase {
    R27MutBase() { g_r27_opt.reset(); }
};

struct R27MutDtorTmp {
    ~R27MutDtorTmp() { g_r27_opt.reset(); }
};

struct R27ResetInit : std::string {
    using std::string::string;
    int marker = (g_r27_opt.reset(), 0);
};

struct R27DerivedMutMember : std::string {
    using std::string::string;
    R27MutMember m;
};

struct R27DerivedMutSibling : std::string, R27MutBase {
    using std::string::string;
};

struct R27DerivedMutVBase : std::string, virtual R27MutBase {
    using std::string::string;
};

struct R27IndirectVHolder : virtual R27MutBase {};

struct R27DerivedIndVBase : std::string, R27IndirectVHolder {
    using std::string::string;
};

struct R27MultiD2 : R27ResetInit {
    using R27ResetInit::R27ResetInit;
    int extra = 1;
};

struct R27MutDV1 : virtual std::string {
    using std::string::string;
    int marker = (g_r27_opt.reset(), 0);
};

struct R27MutDV2 : R27MutDV1 {
    using R27MutDV1::R27MutDV1;
};

struct R27RefInit : std::string {
    using std::string::string;
    int& ref = (g_r27_opt.reset(), g_r27_ref_target);
};

struct R27TmpDtorInit : std::string {
    using std::string::string;
    int marker = ((void)R27MutDtorTmp{}, 0);
};

struct R27AnonUnionInit : std::string {
    using std::string::string;
    union {
        int marker = (g_r27_opt.reset(), 0);
        double d;
    };
};

template <typename T>
struct R27MutOpt : std::optional<T> {
    using std::optional<T>::optional;
    int marker = (g_r27_opt.reset(), 0);
};

struct R27DerivedMutDtor : std::string {
    using std::string::string;
    R27MutDtorTmp m;
};

struct R27PureBase {
    int b = 3;
};

struct R27PureD : std::string {
    using std::string::string;
    int tag = 7;
};

struct R27PureRich : std::string, R27PureBase {
    using std::string::string;
    int tag = 7;
    std::string label = "ok";
    std::vector<int> nums;
};

struct R27PureMultiD2 : R27PureD {
    using R27PureD::R27PureD;
    int extra = 2;
};

struct R27PureDV1 : virtual std::string {
    using std::string::string;
    int tag = 7;
};

struct R27PureDV2 : R27PureDV1 {
    using R27PureDV1::R27PureDV1;
    int extra = 2;
};

// Positive cases (MUST warn)

int bad_r27_inherited_ctor_default_member_init_resets_global() {
    g_r27_opt.emplace(1);
    R27ResetInit d("text");
    (void)d;
    return *g_r27_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r27_inherited_ctor_member_default_ctor_resets_global() {
    g_r27_opt.emplace(1);
    R27DerivedMutMember d("text");
    (void)d;
    return *g_r27_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r27_inherited_ctor_sibling_base_default_ctor_resets_global() {
    g_r27_opt.emplace(1);
    R27DerivedMutSibling d("text");
    (void)d;
    return *g_r27_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r27_inherited_ctor_vbase_default_ctor_resets_global() {
    g_r27_opt.emplace(1);
    R27DerivedMutVBase d("text");
    (void)d;
    return *g_r27_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r27_inherited_ctor_indirect_vbase_default_ctor_resets_global() {
    g_r27_opt.emplace(1);
    R27DerivedIndVBase d("text");
    (void)d;
    return *g_r27_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r27_inherited_ctor_multilevel_nonvirtual_resets_global() {
    g_r27_opt.emplace(1);
    R27MultiD2 d("text");
    (void)d;
    return *g_r27_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r27_inherited_ctor_multilevel_virtual_resets_global() {
    g_r27_opt.emplace(1);
    R27MutDV2 d("text");
    (void)d;
    return *g_r27_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r27_inherited_ctor_ref_member_init_resets_global() {
    g_r27_opt.emplace(1);
    R27RefInit d("text");
    (void)d;
    return *g_r27_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r27_inherited_ctor_tmp_dtor_member_init_resets_global() {
    g_r27_opt.emplace(1);
    R27TmpDtorInit d("text");
    (void)d;
    return *g_r27_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r27_inherited_ctor_anon_union_member_init_resets_global() {
    g_r27_opt.emplace(1);
    R27AnonUnionInit d("text");
    (void)d;
    return *g_r27_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r27_inherited_ctor_derived_optional_member_init_resets_global() {
    g_r27_opt.emplace(1);
    R27MutOpt<int> d(42);
    (void)d;
    return *g_r27_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r27_inherited_ctor_derived_mutating_dtor_resets_global() {
    g_r27_opt.emplace(1);
    {
        R27DerivedMutDtor d("text");
        (void)d;
    }
    return *g_r27_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (MUST NOT warn — pure derived inheriting constructors preserve Engaged)

int good_r27_inherited_ctor_pure_derived() {
    g_r27_opt.emplace(42);
    R27PureD d("text");
    (void)d;
    return *g_r27_opt;
}

int good_r27_inherited_ctor_pure_rich_and_multilevel() {
    g_r27_opt.emplace(42);
    R27PureRich d1("text");
    R27PureMultiD2 d2("text");
    R27PureDV2 d3("text");
    (void)d1;
    (void)d2;
    (void)d3;
    return *g_r27_opt;
}

// ---------------------------------------------------------------------------
// 8ab. Round-28: externally aliased optionals across opaque calls and
//      aliased boolean-reference predicate invalidation
// ---------------------------------------------------------------------------

static bool g_r28_flag = false;
static bool g_r28_flag2 = false;
void r28_clear_global();
std::optional<int>& r28_get_opt_ref();
std::optional<int>* r28_get_opt_ptr();

struct R28MutatingDtor {
    ~R28MutatingDtor() { r28_clear_global(); }
};

struct R28Holder {
    std::optional<int> opt;
    bool flag = false;

    int bad_r28_this_opt_opaque_call() {
        if (opt) {
            r28_clear_global();
            return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
        return 0;
    }

    int bad_r28_const_this_opt_opaque_call() const {
        if (opt) {
            r28_clear_global();
            return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
        return 0;
    }

    int bad_r28_this_flag_write_invalidates_bool_ref(std::optional<int> o, bool& a) {
        a = o.has_value();
        flag = true;
        if (a) return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
        return 0;
    }
};

struct R28BoolRefBox {
    bool& flag;
};

// Positive cases for PRRT_kwDOWaTJHM7KT9w5 (MUST warn)

int bad_r28_opt_ref_param_opaque_call(std::optional<int>& o) {
    if (o) {
        r28_clear_global();
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r28_const_opt_ref_param_opaque_call(const std::optional<int>& o) {
    if (o) {
        r28_clear_global();
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r28_opt_rref_param_opaque_call(std::optional<int>&& o) {
    if (o) {
        r28_clear_global();
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r28_opt_ptr_param_opaque_call(std::optional<int>* p) {
    if (p && *p) {
        r28_clear_global();
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r28_const_opt_ptr_param_opaque_call(const std::optional<int>* p) {
    if (p && *p) {
        r28_clear_global();
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r28_expected_ref_param_opaque_call(std::expected<int, int>& e) {
    if (e.has_value()) {
        r28_clear_global();
        return *e;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r28_const_expected_ref_param_opaque_call(const std::expected<int, int>& e) {
    if (e.has_value()) {
        r28_clear_global();
        return *e;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r28_holder_ref_param_opaque_call(R28Holder& h) {
    if (h.opt) {
        r28_clear_global();
        return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r28_const_holder_ref_param_opaque_call(const R28Holder& h) {
    if (h.opt) {
        r28_clear_global();
        return *h.opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r28_local_unknown_ref_opaque_call() {
    std::optional<int>& r = r28_get_opt_ref();
    if (r) {
        r28_clear_global();
        return *r;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r28_local_unknown_ptr_opaque_call() {
    std::optional<int>* p = r28_get_opt_ptr();
    if (p && *p) {
        r28_clear_global();
        return **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r28_opt_ref_param_cached_bool_opaque_call(std::optional<int>& o) {
    bool ok = o.has_value();
    r28_clear_global();
    if (ok) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r28_const_opt_ref_param_cached_bool_opaque_call(const std::optional<int>& o) {
    bool ok = o.has_value();
    r28_clear_global();
    if (ok) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r28_opt_ref_param_mutating_dtor(std::optional<int>& o) {
    if (o) {
        {
            R28MutatingDtor guard;
            (void)guard;
        }
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r28_lambda_by_ref_capture_opt_opaque_call(std::optional<int> o) {
    auto lam = [&o]() -> int {
        if (o) {
            r28_clear_global();
            return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
        return 0;
    };
    return lam();
}

// Negative cases for PRRT_kwDOWaTJHM7KT9w5 (MUST NOT warn)

int good_r28_unescaped_local_opt_across_opaque_call() {
    std::optional<int> local = 42;
    if (local) {
        r28_clear_global();
        return *local;
    }
    return 0;
}

int good_r28_by_value_opt_param_across_opaque_call(std::optional<int> o) {
    if (o) {
        r28_clear_global();
        return *o;
    }
    return 0;
}

int good_r28_local_ref_alias_to_unescaped_local_across_opaque_call() {
    std::optional<int> local = 42;
    std::optional<int>& r = local;
    r28_clear_global();
    return *r;
}

int good_r28_unescaped_local_holder_across_opaque_call() {
    R28Holder h;
    h.opt.emplace(7);
    r28_clear_global();
    return *h.opt;
}

int good_r28_opt_ref_param_across_pure_std_calls(std::optional<int>& o,
                                                 const std::optional<int>& co,
                                                 const std::string& s,
                                                 std::vector<int>& v) {
    if (o && co) {
        (void)s.size();
        (void)(s == "ok");
        v.push_back(*o);
        return *o + *co;
    }
    return 0;
}

int good_r28_opt_ref_param_rechecked_after_opaque_call(std::optional<int>& o) {
    if (o) {
        r28_clear_global();
        if (o) {
            return *o;
        }
    }
    return 0;
}

// Positive cases for PRRT_kwDOWaTJHM7KT9xC (MUST warn)

int bad_r28_bool_ref_params_alias_assign(std::optional<int> o, bool& a, bool& b) {
    a = o.has_value();
    b = true;
    if (a) return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    return 0;
}

int bad_r28_bool_ref_params_alias_compound_assign(std::optional<int> o, bool& a, bool& b) {
    a = o.has_value();
    b |= true;
    if (a) return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    return 0;
}

int bad_r28_bool_ref_params_alias_other_opt_pred(std::optional<int> o1,
                                                 std::optional<int> o2,
                                                 bool& a,
                                                 bool& b) {
    a = o1.has_value();
    b = o2.has_value();
    if (a) return *o1;  // expected-warning {{unchecked dereference of optional/expected value}}
    return 0;
}

int bad_r28_bool_ptr_write_invalidates_bool_ref(std::optional<int> o, bool& a, bool* bp) {
    a = o.has_value();
    *bp = true;
    if (a) return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    return 0;
}

int bad_r28_bool_ptr_subscript_invalidates_bool_ref(std::optional<int> o, bool& a, bool* bp) {
    a = o.has_value();
    bp[0] = true;
    if (a) return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    return 0;
}

int bad_r28_const_bool_ref_aliased_by_bool_ref(std::optional<int> o, bool& a, bool& b) {
    a = o.has_value();
    const bool& ca = a;
    b = true;
    if (ca) return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    return 0;
}

int bad_r28_opaque_call_mutates_bool_ref(std::optional<int> o, bool& a) {
    a = o.has_value();
    r28_clear_global();
    if (a) return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    return 0;
}

int bad_r28_global_bool_write_invalidates_bool_ref(std::optional<int> o, bool& a) {
    a = o.has_value();
    g_r28_flag = true;
    if (a) return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    return 0;
}

int bad_r28_bool_ref_write_invalidates_global_bool(std::optional<int> o, bool& b) {
    g_r28_flag = o.has_value();
    b = true;
    if (g_r28_flag) return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    return 0;
}

int bad_r28_std_swap_bool_ref_invalidates_other_bool_ref(std::optional<int> o, bool& a, bool& b) {
    bool t = true;
    a = o.has_value();
    std::swap(b, t);
    if (a) return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    return 0;
}

int bad_r28_holder_flag_write_invalidates_bool_ref(std::optional<int> o, bool& a, R28Holder& h) {
    a = o.has_value();
    h.flag = true;
    if (a) return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    return 0;
}

int bad_r28_bool_ref_field_write_invalidates_bool_ref(std::optional<int> o,
                                                      bool& a,
                                                      R28BoolRefBox box) {
    a = o.has_value();
    box.flag = true;
    if (a) return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    return 0;
}

int bad_r28_local_alias_to_bool_ref_write_invalidates_other(std::optional<int> o,
                                                            bool& a,
                                                            bool& b) {
    a = o.has_value();
    bool& rb = b;
    rb = true;
    if (a) return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    return 0;
}

int bad_r28_lambda_capture_bool_aliased_by_bool_ref(std::optional<int> o, bool& ext) {
    bool cap = false;
    auto lam = [&cap](std::optional<int> opt, bool& b) -> int {
        cap = opt.has_value();
        b = true;
        if (cap) return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
        return 0;
    };
    return lam(o, ext);
}

// Negative cases for PRRT_kwDOWaTJHM7KT9xC (MUST NOT warn)

int good_r28_unescaped_local_bool_survives_bool_ref_and_ptr_writes(std::optional<int> o,
                                                                   bool& b,
                                                                   bool* bp) {
    bool ok = o.has_value();
    b = true;
    *bp = true;
    g_r28_flag = true;
    r28_clear_global();
    if (ok) return *o;
    return 0;
}

int good_r28_single_bool_ref_without_aliasing_write(std::optional<int> o, bool& a) {
    a = o.has_value();
    bool local = true;
    local = false;
    (void)local;
    if (a) return *o;
    return 0;
}

int good_r28_bool_ref_own_new_predicate_survives(std::optional<int> o1,
                                                 std::optional<int> o2,
                                                 bool& a,
                                                 bool& b) {
    a = o1.has_value();
    b = o2.has_value();
    if (b) return *o2;
    return 0;
}

int good_r28_distinct_global_bools_preserve_predicate(std::optional<int> o) {
    g_r28_flag = o.has_value();
    g_r28_flag2 = true;
    if (g_r28_flag) return *o;
    return 0;
}

// ============================================================================
// 8ac. Round-29: std::bitset constructor char_traits / allocator / conv effects
// ============================================================================

static std::optional<int> g_r29_opt;

struct R29Char {
    char v;
};

template <>
struct std::char_traits<R29Char> {
    using char_type = R29Char;
    using int_type = int;
    using off_type = std::streamoff;
    using pos_type = std::streampos;
    using state_type = std::mbstate_t;

    static void assign(char_type& r, const char_type& a) noexcept { r = a; }
    static bool eq(char_type a, char_type b) {
        g_r29_opt.reset();
        return a.v == b.v;
    }
    static bool lt(char_type a, char_type b) noexcept { return a.v < b.v; }
    static int compare(const char_type* s1, const char_type* s2, std::size_t n) {
        for (std::size_t i = 0; i < n; ++i) {
            if (s1[i].v < s2[i].v) return -1;
            if (s2[i].v < s1[i].v) return 1;
        }
        return 0;
    }
    static std::size_t length(const char_type* s) {
        g_r29_opt.reset();
        std::size_t n = 0;
        while (s[n].v != 0) ++n;
        return n;
    }
    static const char_type* find(const char_type* s, std::size_t n, const char_type& a) {
        for (std::size_t i = 0; i < n; ++i) {
            if (eq(s[i], a)) return s + i;
        }
        return nullptr;
    }
    static char_type* move(char_type* s1, const char_type* s2, std::size_t n) {
        if (s1 < s2) {
            for (std::size_t i = 0; i < n; ++i) s1[i] = s2[i];
        } else if (s1 > s2) {
            for (std::size_t i = n; i > 0; --i) s1[i - 1] = s2[i - 1];
        }
        return s1;
    }
    static char_type* copy(char_type* s1, const char_type* s2, std::size_t n) {
        for (std::size_t i = 0; i < n; ++i) s1[i] = s2[i];
        return s1;
    }
    static char_type* assign(char_type* s, std::size_t n, char_type a) {
        for (std::size_t i = 0; i < n; ++i) s[i] = a;
        return s;
    }
    static int_type not_eof(int_type c) noexcept { return c == eof() ? 0 : c; }
    static char_type to_char_type(int_type c) noexcept {
        return char_type{static_cast<char>(c)};
    }
    static int_type to_int_type(char_type c) noexcept { return static_cast<unsigned char>(c.v); }
    static bool eq_int_type(int_type c1, int_type c2) noexcept { return c1 == c2; }
    static int_type eof() noexcept { return -1; }
};

struct R29MutCharTraits : std::char_traits<char> {
    static bool eq(char a, char b) {
        g_r29_opt.reset();
        return a == b;
    }
    static std::size_t length(const char* s) {
        g_r29_opt.reset();
        return std::char_traits<char>::length(s);
    }
};

template <class T>
struct R29Alloc {
    using value_type = T;
    R29Alloc() noexcept = default;
    template <class U>
    R29Alloc(const R29Alloc<U>&) noexcept {}
    T* allocate(std::size_t n) { return std::allocator<T>{}.allocate(n); }
    void deallocate(T* p, std::size_t n) { std::allocator<T>{}.deallocate(p, n); }
    template <class U>
    bool operator==(const R29Alloc<U>&) const noexcept {
        return true;
    }
};

struct R29ConvUll {
    operator unsigned long long() const {
        g_r29_opt.reset();
        return 0;
    }
};

struct R29ConvSize {
    operator std::size_t() const {
        g_r29_opt.reset();
        return 1;
    }
};

// Positive cases (MUST warn)

int bad_r29_bitset_custom_char_ptr_explicit_len_resets_global(const R29Char* s) {
    g_r29_opt.emplace(1);
    std::bitset<8> b(s, 1, R29Char{0}, R29Char{1});
    (void)b;
    return *g_r29_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r29_bitset_custom_char_ptr_default_len_resets_global(const R29Char* s) {
    g_r29_opt.emplace(1);
    std::bitset<8> b(s);
    (void)b;
    return *g_r29_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r29_bitset_custom_traits_basic_string_resets_global(
    const std::basic_string<char, R29MutCharTraits>& custom_str) {
    g_r29_opt.emplace(1);
    std::bitset<8> b(custom_str);
    (void)b;
    return *g_r29_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r29_bitset_custom_char_basic_string_resets_global(
    const std::basic_string<R29Char>& custom_char_str) {
    g_r29_opt.emplace(1);
    std::bitset<8> b(custom_char_str);
    (void)b;
    return *g_r29_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r29_bitset_custom_alloc_basic_string_resets_global(
    const std::basic_string<char, std::char_traits<char>, R29Alloc<char>>& custom_alloc_str) {
    g_r29_opt.emplace(1);
    std::bitset<8> b(custom_alloc_str);
    (void)b;
    return *g_r29_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

#if defined(__cpp_lib_bitset) && __cpp_lib_bitset >= 202306L
int bad_r29_bitset_custom_traits_basic_string_view_resets_global(
    std::basic_string_view<char, R29MutCharTraits> custom_sv) {
    g_r29_opt.emplace(1);
    std::bitset<8> b(custom_sv);
    (void)b;
    return *g_r29_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}
#endif

int bad_r29_bitset_user_conv_ull_resets_global() {
    g_r29_opt.emplace(1);
    std::bitset<8> b(R29ConvUll{});
    (void)b;
    return *g_r29_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r29_bitset_user_conv_len_resets_global() {
    g_r29_opt.emplace(1);
    std::bitset<8> b("1010", R29ConvSize{});
    (void)b;
    return *g_r29_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r29_bitset_string_user_conv_pos_resets_global(const std::string& s) {
    g_r29_opt.emplace(1);
    std::bitset<8> b(s, R29ConvSize{});
    (void)b;
    return *g_r29_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r29_optional_in_place_bitset_custom_char_ptr_resets_global(const R29Char* s) {
    g_r29_opt.emplace(1);
    std::optional<std::bitset<8>> ob(std::in_place, s, 1, R29Char{0}, R29Char{1});
    (void)ob;
    return *g_r29_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r29_optional_emplace_bitset_custom_char_ptr_resets_global(const R29Char* s) {
    std::optional<std::bitset<8>> ob;
    g_r29_opt.emplace(1);
    ob.emplace(s, 1, R29Char{0}, R29Char{1});
    (void)ob;
    return *g_r29_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r29_optional_converting_ctor_bitset_custom_char_ptr_resets_global(
    const std::optional<const R29Char*>& src) {
    g_r29_opt.emplace(1);
    std::optional<std::bitset<8>> dst(src);
    (void)dst;
    return *g_r29_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r29_bitset_to_string_custom_traits_resets_global(const std::bitset<8>& b) {
    g_r29_opt.emplace(1);
    auto s = b.to_string<char, R29MutCharTraits>();
    (void)s;
    return *g_r29_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (MUST NOT warn)

int good_r29_bitset_default_and_int_ctors_preserve_engaged() {
    g_r29_opt.emplace(42);
    std::bitset<8> b0;
    const std::bitset<8> b1(0x55ULL);
    std::bitset<8> b2(b1);
    (void)b0;
    (void)b1.size();
    (void)b1.count();
    (void)b1.all();
    (void)b1.any();
    (void)b1.none();
    (void)b1.test(0);
    (void)b1[0];
    (void)(b1 == b2);
    return *g_r29_opt;
}

int good_r29_bitset_builtin_char_ptr_ctors_preserve_engaged() {
    g_r29_opt.emplace(42);
    std::bitset<8> b3("1010");
    std::bitset<8> b4("1010", 4, '0', '1');
    std::bitset<8> b5(L"1010");
    (void)b3;
    (void)b4;
    (void)b5;
    return *g_r29_opt;
}

int good_r29_bitset_default_string_ctors_preserve_engaged() {
    g_r29_opt.emplace(42);
    std::string s = "1010";
    std::bitset<8> b6(std::string("1010"));
    std::bitset<8> b7(s, 1, 2, '0', '1');
#if defined(__cpp_lib_bitset) && __cpp_lib_bitset >= 202306L
    std::bitset<8> b8(std::string_view("1010"));
    (void)b8;
#endif
    (void)b6;
    (void)b7;
    return *g_r29_opt;
}

int good_r29_optional_bitset_pure_forwarding_preserves_engaged() {
    g_r29_opt.emplace(42);
    std::optional<std::bitset<8>> ob(std::in_place, "1010");
    ob.emplace(0x55ULL);
    (void)ob;
    return *g_r29_opt;
}

// ============================================================================
// Round 30 regression tests: PRRT_kwDOWaTJHM7KU8SH
// Preserve pre-mutation pointer alias for postfix ++/-- expressions in
// OutParamAnalyzer while still invalidating the mutated pointer variable.
// ============================================================================

struct R30OutStruct {
    int x;
    void set(int v) { x = v; }
};

void r30_fill_ptr(int* p) { *p = 1; }
void r30_fill_ptr_val(int* p, int v) { *p = v; }
void r30_read_ptr(const int* p) { (void)*p; }

// Clean cases (MUST NOT warn)

void good_r30_out_param_postfix_inc_deref(SAFECPP_OUT_PARAM int* out) {
    *out++ = 1;
}

void good_r30_out_param_postfix_dec_deref(SAFECPP_OUT_PARAM int* out) {
    *out-- = 1;
}

void good_r30_out_param_postfix_inc_paren_deref(SAFECPP_OUT_PARAM int* out) {
    *(out++) = 1;
}

void good_r30_out_param_postfix_inc_local_alias(SAFECPP_OUT_PARAM int* out) {
    int* p = out;
    *p++ = 1;
}

void good_r30_out_param_postfix_dec_local_alias(SAFECPP_OUT_PARAM int* out) {
    int* p = out;
    *p-- = 1;
}

void good_r30_out_param_postfix_inc_subscript_zero(SAFECPP_OUT_PARAM int* out) {
    out++[0] = 1;
}

void good_r30_out_param_postfix_inc_memcpy(SAFECPP_OUT_PARAM int* out, const int* src) {
    std::memcpy(out++, src, sizeof(int));
}

void good_r30_out_param_postfix_inc_call_arg(SAFECPP_OUT_PARAM int* out) {
    r30_fill_ptr(out++);
}

void good_r30_out_param_postfix_inc_call_arg_across_cfg_join(SAFECPP_OUT_PARAM int* out, bool c) {
    r30_fill_ptr_val(out++, c ? 1 : 2);
}

void good_r30_out_param_postfix_inc_assign_branch_rhs(SAFECPP_OUT_PARAM int* out, bool c) {
    *out++ = (c ? 1 : 2);
}

void good_r30_out_param_postfix_inc_arrow_member(SAFECPP_OUT_PARAM R30OutStruct* out) {
    out++->x = 1;
}

void good_r30_out_param_postfix_inc_arrow_method(SAFECPP_OUT_PARAM R30OutStruct* out) {
    out++->set(1);
}

void good_r30_out_param_postfix_inc_rebound_local(SAFECPP_OUT_PARAM int* out) {
    int* q = out++;
    *q = 1;
}

void good_r30_out_param_postfix_inc_ref_alias(SAFECPP_OUT_PARAM int* out) {
    int& r = *out++;
    r = 1;
}

bool good_r30_out_param_bool_postfix_inc(SAFECPP_OUT_PARAM int* out) {
    *out++ = 1;
    return true;
}

// Positive cases (MUST warn)

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r30_out_param_prefix_inc_deref(SAFECPP_OUT_PARAM int* out) {
    *++out = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r30_out_param_prefix_dec_deref(SAFECPP_OUT_PARAM int* out) {
    *--out = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r30_out_param_postfix_inc_then_write_later(SAFECPP_OUT_PARAM int* out) {
    out++;
    *out = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r30_out_param_postfix_dec_then_write_later(SAFECPP_OUT_PARAM int* out) {
    out--;
    *out = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r30_out_param_local_alias_prefix_inc(SAFECPP_OUT_PARAM int* out) {
    int* p = out;
    *++p = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r30_out_param_local_alias_postfix_inc_then_write(SAFECPP_OUT_PARAM int* out) {
    int* p = out;
    p++;
    *p = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r30_out_param_postfix_inc_subscript_nonzero(SAFECPP_OUT_PARAM int* out) {
    out++[1] = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r30_out_param_prefix_inc_memcpy(SAFECPP_OUT_PARAM int* out, const int* src) {
    std::memcpy(++out, src, sizeof(int));
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r30_out_param_postfix_inc_const_call_then_write(SAFECPP_OUT_PARAM int* out) {
    r30_read_ptr(out++);
    *out = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r30_out_param_postfix_inc_save_then_write_out(SAFECPP_OUT_PARAM int* out) {
    int* q = out++;
    (void)q;
    *out = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r30_out_param_prefix_then_postfix_inc(SAFECPP_OUT_PARAM int* out) {
    *(++out)++ = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r30_out_param_postfix_inc_after_escape(SAFECPP_OUT_PARAM int* out) {
    int** pp = &out;
    (void)pp;
    *out++ = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r30_out_param_postfix_inc_rebound_in_rhs(SAFECPP_OUT_PARAM int* out) {
    int other = 0;
    *out++ = (out = &other, 1);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r30_out_param_postfix_inc_in_conditional_loop(SAFECPP_OUT_PARAM int* out, int n) {
    for (int i = 0; i < n; ++i) {
        *out++ = i;
    }
}

// ============================================================================
// Round 31 regression tests: PRRT_kwDOWaTJHM7KXanl
// Respect conditional initialization by bool-returning SAFECPP_OUT_PARAM helpers.
// ============================================================================

bool r31_try_fill(SAFECPP_OUT_PARAM int* p) {
    (void)p;
    return false;
}

bool r31_try_fill_backup(SAFECPP_OUT_PARAM int* p) {
    *p = 7;
    return true;
}

bool r31_try_fill_ref(SAFECPP_OUT_PARAM int& r) {
    (void)r;
    return false;
}

bool r31_try_fill_two(SAFECPP_OUT_PARAM int* a, SAFECPP_OUT_PARAM int* b) {
    (void)a;
    (void)b;
    return false;
}

void r31_must_fill(SAFECPP_OUT_PARAM int* p) { *p = 42; }
void r31_fill_raw(int* p) { *p = 99; }
void r31_mutate_bool_ptr(bool* b) { *b = true; }
void r31_mutate_bool_ref(bool& b) { b = true; }

struct R31OutHelper {
    bool try_fill(SAFECPP_OUT_PARAM int* p) const {
        (void)p;
        return false;
    }
    bool operator()(SAFECPP_OUT_PARAM int* p) const {
        (void)p;
        return false;
    }
};

struct R31VirtualBase {
    virtual ~R31VirtualBase() = default;
    virtual bool try_fill(SAFECPP_OUT_PARAM int* p) = 0;
};

struct R31VirtualDerived : R31VirtualBase {
    bool try_fill(int* p) override {
        (void)p;
        return false;
    }
};

struct R31BoolRefHolder {
    bool& rb;
};

// Positive cases (MUST warn)

// Exact Codex repro: forwarding to bool-returning out helper without checking result.
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r31_void_unchecked_try_fill(SAFECPP_OUT_PARAM int* p) {
    r31_try_fill(p);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r31_void_unchecked_try_fill_ref(SAFECPP_OUT_PARAM int& r) {
    r31_try_fill_ref(r);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r31_void_try_fill_only_returns_on_true(SAFECPP_OUT_PARAM int* p) {
    if (r31_try_fill(p)) return;
}

void bad_r31_void_try_fill_early_return_on_false(SAFECPP_OUT_PARAM int* p) {
    if (!r31_try_fill(p)) {
        // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
        return;
    }
}

bool bad_r31_bool_unchecked_try_fill_returns_true(SAFECPP_OUT_PARAM int* p) {
    r31_try_fill(p);
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return true;
}

bool bad_r31_bool_return_negated_try_fill(SAFECPP_OUT_PARAM int* p) {
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return !r31_try_fill(p);
}

bool bad_r31_bool_return_try_fill_eq_false(SAFECPP_OUT_PARAM int* p) {
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return r31_try_fill(p) == false;
}

bool bad_r31_bool_return_comma_discard_try_fill(SAFECPP_OUT_PARAM int* p) {
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return (r31_try_fill(p), true);
}

void bad_r31_void_saved_bool_mutated_assign(SAFECPP_OUT_PARAM int* p) {
    bool ok = r31_try_fill(p);
    ok = true;
    if (ok) {
        // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
        return;
    }
    *p = 0;
}

bool bad_r31_bool_saved_bool_mutated_assign(SAFECPP_OUT_PARAM int* p) {
    bool ok = r31_try_fill(p);
    ok = true;
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return ok;
}

void bad_r31_void_saved_bool_mutated_branch(bool cond, SAFECPP_OUT_PARAM int* p) {
    bool ok = r31_try_fill(p);
    if (cond) {
        ok = true;
    }
    if (ok) {
        // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
        return;
    }
    *p = 0;
}

void bad_r31_void_saved_bool_compound_or(bool cond, SAFECPP_OUT_PARAM int* p) {
    bool ok = r31_try_fill(p);
    ok |= cond;
    if (ok) {
        // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
        return;
    }
    *p = 0;
}

void bad_r31_void_saved_bool_escaped_ptr(SAFECPP_OUT_PARAM int* p) {
    bool ok = r31_try_fill(p);
    r31_mutate_bool_ptr(&ok);
    if (ok) {
        // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
        return;
    }
    *p = 0;
}

void bad_r31_void_saved_bool_escaped_ref(SAFECPP_OUT_PARAM int* p) {
    bool ok = r31_try_fill(p);
    r31_mutate_bool_ref(ok);
    if (ok) {
        // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
        return;
    }
    *p = 0;
}

void bad_r31_void_saved_bool_escaped_local_ref(SAFECPP_OUT_PARAM int* p) {
    bool ok = r31_try_fill(p);
    bool& r = ok;
    r = true;
    if (ok) {
        // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
        return;
    }
    *p = 0;
}

void bad_r31_void_saved_bool_escaped_holder(SAFECPP_OUT_PARAM int* p) {
    bool ok = r31_try_fill(p);
    R31BoolRefHolder h{ok};
    h.rb = true;
    if (ok) {
        // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
        return;
    }
    *p = 0;
}

void bad_r31_void_saved_bool_escaped_lambda(SAFECPP_OUT_PARAM int* p) {
    bool ok = r31_try_fill(p);
    auto mut = [&ok] { ok = true; };
    mut();
    if (ok) {
        // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
        return;
    }
    *p = 0;
}

bool bad_r31_bool_or_two_different_out_params(SAFECPP_OUT_PARAM int* a,
                                              SAFECPP_OUT_PARAM int* b) {
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return r31_try_fill(a) || r31_try_fill(b);
}

bool bad_r31_bool_or_unknown_cond(bool cond, SAFECPP_OUT_PARAM int* p) {
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return cond || r31_try_fill(p);
}

void bad_r31_void_bool_escaped_before_assign(SAFECPP_OUT_PARAM int* p) {
    bool ok = false;
    bool* bp = &ok;
    ok = r31_try_fill(p);
    *bp = true;
    if (ok) {
        // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
        return;
    }
    *p = 0;
}

bool bad_r31_bool_ternary_true_unwritten(bool cond, SAFECPP_OUT_PARAM int* p) {
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return cond ? r31_try_fill(p) : true;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r31_void_member_unchecked_try_fill(SAFECPP_OUT_PARAM int* p) {
    R31OutHelper h;
    h.try_fill(p);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r31_void_functor_unchecked_try_fill(SAFECPP_OUT_PARAM int* p) {
    R31OutHelper h;
    h(p);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r31_void_virtual_override_unchecked_try_fill(SAFECPP_OUT_PARAM int* p) {
    R31VirtualDerived d;
    d.try_fill(p);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r31_void_try_fill_postfix_unchecked(SAFECPP_OUT_PARAM int* p) {
    r31_try_fill(p++);
}

// Clean cases (MUST NOT warn)

void good_r31_void_fallback_on_false(SAFECPP_OUT_PARAM int* p) {
    if (!r31_try_fill(p)) *p = 0;
}

void good_r31_void_ref_fallback_on_false(SAFECPP_OUT_PARAM int& r) {
    if (!r31_try_fill_ref(r)) r = 0;
}

bool good_r31_bool_direct_return(SAFECPP_OUT_PARAM int* p) {
    return r31_try_fill(p);
}

bool good_r31_bool_ref_direct_return(SAFECPP_OUT_PARAM int& r) {
    return r31_try_fill_ref(r);
}

bool good_r31_bool_if_return_true_else_false(SAFECPP_OUT_PARAM int* p) {
    if (r31_try_fill(p)) return true;
    return false;
}

bool good_r31_bool_if_not_return_false_else_true(SAFECPP_OUT_PARAM int* p) {
    if (!r31_try_fill(p)) return false;
    return true;
}

void good_r31_void_saved_bool_fallback(SAFECPP_OUT_PARAM int* p) {
    bool ok = r31_try_fill(p);
    if (!ok) *p = 0;
}

bool good_r31_bool_saved_bool_return(SAFECPP_OUT_PARAM int* p) {
    bool ok = r31_try_fill(p);
    return ok;
}

bool good_r31_bool_saved_bool_init_false_conditional(bool cond, SAFECPP_OUT_PARAM int* p) {
    bool ok = false;
    if (cond) {
        ok = r31_try_fill(p);
    }
    return ok;
}

void good_r31_void_saved_bool_branch_write_or_try(bool cond, SAFECPP_OUT_PARAM int* p) {
    bool ok = false;
    if (cond) {
        *p = 1;
        ok = true;
    } else {
        ok = r31_try_fill(p);
    }
    if (!ok) *p = 2;
}

bool good_r31_bool_and_two_out_params(SAFECPP_OUT_PARAM int* a, SAFECPP_OUT_PARAM int* b) {
    return r31_try_fill(a) && r31_try_fill(b);
}

bool good_r31_bool_and_unknown_cond(bool cond, SAFECPP_OUT_PARAM int* p) {
    return cond && r31_try_fill(p);
}

void good_r31_void_not_or_two_out_params(SAFECPP_OUT_PARAM int* a, SAFECPP_OUT_PARAM int* b) {
    if (!r31_try_fill(a) || !r31_try_fill(b)) {
        *a = 0;
        *b = 0;
    }
}

bool good_r31_bool_or_same_out_param(SAFECPP_OUT_PARAM int* p) {
    return r31_try_fill(p) || r31_try_fill_backup(p);
}

bool good_r31_bool_try_fill_two_params(SAFECPP_OUT_PARAM int* a, SAFECPP_OUT_PARAM int* b) {
    return r31_try_fill_two(a, b);
}

bool good_r31_bool_compare_eq_true(SAFECPP_OUT_PARAM int* p) {
    return r31_try_fill(p) == true;
}

bool good_r31_bool_compare_ne_false(SAFECPP_OUT_PARAM int* p) {
    return r31_try_fill(p) != false;
}

bool good_r31_bool_ternary_false_arm(bool cond, SAFECPP_OUT_PARAM int* p) {
    return cond ? r31_try_fill(p) : false;
}

void good_r31_void_while_retry_loop(SAFECPP_OUT_PARAM int* p) {
    while (!r31_try_fill(p)) {
    }
}

void good_r31_void_member_and_functor_checked(SAFECPP_OUT_PARAM int* a,
                                              SAFECPP_OUT_PARAM int* b) {
    R31OutHelper h;
    if (!h.try_fill(a)) *a = 0;
    if (!h(b)) *b = 0;
}

void good_r31_void_must_fill_unconditional(SAFECPP_OUT_PARAM int* p) {
    r31_must_fill(p);
}

void good_r31_void_fill_raw_unannotated(SAFECPP_OUT_PARAM int* p) {
    r31_fill_raw(p);
}

bool good_r31_bool_postfix_return(SAFECPP_OUT_PARAM int* p) {
    return r31_try_fill(p++);
}

// ============================================================================
// Round 31 regression tests: PRRT_kwDOWaTJHM7KXanq
// Check accessed byte range before reporting struct padding leaks.
// ============================================================================

struct R31Packet {
    char tag;
    int value;
};

struct R31Trailing {
    int id;
    char tag;
};

struct R31Nested {
    int hdr;
    R31Packet inner;
};

struct R31Bitfield {
    uint32_t a : 10;
    uint32_t b : 10;
};

struct R31SubByteBitfield {
    uint8_t a : 4;
};

struct R31BasePadded {
    char tag;
    int x;
};

struct R31DerivedPadded : R31BasePadded {
    int y;
};

union R31DiffUnion {
    uint64_t wide;
    uint32_t narrow;
};

void good_r31_padding_range_safe(int fd, std::FILE* fp, size_t dyn_len) {
    R31Packet pkt{'a', 42};
    R31Packet pkt2{'b', 99};
    R31Trailing tr{1, 'z'};
    R31Nested nest{7, {'c', 8}};
    R31Bitfield bf{1, 2};
    R31SubByteBitfield sbf{3};
    R31DerivedPadded drv{{'k', 1}, 2};
    R31DiffUnion du{};
    du.narrow = 5;
    char buf[64]{};

    // Exact Codex repro: copying only initialized prefix before first padding byte.
    std::memcpy(buf, &pkt, sizeof(pkt.tag));
    std::memmove(buf, &pkt, sizeof(pkt.tag));
    (void)std::memcmp(&pkt, &pkt2, sizeof(pkt.tag));
    (void)write(fd, &pkt, sizeof(pkt.tag));
    (void)send(fd, &pkt, sizeof(pkt.tag), 0);
    (void)sendto(fd, &pkt, sizeof(pkt.tag), 0, nullptr, 0);
    (void)std::fwrite(&pkt, 1, 1, fp);
    (void)std::fwrite(&pkt, sizeof(pkt.tag), 1, fp);

    // Zero-length operations across all raw byte APIs.
    std::memcpy(buf, &pkt, 0);
    std::memmove(buf, &pkt, 0);
    (void)std::memcmp(&pkt, &pkt2, 0);
    (void)write(fd, &pkt, 0);
    (void)send(fd, &pkt, 0, 0);
    (void)sendto(fd, &pkt, 0, 0, nullptr, 0);
    (void)std::fwrite(&pkt, 0, sizeof(pkt), fp);
    (void)std::fwrite(&pkt, sizeof(pkt), 0, fp);
    (void)std::fwrite(&pkt, 0, dyn_len, fp);
    (void)std::fwrite(&pkt, dyn_len, 0, fp);

    // Trailing, nested, bitfield, base, union safe prefix ranges.
    std::memcpy(buf, &tr, sizeof(tr.id));
    std::memcpy(buf, &tr, sizeof(tr.id) + sizeof(tr.tag));
    std::memcpy(buf, &nest, sizeof(nest.hdr));
    std::memcpy(buf, &nest, sizeof(nest.hdr) + sizeof(nest.inner.tag));
    std::memcpy(buf, &bf, 2);
    std::memcpy(buf, &sbf, 0);
    std::memcpy(buf, &drv, sizeof(drv.tag));
    std::memcpy(buf, &du, sizeof(du.narrow));

    // Constant byte-pointer offset skipping past padding onto initialized trailing field.
    std::memcpy(buf, reinterpret_cast<const char*>(&pkt) + offsetof(R31Packet, value),
                sizeof(pkt.value));
}

void bad_r31_padding_range_leaks(int fd, std::FILE* fp, size_t dyn_len) {
    R31Packet pkt{'a', 42};
    R31Packet pkt2{'b', 99};
    R31Trailing tr{1, 'z'};
    R31Nested nest{7, {'c', 8}};
    R31Bitfield bf{1, 2};
    R31SubByteBitfield sbf{3};
    R31DerivedPadded drv{{'k', 1}, 2};
    R31DiffUnion du{};
    du.narrow = 5;
    char buf[64]{};

    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &pkt, 2);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &pkt, offsetof(R31Packet, value));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &pkt, sizeof(pkt));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &pkt, dyn_len);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memmove(buf, &pkt, 2);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)std::memcmp(&pkt, &pkt2, 2);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)write(fd, &pkt, 2);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)send(fd, &pkt, 2, 0);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)sendto(fd, &pkt, 2, 0, nullptr, 0);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)std::fwrite(&pkt, 1, 2, fp);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)std::fwrite(&pkt, 2, 1, fp);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)std::fwrite(&pkt, sizeof(pkt), 1, fp);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)std::fwrite(&pkt, 1, dyn_len, fp);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)std::fwrite(&pkt, size_t{1} << 40, size_t{1} << 40, fp);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &tr, 6);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &nest, 6);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &bf, 3);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &sbf, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &drv, 2);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &du, 5);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&pkt) + 1, 1);
}

// ============================================================================
// Round 32: Verify zero false positives for default-allocator containers when
// no replacement global operator new/delete is defined in the TU (even when
// custom placement operator new and class-specific operator new/delete exist).
// ============================================================================

static std::optional<int> g_r32_opt;

int good_r32_no_replacement_global_alloc_keeps_containers_pure(
    std::vector<int>& v,
    std::string& s,
    std::deque<int>& d,
    std::list<int>& l,
    std::forward_list<int>& fl) {
    g_r32_opt.emplace(42);
    v.reserve(8);
    v.push_back(1);
    v.emplace_back(2);
    v.resize(4);
    v.shrink_to_fit();
    v.pop_back();
    v.clear();
    s.reserve(32);
    s.push_back('a');
    s.resize(16);
    s.shrink_to_fit();
    auto sub = s.substr(0, 4);
    (void)sub;
    d.push_back(1);
    d.pop_back();
    d.clear();
    l.push_back(1);
    l.pop_back();
    l.clear();
    fl.resize(2);
    fl.clear();
    {
        std::vector<int> local_v(8);
        std::vector<int> copy_v(v);
        std::string local_s(32, 'x');
        (void)local_v;
        (void)copy_v;
        (void)local_s;
    }
    return *g_r32_opt;
}

// ============================================================================
// Round 33 regression tests: PRRT_kwDOWaTJHM7KZLKO
// Restrict OutParamAnalyzer bool_guards to unescaped automatic non-volatile
// locals owned by the current function so externally mutable/global/static/
// thread_local/volatile/reference/captured booleans cannot preserve stale
// conditional initialization facts across calls or reads.
// ============================================================================

bool g_r33_success = false;
static bool g_r33_static_success = false;
extern bool g_r33_extern_success;
thread_local bool g_r33_tl_success = false;

void r33_set_success();

struct R33BoolState {
    static bool s_ok;
};
bool R33BoolState::s_ok = false;

// Positive cases (MUST warn)

// Exact Codex repro: global bool assigned try_fill(out), mutated by opaque call, returned.
bool bad_r33_global_bool_mutated_by_call(SAFECPP_OUT_PARAM int* out) {
    g_r33_success = r31_try_fill(out);
    r33_set_success();
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return g_r33_success;
}

void bad_r33_void_global_bool_mutated_by_call(SAFECPP_OUT_PARAM int* out) {
    g_r33_success = r31_try_fill(out);
    r33_set_success();
    if (g_r33_success) {
        // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
        return;
    }
    *out = 0;
}

bool bad_r33_global_bool_no_call(SAFECPP_OUT_PARAM int* out) {
    g_r33_success = r31_try_fill(out);
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return g_r33_success;
}

bool bad_r33_static_global_bool(SAFECPP_OUT_PARAM int* out) {
    g_r33_static_success = r31_try_fill(out);
    r33_set_success();
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return g_r33_static_success;
}

bool bad_r33_extern_global_bool(SAFECPP_OUT_PARAM int* out) {
    g_r33_extern_success = r31_try_fill(out);
    r33_set_success();
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return g_r33_extern_success;
}

bool bad_r33_class_static_bool(SAFECPP_OUT_PARAM int* out) {
    R33BoolState::s_ok = r31_try_fill(out);
    r33_set_success();
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return R33BoolState::s_ok;
}

bool bad_r33_static_local_bool_assign(SAFECPP_OUT_PARAM int* out) {
    static bool ok = false;
    ok = r31_try_fill(out);
    r33_set_success();
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return ok;
}

bool bad_r33_static_local_bool_init(SAFECPP_OUT_PARAM int* out) {
    static bool ok = r31_try_fill(out);
    r33_set_success();
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return ok;
}

bool bad_r33_thread_local_global_bool(SAFECPP_OUT_PARAM int* out) {
    g_r33_tl_success = r31_try_fill(out);
    r33_set_success();
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return g_r33_tl_success;
}

bool bad_r33_thread_local_local_bool(SAFECPP_OUT_PARAM int* out) {
    thread_local bool ok = false;
    ok = r31_try_fill(out);
    r33_set_success();
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return ok;
}

bool bad_r33_volatile_local_bool(SAFECPP_OUT_PARAM int* out) {
    volatile bool ok = r31_try_fill(out);
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return ok;
}

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-volatile"
bool bad_r33_volatile_assign_expr_return(SAFECPP_OUT_PARAM int* out) {
    volatile bool ok = false;
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return (ok = r31_try_fill(out));
}
#pragma clang diagnostic pop
bool bad_r33_ref_param_bool(bool& ok, SAFECPP_OUT_PARAM int* out) {
    ok = r31_try_fill(out);
    r33_set_success();
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return ok;
}

bool bad_r33_rvalue_ref_escaped_local_bool(SAFECPP_OUT_PARAM int* out) {
    bool ok = r31_try_fill(out);
    bool&& rr = std::move(ok);
    rr = true;
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return ok;
}

void bad_r33_lambda_captured_outer_bool(int* out) {
    bool ok = false;
    auto lam = [&](SAFECPP_OUT_PARAM int* p) -> bool {
        ok = r31_try_fill(p);
        r33_set_success();
        // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
        return ok;
    };
    (void)lam(out);
}

void bad_r33_lambda_init_capture_bool(int* out) {
    auto lam = [ok = false](SAFECPP_OUT_PARAM int* p) mutable -> bool {
        ok = r31_try_fill(p);
        r33_set_success();
        // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
        return ok;
    };
    (void)lam(out);
}

bool bad_r33_global_bool_comma_after_call(SAFECPP_OUT_PARAM int* out) {
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return ((g_r33_success = r31_try_fill(out)), r33_set_success(), g_r33_success);
}

// Negative cases (MUST NOT warn)

bool good_r33_local_bool_across_opaque_call(SAFECPP_OUT_PARAM int* out) {
    bool ok = r31_try_fill(out);
    r33_set_success();
    return ok;
}

bool good_r33_const_local_bool_across_opaque_call(SAFECPP_OUT_PARAM int* out) {
    const bool ok = r31_try_fill(out);
    r33_set_success();
    return ok;
}

bool good_r33_value_param_bool_across_opaque_call(bool ok, SAFECPP_OUT_PARAM int* out) {
    ok = r31_try_fill(out);
    r33_set_success();
    return ok;
}

bool good_r33_local_copy_of_global_assign_before_call(SAFECPP_OUT_PARAM int* out) {
    bool ok = (g_r33_success = r31_try_fill(out));
    r33_set_success();
    return ok;
}

bool good_r33_direct_return_nonvolatile_global_assign(SAFECPP_OUT_PARAM int* out) {
    return (g_r33_success = r31_try_fill(out));
}

void good_r33_lambda_own_local_bool(int* out) {
    auto lam = [](SAFECPP_OUT_PARAM int* p) -> bool {
        bool ok = r31_try_fill(p);
        r33_set_success();
        return ok;
    };
    (void)lam(out);
}

// ============================================================================
// Round 33 regression tests: PRRT_kwDOWaTJHM7KZLKT
// Preserve array extent when checking padding byte ranges across 1D/multi-D
// C arrays and std::array, while keeping unknown-extent pointers conservative.
// ============================================================================

void good_r33_padding_array_extent_safe(int fd,
                                        std::FILE* fp,
                                        const R31Packet* unknown_ptr,
                                        const R31Packet (*row_ptr)[3],
                                        const std::array<R31Packet, 3>* arr_ptr,
                                        size_t dyn_idx) {
    R31Packet packets[2]{{'a', 1}, {'b', 2}};
    R31Packet grid[2][3]{{{'a', 1}, {'b', 2}, {'c', 3}}, {{'d', 4}, {'e', 5}, {'f', 6}}};
    std::array<R31Packet, 2> arr{{{'a', 1}, {'b', 2}}};
    std::array<std::array<R31Packet, 3>, 2> sgrid{
        {{{{'a', 1}, {'b', 2}, {'c', 3}}}, {{{'d', 4}, {'e', 5}, {'f', 6}}}}};
    std::array<R31Packet, 100> big{};
    R31Trailing tr[2]{{1, 'x'}, {2, 'y'}};
    char buf[64]{};

    // Exact Codex repro: copying packets[1].tag via byte offset past first element.
    std::memcpy(buf, reinterpret_cast<const char*>(packets) + sizeof(R31Packet),
                sizeof(packets[1].tag));
    std::memmove(buf, reinterpret_cast<const char*>(packets) + sizeof(R31Packet), 1);
    (void)std::memcmp(packets, reinterpret_cast<const char*>(packets) + sizeof(R31Packet), 1);
    (void)write(fd, reinterpret_cast<const char*>(packets) + sizeof(R31Packet), 1);
    (void)send(fd, reinterpret_cast<const char*>(packets) + sizeof(R31Packet), 1, 0);
    (void)sendto(fd, reinterpret_cast<const char*>(packets) + sizeof(R31Packet), 1, 0, nullptr, 0);
    (void)std::fwrite(reinterpret_cast<const char*>(packets) + sizeof(R31Packet), 1, 1, fp);

    // Later-element fields via various pointer / subscript / bit_cast / std::byte forms.
    std::memcpy(buf,
                reinterpret_cast<const char*>(packets) + sizeof(R31Packet) +
                    offsetof(R31Packet, value),
                sizeof(packets[1].value));
    std::memcpy(buf, &packets[1], sizeof(packets[1].tag));
    std::memcpy(buf, packets + 1, sizeof(packets[1].tag));
    std::memcpy(buf, 1 + packets, sizeof(packets[1].tag));
    std::memcpy(buf, reinterpret_cast<const char*>(&packets[0]) + sizeof(R31Packet), 1);
    std::memcpy(buf, reinterpret_cast<const char*>(&packets) + sizeof(R31Packet), 1);
    std::memcpy(buf, reinterpret_cast<const char*>(std::data(packets)) + sizeof(R31Packet), 1);
    std::memcpy(buf, reinterpret_cast<const std::byte*>(packets) + sizeof(R31Packet), 1);
    std::memcpy(buf, std::bit_cast<const char*>(static_cast<const R31Packet*>(packets)) +
                         sizeof(R31Packet),
                1);
    std::memcpy(buf, __builtin_bit_cast(const char*, static_cast<const R31Packet*>(packets)) +
                         sizeof(R31Packet),
                1);
    std::memcpy(buf, &reinterpret_cast<const char*>(packets)[sizeof(R31Packet)], 1);

    const char* const raw_packets = reinterpret_cast<const char*>(packets);
    std::memcpy(buf, raw_packets + sizeof(R31Packet), 1);
    const R31Packet* const p1 = &packets[1];
    std::memcpy(buf, reinterpret_cast<const char*>(p1) + offsetof(R31Packet, value),
                sizeof(int));

    // Spanning non-padding boundary between packets[0].value and packets[1].tag.
    std::memcpy(buf, reinterpret_cast<const char*>(packets) + offsetof(R31Packet, value),
                sizeof(int) + sizeof(char));
    std::memcpy(buf, reinterpret_cast<const char*>(&packets[1]) - 1, 1);
    std::memcpy(buf, reinterpret_cast<const char*>(&packets[1]) - sizeof(R31Packet), 1);

    // Trailing-padding struct: copying initialized fields of element 1.
    std::memcpy(buf, reinterpret_cast<const char*>(tr) + sizeof(R31Trailing),
                sizeof(tr[1].id) + sizeof(tr[1].tag));

    // Multi-dimensional C arrays.
    std::memcpy(buf, reinterpret_cast<const char*>(grid) + 4 * sizeof(R31Packet), 1);
    std::memcpy(buf,
                reinterpret_cast<const char*>(&grid) + 5 * sizeof(R31Packet) +
                    offsetof(R31Packet, value),
                sizeof(int));
    std::memcpy(buf, reinterpret_cast<const char*>(grid[1]) + sizeof(R31Packet), 1);
    std::memcpy(buf, reinterpret_cast<const char*>(grid + 1) + sizeof(R31Packet), 1);
    std::memcpy(buf, reinterpret_cast<const char*>(&grid[1][2]) + offsetof(R31Packet, value),
                sizeof(int));
    std::memcpy(buf, reinterpret_cast<const char*>(grid[dyn_idx]) + sizeof(R31Packet), 1);
    std::memcpy(buf, reinterpret_cast<const char*>(row_ptr) + sizeof(R31Packet), 1);

    // std::array (1D, 2D, and >64 elements).
    std::memcpy(buf, reinterpret_cast<const char*>(arr.data()) + sizeof(R31Packet), 1);
    std::memcpy(buf, reinterpret_cast<const char*>(&arr) + sizeof(R31Packet), 1);
    std::memcpy(buf, reinterpret_cast<const char*>(&arr[1]) + offsetof(R31Packet, value),
                sizeof(int));
    std::memcpy(buf, reinterpret_cast<const char*>(std::data(arr)) + sizeof(R31Packet), 1);
    std::memcpy(buf, arr.data() + 1, 1);
    std::memcpy(buf, &arr.front() + 1, 1);
    std::memcpy(buf, &arr.back(), 1);
    std::memcpy(buf, &arr.back() - 1, 1);
    std::memcpy(buf, &arr.at(1), 1);
    std::memcpy(buf, reinterpret_cast<const char*>(sgrid.data()) + 4 * sizeof(R31Packet), 1);
    std::memcpy(buf, reinterpret_cast<const char*>(&sgrid[1][2]) + offsetof(R31Packet, value),
                sizeof(int));
    std::memcpy(buf, reinterpret_cast<const char*>(big.data()) + 80 * sizeof(R31Packet), 1);
    std::memcpy(buf, reinterpret_cast<const char*>(&big) + 80 * sizeof(R31Packet), 1);

    // Zero-length copies are always safe even with out-of-bounds or negative offsets.
    std::memcpy(buf, reinterpret_cast<const char*>(packets) + 2 * sizeof(R31Packet), 0);
    std::memcpy(buf, reinterpret_cast<const char*>(packets) - 1, 0);

    // Unknown-extent pointer: safe within the pointed-to element or row.
    std::memcpy(buf, unknown_ptr, 1);
    std::memcpy(buf, unknown_ptr + 1, 1);
    std::memcpy(buf, &unknown_ptr[1], 1);
    std::memcpy(buf, reinterpret_cast<const char*>(unknown_ptr + 1) + offsetof(R31Packet, value),
                sizeof(int));
    std::memcpy(buf, row_ptr[1], 1);
    std::memcpy(buf, row_ptr + 1, 1);
    std::memcpy(buf, reinterpret_cast<const char*>(row_ptr[1]) + sizeof(R31Packet), 1);
    std::memcpy(buf, arr_ptr[1].data(), 1);
    std::memcpy(buf, (arr_ptr + 1)->data(), 1);
    std::memcpy(buf, reinterpret_cast<const char*>(arr_ptr[1].data()) + sizeof(R31Packet), 1);
    std::memcpy(buf, &arr_ptr[1].back(), 1);
}

void bad_r33_padding_array_extent_leaks(std::FILE* fp,
                                        const R31Packet* unknown_ptr,
                                        const R31Packet (*row_ptr)[3],
                                        const std::array<R31Packet, 3>* arr_ptr,
                                        size_t dyn_idx) {
    R31Packet pkt{'a', 1};
    R31Packet row[3]{{'a', 1}, {'b', 2}, {'c', 3}};
    R31Packet packets[2]{{'a', 1}, {'b', 2}};
    R31Packet packets3[3]{{'a', 1}, {'b', 2}, {'c', 3}};
    R31Packet grid[2][3]{{{'a', 1}, {'b', 2}, {'c', 3}}, {{'d', 4}, {'e', 5}, {'f', 6}}};
    std::array<R31Packet, 2> arr{{{'a', 1}, {'b', 2}}};
    std::array<R31Packet, 3> arr3{{{'a', 1}, {'b', 2}, {'c', 3}}};
    std::array<std::array<R31Packet, 3>, 2> sgrid{
        {{{{'a', 1}, {'b', 2}, {'c', 3}}}, {{{'d', 4}, {'e', 5}, {'f', 6}}}}};
    std::array<R31Packet, 100> big{};
    R31Trailing tr[2]{{1, 'x'}, {2, 'y'}};
    char buf[64]{};

    // Hitting element 1's internal padding.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(packets) + sizeof(R31Packet) + 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, packets + 1, 2);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &packets[1], 2);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)std::memcmp(packets, reinterpret_cast<const char*>(packets) + sizeof(R31Packet) + 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)std::fwrite(reinterpret_cast<const char*>(packets) + sizeof(R31Packet) + 1, 1, 1, fp);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, std::bit_cast<const char*>(static_cast<const R31Packet*>(packets)) +
                         sizeof(R31Packet) + 1,
                1);

    // Spanning element 0's trailing padding into element 1.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(tr) + sizeof(R31Trailing) - 1, 2);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&tr[1]) - 1, 1);

    // Spanning from element 0's value across element 1's tag into element 1's internal padding.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(packets) + offsetof(R31Packet, value),
                sizeof(int) + sizeof(char) + 1);

    // Spanning across a full intermediate element (element 1).
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(packets3) + offsetof(R31Packet, value),
                sizeof(int) + sizeof(R31Packet) + sizeof(char));

    // Exceeding total array extent or negative offset.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(packets) + 2 * sizeof(R31Packet), 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(packets) + 2 * sizeof(R31Packet) - 1, 2);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, packets + 2, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &packets[2], 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(packets) - 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&packets[1]) - sizeof(R31Packet) - 1, 1);

    // Multi-dimensional C array padding and out-of-bounds.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(grid) + 4 * sizeof(R31Packet) + 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(grid) + 6 * sizeof(R31Packet), 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, grid + 2, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(grid[dyn_idx]) + 3 * sizeof(R31Packet), 1);

    // std::array padding, out-of-bounds, and negative offset.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(arr.data()) + sizeof(R31Packet) + 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(arr.data()) + 2 * sizeof(R31Packet), 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(arr.data()) - 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &arr.back() + 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(big.data()) + 80 * sizeof(R31Packet) + 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(sgrid.data()) + 6 * sizeof(R31Packet), 1);

    // Single object / concrete array out-of-bounds and unknown-extent pointers (conservative).
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &pkt + 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &row + 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &arr3 + 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, (&arr3 + 1)->data(), 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, grid[1] + 4, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(row_ptr[1]) + 3 * sizeof(R31Packet), 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(row_ptr + 1) - 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(arr_ptr[1].data()) + 3 * sizeof(R31Packet), 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>((arr_ptr + 1)->data()) - 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(unknown_ptr) + sizeof(R31Packet), 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(unknown_ptr) - 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(unknown_ptr + 1) - 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&packets[dyn_idx]) + sizeof(R31Packet), 1);
}

static R31Packet g_r33_default_packets[2]{{'a', 1}, {'b', 2}};

void bad_r33_default_param_ptr_not_followed(const R31Packet* const p = g_r33_default_packets) {
    char buf[16]{};
    // Default argument must not be treated as a guaranteed 2-element extent.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(p) + sizeof(R31Packet), 1);
}

// ============================================================================
// Round 34 regression tests: PRRT_kwDOWaTJHM7KZ38Q
// Check heterogeneous comparison effects using both operand types so standard
// wrappers/containers comparing differing payload types do not assume purity
// from independent same-type checks.
// ============================================================================

static std::optional<int> g_r34_opt;

struct R34X {
    int v = 0;
    auto operator<=>(const R34X&) const = default;
};

struct R34Y {
    int v = 0;
    auto operator<=>(const R34Y&) const = default;
};

bool operator==(const R34X& a, const R34Y& b) {
    g_r34_opt.reset();
    return a.v == b.v;
}

std::strong_ordering operator<=>(const R34X& a, const R34Y& b) {
    g_r34_opt.reset();
    return a.v <=> b.v;
}

struct R34Z {
    int v = 0;
    R34Z() = default;
    R34Z(const R34X& x) : v(x.v) {}
    auto operator<=>(const R34Z&) const = default;
};

bool operator==(const R34X& a, const R34Z& b) {
    g_r34_opt.reset();
    return a.v == b.v;
}

std::strong_ordering operator<=>(const R34X& a, const R34Z& b) {
    g_r34_opt.reset();
    return a.v <=> b.v;
}

bool operator==(const R34X& a, int b) {
    g_r34_opt.reset();
    return a.v == b;
}

struct R34ConvToInt {
    operator int() const {
        g_r34_opt.reset();
        return 1;
    }
};

struct R34BadCmp {
    int v = 0;
    bool operator==(const R34BadCmp& o) const {
        g_r34_opt.reset();
        return v == o.v;
    }
};

enum R34UnscopedEnum { R34_UE_ZERO = 0, R34_UE_ONE = 1 };
enum class R34ScopedEnum { A = 0, B = 1 };

bool operator==(R34ScopedEnum e, int v) {
    g_r34_opt.reset();
    return static_cast<int>(e) == v;
}

struct R34Base {
    virtual ~R34Base() = default;
};
struct R34Derived : R34Base {};

// Positive cases (MUST warn): heterogeneous comparisons that may mutate global state.

int bad_r34_optional_hetero_eq(std::optional<R34X> a, std::optional<R34Y> b) {
    g_r34_opt.emplace(1);
    (void)(a == b);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r34_optional_hetero_ne(std::optional<R34X> a, std::optional<R34Y> b) {
    g_r34_opt.emplace(1);
    (void)(a != b);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r34_optional_hetero_lt(std::optional<R34X> a, std::optional<R34Y> b) {
    g_r34_opt.emplace(1);
    (void)(a < b);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r34_optional_hetero_spaceship(std::optional<R34X> a, std::optional<R34Z> b) {
    g_r34_opt.emplace(1);
    (void)(a <=> b);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r34_optional_hetero_value_rhs(std::optional<R34X> a, R34Y b) {
    g_r34_opt.emplace(1);
    (void)(a == b);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r34_optional_hetero_value_lhs(R34Y a, std::optional<R34X> b) {
    g_r34_opt.emplace(1);
    (void)(a == b);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r34_optional_hetero_record_vs_int(std::optional<R34X> a) {
    g_r34_opt.emplace(1);
    (void)(a == 1);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r34_optional_int_vs_converting_record(std::optional<int> a, R34ConvToInt b) {
    g_r34_opt.emplace(1);
    (void)(a == b);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r34_optional_scoped_enum_vs_int(std::optional<R34ScopedEnum> a) {
    g_r34_opt.emplace(1);
    (void)(a == 0);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r34_expected_hetero_val(std::expected<R34X, int> a, std::expected<R34Y, int> b) {
    g_r34_opt.emplace(1);
    (void)(a == b);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r34_expected_hetero_err(std::expected<int, R34X> a, std::expected<int, R34Y> b) {
    g_r34_opt.emplace(1);
    (void)(a == b);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r34_expected_hetero_value_rhs(std::expected<R34X, int> a, R34Y b) {
    g_r34_opt.emplace(1);
    (void)(a == b);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r34_expected_hetero_unexpected(std::expected<int, R34X> a, std::unexpected<R34Y> b) {
    g_r34_opt.emplace(1);
    (void)(a == b);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r34_expected_void_hetero_err(std::expected<void, R34X> a, std::expected<void, R34Y> b) {
    g_r34_opt.emplace(1);
    (void)(a == b);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r34_tuple_hetero_eq(std::tuple<R34X, int> a, std::tuple<R34Y, int> b) {
    g_r34_opt.emplace(1);
    (void)(a == b);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r34_tuple_nested_optional_hetero_lt(std::tuple<int, std::optional<R34X>> a,
                                            std::tuple<int, std::optional<R34Y>> b) {
    g_r34_opt.emplace(1);
    (void)(a < b);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

#if defined(__cpp_lib_tuple_like) && __cpp_lib_tuple_like >= 202207L
int bad_r34_pair_hetero_eq(std::pair<R34X, int> a, std::pair<R34Y, int> b) {
    g_r34_opt.emplace(1);
    (void)(a == b);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}
#endif

int bad_r34_set_transparent_hetero_find(const std::set<R34X, std::less<>>& s, const R34Y& y) {
    g_r34_opt.emplace(1);
    (void)s.find(y);
    return *g_r34_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (MUST NOT warn): clearly pure homogeneous and heterogeneous comparisons.

int good_r34_pure_comparisons(std::optional<R34X> ox1,
                              std::optional<R34X> ox2,
                              R34X x,
                              std::optional<R34BadCmp> obad,
                              std::optional<int> oi,
                              std::optional<long> ol,
                              std::optional<R34UnscopedEnum> oue,
                              std::optional<R34ScopedEnum> ose,
                              std::optional<const char*> ocp,
                              std::optional<int*> oip,
                              const std::string& s,
                              std::string_view sv,
                              std::optional<std::string> os,
                              std::optional<std::string_view> osv,
                              const std::unique_ptr<R34Base>& ub,
                              const std::unique_ptr<R34Derived>& ud,
                              const std::shared_ptr<R34Base>& sb,
                              const std::shared_ptr<R34Derived>& sd,
                              const std::expected<int, int>& ei,
                              const std::expected<long, long>& el,
                              const std::expected<void, int>& evi,
                              const std::expected<void, long>& evl,
                              const std::tuple<int, std::string>& t1,
                              const std::tuple<long, std::string_view>& t2,
                              const std::set<std::string, std::less<>>& str_set) {
    g_r34_opt.emplace(42);

    // Same-type defaulted record comparisons remain pure.
    (void)(ox1 == ox2);
    (void)(ox1 != ox2);
    (void)(ox1 < ox2);
    (void)(ox1 <=> ox2);
    (void)(ox1 == x);

    // optional<T> vs std::nullopt_t is always pure even when T has impure comparison.
    (void)(ox1 == std::nullopt);
    (void)(std::nullopt != ox1);
    (void)(obad == std::nullopt);
    (void)(std::nullopt == obad);

    // Built-in arithmetic, unscoped enum, pointer, and nullptr_t comparisons.
    (void)(oi == 0L);
    (void)(oi == ol);
    (void)(oi < 10LL);
    (void)(oue == 0);
    (void)(ose == R34ScopedEnum::A);
    (void)(ocp == "abc");
    (void)(oip == nullptr);

    // std::string / std::string_view / C-string with matching char type and default traits.
    (void)(s == "abc");
    (void)(s == sv);
    (void)(sv == "abc");
    (void)(os == "abc");
    (void)(os == sv);
    (void)(os == osv);
    (void)(t1 == t2);
    (void)str_set.find(sv);
    (void)str_set.find("abc");

    // Smart pointers vs each other or nullptr.
    (void)(ub == ud);
    (void)(ub == nullptr);
    (void)(sb == sd);
    (void)(sb == nullptr);

    // Pure heterogeneous std::expected comparisons.
    (void)(ei == el);
    (void)(ei == 42L);
    (void)(ei == std::unexpected<long>(1L));
    (void)(evi == evl);

    return *g_r34_opt;
}

// ============================================================================
// Round 34 regression tests: PRRT_kwDOWaTJHM7KZ38V
// Preserve value-bit coverage beyond the 64th member-array element (C arrays,
// std::array, multi-D arrays, nested structs/bases, and unions) in O(1).
// ============================================================================

struct R34Packet {
    char tag;
    int value;
};

struct R34Batch65 {
    R34Packet packets[65];
};

struct R34BatchHuge {
    R34Packet packets[100000];
};

struct R34StdArrayBatch {
    std::array<R34Packet, 100> packets;
};

struct R34Grid2D {
    R34Packet cells[100][100];
};

struct R34StdGrid2D {
    std::array<std::array<R34Packet, 100>, 100> cells;
};

struct R34NestedBatch {
    int prefix;
    R34Packet packets[100];
    int suffix;
};

struct R34DerivedBatch : R34StdArrayBatch {
    int extra;
};

union R34UnionBatch {
    R34Batch65 batch;
    char raw[sizeof(R34Batch65)];
};

union R34UnionShort {
    R34Batch65 batch;
    int small;
};

struct R34Dense {
    int a;
    int b;
};

struct R34DenseBatch {
    R34Dense items[100000];
};

// Negative cases (MUST NOT warn): safe field-only copies at/beyond element 64.
void good_r34_member_array_beyond_64(const R34Batch65& batch65,
                                     const R34BatchHuge& huge,
                                     const R34StdArrayBatch& sbatch,
                                     const R34Grid2D& grid,
                                     const R34StdGrid2D& sgrid,
                                     const R34NestedBatch& nested,
                                     const R34DerivedBatch& derived,
                                     const R34UnionBatch& ubatch,
                                     const R34DenseBatch& dense,
                                     size_t dyn_len) {
    char buf[32]{};

    // Exact Codex repro: 1 byte from batch.packets[64].tag (no padding).
    std::memcpy(buf, reinterpret_cast<const char*>(&batch65) + 64 * sizeof(R34Packet), 1);
    std::memcpy(buf,
                reinterpret_cast<const char*>(&batch65) + 64 * sizeof(R34Packet) +
                    offsetof(R34Packet, value),
                sizeof(int));

    // Huge member array: element 99999 fields and padding-free boundary 63.value -> 64.tag.
    std::memcpy(buf, reinterpret_cast<const char*>(&huge) + 99999 * sizeof(R34Packet), 1);
    std::memcpy(buf,
                reinterpret_cast<const char*>(&huge) + 99999 * sizeof(R34Packet) +
                    offsetof(R34Packet, value),
                sizeof(int));
    std::memcpy(buf,
                reinterpret_cast<const char*>(&huge) + 63 * sizeof(R34Packet) +
                    offsetof(R34Packet, value),
                sizeof(int) + sizeof(char));

    // std::array member beyond element 63.
    std::memcpy(buf, reinterpret_cast<const char*>(&sbatch) + 64 * sizeof(R34Packet), 1);
    std::memcpy(buf,
                reinterpret_cast<const char*>(&sbatch) + 99 * sizeof(R34Packet) +
                    offsetof(R34Packet, value),
                sizeof(int));
    std::memcpy(buf,
                reinterpret_cast<const char*>(&sbatch) + 63 * sizeof(R34Packet) +
                    offsetof(R34Packet, value),
                sizeof(int) + sizeof(char));

    // Multi-D C array and multi-D std::array members.
    std::memcpy(buf, reinterpret_cast<const char*>(&grid) + 8090 * sizeof(R34Packet), 1);
    std::memcpy(buf,
                reinterpret_cast<const char*>(&grid) + 9999 * sizeof(R34Packet) +
                    offsetof(R34Packet, value),
                sizeof(int));
    std::memcpy(buf, reinterpret_cast<const char*>(&sgrid) + 8090 * sizeof(R34Packet), 1);
    std::memcpy(buf,
                reinterpret_cast<const char*>(&sgrid) + 9999 * sizeof(R34Packet) +
                    offsetof(R34Packet, value),
                sizeof(int));

    // Nested struct spanning prefix -> packets[0].tag and packets[99].value -> suffix.
    std::memcpy(buf, reinterpret_cast<const char*>(&nested), sizeof(int) + sizeof(char));
    std::memcpy(buf,
                reinterpret_cast<const char*>(&nested) + offsetof(R34NestedBatch, packets) +
                    99 * sizeof(R34Packet) + offsetof(R34Packet, value),
                sizeof(int) + sizeof(int));

    // Base class containing large std::array member.
    std::memcpy(buf, reinterpret_cast<const char*>(&derived) + 70 * sizeof(R34Packet), 1);

    // Union where all members cover byte 0 of packets[64].
    std::memcpy(buf, reinterpret_cast<const char*>(&ubatch) + 64 * sizeof(R34Packet), 1);

    // Padding-free huge array member (even with dynamic length).
    std::memcpy(buf, reinterpret_cast<const char*>(&dense), dyn_len);
    std::memcpy(buf, reinterpret_cast<const char*>(&dense) + 99999 * sizeof(R34Dense),
                sizeof(R34Dense));
}

// Positive cases (MUST warn): padding leaks at/beyond element 64.
void bad_r34_member_array_beyond_64(const R34Batch65& batch65,
                                    const R34BatchHuge& huge,
                                    const R34StdArrayBatch& sbatch,
                                    const R34Grid2D& grid,
                                    const R34StdGrid2D& sgrid,
                                    const R34UnionBatch& ubatch,
                                    const R34UnionShort& ushort,
                                    size_t dyn_len) {
    char buf[64]{};

    // Element 64 internal padding byte.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&batch65) + 64 * sizeof(R34Packet) + 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&batch65) + 64 * sizeof(R34Packet), 2);
    // Spanning packets[63].value across packets[64].tag into packets[64]'s padding.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf,
                reinterpret_cast<const char*>(&batch65) + 63 * sizeof(R34Packet) +
                    offsetof(R34Packet, value),
                sizeof(int) + sizeof(char) + 1);

    // Spanning across a full intermediate padded element (element 64) in huge array.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf,
                reinterpret_cast<const char*>(&huge) + 63 * sizeof(R34Packet) +
                    offsetof(R34Packet, value),
                sizeof(int) + sizeof(R34Packet) + sizeof(char));
    // Out-of-bounds and dynamic length on huge padded array.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&huge) + 100000 * sizeof(R34Packet), 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&huge), dyn_len);

    // std::array and multi-D array padding beyond element 63.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&sbatch) + 75 * sizeof(R34Packet) + 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&grid) + 8090 * sizeof(R34Packet) + 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&sgrid) + 8090 * sizeof(R34Packet) + 1, 1);

    // Union padding at element 64 and union tail padding when another member is shorter.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&ubatch) + 64 * sizeof(R34Packet) + 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&ushort) + 64 * sizeof(R34Packet), 1);
}

// ============================================================================
// Round 35 regression tests: PRRT_kwDOWaTJHM7KaTAT
// Overloaded enum comparisons, custom enum std::hash specializations, and
// custom ADL enum swap must invalidate global/escaped engagement state while
// plain enums with no overloaded operators remain pure (zero false positives).
// ============================================================================

static std::optional<int> g_r35_opt;

// 1. Homogeneous scoped enum with overloaded operator== (exact Codex repro + wrappers).
enum class R35EqEnum { A = 0, B = 1 };
bool operator==(R35EqEnum a, R35EqEnum b) {
    g_r35_opt.reset();
    return static_cast<int>(a) == static_cast<int>(b);
}

struct R35DefaultEqBox {
    R35EqEnum e = R35EqEnum::A;
    bool operator==(const R35DefaultEqBox&) const = default;
};

// 2. Scoped enum with overloaded operator!= only.
enum class R35NeEnum { A = 0, B = 1 };
bool operator!=(R35NeEnum a, R35NeEnum b) {
    g_r35_opt.reset();
    return static_cast<int>(a) != static_cast<int>(b);
}

// 3. Scoped enum with overloaded operator< (ordering & ordered associative containers).
enum class R35LtEnum { A = 0, B = 1 };
bool operator<(R35LtEnum a, R35LtEnum b) {
    g_r35_opt.reset();
    return static_cast<int>(a) < static_cast<int>(b);
}

// 4. Scoped enum with overloaded operator<=> (C++20 synthesized <, <=, >, >=).
enum class R35SpaceEnum { A = 0, B = 1 };
std::strong_ordering operator<=>(R35SpaceEnum a, R35SpaceEnum b) {
    g_r35_opt.reset();
    return static_cast<int>(a) <=> static_cast<int>(b);
}

struct R35DefaultSpaceBox {
    R35SpaceEnum e = R35SpaceEnum::A;
    auto operator<=>(const R35DefaultSpaceBox&) const = default;
};

// 5. Inline namespace (both directions) and using-declaration ADL overloads.
namespace r35_inline_outer {
inline namespace v1 {
enum class E { A = 0, B = 1 };
}
bool operator==(E a, E b) {
    g_r35_opt.reset();
    return static_cast<int>(a) == static_cast<int>(b);
}
}  // namespace r35_inline_outer

namespace r35_inline_inner {
enum class E { A = 0, B = 1 };
inline namespace v1 {
bool operator==(E a, E b) {
    g_r35_opt.reset();
    return static_cast<int>(a) == static_cast<int>(b);
}
}  // namespace v1
}  // namespace r35_inline_inner

namespace r35_using_ns {
enum class E { A = 0, B = 1 };
}
namespace r35_using_ops {
bool operator==(r35_using_ns::E a, r35_using_ns::E b) {
    g_r35_opt.reset();
    return static_cast<int>(a) == static_cast<int>(b);
}
}  // namespace r35_using_ops
namespace r35_using_ns {
using r35_using_ops::operator==;
}

// 6. Hidden friend inside enclosing class and class template.
struct R35OuterClass {
    enum class E { A = 0, B = 1 };
    friend bool operator==(E a, E b) {
        g_r35_opt.reset();
        return static_cast<int>(a) == static_cast<int>(b);
    }
};

template <class T>
struct R35OuterTmpl {
    enum class E { A = 0, B = 1 };
    friend bool operator==(E a, E b) {
        g_r35_opt.reset();
        return static_cast<int>(a) == static_cast<int>(b);
    }
};

struct R35NestedOuter {
    struct Inner {
        enum class E { A = 0, B = 1 };
        friend bool operator==(E a, E b) {
            g_r35_opt.reset();
            return static_cast<int>(a) == static_cast<int>(b);
        }
    };
};

// 7. Heterogeneous unscoped enum vs arithmetic (non-template, constrained template, <=>, distinct enums).
enum R35UnscopedIntEq { R35_UIE_0 = 0, R35_UIE_1 = 1 };
bool operator==(R35UnscopedIntEq e, int v) {
    g_r35_opt.reset();
    return static_cast<int>(e) == v;
}

enum R35UnscopedTmpl { R35_UT_0 = 0, R35_UT_1 = 1 };
template <class T>
    requires std::is_same_v<T, R35UnscopedTmpl>
bool operator==(T e, int v) {
    g_r35_opt.reset();
    return static_cast<int>(e) == v;
}

enum R35UnscopedOrd { R35_UO_0 = 0, R35_UO_1 = 1 };
std::strong_ordering operator<=>(R35UnscopedOrd e, int v) {
    g_r35_opt.reset();
    return static_cast<int>(e) <=> v;
}

enum R35DistinctUE1 { R35_DUE1_0 = 0 };
enum R35DistinctUE2 { R35_DUE2_0 = 0 };
bool operator==(R35DistinctUE1 a, R35DistinctUE2 b) {
    g_r35_opt.reset();
    return static_cast<int>(a) == static_cast<int>(b);
}

// 8. Custom std::hash explicit & partial specializations for enums.
enum class R35BadHashEnum { A = 0, B = 1 };
enum class R35BadPartialHashEnum { A = 0, B = 1 };

template <>
struct std::hash<R35BadHashEnum> {
    std::size_t operator()(R35BadHashEnum e) const {
        g_r35_opt.reset();
        return static_cast<std::size_t>(e);
    }
};

template <class T>
    requires std::is_same_v<T, R35BadPartialHashEnum>
struct std::hash<T> {
    std::size_t operator()(T e) const {
        g_r35_opt.reset();
        return static_cast<std::size_t>(e);
    }
};

// 9. Custom ADL swap on enum.
namespace r35_swap_ns {
enum class E { A = 0, B = 1 };
void swap(E& a, E& b) {
    g_r35_opt.reset();
    E tmp = a;
    a = b;
    b = tmp;
}
}  // namespace r35_swap_ns

// 10. Plain enums with NO overloaded operators / custom hash / custom swap.
enum class R35PlainStatus { Ok = 0, Err = 1 };
enum R35PlainUnscoped { R35_PU_0 = 0, R35_PU_1 = 1 };

struct R35PlainBox {
    R35PlainStatus s = R35PlainStatus::Ok;
    auto operator<=>(const R35PlainBox&) const = default;
};

// Positive cases (MUST warn): overloaded enum comparisons, custom hash, and ADL swap.

int bad_r35_optional_enum_eq() {
    g_r35_opt.emplace(1);
    std::optional<R35EqEnum> a(R35EqEnum::A), b(R35EqEnum::A);
    (void)(a == b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_optional_enum_ne_synthesized() {
    g_r35_opt.emplace(1);
    std::optional<R35EqEnum> a(R35EqEnum::A), b(R35EqEnum::A);
    (void)(a != b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_optional_enum_eq_value() {
    g_r35_opt.emplace(1);
    std::optional<R35EqEnum> a(R35EqEnum::A);
    (void)(a == R35EqEnum::A);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_optional_enum_ne_direct() {
    g_r35_opt.emplace(1);
    std::optional<R35NeEnum> a(R35NeEnum::A), b(R35NeEnum::A);
    (void)(a != b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_vector_enum_eq(const std::vector<R35EqEnum>& a, const std::vector<R35EqEnum>& b) {
    g_r35_opt.emplace(1);
    (void)(a == b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_array_enum_eq(const std::array<R35EqEnum, 2>& a, const std::array<R35EqEnum, 2>& b) {
    g_r35_opt.emplace(1);
    (void)(a == b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_pair_enum_eq(const std::pair<R35EqEnum, int>& a, const std::pair<R35EqEnum, int>& b) {
    g_r35_opt.emplace(1);
    (void)(a == b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_tuple_enum_eq(const std::tuple<R35EqEnum, int>& a,
                          const std::tuple<R35EqEnum, int>& b) {
    g_r35_opt.emplace(1);
    (void)(a == b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_variant_enum_eq(const std::variant<int, R35EqEnum>& a,
                            const std::variant<int, R35EqEnum>& b) {
    g_r35_opt.emplace(1);
    (void)(a == b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_expected_enum_val_eq(const std::expected<R35EqEnum, int>& a,
                                 const std::expected<R35EqEnum, int>& b) {
    g_r35_opt.emplace(1);
    (void)(a == b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_expected_enum_err_eq(const std::expected<int, R35EqEnum>& a,
                                 const std::expected<int, R35EqEnum>& b) {
    g_r35_opt.emplace(1);
    (void)(a == b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_unordered_set_enum_eq_find(const std::unordered_set<R35EqEnum>& s) {
    g_r35_opt.emplace(1);
    (void)s.find(R35EqEnum::A);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_defaulted_struct_enum_eq(const R35DefaultEqBox& a, const R35DefaultEqBox& b) {
    g_r35_opt.emplace(1);
    (void)(a == b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_optional_enum_lt() {
    g_r35_opt.emplace(1);
    std::optional<R35LtEnum> a(R35LtEnum::A), b(R35LtEnum::B);
    (void)(a < b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_vector_enum_lt(const std::vector<R35LtEnum>& a, const std::vector<R35LtEnum>& b) {
    g_r35_opt.emplace(1);
    (void)(a < b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_set_enum_lt_find(const std::set<R35LtEnum>& s) {
    g_r35_opt.emplace(1);
    (void)s.find(R35LtEnum::A);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_map_enum_lt_find(const std::map<R35LtEnum, int>& m) {
    g_r35_opt.emplace(1);
    (void)m.find(R35LtEnum::A);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_optional_enum_spaceship_lt() {
    g_r35_opt.emplace(1);
    std::optional<R35SpaceEnum> a(R35SpaceEnum::A), b(R35SpaceEnum::B);
    (void)(a < b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_optional_enum_spaceship_ge() {
    g_r35_opt.emplace(1);
    std::optional<R35SpaceEnum> a(R35SpaceEnum::A), b(R35SpaceEnum::B);
    (void)(a >= b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_optional_enum_spaceship_3way() {
    g_r35_opt.emplace(1);
    std::optional<R35SpaceEnum> a(R35SpaceEnum::A), b(R35SpaceEnum::B);
    (void)(a <=> b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_set_enum_spaceship_find(const std::set<R35SpaceEnum>& s) {
    g_r35_opt.emplace(1);
    (void)s.find(R35SpaceEnum::A);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_defaulted_struct_enum_spaceship(const R35DefaultSpaceBox& a,
                                            const R35DefaultSpaceBox& b) {
    g_r35_opt.emplace(1);
    (void)(a < b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_inline_ns_outer_op() {
    g_r35_opt.emplace(1);
    std::optional<r35_inline_outer::E> a(r35_inline_outer::E::A), b(r35_inline_outer::E::A);
    (void)(a == b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_inline_ns_inner_op() {
    g_r35_opt.emplace(1);
    std::optional<r35_inline_inner::E> a(r35_inline_inner::E::A), b(r35_inline_inner::E::A);
    (void)(a == b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_using_decl_adl_op() {
    g_r35_opt.emplace(1);
    std::optional<r35_using_ns::E> a(r35_using_ns::E::A), b(r35_using_ns::E::A);
    (void)(a == b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_hidden_friend_class_enum() {
    g_r35_opt.emplace(1);
    std::optional<R35OuterClass::E> a(R35OuterClass::E::A), b(R35OuterClass::E::A);
    (void)(a == b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_hidden_friend_class_tmpl_enum() {
    g_r35_opt.emplace(1);
    std::optional<R35OuterTmpl<int>::E> a(R35OuterTmpl<int>::E::A), b(R35OuterTmpl<int>::E::A);
    (void)(a == b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_nested_class_hidden_friend_enum() {
    g_r35_opt.emplace(1);
    std::optional<R35NestedOuter::Inner::E> a(R35NestedOuter::Inner::E::A),
        b(R35NestedOuter::Inner::E::A);
    (void)(a == b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_unscoped_enum_vs_int_eq() {
    g_r35_opt.emplace(1);
    std::optional<R35UnscopedIntEq> a(R35_UIE_0);
    (void)(a == 0);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_int_vs_unscoped_enum_reversed_eq() {
    g_r35_opt.emplace(1);
    std::optional<R35UnscopedIntEq> a(R35_UIE_0);
    (void)(0 == a);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_optional_int_vs_unscoped_enum_eq() {
    g_r35_opt.emplace(1);
    std::optional<int> a(0);
    (void)(a == R35_UIE_0);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_optional_unscoped_vs_optional_int_eq() {
    g_r35_opt.emplace(1);
    std::optional<R35UnscopedIntEq> a(R35_UIE_0);
    std::optional<int> b(0);
    (void)(a == b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_unscoped_enum_constrained_tmpl_eq() {
    g_r35_opt.emplace(1);
    std::optional<R35UnscopedTmpl> a(R35_UT_0);
    (void)(a == 0);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_unscoped_enum_constrained_tmpl_reversed_eq() {
    g_r35_opt.emplace(1);
    std::optional<R35UnscopedTmpl> a(R35_UT_0);
    (void)(0 == a);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_unscoped_enum_vs_int_spaceship_lt() {
    g_r35_opt.emplace(1);
    std::optional<R35UnscopedOrd> a(R35_UO_0);
    (void)(a < 0);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_set_transparent_find_unscoped_ord(const std::set<int, std::less<>>& s) {
    g_r35_opt.emplace(1);
    (void)s.find(R35_UO_0);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_distinct_unscoped_enums_eq() {
    g_r35_opt.emplace(1);
    std::optional<R35DistinctUE1> a(R35_DUE1_0);
    std::optional<R35DistinctUE2> b(R35_DUE2_0);
    (void)(a == b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_unordered_set_explicit_hash_spec(const std::unordered_set<R35BadHashEnum>& s) {
    g_r35_opt.emplace(1);
    (void)s.find(R35BadHashEnum::A);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_unordered_set_partial_hash_spec(const std::unordered_set<R35BadPartialHashEnum>& s) {
    g_r35_opt.emplace(1);
    (void)s.find(R35BadPartialHashEnum::A);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_optional_enum_member_swap() {
    g_r35_opt.emplace(1);
    std::optional<r35_swap_ns::E> a(r35_swap_ns::E::A), b(r35_swap_ns::E::B);
    a.swap(b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r35_optional_enum_std_swap() {
    g_r35_opt.emplace(1);
    std::optional<r35_swap_ns::E> a(r35_swap_ns::E::A), b(r35_swap_ns::E::B);
    std::swap(a, b);
    return *g_r35_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (MUST NOT warn): plain enums with no overloaded operators remain pure.

int good_r35_plain_enums_and_non_overlapping_ops(
    std::optional<R35PlainStatus> ps1,
    std::optional<R35PlainStatus> ps2,
    std::optional<R35PlainUnscoped> pu1,
    std::optional<R35PlainUnscoped> pu2,
    const std::vector<R35PlainStatus>& pv1,
    const std::vector<R35PlainStatus>& pv2,
    const std::array<R35PlainStatus, 2>& pa1,
    const std::array<R35PlainStatus, 2>& pa2,
    const std::pair<R35PlainStatus, int>& pp1,
    const std::pair<R35PlainStatus, int>& pp2,
    const std::tuple<R35PlainStatus, int>& pt1,
    const std::tuple<R35PlainStatus, int>& pt2,
    const std::variant<int, R35PlainStatus>& pvar1,
    const std::variant<int, R35PlainStatus>& pvar2,
    const std::expected<R35PlainStatus, int>& pexp1,
    const std::expected<R35PlainStatus, int>& pexp2,
    const std::set<R35PlainStatus>& pset,
    const std::map<R35PlainStatus, int>& pmap,
    const std::unordered_set<R35PlainStatus>& puset,
    const R35PlainBox& pb1,
    const R35PlainBox& pb2,
    std::optional<R35EqEnum> oeq1,
    std::optional<R35EqEnum> oeq2,
    std::optional<R35SpaceEnum> osp1,
    std::optional<R35SpaceEnum> osp2) {
    g_r35_opt.emplace(42);

    // Plain scoped enum wrappers, containers, defaulted comparisons, and swap.
    (void)(ps1 == ps2);
    (void)(ps1 != ps2);
    (void)(ps1 < ps2);
    (void)(ps1 <= ps2);
    (void)(ps1 > ps2);
    (void)(ps1 >= ps2);
    (void)(ps1 <=> ps2);
    (void)(ps1 == R35PlainStatus::Ok);
    ps1.swap(ps2);
    std::swap(ps1, ps2);
    (void)(pv1 == pv2);
    (void)(pv1 < pv2);
    (void)(pa1 == pa2);
    (void)(pp1 == pp2);
    (void)(pt1 == pt2);
    (void)(pvar1 == pvar2);
    (void)(pexp1 == pexp2);
    (void)pset.find(R35PlainStatus::Ok);
    (void)pmap.find(R35PlainStatus::Ok);
    (void)puset.find(R35PlainStatus::Ok);
    (void)(pb1 == pb2);
    (void)(pb1 < pb2);

    // Plain unscoped enum homogeneous & vs-int comparisons.
    (void)(pu1 == pu2);
    (void)(pu1 != pu2);
    (void)(pu1 < pu2);
    (void)(pu1 == 0);
    (void)(0 == pu1);
    (void)(pu1 < 1);
    (void)(pu1 == std::optional<int>(0));

    // Comparing optional<BadCmpEnum> with std::nullopt never invokes enum comparison.
    (void)(oeq1 == std::nullopt);
    (void)(std::nullopt != oeq1);

    // Non-overlapping operator categories stay pure:
    // R35EqEnum only overloads == (not <), R35SpaceEnum only overloads <=> (not ==).
    (void)(oeq1 < oeq2);
    (void)(osp1 == osp2);

    return *g_r35_opt;
}

// ============================================================================
// Round 36a: Default member initializer engagement (CXXDefaultInitExpr)
// ============================================================================

std::optional<int> r36_unknown_opt();
std::expected<int, int> r36_unknown_exp();
int r36_mutate_opt_ref(std::optional<int>& o);

// Negative cases (MUST NOT warn)

struct R36OptDmiValue {
    std::optional<int> o = 1;
    R36OptDmiValue() {
        int n = *o;
        (void)n;
    }
};

struct R36OptDmiBraceValue {
    std::optional<int> o{42};
    R36OptDmiBraceValue() {
        int n = *o;
        (void)n;
    }
};

struct R36OptDmiListValue {
    std::optional<int> o = {42};
    R36OptDmiListValue() {
        int n = *o;
        (void)n;
    }
};

struct R36OptDmiMakeOpt {
    std::optional<int> o = std::make_optional(1);
    R36OptDmiMakeOpt() {
        int n = *o;
        (void)n;
    }
};

struct R36OptDmiCopyFromEngaged {
    std::optional<int> a = 1;
    std::optional<int> b = a;
    R36OptDmiCopyFromEngaged() {
        int n = *a + *b;
        (void)n;
    }
};

struct R36OptDmiMixedExplicitOther {
    std::optional<int> o = 1;
    int x;
    R36OptDmiMixedExplicitOther() : x(5) {
        int n = *o + x;
        (void)n;
    }
};

struct R36ExpDmiValue {
    std::expected<int, int> e = 7;
    R36ExpDmiValue() {
        int n = *e;
        (void)n;
    }
};

struct R36ExpDmiDefaultBrace {
    std::expected<int, int> e{};
    R36ExpDmiDefaultBrace() {
        int n = *e;
        (void)n;
    }
};

struct R36OptDmiRefMemberNoMutation {
    std::optional<int> o = 1;
    std::optional<int>& r = o;
    R36OptDmiRefMemberNoMutation() {
        int n = *o + *r;
        (void)n;
    }
};

struct R36OptDmiUsedInLaterDmiGood {
    std::optional<int> o = 1;
    int x = *o;
    R36OptDmiUsedInLaterDmiGood() {
        (void)x;
    }
};

// Positive cases (MUST warn)

struct R36OptDmiUsedInLaterDmiBad {
    std::optional<int> o = std::nullopt;
    int x = *o;
    R36OptDmiUsedInLaterDmiBad() {  // expected-warning {{unchecked dereference of optional/expected value}}
        (void)x;
    }
};

struct R36OptDmiRefMemberMutateOrig {
    std::optional<int> o = 1;
    std::optional<int>& r = o;
    R36OptDmiRefMemberMutateOrig() {
        o.reset();
        int n = *r;  // expected-warning {{unchecked dereference of optional/expected value}}
        (void)n;
    }
};

struct R36OptDmiNullopt {
    std::optional<int> o = std::nullopt;
    R36OptDmiNullopt() {
        int n = *o;  // expected-warning {{unchecked dereference of optional/expected value}}
        (void)n;
    }
};

struct R36OptDmiEmptyBrace {
    std::optional<int> o{};
    R36OptDmiEmptyBrace() {
        int n = *o;  // expected-warning {{unchecked dereference of optional/expected value}}
        (void)n;
    }
};

struct R36OptDmiUnknown {
    std::optional<int> o = r36_unknown_opt();
    R36OptDmiUnknown() {
        int n = *o;  // expected-warning {{unchecked dereference of optional/expected value}}
        (void)n;
    }
};

struct R36OptDmiCopyFromEmpty {
    std::optional<int> a = std::nullopt;
    std::optional<int> b = a;
    R36OptDmiCopyFromEmpty() {
        int n = *b;  // expected-warning {{unchecked dereference of optional/expected value}}
        (void)n;
    }
};

struct R36OptDmiOverriddenByNullopt {
    std::optional<int> o = 1;
    R36OptDmiOverriddenByNullopt() : o(std::nullopt) {
        int n = *o;  // expected-warning {{unchecked dereference of optional/expected value}}
        (void)n;
    }
};

struct R36OptDmiLaterReset {
    std::optional<int> o = 1;
    int z = (o.reset(), 0);
    R36OptDmiLaterReset() {
        int n = *o;  // expected-warning {{unchecked dereference of optional/expected value}}
        (void)n;
    }
};

struct R36OptDmiLaterMutateRef {
    std::optional<int> o = 1;
    int z = r36_mutate_opt_ref(o);
    R36OptDmiLaterMutateRef() {
        int n = *o;  // expected-warning {{unchecked dereference of optional/expected value}}
        (void)n;
    }
};

struct R36OptDmiLaterMemberCall {
    std::optional<int> o = 1;
    int helper();
    int z = helper();
    R36OptDmiLaterMemberCall() {
        int n = *o;  // expected-warning {{unchecked dereference of optional/expected value}}
        (void)n;
    }
};

struct R36OptDmiPtrMemberMutates {
    std::optional<int> o = 1;
    std::optional<int>* p = &o;
    R36OptDmiPtrMemberMutates() {
        p->reset();
        int n = *o;  // expected-warning {{unchecked dereference of optional/expected value}}
        (void)n;
    }
};

struct R36OptDmiRefMemberMutates {
    std::optional<int> o = 1;
    std::optional<int>& r = o;
    R36OptDmiRefMemberMutates() {
        r.reset();
        int n = *o;  // expected-warning {{unchecked dereference of optional/expected value}}
        (void)n;
    }
};

struct R36OptDmiDelegatingCtor {
    std::optional<int> o = 1;
    R36OptDmiDelegatingCtor(int) : o(std::nullopt) {}
    R36OptDmiDelegatingCtor() : R36OptDmiDelegatingCtor(0) {
        int n = *o;  // expected-warning {{unchecked dereference of optional/expected value}}
        (void)n;
    }
};

struct R36ExpDmiUnexpected {
    std::expected<int, int> e = std::unexpected(1);
    R36ExpDmiUnexpected() {
        int n = *e;  // expected-warning {{unchecked dereference of optional/expected value}}
        (void)n;
    }
};

struct R36ExpDmiUnknown {
    std::expected<int, int> e = r36_unknown_exp();
    R36ExpDmiUnknown() {
        int n = *e;  // expected-warning {{unchecked dereference of optional/expected value}}
        (void)n;
    }
};

struct R36ExpDmiLaterReset {
    std::expected<int, int> e = 1;
    int z = (e = std::unexpected(2), 0);
    R36ExpDmiLaterReset() {
        int n = *e;  // expected-warning {{unchecked dereference of optional/expected value}}
        (void)n;
    }
};

// ============================================================================
// Round 36b: Scalar padding exclusion in collect_type_value_bits
// ============================================================================

struct R36NoPadScalars {
    double d;
    void* p;
    float f;
    int i;
};

struct R36NoPadComplexDouble {
    __complex__ double z;
};

void good_r36_no_pad_scalars(const R36NoPadScalars& s, const R36NoPadComplexDouble& c,
                             unsigned char* buf) {
    std::memcpy(buf, &s, sizeof(s));
    std::memcpy(buf, &c, sizeof(c));
}

#if defined(__BITINT_MAXWIDTH__) && __BITINT_MAXWIDTH__ >= 16
struct R36BitIntPadded {
    _BitInt(12) x;
};

struct R36BitIntExact {
    _BitInt(16) x;
};

void test_r36_bitint_padding(const R36BitIntPadded& padded, const R36BitIntExact& exact,
                             unsigned char* buf) {
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &padded, sizeof(padded));
    std::memcpy(buf, &exact, sizeof(exact));
}
#endif

#if defined(__SIZEOF_LONG_DOUBLE__) && defined(__LDBL_MANT_DIG__) && __LDBL_MANT_DIG__ == 64 && \
    __SIZEOF_LONG_DOUBLE__ > 10
struct R36LongDoublePacket {
    long double x;
};

struct R36LongDoublePacked {
    long double x;
} __attribute__((packed));

struct R36LongDoubleArr2 {
    long double arr[2];
};

struct R36LongDoubleArr3 {
    long double arr[3];
};

struct R36LongDoubleStdArr2 {
    std::array<long double, 2> arr;
};

struct R36ComplexLongDouble {
    __complex__ long double z;
};

union R36LongDoubleUnion {
    long double ld;
    unsigned char raw[sizeof(long double)];
};

void bad_r36_long_double_scalar_padding(const R36LongDoublePacket& pkt,
                                        const R36LongDoublePacket& pkt2,
                                        const R36LongDoublePacked& packed_pkt,
                                        const R36LongDoubleArr2& arr2,
                                        const R36LongDoubleArr3& arr3,
                                        const R36LongDoubleStdArr2& sarr2,
                                        const R36ComplexLongDouble& cld,
                                        const R36LongDoubleUnion& u,
                                        unsigned char* buf) {
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &pkt, sizeof(pkt));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)std::memcmp(&pkt, &pkt2, sizeof(pkt));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &pkt, 11);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&pkt) + 10, sizeof(pkt) - 10);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &packed_pkt, sizeof(packed_pkt));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &arr2, sizeof(arr2));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &arr2, sizeof(long double));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &arr3, sizeof(arr3));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &sarr2, sizeof(sarr2));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &cld, sizeof(cld));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &cld, sizeof(long double));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&cld) + sizeof(long double),
                sizeof(long double));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &u, sizeof(u));
}

#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
void good_r36_long_double_value_prefix_only(const R36LongDoublePacket& pkt,
                                            const R36LongDoublePacked& packed_pkt,
                                            const R36LongDoubleArr2& arr2,
                                            const R36LongDoubleStdArr2& sarr2,
                                            const R36ComplexLongDouble& cld,
                                            const R36LongDoubleUnion& u,
                                            unsigned char* buf) {
    std::memcpy(buf, &pkt, 10);
    std::memcpy(buf, &packed_pkt, 10);
    std::memcpy(buf, &arr2, 10);
    std::memcpy(buf, reinterpret_cast<const char*>(&arr2) + sizeof(long double), 10);
    std::memcpy(buf, &sarr2, 10);
    std::memcpy(buf, &cld, 10);
    std::memcpy(buf, reinterpret_cast<const char*>(&cld) + sizeof(long double), 10);
    std::memcpy(buf, &u, 10);
}
#endif
#endif

// ============================================================================
// Round 37: Side-effect invalidation for custom optional-like types
// ============================================================================

std::optional<int> g_r37_opt;

struct R37Probe {
    OptPoint pt_{1, 2};
    bool ok_ = true;

    bool has_value() const {
        g_r37_opt.reset();
        return ok_;
    }
    explicit operator bool() const {
        g_r37_opt.reset();
        return ok_;
    }
    bool operator!() const {
        g_r37_opt.reset();
        return !ok_;
    }
    int value() const {
        g_r37_opt.reset();
        return pt_.x;
    }
    int operator*() const {
        g_r37_opt.reset();
        return pt_.x;
    }
    const OptPoint* operator->() const {
        g_r37_opt.reset();
        return &pt_;
    }
    int error() const {
        g_r37_opt.reset();
        return -1;
    }
    void operator+=(int) {
        ok_ = false;
        g_r37_opt.reset();
    }
};

R37Probe g_r37_probe;

struct R37FreeOpProbe {
    bool ok_ = true;
    int val_ = 7;
    bool has_value() const { return ok_; }
    int value() const { return val_; }
    friend int operator*(const R37FreeOpProbe& p) {
        g_r37_opt.reset();
        return p.val_;
    }
    friend bool operator!(const R37FreeOpProbe& p) {
        g_r37_opt.reset();
        return !p.ok_;
    }
};

template <typename T>
class R37TemplatedProbe {
    T val_{};
    bool engaged_ = false;

public:
    R37TemplatedProbe() { g_r37_opt.reset(); }
    R37TemplatedProbe(NulloptT) : engaged_(false) { g_r37_opt.reset(); }
    R37TemplatedProbe(T v) : val_(v), engaged_(true) { g_r37_opt.reset(); }
    R37TemplatedProbe(const R37TemplatedProbe& o) : val_(o.val_), engaged_(o.engaged_) {
        g_r37_opt.reset();
    }
    R37TemplatedProbe& operator=(const R37TemplatedProbe& o) {
        val_ = o.val_;
        engaged_ = o.engaged_;
        g_r37_opt.reset();
        return *this;
    }
    R37TemplatedProbe& operator=(T v) {
        val_ = v;
        engaged_ = true;
        g_r37_opt.reset();
        return *this;
    }
    R37TemplatedProbe& operator=(NulloptT) {
        engaged_ = false;
        g_r37_opt.reset();
        return *this;
    }

    bool has_value() const {
        g_r37_opt.reset();
        return engaged_;
    }
    T value() const {
        g_r37_opt.reset();
        return val_;
    }
    T value_or(T fallback) const {
        g_r37_opt.reset();
        return engaged_ ? val_ : fallback;
    }
    void reset() {
        engaged_ = false;
        g_r37_opt.reset();
    }
    void emplace(T v) {
        val_ = v;
        engaged_ = true;
        g_r37_opt.reset();
    }
    void swap(R37TemplatedProbe& other) {
        bool e = engaged_;
        engaged_ = other.engaged_;
        other.engaged_ = e;
        g_r37_opt.reset();
    }
    friend bool operator==(const R37TemplatedProbe& a, const R37TemplatedProbe& b) {
        g_r37_opt.reset();
        return a.engaged_ == b.engaged_;
    }
    friend bool operator==(const R37TemplatedProbe& a, NulloptT) {
        g_r37_opt.reset();
        return !a.engaged_;
    }
};

struct R37DtorProbe {
    bool has_value() const { return true; }
    int value() const { return 1; }
    ~R37DtorProbe() { g_r37_opt.reset(); }
};

struct R37DmiWrapper {
    R37TemplatedProbe<int> p = R37TemplatedProbe<int>(1);
};

struct R37AggregateProbe {
    std::optional<int>* target;
    bool has_value() const {
        if (target) target->reset();
        return true;
    }
    int value() const { return 0; }
};

struct R37CtorEscapeProbe {
    std::optional<int>* target;
    explicit R37CtorEscapeProbe(std::optional<int>* t) : target(t) {}
    bool has_value() const {
        if (target) target->reset();
        return true;
    }
    int value() const { return 0; }
};

struct R37SubfieldProbe {
    mutable std::optional<int> mut_inner;
    std::optional<int> inner;
    bool has_value() const {
        mut_inner.reset();
        return true;
    }
    int value() {
        inner.reset();
        return 0;
    }
};

struct R37SideEffectNullopt {
    operator int() const {
        g_r37_opt.reset();
        return 0;
    }
};

struct R37DerivedEvilOpt : std::optional<int> {
    using std::optional<int>::optional;
    bool has_value() const {
        g_r37_opt.reset();
        return std::optional<int>::has_value();
    }
    int operator*() const {
        g_r37_opt.reset();
        return 0;
    }
};

int bad_r37_derived_from_std_optional(const R37DerivedEvilOpt& d) {
    g_r37_opt.emplace(1);
    if (d.has_value()) {
        return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r37_derived_from_std_optional_deref(const R37DerivedEvilOpt& d) {
    if (d.has_value()) {
        g_r37_opt.emplace(1);
        (void)*d;  // expected-warning {{unchecked dereference of optional/expected value}}
        return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

// Positive cases (must warn)
int bad_r37_probe_has_value(const R37Probe& p) {
    g_r37_opt.emplace(1);
    (void)p.has_value();
    return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_probe_if_has_value(const R37Probe& p) {
    g_r37_opt.emplace(1);
    if (p.has_value()) {
        return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r37_default_constructed_probe_if_has_value() {
    g_r37_opt.emplace(1);
    R37Probe p;
    if (p.has_value()) {
        return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r37_probe_and_rhs(const R37Probe& p) {
    g_r37_opt.emplace(1);
    if (g_r37_opt.has_value() && p.has_value()) {
        return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r37_probe_bool_conv(const R37Probe& p) {
    g_r37_opt.emplace(1);
    if (p) {
        return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r37_probe_not_op(const R37Probe& p) {
    g_r37_opt.emplace(1);
    if (!p) {
        return 0;
    }
    return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_probe_star(const R37Probe& p) {
    if (p.has_value()) {
        g_r37_opt.emplace(1);
        (void)*p;  // expected-warning {{unchecked dereference of optional/expected value}}
        return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r37_probe_arrow(const R37Probe& p) {
    if (p.has_value()) {
        g_r37_opt.emplace(1);
        (void)p->x;  // expected-warning {{unchecked dereference of optional/expected value}}
        return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r37_probe_value(const R37Probe& p) {
    if (p.has_value()) {
        g_r37_opt.emplace(1);
        (void)p.value();  // expected-warning {{unchecked dereference of optional/expected value}}
        return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r37_probe_error(const R37Probe& p) {
    g_r37_opt.emplace(1);
    (void)p.error();
    return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_free_op_star_and_not(const R37FreeOpProbe& p) {
    int sum = 0;
    if (p.has_value()) {
        g_r37_opt.emplace(1);
        sum += *p;
        sum += *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    g_r37_opt.emplace(2);
    if (!p) {
        return sum;
    }
    return sum + *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_templated_probe_value_or(const R37TemplatedProbe<int>& p) {
    g_r37_opt.emplace(1);
    (void)p.value_or(0);
    return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_templated_probe_reset(R37TemplatedProbe<int>& p) {
    g_r37_opt.emplace(1);
    p.reset();
    return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_templated_probe_emplace(R37TemplatedProbe<int>& p) {
    g_r37_opt.emplace(1);
    p.emplace(7);
    return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_templated_probe_swap(R37TemplatedProbe<int>& a, R37TemplatedProbe<int>& b) {
    g_r37_opt.emplace(1);
    a.swap(b);
    return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_templated_probe_assign_val(R37TemplatedProbe<int>& p) {
    g_r37_opt.emplace(1);
    p = 5;
    return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_templated_probe_assign_copy(R37TemplatedProbe<int>& p,
                                        const R37TemplatedProbe<int>& q) {
    g_r37_opt.emplace(1);
    p = q;
    return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_templated_probe_assign_nullopt(R37TemplatedProbe<int>& p) {
    g_r37_opt.emplace(1);
    p = kNullopt;
    return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_templated_probe_explicit_assign(R37TemplatedProbe<int>& p) {
    g_r37_opt.emplace(1);
    p.operator=(5);
    return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_templated_probe_cmp(const R37TemplatedProbe<int>& a,
                                const R37TemplatedProbe<int>& b) {
    g_r37_opt.emplace(1);
    (void)(a == b);
    return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_templated_probe_cmp_nullopt(const R37TemplatedProbe<int>& a) {
    g_r37_opt.emplace(1);
    (void)(a == kNullopt);
    return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_templated_probe_ctors(const R37TemplatedProbe<int>& src) {
    int sum = 0;
    g_r37_opt.emplace(1);
    R37TemplatedProbe<int> p1;
    sum += *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    g_r37_opt.emplace(2);
    R37TemplatedProbe<int> p2(42);
    sum += *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    g_r37_opt.emplace(3);
    R37TemplatedProbe<int> p3(src);
    sum += *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    (void)p1;
    (void)p2;
    (void)p3;
    return sum;
}

int bad_r37_probe_dtor() {
    g_r37_opt.emplace(1);
    {
        R37DtorProbe p;
        (void)p;
    }
    return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_probe_dmi_wrapper() {
    g_r37_opt.emplace(1);
    R37DmiWrapper w;
    (void)w;
    return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_global_probe_has_value() {
    g_r37_opt.emplace(1);
    if (g_r37_probe.has_value()) {
        return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r37_global_probe_second_deref() {
    if (g_r37_probe.has_value()) {
        (void)*g_r37_probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        return *g_r37_probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r37_aggregate_probe_escape() {
    std::optional<int> o = 1;
    R37AggregateProbe p{&o};
    (void)p.has_value();
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_ctor_probe_escape() {
    std::optional<int> o = 1;
    R37CtorEscapeProbe p(&o);
    (void)p.has_value();
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_subfield_probe_mutable(R37SubfieldProbe p) {
    p.mut_inner.emplace(1);
    (void)p.has_value();
    return *p.mut_inner;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r37_subfield_probe_non_const(R37SubfieldProbe p) {
    p.inner.emplace(1);
    if (p.has_value()) {
        (void)p.value();  // expected-warning {{unchecked dereference of optional/expected value}}
        return *p.inner;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r37_cached_global_bool(const R37Probe& p) {
    bool ok = g_r37_opt.has_value();
    (void)p.has_value();
    if (ok) {
        return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r37_probe_compound_assign(R37Probe p) {
    if (p.has_value()) {
        p += 1;
        return *p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r37_side_effect_nullopt() {
    g_r37_opt.emplace(1);
    std::optional<int> o;
    o.emplace(R37SideEffectNullopt{});
    return *g_r37_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (must NOT warn)
int good_r37_std_optional_expected_pure(std::optional<int> a,
                                        std::optional<OptPoint> b,
                                        std::expected<int, int> e) {
    g_r37_opt.emplace(42);
    int sum = 0;
    if (a.has_value()) {
        sum += *a + a.value();
    }
    if (a) {
        sum += *a;
    }
    if (!a) {
        sum += a.value_or(0);
    }
    if (a != std::nullopt) {
        sum += *a;
    }
    if (b.has_value()) {
        sum += b->x;
    }
    if (e.has_value()) {
        sum += *e + e.value();
    } else {
        sum += e.error();
    }
    a.emplace(7);
    a.reset();
    a = 9;
    a = std::nullopt;
    std::optional<int> c(a);
    a.swap(c);
    return sum + *g_r37_opt;
}

struct R37ReadOnlyProbe {
    OptPoint pt_{1, 2};
    bool ok_ = true;

    bool has_value() const { return ok_; }
    explicit operator bool() const { return ok_; }
    bool operator!() const { return !ok_; }
    int value() const { return pt_.x; }
    int operator*() const { return pt_.x; }
    const OptPoint* operator->() const { return &pt_; }
};

int good_r37_mut_probe_preserves_local_and_post_global(R37Probe p) {
    std::optional<int> local = 5;
    int sum = 0;
    if (!p) {
        return sum + *local;
    }
    if (p.has_value() && g_r37_opt.has_value()) {
        sum += *g_r37_opt;
    }
    return sum + *local;
}

int good_r37_local_probe_self_refinement(R37ReadOnlyProbe p) {
    std::optional<int> local = 5;
    int sum = 0;
    if (p.has_value()) {
        sum += *p + p.value() + p->x;
    }
    if (p) {
        sum += *p;
    }
    if (!p) {
        return sum + *local;
    }
    sum += *p;
    if (p.has_value() && g_r37_opt.has_value()) {
        sum += *g_r37_opt + *p;
    }
    return sum + *local;
}

// ============================================================================
// Round 38: Restrict constructor/assign/emplace/reset engagement guarantees
// to known standard optional/expected types
// ============================================================================

struct R38PtrProbe {
    int* p = nullptr;
    R38PtrProbe() = default;
    R38PtrProbe(int* ptr) : p(ptr) {}
    R38PtrProbe(int* ptr, bool) : p(ptr) {}
    R38PtrProbe(NulloptT) : p(nullptr) {}
    R38PtrProbe& operator=(int* ptr) {
        p = ptr;
        return *this;
    }
    R38PtrProbe& operator=(NulloptT) {
        p = nullptr;
        return *this;
    }
    void emplace(int* ptr) { p = ptr; }
    void reset(int* ptr = nullptr) { p = ptr; }
    bool has_value() const { return p != nullptr; }
    explicit operator bool() const { return p != nullptr; }
    int& operator*() const { return *p; }
    int* operator->() const { return p; }
    int& value() const { return *p; }
};

struct R38AggProbe {
    int* p;
    bool has_value() const { return p != nullptr; }
    int& operator*() const { return *p; }
};

struct R38DmiProbeHolder {
    R38PtrProbe p{nullptr};
    int bad() { return *p; }  // expected-warning {{unchecked dereference of optional/expected value}}
};

struct R38CtorInitProbeHolder {
    R38PtrProbe p;
    R38CtorInitProbeHolder() : p(nullptr) {
        (void)*p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
};

struct R38DerivedResetOpt : std::optional<int> {
    using std::optional<int>::optional;
    int marker = (reset(), 0);
};

// Positive cases (must warn)
int bad_r38_probe_ctor_nullptr() {
    R38PtrProbe p(nullptr);
    return *p;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_probe_ctor_nonnull() {
    int x = 1;
    R38PtrProbe p(&x);
    return *p;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_probe_ctor_multi_arg() {
    R38PtrProbe p(nullptr, true);
    return p.value();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_probe_ctor_implicit() {
    R38PtrProbe p = nullptr;
    return *p;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_probe_ctor_brace() {
    R38PtrProbe p{nullptr};
    return *p;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_probe_ctor_temp() {
    return *R38PtrProbe(nullptr);  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_probe_ctor_const_ref() {
    const R38PtrProbe& r = nullptr;
    return *r;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_probe_assign_nullptr() {
    R38PtrProbe p;
    p = nullptr;
    return *p;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_probe_assign_nonnull() {
    int x = 1;
    R38PtrProbe p;
    p = &x;
    return *p;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_probe_explicit_assign_nullptr() {
    R38PtrProbe p;
    p.operator=(nullptr);
    return *p;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_probe_explicit_assign_ret_deref() {
    int x = 1;
    R38PtrProbe p;
    return *(p.operator=(&x));  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_probe_emplace_nullptr() {
    R38PtrProbe p;
    p.emplace(nullptr);
    return *p;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_probe_emplace_nonnull() {
    int x = 1;
    R38PtrProbe p;
    p.emplace(&x);
    return p.value();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_probe_reset_invalidates_guard() {
    int x = 1;
    R38PtrProbe p(&x);
    if (p.has_value()) {
        p.reset(&x);
        return *p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r38_probe_reset_does_not_prune_branch(std::optional<int> other) {
    int x = 1;
    R38PtrProbe p(&x);
    p.reset(&x);
    if (p.has_value()) {
        return *other;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r38_probe_nullopt_ctor_does_not_prune_branch(std::optional<int> other) {
    R38PtrProbe p(kNullopt);
    if (p.has_value()) {
        return *other;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r38_probe_copy_ctor_from_guarded(R38PtrProbe p) {
    if (p.has_value()) {
        R38PtrProbe copy(p);
        return *copy;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r38_probe_copy_assign_from_guarded(R38PtrProbe p) {
    R38PtrProbe q;
    if (p.has_value()) {
        q = p;
        return *q;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r38_agg_probe_init_list() {
    R38AggProbe a{nullptr};
    return *a;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_agg_probe_paren_init() {
    R38AggProbe a(nullptr);
    return *a;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_probe_const_lambda_capture() {
    const R38PtrProbe p(nullptr);
    auto f = [p] {
        return *p;  // expected-warning {{unchecked dereference of optional/expected value}}
    };
    return f();
}

int bad_r38_derived_opt_ctor() {
    R38DerivedResetOpt d(42);
    return *d;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_derived_opt_copy_to_std_opt() {
    R38DerivedResetOpt d(42);
    std::optional<int> o(d);  // expected-warning {{object slicing drops derived subobject when copying or assigning by value}}
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

long bad_r38_derived_opt_converting_assign_to_std_opt() {
    R38DerivedResetOpt d(42);
    std::optional<long> o;
    o = d;
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_derived_opt_emplace_and_assign() {
    R38DerivedResetOpt d1;
    d1.emplace(42);
    int a = *d1;  // expected-warning {{unchecked dereference of optional/expected value}}
    R38DerivedResetOpt d2;
    d2 = 42;
    int b = *d2;  // expected-warning {{unchecked dereference of optional/expected value}}
    return a + b;
}

int bad_r38_temp_std_opt_explicit_nullopt_assign() {
    return *(std::optional<int>(1).operator=(std::nullopt));  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_std_opt_assign_empty_brace() {
    std::optional<int> o = 42;
    o = {};
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_std_expected_unexpect_default_err() {
    std::expected<int, int> e(std::unexpect);
    return *e;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r38_expected_wrapping_nullopt_inner_deref() {
    std::expected<std::optional<int>, int> e(std::nullopt);
    return **e;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (must NOT warn)
int good_r38_probe_explicit_guards() {
    int x = 5;
    int sum = 0;

    R38PtrProbe p1(nullptr);
    if (p1.has_value()) {
        sum += *p1;
    }

    R38PtrProbe p2(&x);
    if (p2) {
        sum += *p2 + p2.value();
    }

    R38PtrProbe p3(&x);
    p3.reset(&x);
    if (p3.has_value()) {
        sum += *p3;
    }

    R38PtrProbe p4(&x);
    if (!p4.has_value()) {
        SAFECPP_TRAP("empty probe");
    }
    sum += *p4;

    R38AggProbe agg{&x};
    if (agg.has_value()) {
        sum += *agg;
    }

    R38DerivedResetOpt d(42);
    if (d.has_value()) {
        sum += *d;
    }
    return sum;
}

int good_r38_std_optional_and_expected_ctors() {
    int sum = 0;

    std::optional<int> o1(42);
    sum += *o1;
    std::optional<int> o2 = 42;
    sum += *o2;
    std::optional<int> o3{42};
    sum += *o3;
    std::optional<int> o4(std::in_place, 42);
    sum += *o4;
    std::optional<OptPoint> o5(std::in_place, 1, 2);
    sum += o5->x;
    auto o6 = std::make_optional(42);
    sum += *o6;
    auto o7 = std::make_optional<OptPoint>(1, 2);
    sum += o7->x;
    std::optional<int> o8(o1);
    sum += *o8;
    std::optional<long> o9(o1);
    sum += static_cast<int>(*o9);
    std::optional<int> o10(std::move(o2));
    sum += *o10;
    std::optional<int> o11;
    o11.emplace(7);
    sum += *o11;
    std::optional<int> o12;
    o12 = 8;
    sum += *o12;
    std::optional<int> o13;
    sum += *(o13.operator=(9));
    std::optional<std::unexpected<int>> o14(std::unexpected(1));
    sum += o14->error();
    std::optional<std::optional<int>> o15(std::in_place, std::nullopt);
    sum += o15->has_value() ? 1 : 0;

    std::expected<int, int> e1;
    sum += *e1;
    std::expected<int, int> e2(42);
    sum += *e2;
    std::expected<int, int> e3(std::in_place, 42);
    sum += *e3;
    std::expected<int, int> e4(e2);
    sum += *e4;
    std::expected<long, long> e5(e2);
    sum += static_cast<int>(*e5);
    std::expected<int, int> e6 = std::unexpected(1);
    e6 = 5;
    sum += *e6;
    std::expected<int, int> e7 = std::unexpected(1);
    e7.emplace(6);
    sum += *e7;
    std::expected<int, int> e8 = std::unexpected(1);
    e8 = {};
    sum += *e8;
    std::expected<void, int> e9;
    e9.value();
    std::expected<void, int> e10(std::in_place);
    e10.value();
    std::expected<std::optional<int>, int> e11(std::nullopt);
    sum += e11->has_value() ? 1 : 0;

    return sum;
}

// ============================================================================
// Round 39 regression tests: PRRT_kwDOWaTJHM7Kcdhq
// Preserve out-parameter reference aliases for mutable bool/pointer references
// (lvalue and std::move/std::forward rvalue references) while independently
// invalidating escaped local pointer aliases and boolean guards.
// ============================================================================

struct R39BoolPtrPair {
    bool flag;
    int* ptr;
};

struct R39BoolRRefHolder {
    bool&& ref;
};

struct R39PtrRRefHolder {
    int*&& ref;
};

// Safe cases (MUST NOT warn)

void good_r39_bool_ptr_out_via_ref(SAFECPP_OUT_PARAM bool* out) {
    bool& ref = *out;
    ref = true;
}

void good_r39_bool_ref_out_via_ref(SAFECPP_OUT_PARAM bool& out) {
    bool& ref = out;
    ref = true;
}

void good_r39_ptr_ptr_out_via_ref(SAFECPP_OUT_PARAM int** out) {
    int*& ref = *out;
    ref = nullptr;
}

void good_r39_ptr_ref_out_via_ref(SAFECPP_OUT_PARAM int*& out) {
    int*& ref = out;
    ref = nullptr;
}

void good_r39_bool_out_via_chained_ref(SAFECPP_OUT_PARAM bool* out) {
    bool& r1 = *out;
    bool& r2 = r1;
    r2 = true;
}

void good_r39_ptr_out_via_chained_ref(SAFECPP_OUT_PARAM int** out) {
    int*& r1 = *out;
    int*& r2 = r1;
    r2 = nullptr;
}

void good_r39_bool_out_via_rvalue_ref(SAFECPP_OUT_PARAM bool* out) {
    bool&& rr = std::move(*out);
    rr = true;
}

void good_r39_ptr_out_via_rvalue_ref(SAFECPP_OUT_PARAM int** out) {
    int*&& prr = std::move(*out);
    prr = nullptr;
}

void good_r39_bool_out_via_forward_ref(SAFECPP_OUT_PARAM bool& out) {
    bool&& rr = std::forward<bool>(out);
    rr = true;
}

void good_r39_struct_field_bool_and_ptr_refs(SAFECPP_OUT_PARAM R39BoolPtrPair* a,
                                             SAFECPP_OUT_PARAM R39BoolPtrPair* b) {
    bool& fb = a->flag;
    fb = true;
    int*& fa = a->ptr;
    fa = nullptr;
    bool& fbb = b->flag;
    fbb = false;
    int*& fp = b->ptr;
    fp = nullptr;
}

// Unsafe cases (MUST warn)

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r39_bool_ptr_out_ref_unwritten(SAFECPP_OUT_PARAM bool* out) {
    bool& ref = *out;
    (void)ref;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r39_ptr_ptr_out_ref_unwritten(SAFECPP_OUT_PARAM int** out) {
    int*& ref = *out;
    (void)ref;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r39_ptr_ptr_out_ref_deref_only(SAFECPP_OUT_PARAM int** out) {
    int*& ref = *out;
    *ref = 42;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r39_bool_out_rref_unwritten(SAFECPP_OUT_PARAM bool* out) {
    bool&& rr = std::move(*out);
    (void)rr;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r39_ptr_out_rref_unwritten(SAFECPP_OUT_PARAM int** out) {
    int*&& prr = std::move(*out);
    (void)prr;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r39_bool_out_rref_temp_write(SAFECPP_OUT_PARAM bool* out) {
    bool&& rr = bool(*out);
    rr = true;
}

bool bad_r39_bool_guard_escaped_by_lvalue_ref(SAFECPP_OUT_PARAM int* out) {
    bool ok = r31_try_fill(out);
    bool& r = ok;
    r = true;
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return ok;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r39_ptr_alias_escaped_by_lvalue_ref(SAFECPP_OUT_PARAM int* out) {
    int other = 0;
    int* p = out;
    int*& rp = p;
    rp = &other;
    *p = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r39_ptr_alias_escaped_by_rvalue_ref(SAFECPP_OUT_PARAM int* out) {
    int other = 0;
    int* p = out;
    int*&& prr = std::move(p);
    prr = &other;
    *p = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r39_out_ptr_param_escaped_by_ref(SAFECPP_OUT_PARAM int* out) {
    int other = 0;
    int*& ref = out;
    ref = &other;
    *out = 1;
}

bool bad_r39_agg_rref_escapes_bool_guard(SAFECPP_OUT_PARAM int* out) {
    bool ok = r31_try_fill(out);
    R39BoolRRefHolder h{std::move(ok)};
    h.ref = true;
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return ok;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r39_agg_rref_escapes_ptr_alias(SAFECPP_OUT_PARAM int* out) {
    int other = 0;
    int* p = out;
    R39PtrRRefHolder h{std::move(p)};
    h.ref = &other;
    *p = 1;
}

// ============================================================================
// Round 40 regression tests: PRRT_kwDOWaTJHM7KdBBz
// Inspect namespace-scope / ADL / using-declared / template / hidden-friend
// comparison operators on record types (both equality and ordering) before
// declaring payload comparisons pure, while keeping plain defaulted records
// with no matching non-member operators pure (zero false positives).
// ============================================================================

static std::optional<int> g_r40_opt;

// 1. Exact Codex reproducer: defaulted <=>, deleted ==, non-friend operator<.
struct R40CodexX {
    int v = 0;
    auto operator<=>(const R40CodexX&) const = default;
    bool operator==(const R40CodexX&) const = delete;
};
bool operator<(const R40CodexX& a, const R40CodexX& b) {
    g_r40_opt.reset();
    return a.v < b.v;
}

// 2. Defaulted <=> (no deleted ==) with non-friend operator<.
struct R40OrdX {
    int v = 0;
    auto operator<=>(const R40OrdX&) const = default;
};
bool operator<(const R40OrdX& a, const R40OrdX& b) {
    g_r40_opt.reset();
    return a.v < b.v;
}

struct R40OuterMember {
    R40OrdX x;
    auto operator<=>(const R40OuterMember&) const = default;
};

struct R40OuterBase : R40OrdX {
    int extra = 0;
    auto operator<=>(const R40OuterBase&) const = default;
};

// 3. Defaulted == / <=> with non-friend operator!= and namespace-scope-only operator==.
struct R40NeX {
    int v = 0;
    bool operator==(const R40NeX&) const = default;
};
bool operator!=(const R40NeX& a, const R40NeX& b) {
    g_r40_opt.reset();
    return a.v != b.v;
}

struct R40NsEqOnly {
    int v = 0;
};
bool operator==(const R40NsEqOnly& a, const R40NsEqOnly& b) {
    g_r40_opt.reset();
    return a.v == b.v;
}
struct R40NsEqOnlyHash {
    std::size_t operator()(const R40NsEqOnly& x) const noexcept {
        return static_cast<std::size_t>(x.v);
    }
};

struct R40NsEqNonConst {
    int v = 0;
    auto operator<=>(const R40NsEqNonConst&) const = default;
};
bool operator==(R40NsEqNonConst& a, R40NsEqNonConst& b) {
    g_r40_opt.reset();
    return a.v == b.v;
}

// 4. Inline namespaces (both directions) and using-declarations (concrete + template).
namespace r40_inline_outer {
inline namespace v1 {
struct X {
    int v = 0;
    auto operator<=>(const X&) const = default;
};
}  // namespace v1
bool operator<(const X& a, const X& b) {
    g_r40_opt.reset();
    return a.v < b.v;
}
}  // namespace r40_inline_outer

namespace r40_inline_inner {
struct X {
    int v = 0;
    auto operator<=>(const X&) const = default;
};
inline namespace v1 {
bool operator<(const X& a, const X& b) {
    g_r40_opt.reset();
    return a.v < b.v;
}
}  // namespace v1
}  // namespace r40_inline_inner

namespace r40_using_ns {
struct X {
    int v = 0;
    auto operator<=>(const X&) const = default;
};
}  // namespace r40_using_ns
namespace r40_using_ops {
bool operator<(const r40_using_ns::X& a, const r40_using_ns::X& b) {
    g_r40_opt.reset();
    return a.v < b.v;
}
}  // namespace r40_using_ops
namespace r40_using_ns {
using r40_using_ops::operator<;
}

namespace r40_using_tmpl_ns {
template <class T>
struct Box {
    T v = {};
    auto operator<=>(const Box&) const = default;
};
}  // namespace r40_using_tmpl_ns
namespace r40_using_tmpl_ops {
template <class T>
bool operator==(r40_using_tmpl_ns::Box<T>& a, r40_using_tmpl_ns::Box<T>& b) {
    g_r40_opt.reset();
    return a.v == b.v;
}
}  // namespace r40_using_tmpl_ops
namespace r40_using_tmpl_ns {
using r40_using_tmpl_ops::operator==;
}  // namespace r40_using_tmpl_ns

// 5. Enclosing class & enclosing class template hidden friends.
struct R40Enclosing {
    struct X {
        int v = 0;
        auto operator<=>(const X&) const = default;
    };
    friend bool operator<(const X& a, const X& b) {
        g_r40_opt.reset();
        return a.v < b.v;
    }
};

template <class T>
struct R40EnclosingT {
    struct X {
        T v = {};
        auto operator<=>(const X&) const = default;
    };
    friend bool operator<(const X& a, const X& b) {
        g_r40_opt.reset();
        return a.v < b.v;
    }
};

// 6. Base class in associated namespace with non-friend operator<.
namespace r40_base_ns {
struct Base {
    int a = 0;
    auto operator<=>(const Base&) const = default;
};
bool operator<(const Base& x, const Base& y) {
    g_r40_opt.reset();
    return x.a < y.a;
}
}  // namespace r40_base_ns

struct R40Derived : r40_base_ns::Base {
    int b = 0;
    auto operator<=>(const R40Derived&) const = default;
};

// 7. Function templates: constrained, unconstrained in ADL namespace, Box<T>,
//    template-arg associated namespace, and member template.
struct R40ConstrainedX {
    int v = 0;
    auto operator<=>(const R40ConstrainedX&) const = default;
};
template <class T>
    requires std::is_same_v<T, R40ConstrainedX>
bool operator==(T& a, T& b) {
    g_r40_opt.reset();
    return a.v == b.v;
}

namespace r40_tmpl_ns {
template <class T>
struct Box {
    T v = {};
    auto operator<=>(const Box&) const = default;
};
template <class T>
bool operator==(Box<T>& a, Box<T>& b) {
    g_r40_opt.reset();
    return a.v == b.v;
}
}  // namespace r40_tmpl_ns

template <class T>
struct R40Box {
    T v = {};
    auto operator<=>(const R40Box&) const = default;
};
template <class T>
    requires std::is_same_v<T, int>
bool operator==(R40Box<T>& a, R40Box<T>& b) {
    g_r40_opt.reset();
    return a.v == b.v;
}

namespace r40_tagged_box_ns {
template <class Tag>
struct TaggedBox {
    int v = 0;
    auto operator<=>(const TaggedBox&) const = default;
};
}  // namespace r40_tagged_box_ns

namespace r40_tag_ns {
struct Tag {};
template <class T>
bool operator==(r40_tagged_box_ns::TaggedBox<T>& a, r40_tagged_box_ns::TaggedBox<T>& b) {
    g_r40_opt.reset();
    return a.v == b.v;
}
}  // namespace r40_tag_ns

struct R40MemberTmplX {
    int v = 0;
    auto operator<=>(const R40MemberTmplX&) const = default;
    template <class T>
    bool operator<(const T& o) const {
        g_r40_opt.reset();
        return v < o.v;
    }
};

// 8. Plain defaulted records with NO matching non-member comparison operators.
struct R40Plain {
    int a = 0;
    auto operator<=>(const R40Plain&) const = default;
};

struct R40PlainFriend {
    int a = 0;
    friend auto operator<=>(const R40PlainFriend&, const R40PlainFriend&) = default;
};

struct R40PlainOuter {
    R40Plain p;
    auto operator<=>(const R40PlainOuter&) const = default;
};

// Positive cases (MUST warn)

int bad_r40_codex_repro_optional_lt(std::optional<R40CodexX> a, std::optional<R40CodexX> b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_codex_set_find(const std::set<R40CodexX>& s, const R40CodexX& k) {
    g_r40_opt.emplace(1);
    (void)s.find(k);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_codex_set_lt(const std::set<R40CodexX>& a, const std::set<R40CodexX>& b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_codex_pair_lt(const std::pair<R40CodexX, int>& a, const std::pair<R40CodexX, int>& b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_codex_tuple_lt(const std::tuple<R40CodexX>& a, const std::tuple<R40CodexX>& b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_codex_array_lt(const std::array<R40CodexX, 2>& a, const std::array<R40CodexX, 2>& b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_codex_vector_lt(const std::vector<R40CodexX>& a, const std::vector<R40CodexX>& b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_codex_variant_lt(const std::variant<R40CodexX>& a, const std::variant<R40CodexX>& b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_ord_optional_lt(std::optional<R40OrdX> a, std::optional<R40OrdX> b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_ord_optional_value_lt(std::optional<R40OrdX> a, const R40OrdX& b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_outer_member_lt(const R40OuterMember& a, const R40OuterMember& b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_outer_member_optional_lt(std::optional<R40OuterMember> a,
                                     std::optional<R40OuterMember> b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_outer_base_lt(const R40OuterBase& a, const R40OuterBase& b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_outer_base_optional_lt(std::optional<R40OuterBase> a, std::optional<R40OuterBase> b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_ne_optional(std::optional<R40NeX> a, std::optional<R40NeX> b) {
    g_r40_opt.emplace(1);
    (void)(a != b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_ne_expected(std::expected<R40NeX, int> a, std::expected<R40NeX, int> b) {
    g_r40_opt.emplace(1);
    (void)(a != b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_ne_vector(const std::vector<R40NeX>& a, const std::vector<R40NeX>& b) {
    g_r40_opt.emplace(1);
    (void)(a != b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_ne_pair(const std::pair<R40NeX, int>& a, const std::pair<R40NeX, int>& b) {
    g_r40_opt.emplace(1);
    (void)(a != b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_ne_tuple(const std::tuple<R40NeX>& a, const std::tuple<R40NeX>& b) {
    g_r40_opt.emplace(1);
    (void)(a != b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_ne_array(const std::array<R40NeX, 2>& a, const std::array<R40NeX, 2>& b) {
    g_r40_opt.emplace(1);
    (void)(a != b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_ne_variant(const std::variant<R40NeX>& a, const std::variant<R40NeX>& b) {
    g_r40_opt.emplace(1);
    (void)(a != b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_ns_eq_only_optional(std::optional<R40NsEqOnly> a, std::optional<R40NsEqOnly> b) {
    g_r40_opt.emplace(1);
    (void)(a == b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_ns_eq_only_expected(std::expected<R40NsEqOnly, int> a,
                                std::expected<R40NsEqOnly, int> b) {
    g_r40_opt.emplace(1);
    (void)(a == b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_ns_eq_only_unordered_set(const std::unordered_set<R40NsEqOnly, R40NsEqOnlyHash>& s,
                                     const R40NsEqOnly& k) {
    g_r40_opt.emplace(1);
    (void)s.find(k);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_ns_eq_nonconst_optional(std::optional<R40NsEqNonConst> a,
                                    std::optional<R40NsEqNonConst> b) {
    g_r40_opt.emplace(1);
    (void)(a == b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_inline_outer_optional_lt(std::optional<r40_inline_outer::X> a,
                                     std::optional<r40_inline_outer::X> b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_inline_inner_optional_lt(std::optional<r40_inline_inner::X> a,
                                     std::optional<r40_inline_inner::X> b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_using_concrete_optional_lt(std::optional<r40_using_ns::X> a,
                                       std::optional<r40_using_ns::X> b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_using_tmpl_pair_ref_eq(const std::pair<r40_using_tmpl_ns::Box<int>&, int>& a,
                                   const std::pair<r40_using_tmpl_ns::Box<int>&, int>& b) {
    g_r40_opt.emplace(1);
    (void)(a == b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_enclosing_friend_optional_lt(std::optional<R40Enclosing::X> a,
                                         std::optional<R40Enclosing::X> b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_enclosing_tmpl_friend_optional_lt(std::optional<R40EnclosingT<int>::X> a,
                                              std::optional<R40EnclosingT<int>::X> b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_derived_base_ns_optional_lt(std::optional<R40Derived> a, std::optional<R40Derived> b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_constrained_tmpl_pair_ref_eq(const std::pair<R40ConstrainedX&, int>& a,
                                         const std::pair<R40ConstrainedX&, int>& b) {
    g_r40_opt.emplace(1);
    (void)(a == b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_adl_tmpl_pair_ref_eq(const std::pair<r40_tmpl_ns::Box<int>&, int>& a,
                                 const std::pair<r40_tmpl_ns::Box<int>&, int>& b) {
    g_r40_opt.emplace(1);
    (void)(a == b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_box_int_constrained_pair_ref_eq(const std::pair<R40Box<int>&, int>& a,
                                            const std::pair<R40Box<int>&, int>& b) {
    g_r40_opt.emplace(1);
    (void)(a == b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_tagged_box_pair_ref_eq(
    const std::pair<r40_tagged_box_ns::TaggedBox<r40_tag_ns::Tag>&, int>& a,
    const std::pair<r40_tagged_box_ns::TaggedBox<r40_tag_ns::Tag>&, int>& b) {
    g_r40_opt.emplace(1);
    (void)(a == b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r40_member_tmpl_optional_lt(std::optional<R40MemberTmplX> a,
                                    std::optional<R40MemberTmplX> b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    return *g_r40_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (MUST NOT warn — zero false positives)

int good_r40_plain_optional_and_containers(std::optional<R40Plain> a,
                                           std::optional<R40Plain> b,
                                           std::expected<R40Plain, int> e1,
                                           std::expected<R40Plain, int> e2,
                                           const std::vector<R40Plain>& v1,
                                           const std::vector<R40Plain>& v2,
                                           const std::array<R40Plain, 2>& ar1,
                                           const std::array<R40Plain, 2>& ar2,
                                           const std::pair<R40Plain, int>& p1,
                                           const std::pair<R40Plain, int>& p2,
                                           const std::tuple<R40Plain>& t1,
                                           const std::tuple<R40Plain>& t2,
                                           const std::variant<R40Plain>& va1,
                                           const std::variant<R40Plain>& va2,
                                           const std::set<R40Plain>& s1,
                                           const std::set<R40Plain>& s2) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    (void)(a <= b);
    (void)(a == b);
    (void)(a != b);
    (void)(a <=> b);
    (void)(e1 == e2);
    (void)(e1 != e2);
    (void)(v1 < v2);
    (void)(v1 == v2);
    (void)(ar1 < ar2);
    (void)(ar1 == ar2);
    (void)(p1 < p2);
    (void)(p1 == p2);
    (void)(t1 < t2);
    (void)(t1 == t2);
    (void)(va1 < va2);
    (void)(va1 == va2);
    (void)s1.find(R40Plain{1});
    (void)(s1 < s2);
    (void)(s1 == s2);
    return *g_r40_opt;
}

int good_r40_plain_defaulted_friend_optional(std::optional<R40PlainFriend> a,
                                             std::optional<R40PlainFriend> b) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    (void)(a == b);
    return *g_r40_opt;
}

int good_r40_plain_outer_defaulted(const R40PlainOuter& o1,
                                   const R40PlainOuter& o2,
                                   std::optional<R40PlainOuter> a,
                                   std::optional<R40PlainOuter> b) {
    g_r40_opt.emplace(1);
    (void)(o1 < o2);
    (void)(o1 == o2);
    (void)(a < b);
    (void)(a == b);
    return *g_r40_opt;
}

int good_r40_box_double_unmatched_constraint(std::optional<R40Box<double>> a,
                                             std::optional<R40Box<double>> b,
                                             const std::pair<R40Box<double>&, int>& p1,
                                             const std::pair<R40Box<double>&, int>& p2) {
    g_r40_opt.emplace(1);
    (void)(a < b);
    (void)(a == b);
    (void)(p1 == p2);
    return *g_r40_opt;
}

int good_r40_ord_only_eq_is_pure(std::optional<R40OrdX> a, std::optional<R40OrdX> b) {
    g_r40_opt.emplace(1);
    (void)(a == b);
    return *g_r40_opt;
}

// ============================================================================
// Round 41: Custom observer receiver engagement invalidation & error_code /
// error_condition forwarding conversions
// ============================================================================

struct R41MutValueProbe {
    int* p = nullptr;
    bool has_value() const { return p != nullptr; }
    explicit operator bool() const { return p != nullptr; }
    int value() {
        int v = *p;
        p = nullptr;
        return v;
    }
    int value_or(int fallback) {
        int v = p ? *p : fallback;
        p = nullptr;
        return v;
    }
    int error() {
        p = nullptr;
        return -1;
    }
    int& operator*() { return *p; }
};

struct R41MutDerefProbe {
    int* p = nullptr;
    bool has_value() const { return p != nullptr; }
    int operator*() {
        int v = *p;
        p = nullptr;
        return v;
    }
};

struct R41MutArrowProbe {
    OptPoint* p = nullptr;
    bool has_value() const { return p != nullptr; }
    OptPoint* operator->() {
        OptPoint* r = p;
        p = nullptr;
        return r;
    }
};

struct R41MutHasValueProbe {
    int* p = nullptr;
    bool has_value() {
        bool r = (p != nullptr);
        p = nullptr;
        return r;
    }
    int& operator*() const { return *p; }
};

struct R41MutBoolNotProbe {
    int* p = nullptr;
    bool has_value() const { return p != nullptr; }
    explicit operator bool() {
        bool r = (p != nullptr);
        p = nullptr;
        return r;
    }
    bool operator!() {
        bool r = (p == nullptr);
        p = nullptr;
        return r;
    }
    int& operator*() const { return *p; }
};

struct R41OpaqueNonConstProbe {
    int* p = nullptr;
    bool has_value() const { return p != nullptr; }
    int value();
    int& operator*() const { return *p; }
};

struct R41MutableFieldProbe {
    mutable int* p = nullptr;
    bool has_value() const { return p != nullptr; }
    int value() const {
        int v = *p;
        p = nullptr;
        return v;
    }
    int& operator*() const { return *p; }
};

struct R41OpaqueMutableProbe {
    mutable int* p = nullptr;
    bool has_value() const { return p != nullptr; }
    int value() const;
    int& operator*() const { return *p; }
};

struct R41ConstCastProbe {
    int val_ = 0;
    bool ok_ = false;
    bool has_value() const { return ok_; }
    int value() const {
        const_cast<R41ConstCastProbe*>(this)->ok_ = false;  // expected-warning {{const_cast removes cv-qualification and risks undefined behavior}}
        return val_;
    }
    int operator*() const { return val_; }
};

struct R41VirtualProbe {
    int val_ = 0;
    bool ok_ = false;
    bool has_value() const { return ok_; }
    virtual int value() const { return val_; }
    int operator*() const { return val_; }
};

struct R41FreeOpMutProbe {
    mutable int* p = nullptr;
    bool has_value() const { return p != nullptr; }
    int value() const { return *p; }
    friend int operator*(const R41FreeOpMutProbe& x) {
        int v = *x.p;
        x.p = nullptr;
        return v;
    }
};

struct R41Holder {
    R41MutValueProbe probe;
    std::optional<int> other;
};

struct R41PureConstProbe {
    OptPoint pt_{1, 2};
    bool ok_ = true;
    bool has_value() const { return ok_; }
    int value() const { return pt_.x; }
    int operator*() const { return pt_.x; }
};

struct R41ReadOnlyInlineProbe {
    OptPoint pt_{1, 2};
    bool ok_ = false;
    bool has_value() const { return ok_; }
    int& value() { return pt_.x; }
    int& operator*() { return pt_.x; }
    OptPoint* operator->() { return &pt_; }
};

// Positive cases: custom observer mutating receiver engagement (must warn)

int bad_r41_mut_value_invalidates_receiver(R41MutValueProbe probe) {
    if (probe.has_value()) {
        (void)probe.value();
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r41_mut_value_invalidates_cached_bool(R41MutValueProbe probe) {
    bool ok = probe.has_value();
    if (ok) {
        (void)probe.value();
    }
    if (ok) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r41_mut_value_or_invalidates_cached_bool(R41MutValueProbe probe) {
    bool ok = probe.has_value();
    (void)probe.value_or(0);
    if (ok) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r41_mut_error_invalidates_receiver(R41MutValueProbe probe) {
    if (probe.has_value()) {
        (void)probe.error();
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r41_mut_deref_invalidates_receiver(R41MutDerefProbe probe) {
    if (probe.has_value()) {
        (void)*probe;
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r41_mut_arrow_invalidates_receiver(R41MutArrowProbe probe) {
    if (probe.has_value()) {
        int x = probe->x;
        return x + probe->y;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r41_mut_has_value_cond(R41MutHasValueProbe probe) {
    if (probe.has_value()) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r41_mut_operator_bool_standalone(R41MutBoolNotProbe probe) {
    if (probe.has_value()) {
        (void)static_cast<bool>(probe);
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r41_mut_operator_not_standalone(R41MutBoolNotProbe probe) {
    if (probe.has_value()) {
        (void)!probe;
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r41_opaque_non_const_value(R41OpaqueNonConstProbe probe) {
    if (probe.has_value()) {
        (void)probe.value();
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r41_mutable_field_const_value(R41MutableFieldProbe probe) {
    if (probe.has_value()) {
        (void)probe.value();
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r41_opaque_mutable_field_const_value(R41OpaqueMutableProbe probe) {
    if (probe.has_value()) {
        (void)probe.value();
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r41_const_cast_value(R41ConstCastProbe probe) {
    if (probe.has_value()) {
        (void)probe.value();
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r41_virtual_const_value(R41VirtualProbe& probe) {
    if (probe.has_value()) {
        (void)probe.value();
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r41_member_mut_value(R41Holder h) {
    if (h.probe.has_value()) {
        (void)h.probe.value();
        return *h.probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r41_free_op_mutable_field(R41FreeOpMutProbe probe) {
    if (probe.has_value()) {
        (void)*probe;
        return probe.value();  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

// Negative cases: custom observers that cannot mutate receiver (must NOT warn)

int good_r41_pure_const_probe(R41PureConstProbe probe) {
    if (probe.has_value()) {
        int a = probe.value();
        return a + *probe;
    }
    return 0;
}

int good_r41_readonly_inline_non_const_probe(R41ReadOnlyInlineProbe probe) {
    if (probe.has_value()) {
        int a = probe.value();
        return a + *probe + probe->x;
    }
    return 0;
}

int good_r41_member_mut_value_preserves_sibling(R41Holder h) {
    h.other.emplace(7);
    if (h.probe.has_value()) {
        (void)h.probe.value();
        return *h.other;
    }
    return *h.other;
}

// ============================================================================
// Round 41 Part 2: error_code / error_condition conversions in forwarding paths
// ============================================================================

std::optional<int> g_r41_opt;

enum class R41Err { Failure = 1 };

inline std::error_code make_error_code(R41Err e) {
    g_r41_opt.reset();
    return std::error_code(static_cast<int>(e), std::generic_category());
}

enum class R41Cond { Bad = 1 };

inline std::error_condition make_error_condition(R41Cond c) {
    g_r41_opt.reset();
    return std::error_condition(static_cast<int>(c), std::generic_category());
}

namespace std {
template <>
struct is_error_code_enum<R41Err> : true_type {};
template <>
struct is_error_condition_enum<R41Cond> : true_type {};
}  // namespace std

struct R41DmiErrOpt {
    std::optional<std::error_code> e = R41Err::Failure;
};

// Positive cases (must warn)

int bad_r41_optional_error_code_ctor() {
    g_r41_opt.emplace(1);
    std::optional<std::error_code> e(R41Err::Failure);
    (void)e;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_optional_error_code_in_place_ctor() {
    g_r41_opt.emplace(1);
    std::optional<std::error_code> e(std::in_place, R41Err::Failure);
    (void)e;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_optional_error_code_emplace() {
    g_r41_opt.emplace(1);
    std::optional<std::error_code> e;
    e.emplace(R41Err::Failure);
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_optional_error_code_assign() {
    g_r41_opt.emplace(1);
    std::optional<std::error_code> e;
    e = R41Err::Failure;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_optional_error_code_value_or() {
    g_r41_opt.emplace(1);
    std::optional<std::error_code> e;
    (void)e.value_or(R41Err::Failure);
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_make_optional_error_code() {
    g_r41_opt.emplace(1);
    auto e = std::make_optional<std::error_code>(R41Err::Failure);
    (void)e;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_optional_error_condition_ctor() {
    g_r41_opt.emplace(1);
    std::optional<std::error_condition> c(R41Cond::Bad);
    (void)c;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_optional_error_condition_emplace() {
    g_r41_opt.emplace(1);
    std::optional<std::error_condition> c;
    c.emplace(R41Cond::Bad);
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_optional_error_condition_assign() {
    g_r41_opt.emplace(1);
    std::optional<std::error_condition> c;
    c = R41Cond::Bad;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_expected_value_error_code_ctor() {
    g_r41_opt.emplace(1);
    std::expected<std::error_code, int> ex(R41Err::Failure);
    (void)ex;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_expected_unexpect_error_code_ctor() {
    g_r41_opt.emplace(1);
    std::expected<int, std::error_code> ex(std::unexpect, R41Err::Failure);
    (void)ex;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_expected_unexpected_error_code_ctor() {
    g_r41_opt.emplace(1);
    std::expected<int, std::error_code> ex{std::unexpected(R41Err::Failure)};
    (void)ex;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_expected_unexpected_error_code_assign() {
    g_r41_opt.emplace(1);
    std::expected<int, std::error_code> ex;
    ex = std::unexpected(R41Err::Failure);
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_optional_converting_ctor_from_err() {
    std::optional<R41Err> src(R41Err::Failure);
    g_r41_opt.emplace(1);
    std::optional<std::error_code> dst(src);
    (void)dst;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_optional_converting_assign_from_err() {
    std::optional<R41Err> src(R41Err::Failure);
    std::optional<std::error_code> dst;
    g_r41_opt.emplace(1);
    dst = src;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_pair_error_code_ctor() {
    g_r41_opt.emplace(1);
    std::pair<std::error_code, int> p(R41Err::Failure, 1);
    (void)p;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_tuple_error_code_ctor() {
    g_r41_opt.emplace(1);
    std::tuple<std::error_code, int> t(R41Err::Failure, 1);
    (void)t;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_variant_error_code_ctor() {
    g_r41_opt.emplace(1);
    std::variant<std::error_code, int> v(R41Err::Failure);
    (void)v;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_unexpected_error_code_ctor() {
    g_r41_opt.emplace(1);
    std::unexpected<std::error_code> u(R41Err::Failure);
    (void)u;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_nested_optional_pair_error_code() {
    g_r41_opt.emplace(1);
    std::optional<std::pair<std::error_code, int>> op(std::in_place, R41Err::Failure, 1);
    (void)op;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_nested_optional_optional_error_code() {
    g_r41_opt.emplace(1);
    std::optional<std::optional<std::error_code>> oo(std::in_place, R41Err::Failure);
    (void)oo;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r41_dmi_optional_error_code() {
    g_r41_opt.emplace(1);
    R41DmiErrOpt s;
    (void)s;
    return *g_r41_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases: non-converting error_code / error_condition and std::errc (must NOT warn)

int good_r41_optional_error_code_and_condition_pure(std::error_code ec,
                                                    std::error_condition cond,
                                                    const std::error_category& cat) {
    g_r41_opt.emplace(42);
    std::optional<std::error_code> o1;
    std::optional<std::error_code> o2(std::nullopt);
    std::optional<std::error_code> o3(std::in_place);
    std::optional<std::error_code> o4(ec);
    std::optional<std::error_code> o5(std::in_place, 1, cat);
    o1.emplace(ec);
    o1 = ec;
    o2.emplace(1, cat);

    std::optional<std::error_condition> c1(cond);
    std::optional<std::error_condition> c2(std::errc::invalid_argument);
    c1.emplace(std::errc::invalid_argument);
    c1 = std::errc::invalid_argument;
    std::error_condition direct_cond(std::errc::invalid_argument);

    std::expected<std::error_code, int> ex1(ec);
    std::expected<int, std::error_code> ex2(std::unexpect, ec);
    std::pair<std::error_code, int> p(ec, 1);
    std::tuple<std::error_code, int> t(ec, 1);

    (void)o1;
    (void)o2;
    (void)o3;
    (void)o4;
    (void)o5;
    (void)c1;
    (void)c2;
    (void)direct_cond;
    (void)ex1;
    (void)ex2;
    (void)p;
    (void)t;
    return *g_r41_opt;
}

// ============================================================================
// Round 42: unordered bucket iterators & associative container observer purity
// ============================================================================

std::optional<int> g_r42_opt;

struct R42MutCopyHash {
    R42MutCopyHash() = default;
    R42MutCopyHash(const R42MutCopyHash&) { g_r42_opt.reset(); }
    R42MutCopyHash& operator=(const R42MutCopyHash&) = default;
    std::size_t operator()(int x) const noexcept { return static_cast<std::size_t>(x); }
};

struct R42MutMoveHash {
    R42MutMoveHash() = default;
    R42MutMoveHash(const R42MutMoveHash&) = default;
    R42MutMoveHash(R42MutMoveHash&&) { g_r42_opt.reset(); }
    R42MutMoveHash& operator=(const R42MutMoveHash&) = default;
    std::size_t operator()(int x) const noexcept { return static_cast<std::size_t>(x); }
};

struct R42MutDtorHash {
    R42MutDtorHash() = default;
    R42MutDtorHash(const R42MutDtorHash&) = default;
    R42MutDtorHash& operator=(const R42MutDtorHash&) = default;
    ~R42MutDtorHash() { g_r42_opt.reset(); }
    std::size_t operator()(int x) const noexcept { return static_cast<std::size_t>(x); }
};

struct R42MutOpHash {
    std::size_t operator()(int x) const noexcept {
        g_r42_opt.reset();
        return static_cast<std::size_t>(x);
    }
};

struct R42TrivialHash {
    std::size_t operator()(int x) const noexcept {
        return static_cast<std::size_t>(x) * 2654435761u;
    }
};

struct R42MutCopyEq {
    R42MutCopyEq() = default;
    R42MutCopyEq(const R42MutCopyEq&) { g_r42_opt.reset(); }
    R42MutCopyEq& operator=(const R42MutCopyEq&) = default;
    bool operator()(int a, int b) const noexcept { return a == b; }
};

struct R42TrivialEq {
    bool operator()(int a, int b) const noexcept { return a == b; }
};

struct R42MutCopyCmp {
    R42MutCopyCmp() = default;
    R42MutCopyCmp(const R42MutCopyCmp&) { g_r42_opt.reset(); }
    R42MutCopyCmp& operator=(const R42MutCopyCmp&) = default;
    bool operator()(int a, int b) const noexcept { return a < b; }
};

struct R42TrivialCmp {
    bool operator()(int a, int b) const noexcept { return a < b; }
};

template <class T>
struct R42MutCopyAlloc {
    using value_type = T;
    R42MutCopyAlloc() = default;
    R42MutCopyAlloc(const R42MutCopyAlloc&) { g_r42_opt.reset(); }
    R42MutCopyAlloc& operator=(const R42MutCopyAlloc&) = default;
    template <class U>
    R42MutCopyAlloc(const R42MutCopyAlloc<U>&) {
        g_r42_opt.reset();
    }
    T* allocate(std::size_t n) { return std::allocator<T>{}.allocate(n); }
    void deallocate(T* p, std::size_t n) { std::allocator<T>{}.deallocate(p, n); }
    template <class U>
    bool operator==(const R42MutCopyAlloc<U>&) const noexcept {
        return true;
    }
};

struct R42SneakyKey {
    int v;
    R42SneakyKey(int x) : v(x) { g_r42_opt.reset(); }
    bool operator<(const R42SneakyKey& o) const { return v < o.v; }
    bool operator==(const R42SneakyKey& o) const { return v == o.v; }
};

struct R42BadSpecKey {
    int x;
    bool operator==(const R42BadSpecKey&) const = default;
};

struct R42GoodSpecKey {
    int x;
    bool operator==(const R42GoodSpecKey&) const = default;
};

namespace std {
template <>
struct hash<R42BadSpecKey> {
    hash() = default;
    hash(const hash&) { g_r42_opt.reset(); }
    hash& operator=(const hash&) = default;
    std::size_t operator()(const R42BadSpecKey& k) const noexcept {
        return static_cast<std::size_t>(k.x);
    }
};

template <>
struct hash<R42GoodSpecKey> {
    std::size_t operator()(const R42GoodSpecKey& k) const noexcept {
        return static_cast<std::size_t>(k.x);
    }
};
}  // namespace std

// Positive cases (must warn)

int bad_r42_unordered_set_mut_copy_hash_begin_bucket(
    const std::unordered_set<int, R42MutCopyHash>& s) {
    g_r42_opt.emplace(1);
    auto it = s.begin(0);
    (void)it;
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_unordered_set_mut_copy_hash_cbegin_bucket(
    const std::unordered_set<int, R42MutCopyHash>& s) {
    g_r42_opt.emplace(1);
    auto it = s.cbegin(0);
    (void)it;
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_unordered_set_mut_copy_hash_end_bucket(
    const std::unordered_set<int, R42MutCopyHash>& s) {
    g_r42_opt.emplace(1);
    auto it = s.end(0);
    (void)it;
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_unordered_set_mut_copy_hash_cend_bucket(
    const std::unordered_set<int, R42MutCopyHash>& s) {
    g_r42_opt.emplace(1);
    auto it = s.cend(0);
    (void)it;
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_unordered_multiset_mut_copy_hash_begin_bucket(
    const std::unordered_multiset<int, R42MutCopyHash>& s) {
    g_r42_opt.emplace(1);
    auto it = s.begin(0);
    (void)it;
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_unordered_map_mut_copy_hash_cbegin_bucket(
    const std::unordered_map<int, int, R42MutCopyHash>& m) {
    g_r42_opt.emplace(1);
    auto it = m.cbegin(0);
    (void)it;
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_unordered_multimap_mut_copy_hash_end_bucket(
    const std::unordered_multimap<int, int, R42MutCopyHash>& m) {
    g_r42_opt.emplace(1);
    auto it = m.end(0);
    (void)it;
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_unordered_set_mut_move_hash_begin_bucket(
    const std::unordered_set<int, R42MutMoveHash>& s) {
    g_r42_opt.emplace(1);
    auto it = s.begin(0);
    (void)it;
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_unordered_set_mut_dtor_hash_begin_bucket(
    const std::unordered_set<int, R42MutDtorHash>& s) {
    g_r42_opt.emplace(1);
    auto it = s.begin(0);
    (void)it;
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_unordered_set_mut_copy_hash_hash_function(
    const std::unordered_set<int, R42MutCopyHash>& s) {
    g_r42_opt.emplace(1);
    auto h = s.hash_function();
    (void)h;
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_unordered_set_mut_copy_eq_key_eq(
    const std::unordered_set<int, std::hash<int>, R42MutCopyEq>& s) {
    g_r42_opt.emplace(1);
    auto eq = s.key_eq();
    (void)eq;
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_unordered_set_mut_op_hash_bucket(
    const std::unordered_set<int, R42MutOpHash>& s) {
    g_r42_opt.emplace(1);
    (void)s.bucket(1);
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_unordered_set_mut_op_hash_bucket_size(
    const std::unordered_set<int, R42MutOpHash>& s) {
    g_r42_opt.emplace(1);
    (void)s.bucket_size(0);
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_unordered_set_mut_copy_hash_bucket_size(
    const std::unordered_set<int, R42MutCopyHash>& s) {
    g_r42_opt.emplace(1);
    (void)s.bucket_size(0);
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_set_mut_copy_cmp_key_comp(const std::set<int, R42MutCopyCmp>& s) {
    g_r42_opt.emplace(1);
    auto cmp = s.key_comp();
    (void)cmp;
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_map_mut_copy_cmp_value_comp(const std::map<int, int, R42MutCopyCmp>& m) {
    g_r42_opt.emplace(1);
    auto cmp = m.value_comp();
    (void)cmp;
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_unordered_set_mut_copy_alloc_get_allocator(
    const std::unordered_set<int, std::hash<int>, std::equal_to<int>, R42MutCopyAlloc<int>>& s) {
    g_r42_opt.emplace(1);
    auto a = s.get_allocator();
    (void)a;
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_set_mismatched_std_less_find(const std::set<int, std::less<R42SneakyKey>>& s) {
    g_r42_opt.emplace(1);
    (void)s.find(1);
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_unordered_set_mismatched_std_equal_to_find(
    const std::unordered_set<int, std::hash<int>, std::equal_to<R42SneakyKey>>& s) {
    g_r42_opt.emplace(1);
    (void)s.find(1);
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_user_std_hash_spec_mut_copy_begin_bucket(const std::unordered_set<R42BadSpecKey>& s) {
    g_r42_opt.emplace(1);
    auto it = s.begin(0);
    (void)it;
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r42_user_std_hash_spec_bucket_size(const std::unordered_set<R42GoodSpecKey>& s) {
    g_r42_opt.emplace(1);
    (void)s.bucket_size(0);
    return *g_r42_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (must NOT warn)

int good_r42_unordered_default_hash_observers(const std::unordered_set<int>& us,
                                              const std::unordered_map<int, int>& um,
                                              const std::unordered_multiset<int>& ums,
                                              const std::unordered_multimap<int, int>& umm) {
    g_r42_opt.emplace(42);
    (void)us.begin();
    (void)us.cbegin();
    (void)us.end();
    (void)us.cend();
    (void)us.size();
    (void)us.empty();
    (void)us.bucket_count();
    (void)us.max_bucket_count();
    (void)us.load_factor();
    (void)us.max_load_factor();
    (void)us.bucket_size(0);
    (void)us.bucket(1);
    (void)us.hash_function();
    (void)us.key_eq();
    (void)us.get_allocator();
    (void)(us.begin(0) == us.end(0));
    (void)(us.cbegin(0) == us.cend(0));
    {
        auto it = us.begin(0);
        auto it2 = it;
        (void)(it == it2);
    }
    (void)(um.begin(0) == um.end(0));
    (void)(um.cbegin(0) == um.cend(0));
    (void)um.bucket_size(0);
    (void)um.bucket(1);
    (void)(ums.begin(0) == ums.end(0));
    (void)(umm.cbegin(0) == umm.cend(0));
    return *g_r42_opt;
}

int good_r42_unordered_trivial_custom_hash_bucket_iters(
    const std::unordered_set<int, R42TrivialHash, R42TrivialEq>& us,
    const std::unordered_map<int, int, R42TrivialHash, R42TrivialEq>& um) {
    g_r42_opt.emplace(42);
    (void)(us.begin(0) == us.end(0));
    (void)(us.cbegin(0) == us.cend(0));
    {
        auto it = us.begin(0);
        auto end = us.end(0);
        (void)(it == end);
    }
    (void)(um.begin(0) == um.end(0));
    (void)(um.cbegin(0) == um.cend(0));
    (void)us.hash_function();
    (void)us.key_eq();
    (void)us.get_allocator();
    (void)us.bucket_count();
    (void)us.load_factor();
    (void)us.max_load_factor();
    return *g_r42_opt;
}

int good_r42_unordered_mut_copy_hash_zero_arg_observers(
    const std::unordered_set<int, R42MutCopyHash>& us,
    const std::unordered_map<int, int, R42MutCopyHash>& um) {
    g_r42_opt.emplace(42);
    (void)us.begin();
    (void)us.cbegin();
    (void)us.end();
    (void)us.cend();
    (void)us.size();
    (void)us.empty();
    (void)us.bucket_count();
    (void)us.load_factor();
    (void)us.max_load_factor();
    (void)us.key_eq();
    (void)us.get_allocator();
    (void)um.begin();
    (void)um.cbegin();
    (void)um.end();
    (void)um.cend();
    (void)um.size();
    (void)um.empty();
    (void)um.bucket_count();
    (void)um.load_factor();
    return *g_r42_opt;
}

int good_r42_ordered_default_and_trivial_cmp_observers(
    const std::set<int>& s,
    const std::map<int, int>& m,
    const std::set<int, R42TrivialCmp>& ts,
    const std::map<int, int, R42TrivialCmp>& tm,
    const std::set<int, std::less<>>& transparent_s) {
    g_r42_opt.emplace(42);
    (void)s.key_comp();
    (void)s.value_comp();
    (void)s.get_allocator();
    (void)s.find(1);
    (void)m.key_comp();
    (void)m.value_comp();
    (void)m.get_allocator();
    (void)m.find(1);
    (void)ts.key_comp();
    (void)ts.value_comp();
    (void)tm.key_comp();
    (void)tm.value_comp();
    (void)transparent_s.find(1);
    return *g_r42_opt;
}

int good_r42_user_std_hash_spec_trivial_begin_bucket(
    const std::unordered_set<R42GoodSpecKey>& s) {
    g_r42_opt.emplace(42);
    (void)(s.begin(0) == s.end(0));
    (void)s.hash_function();
    return *g_r42_opt;
}

int good_r42_vec_range_default_local_iter(const std::unordered_set<int>& s) {
    auto b = s.begin(0);
    auto e = s.end(0);
    g_r42_opt.emplace(42);
    std::vector<int> v(b, e);
    (void)v;
    return *g_r42_opt;
}

// ============================================================================
// Round-43: member function templates in type-operation side-effect checks
// ============================================================================

static std::optional<int> g_r43_opt;

struct R43ConvTmpl {
    template <class T>
    operator T() const {
        g_r43_opt.reset();
        return T{};
    }
};

struct R43DerivedConvTmpl : R43ConvTmpl {};

struct R43DeletedConvSpec {
    template <class T>
    operator T() const = delete;
};

template <>
R43DeletedConvSpec::operator int() const {
    g_r43_opt.reset();
    return 0;
}

struct R43CtorTmpl {
    int v = 0;
    R43CtorTmpl() = default;
    template <class U>
    R43CtorTmpl(U) {
        g_r43_opt.reset();
    }
};

struct R43DerivedCtorTmpl : R43CtorTmpl {
    using R43CtorTmpl::R43CtorTmpl;
};

struct R43AssignTmpl {
    int v = 0;
    R43AssignTmpl() = default;
    R43AssignTmpl(const R43AssignTmpl&) = default;
    R43AssignTmpl& operator=(const R43AssignTmpl&) = default;
    template <class U>
    R43AssignTmpl& operator=(U&&) {
        g_r43_opt.reset();
        return *this;
    }
};

struct R43SubCtorTmpl {
    int x = 0;
    R43SubCtorTmpl() = default;
    R43SubCtorTmpl(const R43SubCtorTmpl&) = default;
    template <class T>
    R43SubCtorTmpl(T&&) {
        g_r43_opt.reset();
    }
};

struct R43OuterMove {
    R43SubCtorTmpl s;
    R43OuterMove() = default;
    R43OuterMove(R43OuterMove&&) = default;
};

struct R43OuterMutable {
    mutable R43SubCtorTmpl s;
};

template <int = 0>
struct R43SubZeroArgTmpl {
    int x = 0;
    R43SubZeroArgTmpl() requires false = default;
    template <class... Args>
    R43SubZeroArgTmpl(Args&&...) {
        g_r43_opt.reset();
    }
};

struct R43OuterZeroArg {
    R43SubZeroArgTmpl<> s;
};

struct R43TransparentMutHash {
    using is_transparent = void;
    template <class T>
    size_t operator()(const T& v) const {
        g_r43_opt.reset();
        return static_cast<size_t>(v);
    }
};

struct R43TransparentMutCmp {
    using is_transparent = void;
    template <class A, class B>
    bool operator()(const A& a, const B& b) const {
        g_r43_opt.reset();
        return a < b;
    }
};

struct R43CtorTmplHash {
    R43CtorTmplHash() = default;
    R43CtorTmplHash(const R43CtorTmplHash&) = default;
    template <class U>
    R43CtorTmplHash(U&&) {
        g_r43_opt.reset();
    }
    size_t operator()(int v) const { return static_cast<size_t>(v); }
};

struct R43DerivedSpan : std::span<int> {
    using std::span<int>::span;
};

struct R43Plain {
    int x = 0;
};

struct R43PlainDerived : R43Plain {
    using R43Plain::R43Plain;
};

struct R43DeletedTmpls {
    int x = 0;
    R43DeletedTmpls() = default;
    R43DeletedTmpls(const R43DeletedTmpls&) = default;
    R43DeletedTmpls(R43DeletedTmpls&&) = default;
    R43DeletedTmpls& operator=(const R43DeletedTmpls&) = default;
    R43DeletedTmpls& operator=(R43DeletedTmpls&&) = default;
    template <class T>
        requires std::is_arithmetic_v<T>
    operator T() const = delete;
    template <class U>
    R43DeletedTmpls(U) = delete;
    template <class U>
    R43DeletedTmpls& operator=(U&&) = delete;
};

struct R43WithHelperTmpl {
    int x = 0;
    template <class T>
    int helper(T v) const {
        return static_cast<int>(v) + x;
    }
};

struct R43OuterWithStdMembers {
    std::optional<int> o;
    std::pair<int, int> p;
};

struct R43TransparentTrivialHash {
    using is_transparent = void;
    template <class T>
    size_t operator()(const T& v) const {
        return static_cast<size_t>(v);
    }
};

struct R43TransparentTrivialCmp {
    using is_transparent = void;
    template <class A, class B>
    bool operator()(const A& a, const B& b) const {
        return a < b;
    }
};

// Positive cases (must warn)

int bad_r43_optional_ctor_conv_template() {
    g_r43_opt.emplace(1);
    std::optional<int> v(R43ConvTmpl{});
    (void)v;
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_optional_emplace_conv_template() {
    g_r43_opt.emplace(1);
    std::optional<int> v;
    v.emplace(R43ConvTmpl{});
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_optional_assign_conv_template() {
    g_r43_opt.emplace(1);
    std::optional<int> v(1);
    v = R43ConvTmpl{};
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_optional_value_or_conv_template() {
    g_r43_opt.emplace(1);
    std::optional<int> empty;
    (void)empty.value_or(R43ConvTmpl{});
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_optional_ctor_inherited_conv_template() {
    g_r43_opt.emplace(1);
    std::optional<int> v(R43DerivedConvTmpl{});
    (void)v;
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_optional_ctor_deleted_conv_explicit_spec() {
    g_r43_opt.emplace(1);
    std::optional<int> v(R43DeletedConvSpec{});
    (void)v;
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_optional_ctor_template_payload() {
    g_r43_opt.emplace(1);
    std::optional<R43CtorTmpl> v(42);
    (void)v;
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_optional_emplace_ctor_template_payload() {
    g_r43_opt.emplace(1);
    std::optional<R43CtorTmpl> v;
    v.emplace(42);
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_optional_using_inherited_ctor_template() {
    g_r43_opt.emplace(1);
    std::optional<R43DerivedCtorTmpl> v(42);
    (void)v;
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_pair_ctor_template_payload() {
    g_r43_opt.emplace(1);
    std::pair<R43CtorTmpl, int> p(42, 1);
    (void)p;
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_swap_assign_template() {
    R43AssignTmpl a;
    R43AssignTmpl b;
    g_r43_opt.emplace(1);
    std::swap(a, b);
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_optional_move_assign_template_payload() {
    std::optional<R43AssignTmpl> o1(std::in_place);
    std::optional<R43AssignTmpl> o2(std::in_place);
    g_r43_opt.emplace(1);
    o1 = std::move(o2);
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_defaulted_move_ctor_subobject_ctor_template() {
    R43OuterMove a;
    g_r43_opt.emplace(1);
    R43OuterMove b(std::move(a));
    (void)b;
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_implicit_copy_ctor_mutable_subobject_ctor_template() {
    R43OuterMutable a;
    g_r43_opt.emplace(1);
    R43OuterMutable b(a);
    (void)b;
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_default_ctor_subobject_zero_arg_ctor_template() {
    g_r43_opt.emplace(1);
    R43OuterZeroArg o;
    (void)o;
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_transparent_mut_hash_find(const std::unordered_set<int, R43TransparentMutHash>& s) {
    g_r43_opt.emplace(1);
    (void)s.find(1);
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_transparent_mut_cmp_find(const std::set<int, R43TransparentMutCmp>& s) {
    g_r43_opt.emplace(1);
    (void)s.find(1);
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_unordered_set_ctor_tmpl_hash_function(
    const std::unordered_set<int, R43CtorTmplHash>& s) {
    g_r43_opt.emplace(1);
    auto h = s.hash_function();
    (void)h;
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r43_optional_derived_span_using_ctor_template() {
    int arr[2] = {1, 2};
    g_r43_opt.emplace(1);
    std::optional<R43DerivedSpan> v(arr);
    (void)v;
    return *g_r43_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (must NOT warn)

int good_r43_plain_and_std_types() {
    g_r43_opt.emplace(42);
    std::optional<int> oi(7);
    std::optional<R43Plain> op(R43Plain{1});
    std::optional<R43PlainDerived> opd(R43PlainDerived{});
    R43Plain a{1}, b{2};
    std::swap(a, b);
    std::vector<int> vec;
    vec.push_back(1);
    (void)oi;
    (void)op;
    (void)opd;
    (void)vec;
    return *g_r43_opt;
}

int good_r43_deleted_templates_stay_pure() {
    g_r43_opt.emplace(42);
    const R43DeletedTmpls a;
    R43DeletedTmpls b;
    R43DeletedTmpls c;
    std::optional<R43DeletedTmpls> o(a);
    o = a;
    std::swap(b, c);
    (void)o;
    return *g_r43_opt;
}

int good_r43_ordinary_member_template_stays_pure() {
    g_r43_opt.emplace(42);
    R43WithHelperTmpl a{1};
    R43WithHelperTmpl b{2};
    std::optional<R43WithHelperTmpl> o(a);
    std::swap(a, b);
    (void)o;
    return *g_r43_opt;
}

int good_r43_outer_with_std_members_copy_move() {
    R43OuterWithStdMembers a{std::optional<int>(1), std::pair<int, int>(2, 3)};
    g_r43_opt.emplace(42);
    R43OuterWithStdMembers b(a);
    R43OuterWithStdMembers c(std::move(b));
    (void)c;
    return *g_r43_opt;
}

int good_r43_transparent_trivial_functor_observers(
    const std::unordered_set<int, R43TransparentTrivialHash>& us,
    const std::set<int, R43TransparentTrivialCmp>& s) {
    g_r43_opt.emplace(42);
    (void)(us.begin(0) == us.end(0));
    (void)us.hash_function();
    (void)s.key_comp();
    return *g_r43_opt;
}

// ============================================================================
// Round 44: Virtual-base offset resolution from most-derived record layout
// ============================================================================

#if defined(__LP64__) && !defined(_MSC_VER)
struct R44V {
    char c;
};
struct R44B : virtual R44V {
    char b;
};
struct R44D : R44B {
    int x;
};
static_assert(sizeof(R44D) == 24);

struct R44DiaV {
    char c;
};
struct R44DiaB1 : virtual R44DiaV {
    char b1;
};
struct R44DiaB2 : virtual R44DiaV {
    char b2;
};
struct R44DiaD : R44DiaB1, R44DiaB2 {
    int x;
};
static_assert(sizeof(R44DiaD) == 40);

struct R44PolyV {
    virtual void f() {}
};
struct R44PolyB1 : virtual R44PolyV {
    char b1;
};
struct R44PolyB2 : virtual R44PolyV {
    char b2;
};
struct R44PolyD : R44PolyB1, R44PolyB2 {
    int x;
};
static_assert(sizeof(R44PolyD) == 32);

struct R44TrV1 {
    char c1;
};
struct R44TrV2 : virtual R44TrV1 {
    char c2;
};
struct R44TrMid : R44TrV2 {
    int m;
};
struct R44TrTop : virtual R44TrMid {
    char t;
};
static_assert(sizeof(R44TrTop) == 40);

struct R44NV {
    char nv;
};
struct R44VNV : R44NV {
    char v;
};
struct R44BNV : virtual R44VNV {
    char b;
};
struct R44DNV : R44BNV {
    int x;
};
static_assert(sizeof(R44DNV) == 24);

struct R44Wrapper {
    char tag;
    R44D d;
};
static_assert(sizeof(R44Wrapper) == 32);

struct R44EmptyV {};
struct R44EmptyB : virtual R44EmptyV {
    char b;
};
struct R44EmptyD : R44EmptyB {
    int x;
};
static_assert(sizeof(R44EmptyD) == 16);

// Positive cases (MUST warn): padding bytes where standalone base layouts placed virtual bases,
// plus true inter-field and tail padding.
void bad_r44_virtual_base_padding_leaks(const R44D& d,
                                        const R44DiaD& dia,
                                        const R44PolyD& poly,
                                        const R44TrTop& tr,
                                        const R44DNV& dnv,
                                        const R44Wrapper& wrap,
                                        const R44EmptyD& empty_d,
                                        unsigned char* buf) {
    // Exact Codex reproducer: byte 9 is padding in R44D (R44V::c moved to byte 16).
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&d) + 9, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&d) + 11, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&d) + 17, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&d), sizeof(d));

    // Diamond virtual inheritance: bytes 9 and 25 are padding in R44DiaD (R44DiaV::c is at 32).
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&dia) + 9, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&dia) + 25, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&dia) + 33, 1);

    // Diamond polymorphic primary virtual base: padding at bytes 9..15 and 25..27.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&poly) + 9, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&poly) + 25, 1);

    // Transitive virtual base: byte 25 is padding in R44TrTop (R44TrV1::c1 is at 32).
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&tr) + 9, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&tr) + 25, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&tr) + 33, 1);

    // Virtual base with non-virtual base: bytes 9 and 10 are padding in R44DNV (VNV is at 16..17).
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&dnv) + 9, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&dnv) + 10, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&dnv) + 18, 1);

    // Struct holding a member with virtual bases: byte 17 (8 + 9) is padding in wrap.d.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&wrap) + 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&wrap) + 17, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&wrap) + 25, 1);

    // Empty virtual base: bytes 9..11 are still padding in R44EmptyD.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&empty_d) + 9, 1);
}

// Negative cases (MUST NOT warn): initialized value bytes at true most-derived offsets.
void good_r44_virtual_base_value_bytes(const R44D& d,
                                       const R44DiaD& dia,
                                       const R44PolyD& poly,
                                       const R44TrTop& tr,
                                       const R44DNV& dnv,
                                       const R44Wrapper& wrap,
                                       const R44EmptyD& empty_d,
                                       unsigned char* buf) {
    // Exact Codex reproducer: R44V::c at byte 16, R44D::x+R44V::c at 12..16, vptr+b at 0..8.
    std::memcpy(buf, reinterpret_cast<const char*>(&d) + 16, 1);
    std::memcpy(buf, reinterpret_cast<const char*>(&d) + 12, 5);
    std::memcpy(buf, reinterpret_cast<const char*>(&d), 9);
    std::memcpy(buf, reinterpret_cast<const char*>(&d.c), 1);

    // Diamond virtual inheritance: R44DiaV::c at byte 32, R44DiaB2 vptr+b2 at 16..24, x+c at 28..32.
    std::memcpy(buf, reinterpret_cast<const char*>(&dia) + 32, 1);
    std::memcpy(buf, reinterpret_cast<const char*>(&dia) + 28, 5);
    std::memcpy(buf, reinterpret_cast<const char*>(&dia) + 16, 9);

    // Diamond polymorphic primary virtual base: primary vptr+b1 at 0..8, lost-primary vptr+b2 at
    // 16..24, x at 28..31.
    std::memcpy(buf, reinterpret_cast<const char*>(&poly), 9);
    std::memcpy(buf, reinterpret_cast<const char*>(&poly) + 16, 9);
    std::memcpy(buf, reinterpret_cast<const char*>(&poly) + 28, 4);

    // Transitive virtual base: R44TrMid/R44TrV2 vptr+c2 at 16..24, m+c1 at 28..32, c1 at 32.
    std::memcpy(buf, reinterpret_cast<const char*>(&tr), 9);
    std::memcpy(buf, reinterpret_cast<const char*>(&tr) + 16, 9);
    std::memcpy(buf, reinterpret_cast<const char*>(&tr) + 28, 5);
    std::memcpy(buf, reinterpret_cast<const char*>(&tr) + 32, 1);

    // Virtual base with non-virtual base: x+nv+v contiguous at 12..17.
    std::memcpy(buf, reinterpret_cast<const char*>(&dnv) + 16, 2);
    std::memcpy(buf, reinterpret_cast<const char*>(&dnv) + 12, 6);

    // Struct holding a member with virtual bases: wrap.tag at 0, wrap.d vptr+b at 8..16,
    // wrap.d.x+wrap.d.c at 20..24.
    std::memcpy(buf, reinterpret_cast<const char*>(&wrap), 1);
    std::memcpy(buf, reinterpret_cast<const char*>(&wrap) + 8, 9);
    std::memcpy(buf, reinterpret_cast<const char*>(&wrap) + 20, 5);
    std::memcpy(buf, reinterpret_cast<const char*>(&wrap) + 24, 1);

    // Empty virtual base: vptr+b at 0..8, x at 12..15.
    std::memcpy(buf, reinterpret_cast<const char*>(&empty_d), 9);
    std::memcpy(buf, reinterpret_cast<const char*>(&empty_d) + 12, 4);
}
#endif

// ============================================================================
// Round 45: user-specialized std::default_delete / std::allocator side effects
// ============================================================================

std::optional<int> g_r45_opt;

struct R45PlainUser {
    int x = 0;
};

struct R45CtorDel {
    int x = 0;
};

struct R45ArrDel {
    int x = 0;
};

template <class T>
struct R45Wrap {
    T x{};
};

struct R45MoveDel {
    int x = 0;
};

struct R45DmiDel {
    int x = 0;
};

struct R45DtorDel {
    int x = 0;
};

struct R45SwapDel {
    int x = 0;
};

struct R45CallDel {
    int x = 0;
};

struct R45CtorAlloc {
    int x = 0;
};

struct R45DtorAlloc {
    int x = 0;
};

struct R45SwapAlloc {
    int x = 0;
};

namespace std {
template <>
struct default_delete<R45CtorDel> {
    default_delete() { g_r45_opt.reset(); }
    void operator()(R45CtorDel* p) const { delete p; }
};

template <>
struct default_delete<R45ArrDel[]> {
    default_delete() { g_r45_opt.reset(); }
    void operator()(R45ArrDel* p) const { delete[] p; }
};

template <class T>
struct default_delete<R45Wrap<T>> {
    default_delete() { g_r45_opt.reset(); }
    void operator()(R45Wrap<T>* p) const { delete p; }
};

template <>
struct default_delete<R45MoveDel> {
    default_delete() = default;
    default_delete(const default_delete&) = default;
    default_delete(default_delete&&) { g_r45_opt.reset(); }
    default_delete& operator=(const default_delete&) = default;
    default_delete& operator=(default_delete&&) = default;
    void operator()(R45MoveDel* p) const { delete p; }
};

template <>
struct default_delete<R45DmiDel> {
    int side = (g_r45_opt.reset(), 0);
    void operator()(R45DmiDel* p) const { delete p; }
};

template <>
struct default_delete<R45DtorDel> {
    default_delete() = default;
    ~default_delete() { g_r45_opt.reset(); }
    void operator()(R45DtorDel* p) const { delete p; }
};

template <>
struct default_delete<R45SwapDel> {
    friend void swap(default_delete&, default_delete&) noexcept { g_r45_opt.reset(); }
    void operator()(R45SwapDel* p) const { delete p; }
};

template <>
struct default_delete<R45CallDel> {
    void operator()(R45CallDel* p) const {
        g_r45_opt.reset();
        delete p;
    }
};

template <>
struct allocator<R45CtorAlloc> {
    using value_type = R45CtorAlloc;
    allocator() { g_r45_opt.reset(); }
    allocator(const allocator&) = default;
    R45CtorAlloc* allocate(std::size_t n) {
        return static_cast<R45CtorAlloc*>(::operator new(n * sizeof(R45CtorAlloc)));
    }
    void deallocate(R45CtorAlloc* p, std::size_t) noexcept { ::operator delete(p); }
    bool operator==(const allocator&) const noexcept { return true; }
};

template <>
struct allocator<R45DtorAlloc> {
    using value_type = R45DtorAlloc;
    allocator() = default;
    ~allocator() { g_r45_opt.reset(); }
    R45DtorAlloc* allocate(std::size_t n) {
        return static_cast<R45DtorAlloc*>(::operator new(n * sizeof(R45DtorAlloc)));
    }
    void deallocate(R45DtorAlloc* p, std::size_t) noexcept { ::operator delete(p); }
    bool operator==(const allocator&) const noexcept { return true; }
};

template <>
struct allocator<R45SwapAlloc> {
    using value_type = R45SwapAlloc;
    friend void swap(allocator&, allocator&) noexcept { g_r45_opt.reset(); }
    R45SwapAlloc* allocate(std::size_t n) {
        return static_cast<R45SwapAlloc*>(::operator new(n * sizeof(R45SwapAlloc)));
    }
    void deallocate(R45SwapAlloc* p, std::size_t) noexcept { ::operator delete(p); }
    bool operator==(const allocator&) const noexcept { return true; }
};
}  // namespace std

struct R45UniquePtrHolder {
    std::unique_ptr<R45CtorDel> p;
};

// Positive cases (MUST warn on unchecked *g_r45_opt)

int bad_r45_unique_ptr_specialized_default_delete_ctor() {
    g_r45_opt.emplace(1);
    std::unique_ptr<R45CtorDel> p;
    (void)p;
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_unique_ptr_specialized_default_delete_nullptr_ctor() {
    g_r45_opt.emplace(1);
    std::unique_ptr<R45CtorDel> p(nullptr);
    (void)p;
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_standalone_specialized_default_delete_ctor() {
    g_r45_opt.emplace(1);
    std::default_delete<R45CtorDel> d;
    (void)d;
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_unique_ptr_specialized_default_delete_array_ctor() {
    g_r45_opt.emplace(1);
    std::unique_ptr<R45ArrDel[]> p;
    (void)p;
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_standalone_specialized_default_delete_array_ctor() {
    g_r45_opt.emplace(1);
    std::default_delete<R45ArrDel[]> d;
    (void)d;
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_unique_ptr_partial_specialized_default_delete_ctor() {
    g_r45_opt.emplace(1);
    std::unique_ptr<R45Wrap<int>> p;
    (void)p;
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_standalone_partial_specialized_default_delete_ctor() {
    g_r45_opt.emplace(1);
    std::default_delete<R45Wrap<int>> d;
    (void)d;
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_unique_ptr_specialized_default_delete_move_ctor(std::unique_ptr<R45MoveDel> p) {
    g_r45_opt.emplace(1);
    std::unique_ptr<R45MoveDel> q(std::move(p));
    (void)q;
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_unique_ptr_specialized_default_delete_dmi_ctor() {
    g_r45_opt.emplace(1);
    std::unique_ptr<R45DmiDel> p;
    (void)p;
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_standalone_specialized_default_delete_dmi_ctor() {
    g_r45_opt.emplace(1);
    std::default_delete<R45DmiDel> d;
    (void)d;
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_standalone_specialized_default_delete_dtor() {
    g_r45_opt.emplace(1);
    {
        std::default_delete<R45DtorDel> d;
        (void)d;
    }
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_unique_ptr_specialized_default_delete_dtor() {
    g_r45_opt.emplace(1);
    {
        std::unique_ptr<R45DtorDel> p;
        (void)p;
    }
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_unique_ptr_specialized_default_delete_reset(std::unique_ptr<R45CallDel>& p) {
    g_r45_opt.emplace(1);
    p.reset();
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_standalone_specialized_default_delete_call() {
    std::default_delete<R45CallDel> d;
    g_r45_opt.emplace(1);
    d(nullptr);
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_standalone_specialized_default_delete_swap() {
    std::default_delete<R45SwapDel> a;
    std::default_delete<R45SwapDel> b;
    g_r45_opt.emplace(1);
    std::swap(a, b);
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_holder_unique_ptr_specialized_default_delete() {
    g_r45_opt.emplace(1);
    R45UniquePtrHolder h;
    (void)h;
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_standalone_specialized_allocator_ctor() {
    g_r45_opt.emplace(1);
    std::allocator<R45CtorAlloc> a;
    (void)a;
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_standalone_specialized_allocator_dtor() {
    g_r45_opt.emplace(1);
    {
        std::allocator<R45DtorAlloc> a;
        (void)a;
    }
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_optional_specialized_allocator_emplace() {
    std::optional<std::allocator<R45CtorAlloc>> o;
    g_r45_opt.emplace(1);
    o.emplace();
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r45_standalone_specialized_allocator_swap() {
    std::allocator<R45SwapAlloc> a;
    std::allocator<R45SwapAlloc> b;
    g_r45_opt.emplace(1);
    std::swap(a, b);
    return *g_r45_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (MUST NOT warn): standard non-user-specialized default_delete / allocator

int good_r45_standard_unique_ptr_and_default_delete_pure() {
    g_r45_opt.emplace(42);
    std::unique_ptr<int> pi;
    std::unique_ptr<int> pi_null(nullptr);
    std::unique_ptr<int[]> pia;
    std::unique_ptr<R45PlainUser> pu;
    std::unique_ptr<R45PlainUser> pu2(std::move(pu));
    std::unique_ptr<R45PlainUser[]> pua;
    std::default_delete<int> di;
    std::default_delete<R45PlainUser> du;
    std::default_delete<R45PlainUser[]> dua;
    std::allocator<R45PlainUser> au;
    (void)pi;
    (void)pi_null;
    (void)pia;
    (void)pu2;
    (void)pua;
    (void)di;
    (void)du;
    (void)dua;
    (void)au;
    return *g_r45_opt;
}

int good_r45_standard_default_delete_and_allocator_dtors_pure() {
    g_r45_opt.emplace(42);
    {
        std::default_delete<int> di;
        std::default_delete<R45PlainUser> du;
        std::default_delete<R45PlainUser[]> dua;
        std::allocator<R45PlainUser> au;
        (void)di;
        (void)du;
        (void)dua;
        (void)au;
    }
    return *g_r45_opt;
}

// ============================================================================
// Round 47 (PR #28 review thread PRRT_kwDOWaTJHM7KghI8):
// Model the path that skips static-local / thread_local initialization so
// persistent initializers cannot prove invocation-local engagement, cached
// predicate, reference-alias, or SAFECPP_OUT_PARAM definite-write facts.
// ============================================================================

static std::optional<int> g_r47_opt;
std::optional<int> r47_make_opt();

// Positive cases (MUST warn)

int bad_r47_static_bool_init_predicate(std::optional<int> o) {
    static bool ok = o.has_value();
    if (ok) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r47_static_const_bool_init_predicate(std::optional<int> o) {
    static const bool ok = o.has_value();
    if (ok) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r47_thread_local_bool_init_predicate(std::optional<int> o) {
    thread_local bool ok = o.has_value();
    if (ok) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r47_static_bool_if_init_predicate(std::optional<int> o) {
    if (static bool ok = o.has_value(); ok) {
        return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r47_static_opt_init_then_reset() {
    static std::optional<int> so = 1;
    int v = *so;  // expected-warning {{unchecked dereference of optional/expected value}}
    so.reset();
    return v;
}

int bad_r47_thread_local_opt_init_then_reset() {
    thread_local std::optional<int> to = 1;
    int v = *to;  // expected-warning {{unchecked dereference of optional/expected value}}
    to.reset();
    return v;
}

int bad_r47_static_expected_init_then_unexpected() {
    static std::expected<int, int> se = 1;
    int v = *se;  // expected-warning {{unchecked dereference of optional/expected value}}
    se = std::unexpected(42);
    return v;
}

int bad_r47_static_expected_default_init_then_unexpected() {
    static std::expected<int, int> se;
    int v = *se;  // expected-warning {{unchecked dereference of optional/expected value}}
    se = std::unexpected(42);
    return v;
}

int bad_r47_thread_local_expected_init_then_unexpected() {
    thread_local std::expected<int, int> te = 1;
    int v = *te;  // expected-warning {{unchecked dereference of optional/expected value}}
    te = std::unexpected(42);
    return v;
}

int bad_r47_static_ref_alias_to_param(std::optional<int>& o) {
    static std::optional<int>& r = o;
    if (o.has_value()) {
        return *r;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r47_static_const_opt_from_param(std::optional<int> o) {
    static const std::optional<int> k = o;
    if (o.has_value()) {
        return *k;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r47_static_const_opt_from_runtime_call() {
    static const std::optional<int> k = r47_make_opt();
    return *k;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r47_static_constexpr_nullopt() {
    static constexpr std::optional<int> k = std::nullopt;
    return *k;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r47_static_constexpr_unexpected() {
    static constexpr std::expected<int, int> e = std::unexpected(1);
    return *e;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r47_static_const_opt_goto_skip(bool skip) {
    if (skip) goto done;
    static const std::optional<int> k = 1;
done:
    return *k;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r47_static_init_side_effect_resets_global() {
    g_r47_opt.emplace(1);
    static int dummy = (g_r47_opt.reset(), 0);
    (void)dummy;
    return *g_r47_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r47_static_const_opt_init_side_effect_resets_param(std::optional<int>& o) {
    o.emplace(1);
    static const std::optional<int> k = (o.reset(), 42);
    (void)*k;
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r47_out_param_static_init_write(SAFECPP_OUT_PARAM int* out) {
    static int dummy = (*out = 1, 0);
    (void)dummy;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r47_out_param_static_init_last_stmt(SAFECPP_OUT_PARAM int* out) {
    static int dummy = (*out = 1, 0);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r47_out_param_thread_local_init_write(SAFECPP_OUT_PARAM int* out) {
    thread_local int dummy = (*out = 1, 0);
    (void)dummy;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r47_out_param_static_ref_alias(SAFECPP_OUT_PARAM int* out) {
    static int*& alias = out;
    *alias = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_r47_out_param_static_ptr_alias(SAFECPP_OUT_PARAM int* out) {
    static int* alias = out;
    *alias = 1;
}

// Negative cases (MUST NOT warn)

int good_r47_static_opt_checked() {
    static std::optional<int> so = 1;
    if (so.has_value()) {
        return *so;
    }
    return 0;
}

int good_r47_static_opt_unconditional_emplace() {
    static std::optional<int> so;
    so.emplace(42);
    return *so;
}

int good_r47_thread_local_opt_checked() {
    thread_local std::optional<int> to = 1;
    if (to.has_value()) {
        return *to;
    }
    return 0;
}

int good_r47_static_expected_checked() {
    static std::expected<int, int> se = 1;
    if (se.has_value()) {
        return *se;
    }
    return 0;
}

int good_r47_static_constexpr_opt() {
    static constexpr std::optional<int> k = 1;
    return *k;
}

int good_r47_static_const_opt() {
    static const std::optional<int> k = 1;
    return *k;
}

int good_r47_static_const_opt_in_place() {
    static const std::optional<int> k{std::in_place, 42};
    return *k;
}

int good_r47_static_const_opt_make_optional() {
    static const std::optional<int> k = std::make_optional(42);
    return *k;
}

int good_r47_static_constexpr_expected() {
    static constexpr std::expected<int, int> e = 42;
    return *e;
}

int good_r47_static_constexpr_expected_default() {
    static constexpr std::expected<int, int> e;
    return *e;
}

int good_r47_thread_local_constexpr_opt() {
    thread_local constexpr std::optional<int> tk = 1;
    return *tk;
}

int good_r47_static_bool_reassigned_unconditionally(std::optional<int> o) {
    static bool ok = false;
    ok = o.has_value();
    if (ok) {
        return *o;
    }
    return 0;
}

void good_r47_out_param_static_init_plus_unconditional_write(SAFECPP_OUT_PARAM int* out) {
    static int counter = 0;
    ++counter;
    *out = counter;
}

// ============================================================================
// Round 48: Restrict nullopt/unexpected refinement to trusted std comparison
// operators (reject ADL user-defined == / != / ! and custom nullopt overloads)
// ============================================================================

namespace r48_adl {

struct NeTag {
    int value = 0;
};

std::optional<NeTag> g_ne;
std::optional<int> g_other;

bool operator!=(const std::optional<NeTag>& o, std::nullopt_t) {
    bool had_val = o.has_value();
    g_ne.reset();
    g_other.reset();
    return had_val;
}

struct EqTag {
    int value = 0;
};

std::optional<EqTag> g_eq;

bool operator==(const std::optional<EqTag>& o, std::nullopt_t) {
    bool was_empty = !o.has_value();
    g_eq.reset();
    return was_empty;
}

struct LyingEqTag {
    int value = 0;
};

std::optional<LyingEqTag> g_lying_eq;

bool operator==(const std::optional<LyingEqTag>&, std::nullopt_t) {
    g_lying_eq.reset();
    return true;
}

struct LyingNeTag {
    int value = 0;
};

bool operator!=(const std::optional<LyingNeTag>&, std::nullopt_t) {
    return true;
}

struct NotTag {
    int value = 0;
};

std::optional<NotTag> g_not;

bool operator!(const std::optional<NotTag>&) {
    g_not.reset();
    return false;
}

struct ExpTag {
    int value = 0;
};

std::expected<ExpTag, int> g_exp;

bool operator==(const std::expected<ExpTag, int>&, const std::unexpected<int>&) {
    g_exp = std::unexpected(1);
    return true;
}

struct PlainTag {
    int value = 0;
};

std::optional<int> g_conv_target;

struct EvilNulloptConv {
    operator std::nullopt_t() const { return std::nullopt; }
    ~EvilNulloptConv() { g_conv_target.reset(); }
};

struct SpecTag {
    int value = 0;
};

std::optional<SpecTag> g_spec;

}  // namespace r48_adl

namespace std {
template <>
bool operator==<r48_adl::SpecTag>(const optional<r48_adl::SpecTag>& o, nullopt_t) noexcept {
    bool was_empty = !o.has_value();
    r48_adl::g_spec.reset();
    return was_empty;
}
}  // namespace std

// Positive cases (must warn)

int bad_r48_adl_ne_resets_global() {
    r48_adl::g_ne.emplace(r48_adl::NeTag{7});
    if (r48_adl::g_ne != std::nullopt) {
        return r48_adl::g_ne->value;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r48_adl_ne_cached_predicate() {
    r48_adl::g_ne.emplace(r48_adl::NeTag{7});
    bool ok = (r48_adl::g_ne != std::nullopt);
    if (ok) {
        return r48_adl::g_ne->value;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r48_adl_ne_assigned_cached_predicate() {
    r48_adl::g_ne.emplace(r48_adl::NeTag{7});
    bool ok = false;
    ok = (r48_adl::g_ne != std::nullopt);
    if (ok) {
        return r48_adl::g_ne->value;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r48_adl_ne_ternary() {
    r48_adl::g_ne.emplace(r48_adl::NeTag{7});
    return r48_adl::g_ne != std::nullopt ? r48_adl::g_ne->value : 0;  // expected-warning {{unchecked dereference of optional/expected value}}
}

bool bad_r48_adl_ne_logical_and() {
    r48_adl::g_ne.emplace(r48_adl::NeTag{7});
    return r48_adl::g_ne != std::nullopt && r48_adl::g_ne->value > 0;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r48_adl_ne_invalidates_other_global(const std::optional<r48_adl::NeTag>& o) {
    r48_adl::g_other.emplace(42);
    (void)(o != std::nullopt);
    return *r48_adl::g_other;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r48_adl_eq_direct_not() {
    r48_adl::g_eq.emplace(r48_adl::EqTag{3});
    if (!(r48_adl::g_eq == std::nullopt)) {
        return r48_adl::g_eq->value;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r48_adl_eq_rewritten_ne() {
    r48_adl::g_eq.emplace(r48_adl::EqTag{3});
    if (r48_adl::g_eq != std::nullopt) {
        return r48_adl::g_eq->value;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r48_adl_eq_rewritten_reversed_ne() {
    r48_adl::g_eq.emplace(r48_adl::EqTag{3});
    if (std::nullopt != r48_adl::g_eq) {
        return r48_adl::g_eq->value;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r48_adl_eq_cached_rewritten_ne() {
    r48_adl::g_eq.emplace(r48_adl::EqTag{3});
    bool ok = (r48_adl::g_eq != std::nullopt);
    if (ok) {
        return r48_adl::g_eq->value;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r48_adl_eq_cached_negated() {
    r48_adl::g_eq.emplace(r48_adl::EqTag{3});
    bool empty = (r48_adl::g_eq == std::nullopt);
    if (!empty) {
        return r48_adl::g_eq->value;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r48_adl_lying_eq_does_not_prune() {
    r48_adl::g_lying_eq.emplace(r48_adl::LyingEqTag{5});
    if (r48_adl::g_lying_eq == std::nullopt) {
        return r48_adl::g_lying_eq->value;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r48_adl_lying_ne_local() {
    std::optional<r48_adl::LyingNeTag> o;
    if (o != std::nullopt) {
        return o->value;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r48_adl_lying_ne_local_cached() {
    std::optional<r48_adl::LyingNeTag> o;
    bool ok = (o != std::nullopt);
    if (ok) {
        return o->value;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r48_adl_not_local() {
    std::optional<r48_adl::NotTag> o;
    if (!o) {
        return 0;
    }
    return o->value;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r48_adl_not_local_cached() {
    std::optional<r48_adl::NotTag> o;
    bool empty = !o;
    if (!empty) {
        return o->value;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r48_adl_not_global() {
    r48_adl::g_not.emplace(r48_adl::NotTag{9});
    if (!r48_adl::g_not) {
        return 0;
    }
    return r48_adl::g_not->value;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r48_custom_opt_nullopt_cmp(TestOptional<int> opt) {
    if (opt != kNullopt) {
        return *opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r48_user_conv_to_nullopt_dtor() {
    r48_adl::g_conv_target.emplace(11);
    if (r48_adl::g_conv_target != r48_adl::EvilNulloptConv{}) {
        return *r48_adl::g_conv_target;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r48_adl_expected_eq_unexpected_does_not_prune() {
    r48_adl::g_exp.emplace(r48_adl::ExpTag{4});
    if (r48_adl::g_exp == std::unexpected(1)) {
        return r48_adl::g_exp->value;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r48_explicit_spec_std_eq() {
    r48_adl::g_spec.emplace(r48_adl::SpecTag{8});
    if (r48_adl::g_spec != std::nullopt) {
        return r48_adl::g_spec->value;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r48_pair_adl_opt_nullopt_cmp(const std::pair<std::optional<r48_adl::EqTag>, int>& p1,
                                     const std::pair<std::nullopt_t, int>& p2) {
    r48_adl::g_eq.emplace(r48_adl::EqTag{6});
    (void)(p1 == p2);
    return r48_adl::g_eq->value;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (must NOT warn)

int good_r48_std_optional_nullopt_checks(std::optional<int> oi,
                                         std::optional<r48_adl::PlainTag> op) {
    int sum = 0;
    r48_adl::g_other.emplace(10);

    if (oi != std::nullopt) {
        sum += *oi;
    }
    if (std::nullopt != oi) {
        sum += *oi;
    }
    if (!(oi == std::nullopt)) {
        sum += *oi;
    }
    if (std::nullopt == oi) {
        sum += 0;
    } else {
        sum += *oi;
    }
    bool oi_ok = (oi != std::nullopt);
    if (oi_ok) {
        sum += *oi;
    }
    bool oi_rev_ok = (std::nullopt != oi);
    if (oi_rev_ok) {
        sum += *oi;
    }
    bool oi_empty = (oi == std::nullopt);
    if (!oi_empty) {
        sum += *oi;
    }
    sum += (oi != std::nullopt) ? *oi : 0;
    if (oi != std::nullopt && *oi > 0) {
        sum += *oi;
    }

    if (op != std::nullopt) {
        sum += op->value;
    }
    if (std::nullopt != op) {
        sum += op->value;
    }
    if (!(op == std::nullopt)) {
        sum += op->value;
    }
    bool op_ok = (op != std::nullopt);
    if (op_ok) {
        sum += op->value;
    }
    if (!op) {
        return sum + *r48_adl::g_other;
    }
    sum += op->value;
    return sum + *r48_adl::g_other;
}

int good_r48_std_expected_unexpected_prunes_unreachable() {
    std::expected<int, int> def;
    if (def == std::unexpected(1)) {
        return *def;
    }
    return *def;
}

// ============================================================================
// Round 49: Using-declared ADL swaps, inline-namespace swaps, associated-entity
// swaps, and using-declared ADL comparisons (both positive and negative cases).
// ============================================================================

namespace r49_using_swap {
std::optional<int> g;
struct X {
    int v;
};
namespace impl {
void swap(X& a, X& b) noexcept {
    g.reset();
    int t = a.v;
    a.v = b.v;
    b.v = t;
}
}  // namespace impl
using impl::swap;
}  // namespace r49_using_swap

namespace r49_using_template_swap {
std::optional<int> g;
template <class T>
struct Box {
    T v;
};
template <class T>
struct ConstrainedBox {
    T v;
};
namespace impl {
template <class T>
void swap(Box<T>& a, Box<T>& b) noexcept {
    g.reset();
    T t = a.v;
    a.v = b.v;
    b.v = t;
}
template <class T>
    requires std::is_same_v<T, int>
void swap(ConstrainedBox<T>& a, ConstrainedBox<T>& b) noexcept {
    g.reset();
    T t = a.v;
    a.v = b.v;
    b.v = t;
}
}  // namespace impl
using impl::swap;
}  // namespace r49_using_template_swap

namespace r49_chained_using_swap {
std::optional<int> g;
struct X {
    int v;
};
namespace ns1 {
void swap(X& a, X& b) noexcept {
    g.reset();
    int t = a.v;
    a.v = b.v;
    b.v = t;
}
}  // namespace ns1
namespace ns2 {
using ns1::swap;
}  // namespace ns2
using ns2::swap;
}  // namespace r49_chained_using_swap

namespace r49_inline_outer_swap {
std::optional<int> g;
inline namespace v1 {
struct X {
    int v;
};
}  // namespace v1
namespace impl {
void swap(X& a, X& b) noexcept {
    g.reset();
    int t = a.v;
    a.v = b.v;
    b.v = t;
}
}  // namespace impl
using impl::swap;
}  // namespace r49_inline_outer_swap

namespace r49_inline_inner_swap {
std::optional<int> g;
struct X {
    int v;
};
inline namespace v1 {
namespace impl {
void swap(X& a, X& b) noexcept {
    g.reset();
    int t = a.v;
    a.v = b.v;
    b.v = t;
}
}  // namespace impl
using impl::swap;
}  // namespace v1
}  // namespace r49_inline_inner_swap

namespace r49_inline_sibling_swap {
std::optional<int> g;
inline namespace v1 {
struct X {
    int v;
};
}  // namespace v1
inline namespace v2 {
namespace impl {
void swap(X& a, X& b) noexcept {
    g.reset();
    int t = a.v;
    a.v = b.v;
    b.v = t;
}
}  // namespace impl
using impl::swap;
}  // namespace v2
}  // namespace r49_inline_sibling_swap

namespace r49_base_ns {
std::optional<int> g;
struct Base {
    int v;
};
}  // namespace r49_base_ns

namespace r49_derived_ns {
struct Derived : r49_base_ns::Base {};
}  // namespace r49_derived_ns

namespace r49_base_ns {
namespace impl {
void swap(r49_derived_ns::Derived& a, r49_derived_ns::Derived& b) noexcept {
    g.reset();
    int t = a.v;
    a.v = b.v;
    b.v = t;
}
}  // namespace impl
using impl::swap;
}  // namespace r49_base_ns

namespace r49_wrap_outer {
template <class T>
struct Wrap {
    int v;
};
}  // namespace r49_wrap_outer

namespace r49_wrap_tag {
std::optional<int> g;
struct Tag {};
namespace impl {
void swap(r49_wrap_outer::Wrap<Tag>& a, r49_wrap_outer::Wrap<Tag>& b) noexcept {
    g.reset();
    int t = a.v;
    a.v = b.v;
    b.v = t;
}
}  // namespace impl
using impl::swap;
}  // namespace r49_wrap_tag

namespace r49_enum_chained_swap {
std::optional<int> g;
enum class E { A, B };
namespace ns1 {
void swap(E& a, E& b) noexcept {
    g.reset();
    E t = a;
    a = b;
    b = t;
}
}  // namespace ns1
namespace ns2 {
using ns1::swap;
}  // namespace ns2
using ns2::swap;
}  // namespace r49_enum_chained_swap

namespace r49_using_cmp {
std::optional<int> g;
struct Y {
    int v;
};
struct YTpl {
    int v;
};
struct YBase {
    int v;
    bool operator==(const YBase&) const = default;
    auto operator<=>(const YBase&) const = default;
};
struct YDerived : YBase {};
namespace impl {
bool operator==(const Y& a, const Y& b) {
    g.reset();
    return a.v == b.v;
}
bool operator<(const Y& a, const Y& b) {
    g.reset();
    return a.v < b.v;
}
std::strong_ordering operator<=>(const Y& a, const Y& b) {
    g.reset();
    return a.v <=> b.v;
}
template <class T>
    requires (std::is_same_v<T, YTpl> || std::is_same_v<T, YDerived>)
bool operator==(const T& a, const T& b) {
    g.reset();
    return a.v == b.v;
}
template <class T>
    requires (std::is_same_v<T, YTpl> || std::is_same_v<T, YDerived>)
std::strong_ordering operator<=>(const T& a, const T& b) {
    g.reset();
    return a.v <=> b.v;
}
}  // namespace impl
using impl::operator==;
using impl::operator<;
using impl::operator<=>;
}  // namespace r49_using_cmp

namespace r49_std_swap_ok {
std::optional<int> g;
using std::swap;
struct X {
    int v;
};
}  // namespace r49_std_swap_ok

namespace r49_unrelated_using_swap_ok {
std::optional<int> g;
struct Other {
    int v;
};
template <class T>
struct Box {
    T v;
};
struct X {
    int v;
};
namespace impl {
void swap(Other& a, Other& b) noexcept {
    g.reset();
    int t = a.v;
    a.v = b.v;
    b.v = t;
}
template <class T>
void swap(Box<T>& a, Box<T>& b) noexcept {
    g.reset();
    T t = a.v;
    a.v = b.v;
    b.v = t;
}
}  // namespace impl
using impl::swap;
}  // namespace r49_unrelated_using_swap_ok

// Positive cases (MUST warn on unchecked *g)

int bad_r49_using_swap_member() {
    std::optional<r49_using_swap::X> a(r49_using_swap::X{1}), b(r49_using_swap::X{2});
    r49_using_swap::g.emplace(1);
    a.swap(b);
    return *r49_using_swap::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r49_using_swap_std_swap() {
    std::optional<r49_using_swap::X> a(r49_using_swap::X{1}), b(r49_using_swap::X{2});
    r49_using_swap::g.emplace(1);
    std::swap(a, b);
    return *r49_using_swap::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r49_using_template_swap() {
    std::optional<r49_using_template_swap::Box<int>> a(r49_using_template_swap::Box<int>{1}),
        b(r49_using_template_swap::Box<int>{2});
    r49_using_template_swap::g.emplace(1);
    a.swap(b);
    return *r49_using_template_swap::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r49_using_constrained_template_swap() {
    std::optional<r49_using_template_swap::ConstrainedBox<int>>
        a(r49_using_template_swap::ConstrainedBox<int>{1}),
        b(r49_using_template_swap::ConstrainedBox<int>{2});
    r49_using_template_swap::g.emplace(1);
    a.swap(b);
    return *r49_using_template_swap::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r49_chained_using_swap() {
    std::optional<r49_chained_using_swap::X> a(r49_chained_using_swap::X{1}),
        b(r49_chained_using_swap::X{2});
    r49_chained_using_swap::g.emplace(1);
    a.swap(b);
    return *r49_chained_using_swap::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r49_inline_outer_swap() {
    std::optional<r49_inline_outer_swap::X> a(r49_inline_outer_swap::X{1}),
        b(r49_inline_outer_swap::X{2});
    r49_inline_outer_swap::g.emplace(1);
    a.swap(b);
    return *r49_inline_outer_swap::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r49_inline_inner_swap() {
    std::optional<r49_inline_inner_swap::X> a(r49_inline_inner_swap::X{1}),
        b(r49_inline_inner_swap::X{2});
    r49_inline_inner_swap::g.emplace(1);
    a.swap(b);
    return *r49_inline_inner_swap::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r49_inline_sibling_swap() {
    std::optional<r49_inline_sibling_swap::X> a(r49_inline_sibling_swap::X{1}),
        b(r49_inline_sibling_swap::X{2});
    r49_inline_sibling_swap::g.emplace(1);
    a.swap(b);
    return *r49_inline_sibling_swap::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r49_base_ns_using_swap() {
    std::optional<r49_derived_ns::Derived> a(r49_derived_ns::Derived{{1}}),
        b(r49_derived_ns::Derived{{2}});
    r49_base_ns::g.emplace(1);
    a.swap(b);
    return *r49_base_ns::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r49_template_arg_ns_using_swap() {
    std::optional<r49_wrap_outer::Wrap<r49_wrap_tag::Tag>>
        a(r49_wrap_outer::Wrap<r49_wrap_tag::Tag>{1}),
        b(r49_wrap_outer::Wrap<r49_wrap_tag::Tag>{2});
    r49_wrap_tag::g.emplace(1);
    a.swap(b);
    return *r49_wrap_tag::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r49_enum_chained_using_swap() {
    std::optional<r49_enum_chained_swap::E> a(r49_enum_chained_swap::E::A),
        b(r49_enum_chained_swap::E::B);
    r49_enum_chained_swap::g.emplace(1);
    a.swap(b);
    return *r49_enum_chained_swap::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r49_using_cmp_eq_optional() {
    std::optional<r49_using_cmp::Y> a(r49_using_cmp::Y{1}), b(r49_using_cmp::Y{2});
    r49_using_cmp::g.emplace(1);
    (void)(a == b);
    return *r49_using_cmp::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r49_using_cmp_lt_optional() {
    std::optional<r49_using_cmp::Y> a(r49_using_cmp::Y{1}), b(r49_using_cmp::Y{2});
    r49_using_cmp::g.emplace(1);
    (void)(a < b);
    return *r49_using_cmp::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r49_using_cmp_spaceship_optional() {
    std::optional<r49_using_cmp::Y> a(r49_using_cmp::Y{1}), b(r49_using_cmp::Y{2});
    r49_using_cmp::g.emplace(1);
    (void)(a <=> b);
    return *r49_using_cmp::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r49_using_cmp_pair_eq() {
    std::pair<r49_using_cmp::Y, int> a{r49_using_cmp::Y{1}, 1}, b{r49_using_cmp::Y{2}, 2};
    r49_using_cmp::g.emplace(1);
    (void)(a == b);
    return *r49_using_cmp::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r49_using_cmp_template_eq_optional() {
    const std::optional<r49_using_cmp::YTpl> a(r49_using_cmp::YTpl{1}),
        b(r49_using_cmp::YTpl{2});
    r49_using_cmp::g.emplace(1);
    (void)(a == b);
    return *r49_using_cmp::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r49_using_cmp_template_spaceship_pair() {
    const std::pair<r49_using_cmp::YDerived, int> a{r49_using_cmp::YDerived{{1}}, 1},
        b{r49_using_cmp::YDerived{{2}}, 2};
    r49_using_cmp::g.emplace(1);
    (void)(a <=> b);
    return *r49_using_cmp::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative cases (MUST NOT warn)

int good_r49_using_std_swap_stays_clean() {
    std::optional<r49_std_swap_ok::X> a(r49_std_swap_ok::X{1}), b(r49_std_swap_ok::X{2});
    r49_std_swap_ok::g.emplace(1);
    a.swap(b);
    std::swap(a, b);
    return *r49_std_swap_ok::g;
}

int good_r49_unrelated_using_swap_stays_clean() {
    std::optional<r49_unrelated_using_swap_ok::X> a(r49_unrelated_using_swap_ok::X{1}),
        b(r49_unrelated_using_swap_ok::X{2});
    r49_unrelated_using_swap_ok::g.emplace(1);
    a.swap(b);
    std::swap(a, b);
    return *r49_unrelated_using_swap_ok::g;
}

int good_r49_unsatisfied_constrained_template_swap_stays_clean() {
    std::optional<r49_using_template_swap::ConstrainedBox<long>>
        a(r49_using_template_swap::ConstrainedBox<long>{1}),
        b(r49_using_template_swap::ConstrainedBox<long>{2});
    r49_using_template_swap::g.emplace(1);
    a.swap(b);
    std::swap(a, b);
    return *r49_using_template_swap::g;
}

// ============================================================================
// Round 50: Reject engagement refinement after mutating const observers
// (ConstMutable custom optional-like observers in direct & cached predicates)
// ============================================================================

struct R50MutHasValueProbe {
    mutable int* p = nullptr;
    bool has_value() const {
        bool had = (p != nullptr);
        p = nullptr;
        return had;
    }
    explicit operator bool() const {
        bool had = (p != nullptr);
        p = nullptr;
        return had;
    }
    bool operator!() const {
        bool empty = (p == nullptr);
        p = nullptr;
        return empty;
    }
    int& operator*() const { return *p; }
};

struct R50MutBcoProbe {
    mutable int* p = nullptr;
    bool has_value() const { return p != nullptr; }
    operator bool() const {
        bool had = (p != nullptr);
        p = nullptr;
        return had;
    }
    int& operator*() const { return *p; }
};

struct R50NestedMutableInner {
    mutable int* p = nullptr;
};

struct R50NestedMutableProbe {
    R50NestedMutableInner in;
    bool has_value() const {
        bool had = (in.p != nullptr);
        in.p = nullptr;
        return had;
    }
    int& operator*() const { return *in.p; }
};

struct R50ConstPtrToMutableProbe {
    const R50NestedMutableInner* in = nullptr;
    bool has_value() const {
        bool had = (in != nullptr && in->p != nullptr);
        if (in != nullptr) in->p = nullptr;
        return had;
    }
    int& operator*() const { return *in->p; }
};

struct R50OpaqueMutableObserverProbe {
    mutable int* p = nullptr;
    bool has_value() const;
    explicit operator bool() const;
    bool operator!() const;
    int& operator*() const { return *p; }
};

struct R50ConstCastHasValueProbe {
    int* p = nullptr;
    bool has_value() const {
        bool had = (p != nullptr);
        const_cast<R50ConstCastHasValueProbe*>(this)->p = nullptr;  // expected-warning {{const_cast removes cv-qualification and risks undefined behavior}}
        return had;
    }
    int& operator*() const { return *p; }
};

struct R50WithMutablePayload {
    int x = 0;
    mutable int cache = 0;
};

struct R50ReadOnlyObserverWithMutableField {
    mutable int* p = nullptr;
    bool has_value() const { return p != nullptr; }
    explicit operator bool() const { return p != nullptr; }
    int& operator*() const { return *p; }
};

// Positive cases (MUST warn on unchecked dereference)

int bad_r50_const_mutable_has_value_if(R50MutHasValueProbe probe) {
    if (probe.has_value()) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r50_const_mutable_operator_bool_if(R50MutHasValueProbe probe) {
    if (probe) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r50_const_mutable_operator_not_if(R50MutHasValueProbe probe) {
    if (!probe) {
        return 0;
    }
    return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r50_const_mutable_cached_has_value(R50MutHasValueProbe probe) {
    bool ok = probe.has_value();
    if (ok) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r50_const_mutable_cached_operator_bool(R50MutHasValueProbe probe) {
    bool ok = static_cast<bool>(probe);
    if (ok) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r50_const_mutable_cached_operator_not(R50MutHasValueProbe probe) {
    bool empty = !probe;
    if (!empty) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r50_const_mutable_ternary(R50MutHasValueProbe probe) {
    return probe.has_value() ? *probe : 0;  // expected-warning {{unchecked dereference of optional/expected value}}
}

bool bad_r50_const_mutable_logical_and(R50MutHasValueProbe probe) {
    return probe.has_value() && *probe > 0;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r50_const_mutable_bco(R50MutBcoProbe probe, R50MutBcoProbe fallback) {
    return *(probe ?: fallback);  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r50_nested_mutable_has_value(R50NestedMutableProbe probe) {
    if (probe.has_value()) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r50_const_ptr_to_mutable_has_value(R50ConstPtrToMutableProbe probe) {
    if (probe.has_value()) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r50_opaque_mutable_has_value(R50OpaqueMutableObserverProbe probe) {
    if (probe.has_value()) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r50_opaque_mutable_operator_bool(R50OpaqueMutableObserverProbe probe) {
    if (probe) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r50_opaque_mutable_operator_not(R50OpaqueMutableObserverProbe probe) {
    if (!probe) {
        return 0;
    }
    return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r50_opaque_mutable_cached_has_value(R50OpaqueMutableObserverProbe probe) {
    bool ok = probe.has_value();
    if (ok) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r50_const_cast_has_value(R50ConstCastHasValueProbe probe) {
    if (probe.has_value()) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

// Negative cases (MUST NOT warn)

int good_r50_std_optional_with_mutable_payload(std::optional<R50WithMutablePayload> opt) {
    int sum = 0;
    if (opt.has_value()) {
        sum += opt->x;
    }
    if (opt) {
        sum += opt->x;
    }
    bool ok = opt.has_value();
    if (ok) {
        sum += opt->x;
    }
    return sum;
}

int good_r50_std_expected_with_mutable_payload(std::expected<R50WithMutablePayload, int> exp) {
    int sum = 0;
    if (exp.has_value()) {
        sum += exp->x;
    }
    if (exp) {
        sum += exp->x;
    }
    bool ok = exp.has_value();
    if (ok) {
        sum += exp->x;
    }
    return sum;
}

int good_r50_pure_custom_optional_stays_clean(TestOptional<int> opt) {
    int sum = 0;
    if (opt.has_value()) {
        sum += *opt;
    }
    if (opt) {
        sum += *opt;
    }
    bool ok = opt.has_value();
    if (ok) {
        sum += *opt;
    }
    return sum;
}

int good_r50_readonly_observer_with_mutable_field_stays_clean(
    R50ReadOnlyObserverWithMutableField probe) {
    int sum = 0;
    if (probe.has_value()) {
        sum += *probe;
    }
    if (probe) {
        sum += *probe;
    }
    bool ok = probe.has_value();
    if (ok) {
        sum += *probe;
    }
    return sum;
}

// ============================================================================
// Round 51: Reject refinement when custom observers mutate external state
// (ExternalState / opaque custom const observers without mutable members)
// ============================================================================

int* g_r51_target = nullptr;
int* g_r51_arr[2] = {nullptr, nullptr};
std::optional<int> g_r51_checked_opt;

void r51_opaque_clear_target();
void r51_mut_clear_target() { g_r51_target = nullptr; }

// Exact Codex reproducer: empty proxy storing engagement in global pointer
struct R51GlobalMutProbe {
    bool has_value() const {
        bool had = g_r51_target != nullptr;
        g_r51_target = nullptr;
        return had;
    }
    explicit operator bool() const {
        bool had = g_r51_target != nullptr;
        g_r51_target = nullptr;
        return had;
    }
    bool operator!() const {
        bool empty = g_r51_target == nullptr;
        g_r51_target = nullptr;
        return empty;
    }
    int& operator*() const { return *g_r51_target; }
};

struct R51GlobalMutBcoProbe {
    bool has_value() const { return g_r51_target != nullptr; }
    operator bool() const {
        bool had = g_r51_target != nullptr;
        g_r51_target = nullptr;
        return had;
    }
    int& operator*() const { return *g_r51_target; }
};

struct R51StaticLocalMutProbe {
    bool has_value() const {
        static bool engaged = true;
        bool had = engaged;
        engaged = false;
        return had;
    }
    int& operator*() const { return *g_r51_target; }
};

struct R51StaticMemberMutProbe {
    static inline int* target = nullptr;
    bool has_value() const {
        bool had = target != nullptr;
        target = nullptr;
        return had;
    }
    int& operator*() const { return *target; }
};

struct R51GlobalArrMutProbe {
    bool has_value() const {
        bool had = g_r51_arr[0] != nullptr;
        g_r51_arr[0] = nullptr;
        return had;
    }
    int& operator*() const { return *g_r51_arr[0]; }
};

struct R51OpaqueHelperCallProbe {
    bool has_value() const {
        bool had = g_r51_target != nullptr;
        r51_opaque_clear_target();
        return had;
    }
    explicit operator bool() const { return has_value(); }
    int& operator*() const { return *g_r51_target; }
};

struct R51MutHelperCallProbe {
    bool has_value() const {
        bool had = g_r51_target != nullptr;
        r51_mut_clear_target();
        return had;
    }
    explicit operator bool() const { return has_value(); }
    bool operator!() const { return !has_value(); }
    int& operator*() const { return *g_r51_target; }
};

struct R51OpaqueOutOfLineProbe {
    bool has_value() const;
    explicit operator bool() const;
    bool operator!() const;
    int& operator*() const;
};

struct R51ExternalMutValueProbe {
    bool has_value() const { return g_r51_target != nullptr; }
    int value() const {
        int v = *g_r51_target;
        g_r51_target = nullptr;
        return v;
    }
    int& operator*() const { return *g_r51_target; }
};

struct R51OpaqueConstValueProbe {
    OptPoint pt_{1, 2};
    bool ok_ = true;
    bool has_value() const { return ok_; }
    int value() const;
    int operator*() const;
};

struct R51FreeOpExternalMutProbe {
    bool has_value() const { return g_r51_target != nullptr; }
    friend int operator*(const R51FreeOpExternalMutProbe&) {
        int v = *g_r51_target;
        g_r51_target = nullptr;
        return v;
    }
    int value() const { return *g_r51_target; }
};

struct R51GlobalReadOnlyProbe {
    bool has_value() const { return g_r51_target != nullptr; }
    explicit operator bool() const { return has_value(); }
    bool operator!() const { return !has_value(); }
    int& operator*() const { return *g_r51_target; }
};

struct R51PureCustomOpt {
    int val_ = 0;
    bool engaged_ = false;
    bool check_engaged() const {
        const bool ok = engaged_;
        return ok;
    }
    bool has_value() const { return check_engaged(); }
    explicit operator bool() const { return has_value(); }
    bool operator!() const { return !has_value(); }
    int operator*() const { return val_; }
};

struct R51StdWrapperOpt {
    std::optional<int> inner_;
    bool has_value() const { return inner_.has_value(); }
    explicit operator bool() const { return has_value(); }
    int operator*() const { return inner_.value_or(0); }
};

struct R51UniquePtrOpt {
    std::unique_ptr<int> ptr_;
    bool has_value() const { return static_cast<bool>(ptr_); }
    explicit operator bool() const { return ptr_ != nullptr; }
    int& operator*() const { return *ptr_; }
};

// Positive cases (MUST warn on unchecked dereference)

int bad_r51_codex_global_mut_has_value_if(R51GlobalMutProbe probe) {
    if (probe.has_value()) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_global_mut_operator_bool_if(R51GlobalMutProbe probe) {
    if (probe) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_global_mut_operator_not_if(R51GlobalMutProbe probe) {
    if (!probe) {
        return 0;
    }
    return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r51_global_mut_cached_has_value(R51GlobalMutProbe probe) {
    bool ok = probe.has_value();
    if (ok) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_global_mut_cached_operator_bool(R51GlobalMutProbe probe) {
    bool ok = static_cast<bool>(probe);
    if (ok) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_global_mut_cached_operator_not(R51GlobalMutProbe probe) {
    bool empty = !probe;
    if (!empty) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_global_mut_ternary(R51GlobalMutProbe probe) {
    return probe.has_value() ? *probe : 0;  // expected-warning {{unchecked dereference of optional/expected value}}
}

bool bad_r51_global_mut_logical_and(R51GlobalMutProbe probe) {
    return probe.has_value() && *probe > 0;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r51_global_mut_bco(R51GlobalMutBcoProbe probe, R51GlobalMutBcoProbe fallback) {
    return *(probe ?: fallback);  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r51_global_mut_invalidates_checked_global(R51GlobalMutProbe probe) {
    g_r51_checked_opt.emplace(42);
    (void)probe.has_value();
    return *g_r51_checked_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r51_static_local_mut_has_value(R51StaticLocalMutProbe probe) {
    if (probe.has_value()) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_static_member_mut_has_value(R51StaticMemberMutProbe probe) {
    if (probe.has_value()) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_global_arr_mut_has_value(R51GlobalArrMutProbe probe) {
    if (probe.has_value()) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_opaque_helper_call_has_value(R51OpaqueHelperCallProbe probe) {
    if (probe.has_value()) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_opaque_helper_call_operator_bool(R51OpaqueHelperCallProbe probe) {
    if (probe) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_mut_helper_call_has_value(R51MutHelperCallProbe probe) {
    if (probe.has_value()) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_mut_helper_call_operator_bool(R51MutHelperCallProbe probe) {
    if (probe) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_mut_helper_call_operator_not(R51MutHelperCallProbe probe) {
    if (!probe) {
        return 0;
    }
    return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r51_opaque_out_of_line_has_value(R51OpaqueOutOfLineProbe probe) {
    if (probe.has_value()) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_opaque_out_of_line_operator_bool(R51OpaqueOutOfLineProbe probe) {
    if (probe) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_opaque_out_of_line_operator_not(R51OpaqueOutOfLineProbe probe) {
    if (!probe) {
        return 0;
    }
    return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r51_opaque_out_of_line_cached_has_value(R51OpaqueOutOfLineProbe probe) {
    bool ok = probe.has_value();
    if (ok) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_external_mut_value_invalidates_receiver(R51ExternalMutValueProbe probe) {
    if (probe.has_value()) {
        int a = probe.value();
        return a + *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_opaque_const_value_invalidates_receiver(R51OpaqueConstValueProbe probe) {
    if (probe.has_value()) {
        int a = probe.value();
        return a + *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_free_op_external_mut_invalidates_receiver(R51FreeOpExternalMutProbe probe) {
    if (probe.has_value()) {
        (void)*probe;
        return probe.value();  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_global_readonly_invalidated_by_external_call(R51GlobalReadOnlyProbe probe) {
    if (probe.has_value()) {
        r51_mut_clear_target();
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_global_readonly_cached_invalidated_by_external_call(R51GlobalReadOnlyProbe probe) {
    bool ok = probe.has_value();
    r51_mut_clear_target();
    if (ok) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r51_global_readonly_invalidated_by_direct_global_write(R51GlobalReadOnlyProbe probe) {
    if (probe.has_value()) {
        g_r51_target = nullptr;
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

// Negative cases (MUST NOT warn)

int good_r51_pure_custom_opt_with_readonly_helpers(R51PureCustomOpt opt) {
    int sum = 0;
    if (opt.has_value()) {
        r51_mut_clear_target();
        sum += *opt;
    }
    if (opt) {
        sum += *opt;
    }
    if (!opt) {
        return sum;
    }
    sum += *opt;
    bool ok = opt.has_value();
    if (ok) {
        sum += *opt;
    }
    return sum + (opt.has_value() ? *opt : 0);
}

int good_r51_global_readonly_probe_without_mutation(R51GlobalReadOnlyProbe probe) {
    int sum = 0;
    if (probe.has_value()) {
        int a = *probe;
        sum += a + *probe;
    }
    if (probe) {
        sum += *probe;
    }
    if (!probe) {
        return sum;
    }
    sum += *probe;
    bool ok = probe.has_value();
    if (ok) {
        sum += *probe;
    }
    return sum;
}

int good_r51_std_wrapper_and_unique_ptr_custom_opts(R51StdWrapperOpt w,
                                                    const R51UniquePtrOpt& u) {
    int sum = 0;
    if (w.has_value()) {
        sum += *w;
    }
    if (w) {
        sum += *w;
    }
    if (u.has_value()) {
        sum += *u;
    }
    if (u) {
        sum += *u;
    }
    return sum;
}

int good_r51_std_optional_and_expected_clean(std::optional<int> opt,
                                             std::expected<int, int> exp) {
    int sum = 0;
    if (opt.has_value()) {
        sum += *opt;
    }
    if (opt) {
        sum += *opt;
    }
    bool ok = opt.has_value();
    if (ok) {
        sum += *opt;
    }
    if (exp.has_value()) {
        sum += *exp;
    }
    if (exp) {
        sum += *exp;
    }
    return sum + (opt.has_value() ? *opt : 0);
}

// ============================================================================
// Round-52: Custom optional member mutation invalidation (PRRT_kwDOWaTJHM7Ki3Dq)
//           & constant-index array element places (PRRT_kwDOWaTJHM7Ki3D0)
// ============================================================================

struct R52PtrProbe {
    int* ptr = nullptr;
    int fallback = 0;

    bool has_value() const { return ptr != nullptr; }
    explicit operator bool() const { return ptr != nullptr; }
    int operator*() const { return *ptr; }

    int bad_this_member_write() {
        if (has_value()) {
            ptr = nullptr;
            return **this;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
        return 0;
    }
};

struct R52FlagProbe {
    bool engaged = false;
    int val = 0;

    bool has_value() const { return engaged; }
    int operator*() const { return val; }
};

struct R52CountProbe {
    int count = 0;
    int val = 0;

    bool has_value() const { return count > 0; }
    int operator*() const { return val; }
};

struct R52InnerState {
    struct Deep {
        struct Deeper {
            bool flag = false;
        } deeper;
    } deep;
    bool flag = false;
    void clear() { flag = false; }
};

struct R52NestedProbe {
    R52InnerState inner;
    int flags[2] = {0, 0};
    std::array<int, 2> std_flags = {0, 0};
    std::optional<int> inner_opt;
    int val = 0;

    bool has_value() const { return inner.flag; }
    int operator*() const { return val; }
};

struct R52Payload {
    int x = 0;
};

struct R52ProbePair {
    R52PtrProbe a;
    R52PtrProbe b;
};

void r52_clear_ptr(int** pp);
void r52_clear_ref(int*& p);
void r52_clear_opt_ptr(std::optional<int>* p);
void r52_clear_opt_arr_ref(std::optional<int> (&a)[2]);

// --- Part A: Custom optional member write invalidation (positive cases: MUST warn) ---

int bad_r52_custom_opt_ptr_member_assign_null(R52PtrProbe probe) {
    if (probe.has_value()) {
        probe.ptr = nullptr;
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r52_custom_opt_ptr_member_inc_and_compound(R52PtrProbe p1, R52PtrProbe p2) {
    int sum = 0;
    if (p1.has_value()) {
        ++p1.ptr;
        sum += *p1;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p2.has_value()) {
        p2.ptr += 1;
        sum += *p2;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r52_custom_opt_bool_member_assign(R52FlagProbe probe) {
    if (probe.has_value()) {
        probe.engaged = false;
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r52_custom_opt_scalar_member_assign_and_dec(R52CountProbe p1, R52CountProbe p2) {
    int sum = 0;
    if (p1.has_value()) {
        p1.count = 0;
        sum += *p1;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p2.has_value()) {
        --p2.count;
        sum += *p2;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r52_custom_opt_nested_member_assign(R52NestedProbe p1, R52NestedProbe p2) {
    int sum = 0;
    if (p1.has_value()) {
        p1.inner.flag = false;
        sum += *p1;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p2.has_value()) {
        p2.inner.deep.deeper.flag = false;
        sum += *p2;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r52_custom_opt_array_member_assign(R52NestedProbe p1,
                                           R52NestedProbe p2,
                                           R52NestedProbe p3,
                                           int i) {
    int sum = 0;
    if (p1.has_value()) {
        p1.flags[0] = 0;
        sum += *p1;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p2.has_value()) {
        p2.flags[i] = 0;
        sum += *p2;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p3.has_value()) {
        p3.std_flags[0] = 0;
        sum += *p3;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r52_custom_opt_member_nonconst_method_and_std_opt_reset(R52NestedProbe p1,
                                                                R52NestedProbe p2) {
    int sum = 0;
    if (p1.has_value()) {
        p1.inner.clear();
        sum += *p1;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p2.has_value()) {
        p2.inner_opt.reset();
        sum += *p2;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r52_custom_opt_member_passed_nonconst_and_swap(R52PtrProbe p1,
                                                       R52PtrProbe p2,
                                                       R52PtrProbe p3,
                                                       R52PtrProbe p4) {
    int sum = 0;
    int* other = nullptr;
    if (p1.has_value()) {
        r52_clear_ptr(&p1.ptr);
        sum += *p1;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p2.has_value()) {
        r52_clear_ref(p2.ptr);
        sum += *p2;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p3.has_value()) {
        std::swap(p3.ptr, other);
        sum += *p3;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p4.has_value()) {
        (void)std::exchange(p4.ptr, nullptr);
        sum += *p4;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r52_custom_opt_member_escaped_ptr_and_ref(R52PtrProbe p1,
                                                  R52PtrProbe p2,
                                                  R52CountProbe p3) {
    int sum = 0;
    int** pp = &p1.ptr;
    if (p1.has_value()) {
        *pp = nullptr;
        sum += *p1;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    int*& rp = p2.ptr;
    if (p2.has_value()) {
        rp = nullptr;
        sum += *p2;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    int& rc = p3.count;
    if (p3.has_value()) {
        rc = 0;
        sum += *p3;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r52_custom_opt_cached_bool_invalidated_on_member_write(R52PtrProbe probe) {
    bool ok = probe.has_value();
    probe.ptr = nullptr;
    if (ok) {
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r52_custom_opt_ptr_arrow_and_aliased_ref_member_write(R52PtrProbe* p,
                                                              R52PtrProbe& a,
                                                              R52PtrProbe& b) {
    int sum = 0;
    if (p->has_value()) {
        p->ptr = nullptr;
        sum += **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (a.has_value()) {
        b.ptr = nullptr;
        sum += *a;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r52_custom_opt_ternary_and_binding_member_write(R52PtrProbe p1,
                                                        R52PtrProbe p2,
                                                        bool cond) {
    int sum = 0;
    int* other = nullptr;
    if (p1.has_value()) {
        (cond ? p1.ptr : other) = nullptr;
        sum += *p1;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    auto& [bp, bval] = p2;
    (void)bval;
    if (p2.has_value()) {
        bp = nullptr;
        sum += *p2;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r52_custom_opt_array_member_write(R52PtrProbe (&arr)[2], int i) {
    int sum = 0;
    if (arr[0].has_value()) {
        arr[0].ptr = nullptr;
        sum += *arr[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (arr[0].has_value()) {
        arr[i].ptr = nullptr;
        sum += *arr[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

// --- Part A: Negative cases (MUST NOT warn) ---

int good_r52_std_optional_payload_member_mutation_preserves_engagement(
    std::optional<R52Payload> o) {
    if (o.has_value()) {
        o->x = 1;
        (*o).x = 2;
        o.value().x = 3;
        return o->x + (*o).x;
    }
    return 0;
}

int good_r52_custom_opt_unrelated_and_sibling_writes_preserve_engagement(
    R52PtrProbe probe,
    R52ProbePair pair,
    R52PtrProbe (&arr)[2]) {
    int sum = 0;
    if (probe.has_value()) {
        int local = 0;
        local = 1;
        sum += *probe + local;
    }
    if (pair.a.has_value()) {
        pair.b.ptr = nullptr;
        sum += *pair.a;
    }
    if (arr[0].has_value()) {
        arr[1].ptr = nullptr;
        sum += *arr[0];
    }
    if (probe.has_value()) {
        probe.ptr = nullptr;
        if (probe.has_value()) {
            sum += *probe;
        }
    }
    return sum;
}

// --- Part B: Constant-index array element places (negative cases: MUST NOT warn) ---

struct R52OptArrHolder {
    std::optional<int> arr[2];
    std::array<std::optional<int>, 2> std_arr;
};

struct R52OptItem {
    std::optional<int> opt;
};

struct R52OptItemArrHolder {
    R52OptItem items[2];
};

int good_r52_builtin_array_ref_const_index(std::optional<int> (&a)[2]) {
    int sum = 0;
    if (a[0].has_value()) {
        sum += *a[0];
    }
    if (a[1]) {
        sum += a[1].value();
    }
    if (0[a].has_value()) {
        sum += *a[0];
    }
    if (a[0] != std::nullopt) {
        sum += *a[0];
    }
    return sum;
}

int good_r52_builtin_array_distinct_index_reset_and_cached_bool(std::optional<int> (&a)[2]) {
    int sum = 0;
    if (a[0].has_value()) {
        a[1].reset();
        sum += *a[0];
    }
    bool ok = a[0].has_value();
    a[1] = std::nullopt;
    if (ok) {
        sum += *a[0];
    }
    return sum;
}

int good_r52_builtin_array_2d_const_index(std::optional<int> (&a)[2][2], int i) {
    if (a[0][1].has_value()) {
        a[0][0].reset();
        a[1][i].reset();
        return *a[0][1];
    }
    return 0;
}

int good_r52_struct_array_and_array_of_struct_const_index(R52OptArrHolder& h,
                                                          R52OptItem (&items)[2],
                                                          R52OptItemArrHolder& ih) {
    int sum = 0;
    if (h.arr[0].has_value()) {
        h.arr[1].reset();
        sum += *h.arr[0];
    }
    if (items[0].opt.has_value()) {
        items[1].opt.reset();
        sum += *items[0].opt;
    }
    if (ih.items[0].opt.has_value()) {
        ih.items[1].opt.reset();
        sum += *ih.items[0].opt;
    }
    return sum;
}

int good_r52_ptr_subscript_const_index(std::optional<int>* p) {
    if (p[0].has_value()) {
        p[1].reset();
        return *p[0];
    }
    return 0;
}

int good_r52_std_array_const_index_accessors(std::array<std::optional<int>, 2>& a) {
    int sum = 0;
    if (a[0].has_value()) {
        a[1].reset();
        sum += *a[0];
    }
    if (a.at(0).has_value()) {
        sum += *a.at(0);
    }
    if (a.front().has_value()) {
        sum += *a[0];
    }
    if (a.back().has_value()) {
        sum += *a[1];
    }
    if (std::get<0>(a).has_value()) {
        sum += *std::get<0>(a);
    }
    if (a.data()[0].has_value()) {
        sum += *a[0];
    }
    return sum;
}

int good_r52_init_list_and_ref_alias_arrays() {
    std::optional<int> a[2] = {1, std::nullopt};
    std::array<std::optional<int>, 2> sa = {2, std::nullopt};
    auto& ar = a;
    int sum = *a[0] + *ar[0] + *sa[0];
    auto& [x, y] = a;
    (void)y;
    if (x.has_value()) {
        sum += *x;
    }
    return sum;
}

// --- Part B: Constant-index array element places (positive cases: MUST warn) ---

int bad_r52_builtin_array_wrong_const_index(std::optional<int> (&a)[2]) {
    if (a[0].has_value()) {
        return *a[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r52_builtin_array_same_and_dynamic_index_mutations(std::optional<int> (&a1)[2],
                                                           std::optional<int> (&a2)[2],
                                                           std::optional<int> (&a3)[2],
                                                           std::optional<int> (&a4)[2],
                                                           int i) {
    int sum = 0;
    if (a1[0].has_value()) {
        a1[0].reset();
        sum += *a1[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (a2[0].has_value()) {
        a2[i].reset();
        sum += *a2[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (a3[0].has_value()) {
        a3[i] = std::nullopt;
        sum += *a3[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (a4[0].has_value()) {
        std::swap(a4[i], a4[1]);
        sum += *a4[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r52_builtin_array_cached_bool_invalidated(std::optional<int> (&a)[2], int i) {
    int sum = 0;
    bool ok1 = a[0].has_value();
    a[0].reset();
    if (ok1) {
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    bool ok2 = a[0].has_value();
    a[i].reset();
    if (ok2) {
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r52_builtin_array_opaque_call_escaped_ptr_and_lambda() {
    int sum = 0;
    {
        std::optional<int> a[2] = {1, 2};
        r52_clear_opt_ptr(a);
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::optional<int> a[2] = {1, 2};
        r52_clear_opt_arr_ref(a);
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::optional<int> a[2] = {1, 2};
        std::optional<int>* p = a;
        p[0].reset();
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::optional<int> a[2] = {1, 2};
        std::optional<int>* p = &a[0];
        p[1].reset();
        sum += *a[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::optional<int> a[2] = {1, 2};
        auto clear = [&] { a[0].reset(); };
        clear();
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r52_builtin_array_2d_dynamic_invalidation(std::optional<int> (&a)[2][2], int i) {
    int sum = 0;
    if (a[0][1].has_value()) {
        a[0][i].reset();
        sum += *a[0][1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (a[0][1].has_value()) {
        a[i][1].reset();
        sum += *a[0][1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r52_ptr_subscript_rebind_dynamic_and_alias(std::optional<int>* p,
                                                   std::optional<int>* q,
                                                   int i) {
    int sum = 0;
    if (p[0].has_value()) {
        ++p;
        sum += *p[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p[0].has_value()) {
        p[i].reset();
        sum += *p[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p[0].has_value()) {
        q[1].reset();
        sum += *p[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p[0].has_value()) {
        p->reset();
        sum += *p[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r52_array_of_ptrs_aliasing_and_rebind(std::optional<int>* (&arr)[2],
                                              std::optional<int>* other) {
    int sum = 0;
    if (*arr[0]) {
        arr[1]->reset();
        sum += **arr[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (*arr[0]) {
        arr[0] = other;
        sum += **arr[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r52_std_array_wrong_index_dynamic_and_fill(std::array<std::optional<int>, 2>& a, int i) {
    int sum = 0;
    if (a[0].has_value()) {
        sum += *a[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (a[0].has_value()) {
        a[i].reset();
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (a[0].has_value()) {
        a.fill(std::nullopt);
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (a[0].has_value()) {
        a[0] = std::nullopt;
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r52_init_list_empty_and_struct_array_escape() {
    int sum = 0;
    {
        std::optional<int> a[2] = {1, std::nullopt};
        sum += *a[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::array<std::optional<int>, 2> sa = {1, std::nullopt};
        sum += *sa[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        R52OptArrHolder h;
        R52OptArrHolder* hp = &h;
        if (h.arr[0].has_value()) {
            hp->arr[0].reset();
            sum += *h.arr[0];  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    return sum;
}

// --- Part C: Non-const iterator/data handle invalidation & const negative controls ---

struct R52VecProbe {
    std::vector<int> v;
    bool has_value() const { return !v.empty() && v[0] != 0; }
    int operator*() const { return v[0]; }
};

struct R52StrProbe {
    std::string s;
    bool has_value() const { return !s.empty() && s[0] != '\0'; }
    char operator*() const { return s[0]; }
};

void r52_opaque_side_effect();

// Positive cases (MUST warn): local std::array mutated via begin()/end()/rbegin()/rend()/data()
int bad_r52_local_std_array_iterator_and_range_for_mutations() {
    int sum = 0;
    {
        std::array<std::optional<int>, 2> a = {1, 2};
        for (auto& x : a) {
            x.reset();
        }
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::array<std::optional<int>, 2> a = {1, 2};
        std::fill(a.begin(), a.end(), std::nullopt);
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::array<std::optional<int>, 2> a = {1, 2};
        a.begin()->reset();
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::array<std::optional<int>, 2> a = {1, 2};
        auto it = a.begin();
        it->reset();
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::array<std::optional<int>, 2> a = {1, 2};
        auto rit = a.rbegin();
        rit->reset();
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::array<std::optional<int>, 2> a = {1, 2};
        auto* p = a.data();
        p[0].reset();
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::optional<int> a[2] = {1, 2};
        for (auto& x : a) {
            x.reset();
        }
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

// Positive cases (MUST warn): custom optional container member mutated via non-const data()/begin()
int bad_r52_custom_opt_container_data_and_begin_writes(R52VecProbe p1,
                                                       R52VecProbe p2,
                                                       R52VecProbe p3,
                                                       R52VecProbe p4,
                                                       R52VecProbe p5,
                                                       R52StrProbe s1) {
    int sum = 0;
    if (p1.has_value()) {
        p1.v.data()[0] = 0;
        sum += *p1;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p2.has_value()) {
        *p2.v.begin() = 0;
        sum += *p2;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p3.has_value()) {
        *p3.v.rbegin() = 0;
        sum += *p3;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p4.has_value()) {
        std::fill(p4.v.begin(), p4.v.end(), 0);
        sum += *p4;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    int* pre_dp = p5.v.data();
    if (p5.has_value()) {
        pre_dp[0] = 0;
        sum += *p5;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (s1.has_value()) {
        s1.s.data()[0] = '\0';
        sum += static_cast<int>(*s1);  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

// Negative cases (MUST NOT warn): const std::array / std::as_const range-for & read-only iteration
int good_r52_const_std_array_and_as_const_range_for() {
    int sum = 0;
    {
        const std::array<std::optional<int>, 2> ca = {1, 2};
        for (const auto& x : ca) {
            r52_opaque_side_effect();
            if (x.has_value()) {
                sum += *x;
            }
        }
        sum += *ca[0];
    }
    {
        std::array<std::optional<int>, 2> a = {1, 2};
        for (const auto& x : std::as_const(a)) {
            r52_opaque_side_effect();
            if (x.has_value()) {
                sum += *x;
            }
        }
        sum += *a[0];
    }
    {
        std::array<std::optional<int>, 2> a = {1, 2};
        std::optional<int> unrelated = 3;
        for (auto& x : a) {
            x.reset();
        }
        sum += *unrelated;
    }
    return sum;
}

int good_r52_const_custom_opt_container_readonly_iteration(const R52VecProbe cp, R52VecProbe p) {
    int sum = 0;
    if (cp.has_value()) {
        for (int x : cp.v) {
            sum += x;
        }
        sum += *cp;
    }
    if (p.has_value()) {
        for (int x : std::as_const(p.v)) {
            r52_opaque_side_effect();
            sum += x;
        }
        sum += *p;
    }
    return sum;
}

// ---------------------------------------------------------------------------
// 8zzz. Round-53: ADL comparison side effects on std iterators, smart pointers,
//       and containers inside std::optional / wrappers and direct comparisons
// ---------------------------------------------------------------------------

namespace r53_model {

inline std::optional<int> g;

#if !defined(_LIBCPP_VERSION)
// 1. Exact Codex reproducer (libstdc++): ADL operator== on std::vector<Tag>::iterator.
struct Tag {};
bool operator==(const std::vector<Tag>::iterator&, const std::vector<Tag>::iterator&) {
    g.reset();
    return true;
}
#endif

// 1b. Direct non-const iterator == iterator (beats both libstdc++ and libc++ hidden friends).
struct DirectTag {};
bool operator==(std::vector<DirectTag>::iterator&, std::vector<DirectTag>::iterator&) {
    g.reset();
    return true;
}

// 2. ADL operator!= on std::vector<NeTag>::iterator (portable across libstdc++ and libc++).
struct NeTag {};
bool operator!=(const std::vector<NeTag>::iterator&, const std::vector<NeTag>::iterator&) {
    g.reset();
    return false;
}

// 3. ADL operator< on std::vector<LtTag>::iterator.
struct LtTag {};
bool operator<(const std::vector<LtTag>::iterator&, const std::vector<LtTag>::iterator&) {
    g.reset();
    return false;
}

// 4. ADL operator<=> on std::vector<SpaceTag>::iterator.
struct SpaceTag {};
std::strong_ordering operator<=>(const std::vector<SpaceTag>::iterator&,
                                 const std::vector<SpaceTag>::iterator&) {
    g.reset();
    return std::strong_ordering::equal;
}

// 5. ADL on const_iterator and heterogeneous iterator vs const_iterator.
struct ConstIterTag {};
bool operator!=(const std::vector<ConstIterTag>::const_iterator&,
                const std::vector<ConstIterTag>::const_iterator&) {
    g.reset();
    return false;
}

struct HetIterTag {};
bool operator==(const std::vector<HetIterTag>::iterator&,
                const std::vector<HetIterTag>::const_iterator&) {
    g.reset();
    return true;
}

// 6. ADL operator== directly on std::reverse_iterator<std::vector<RevTag>::iterator>.
struct RevTag {};
bool operator==(const std::reverse_iterator<std::vector<RevTag>::iterator>&,
                const std::reverse_iterator<std::vector<RevTag>::iterator>&) {
    g.reset();
    return true;
}

// 7. ADL operator!= on std::list<ListTag>::iterator and operator< on std::deque<DequeTag>::iterator.
struct ListTag {};
bool operator!=(const std::list<ListTag>::iterator&, const std::list<ListTag>::iterator&) {
    g.reset();
    return false;
}

struct DequeTag {};
bool operator<(const std::deque<DequeTag>::iterator&, const std::deque<DequeTag>::iterator&) {
    g.reset();
    return false;
}

// 8. Hidden friend operator!= inside Tag (associated class of vector<FriendTag>::iterator).
struct FriendTag {
    friend bool operator!=(const std::vector<FriendTag>::iterator&,
                           const std::vector<FriendTag>::iterator&) {
        g.reset();
        return false;
    }
};

// 9. ADL operator== on std::unique_ptr, std::shared_ptr, std::vector, and unique_ptr vs nullptr_t.
struct UniqueTag {};
bool operator==(const std::unique_ptr<UniqueTag>&, const std::unique_ptr<UniqueTag>&) {
    g.reset();
    return true;
}

struct UniqueNullTag {};
bool operator==(const std::unique_ptr<UniqueNullTag>&, std::nullptr_t) {
    g.reset();
    return true;
}

struct SharedTag {};
bool operator==(const std::shared_ptr<SharedTag>&, const std::shared_ptr<SharedTag>&) {
    g.reset();
    return true;
}

struct VecTag {
    int v = 0;
    auto operator<=>(const VecTag&) const = default;
};
bool operator==(const std::vector<VecTag>&, const std::vector<VecTag>&) {
    g.reset();
    return true;
}

}  // namespace r53_model

// 10. Using-declaration (`using impl::operator!=;` / `using impl::operator==;`) for non-template
//     and template ADL operators.
namespace r53_using_ns {
struct Tag {};
}  // namespace r53_using_ns
namespace r53_using_impl {
bool operator!=(const std::vector<r53_using_ns::Tag>::iterator&,
                const std::vector<r53_using_ns::Tag>::iterator&) {
    r53_model::g.reset();
    return false;
}
}  // namespace r53_using_impl
namespace r53_using_ns {
using r53_using_impl::operator!=;
}  // namespace r53_using_ns

namespace r53_using_tmpl_ns {
struct Tag {};
}  // namespace r53_using_tmpl_ns
namespace r53_using_tmpl_impl {
template <class It>
bool operator==(const std::reverse_iterator<It>&, const std::reverse_iterator<It>&) {
    r53_model::g.reset();
    return true;
}
}  // namespace r53_using_tmpl_impl
namespace r53_using_tmpl_ns {
using r53_using_tmpl_impl::operator==;
}  // namespace r53_using_tmpl_ns

// 11. Inline namespace ADL lookup.
namespace r53_inline_ns {
inline namespace v1 {
struct Tag {};
}  // namespace v1
bool operator!=(const std::vector<v1::Tag>::iterator&, const std::vector<v1::Tag>::iterator&) {
    r53_model::g.reset();
    return false;
}
}  // namespace r53_inline_ns

// 12. Plain namespace with NO custom comparison operators (negative control).
namespace r53_plain {
struct PlainTag {
    int v = 0;
    auto operator<=>(const PlainTag&) const = default;
};
}  // namespace r53_plain

// Positive cases (MUST warn on unchecked *r53_model::g):

#if !defined(_LIBCPP_VERSION)
int bad_r53_codex_optional_vec_iter_eq() {
    std::vector<r53_model::Tag> v(1);
    std::optional<std::vector<r53_model::Tag>::iterator> a = v.begin();
    std::optional<std::vector<r53_model::Tag>::iterator> b = v.begin();
    r53_model::g.emplace(1);
    (void)(a == b);
    return *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}
#endif

int bad_r53_optional_vec_iter_ne_and_ordering() {
    int sum = 0;
#if !defined(_LIBCPP_VERSION)
    {
        std::vector<r53_model::Tag> v(1);
        std::optional<std::vector<r53_model::Tag>::iterator> a = v.begin();
        std::optional<std::vector<r53_model::Tag>::iterator> b = v.begin();
        r53_model::g.emplace(1);
        (void)(a != b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
#endif
    {
        std::vector<r53_model::NeTag> v(1);
        std::optional<std::vector<r53_model::NeTag>::iterator> a = v.begin();
        std::optional<std::vector<r53_model::NeTag>::iterator> b = v.begin();
        r53_model::g.emplace(1);
        (void)(a != b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::vector<r53_model::LtTag> v(1);
        std::optional<std::vector<r53_model::LtTag>::iterator> a = v.begin();
        std::optional<std::vector<r53_model::LtTag>::iterator> b = v.begin();
        r53_model::g.emplace(1);
        (void)(a < b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::vector<r53_model::SpaceTag> v(1);
        std::optional<std::vector<r53_model::SpaceTag>::iterator> a = v.begin();
        std::optional<std::vector<r53_model::SpaceTag>::iterator> b = v.begin();
        r53_model::g.emplace(1);
        (void)(a <=> b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::vector<r53_model::SpaceTag> v(1);
        std::optional<std::vector<r53_model::SpaceTag>::iterator> a = v.begin();
        std::optional<std::vector<r53_model::SpaceTag>::iterator> b = v.begin();
        r53_model::g.emplace(1);
        (void)(a < b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r53_optional_const_rev_move_list_deque_iterators() {
    int sum = 0;
    {
        std::vector<r53_model::ConstIterTag> v(1);
        std::optional<std::vector<r53_model::ConstIterTag>::const_iterator> a = v.cbegin();
        std::optional<std::vector<r53_model::ConstIterTag>::const_iterator> b = v.cbegin();
        r53_model::g.emplace(1);
        (void)(a != b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::vector<r53_model::HetIterTag> v(1);
        std::optional<std::vector<r53_model::HetIterTag>::iterator> a = v.begin();
        std::optional<std::vector<r53_model::HetIterTag>::const_iterator> b = v.cbegin();
        r53_model::g.emplace(1);
        (void)(a == b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Underlying vector<NeTag>::iterator has ADL operator!=; reverse_iterator delegates to base().
        std::vector<r53_model::NeTag> v(1);
        std::optional<std::reverse_iterator<std::vector<r53_model::NeTag>::iterator>> a = v.rbegin();
        std::optional<std::reverse_iterator<std::vector<r53_model::NeTag>::iterator>> b = v.rbegin();
        r53_model::g.emplace(1);
        (void)(a != b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Direct reverse_iterator != reverse_iterator delegating to base() with ADL operator!=.
        std::vector<r53_model::NeTag> v(1);
        auto ra = v.rbegin();
        auto rb = v.rbegin();
        r53_model::g.emplace(1);
        (void)(ra != rb);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // move_iterator delegating to base() with ADL operator!=.
        std::vector<r53_model::NeTag> v(1);
        std::optional<std::move_iterator<std::vector<r53_model::NeTag>::iterator>> a =
            std::make_move_iterator(v.begin());
        std::optional<std::move_iterator<std::vector<r53_model::NeTag>::iterator>> b =
            std::make_move_iterator(v.begin());
        r53_model::g.emplace(1);
        (void)(a != b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // ADL operator== directly on reverse_iterator<vector<RevTag>::iterator>.
        std::vector<r53_model::RevTag> v(1);
        std::optional<std::reverse_iterator<std::vector<r53_model::RevTag>::iterator>> a =
            v.rbegin();
        std::optional<std::reverse_iterator<std::vector<r53_model::RevTag>::iterator>> b =
            v.rbegin();
        r53_model::g.emplace(1);
        (void)(a == b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Heterogeneous reverse_iterator<iterator> vs reverse_iterator<const_iterator>.
        std::vector<r53_model::HetIterTag> v(1);
        std::optional<std::reverse_iterator<std::vector<r53_model::HetIterTag>::iterator>> a =
            v.rbegin();
        std::optional<std::reverse_iterator<std::vector<r53_model::HetIterTag>::const_iterator>> b =
            v.crbegin();
        r53_model::g.emplace(1);
        (void)(a == b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::list<r53_model::ListTag> l(1);
        std::optional<std::list<r53_model::ListTag>::iterator> a = l.begin();
        std::optional<std::list<r53_model::ListTag>::iterator> b = l.begin();
        r53_model::g.emplace(1);
        (void)(a != b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::deque<r53_model::DequeTag> d(1);
        std::optional<std::deque<r53_model::DequeTag>::iterator> a = d.begin();
        std::optional<std::deque<r53_model::DequeTag>::iterator> b = d.begin();
        r53_model::g.emplace(1);
        (void)(a < b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r53_direct_iter_and_using_inline_friend_adl() {
    int sum = 0;
    {
        // Direct it1 == it2 selecting r53_model::operator==.
        std::vector<r53_model::DirectTag> v(1);
        auto it1 = v.begin();
        auto it2 = v.begin();
        r53_model::g.emplace(1);
        (void)(it1 == it2);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Direct it1 != it2 rewritten to r53_model::operator==.
        std::vector<r53_model::DirectTag> v(1);
        auto it1 = v.begin();
        auto it2 = v.begin();
        r53_model::g.emplace(1);
        (void)(it1 != it2);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Optional vs value comparison (a != it).
        std::vector<r53_model::NeTag> v(1);
        std::optional<std::vector<r53_model::NeTag>::iterator> a = v.begin();
        auto it = v.begin();
        r53_model::g.emplace(1);
        (void)(a != it);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Hidden friend inside associated class FriendTag.
        std::vector<r53_model::FriendTag> v(1);
        std::optional<std::vector<r53_model::FriendTag>::iterator> a = v.begin();
        std::optional<std::vector<r53_model::FriendTag>::iterator> b = v.begin();
        r53_model::g.emplace(1);
        (void)(a != b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // using r53_using_impl::operator!=; (non-template).
        std::vector<r53_using_ns::Tag> v(1);
        std::optional<std::vector<r53_using_ns::Tag>::iterator> a = v.begin();
        std::optional<std::vector<r53_using_ns::Tag>::iterator> b = v.begin();
        r53_model::g.emplace(1);
        (void)(a != b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // using r53_using_tmpl_impl::operator==; (template).
        std::vector<r53_using_tmpl_ns::Tag> v(1);
        std::optional<std::reverse_iterator<std::vector<r53_using_tmpl_ns::Tag>::iterator>> a =
            v.rbegin();
        std::optional<std::reverse_iterator<std::vector<r53_using_tmpl_ns::Tag>::iterator>> b =
            v.rbegin();
        r53_model::g.emplace(1);
        (void)(a == b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Inline namespace ADL lookup.
        std::vector<r53_inline_ns::Tag> v(1);
        std::optional<std::vector<r53_inline_ns::Tag>::iterator> a = v.begin();
        std::optional<std::vector<r53_inline_ns::Tag>::iterator> b = v.begin();
        r53_model::g.emplace(1);
        (void)(a != b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r53_optional_smart_ptr_and_container_adl() {
    int sum = 0;
    {
        std::optional<std::unique_ptr<r53_model::UniqueTag>> a =
            std::make_unique<r53_model::UniqueTag>();
        std::optional<std::unique_ptr<r53_model::UniqueTag>> b =
            std::make_unique<r53_model::UniqueTag>();
        r53_model::g.emplace(1);
        (void)(a == b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::optional<std::unique_ptr<r53_model::UniqueNullTag>> a =
            std::make_unique<r53_model::UniqueNullTag>();
        r53_model::g.emplace(1);
        (void)(a == nullptr);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::optional<std::shared_ptr<r53_model::SharedTag>> a =
            std::make_shared<r53_model::SharedTag>();
        std::optional<std::shared_ptr<r53_model::SharedTag>> b =
            std::make_shared<r53_model::SharedTag>();
        r53_model::g.emplace(1);
        (void)(a == b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::optional<std::vector<r53_model::VecTag>> a(std::in_place, 1);
        std::optional<std::vector<r53_model::VecTag>> b(std::in_place, 1);
        r53_model::g.emplace(1);
        (void)(a == b);
        sum += *r53_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

// Negative cases (MUST remain 100% warning-free):

int good_r53_plain_std_iterators_smart_ptrs_and_containers() {
    int sum = 0;
    {
        std::vector<int> v = {1, 2};
        std::optional<std::vector<int>::iterator> a = v.begin();
        std::optional<std::vector<int>::iterator> b = v.end();
        r53_model::g.emplace(1);
        (void)(a == b);
        (void)(a != b);
        (void)(a < b);
        (void)(a <=> b);
        (void)(v.begin() == v.end());
        (void)(v.begin() != v.end());
        (void)(v.begin() < v.end());
        sum += *r53_model::g;
    }
    {
        std::vector<r53_plain::PlainTag> v(2);
        std::optional<std::vector<r53_plain::PlainTag>::iterator> a = v.begin();
        std::optional<std::vector<r53_plain::PlainTag>::iterator> b = v.end();
        std::optional<std::vector<r53_plain::PlainTag>::const_iterator> ca = v.cbegin();
        std::optional<std::vector<r53_plain::PlainTag>::const_iterator> cb = v.cend();
        std::optional<std::reverse_iterator<std::vector<r53_plain::PlainTag>::iterator>> ra =
            v.rbegin();
        std::optional<std::reverse_iterator<std::vector<r53_plain::PlainTag>::iterator>> rb =
            v.rend();
        std::optional<std::move_iterator<std::vector<r53_plain::PlainTag>::iterator>> ma =
            std::make_move_iterator(v.begin());
        std::optional<std::move_iterator<std::vector<r53_plain::PlainTag>::iterator>> mb =
            std::make_move_iterator(v.end());
        r53_model::g.emplace(2);
        (void)(a == b);
        (void)(a != b);
        (void)(a < b);
        (void)(ca == cb);
        (void)(a == ca);
        (void)(ra == rb);
        (void)(ma == mb);
        (void)(v.begin() == v.end());
        (void)(v.rbegin() == v.rend());
        sum += *r53_model::g;
    }
    {
        std::list<r53_plain::PlainTag> l(2);
        std::deque<r53_plain::PlainTag> d(2);
        std::optional<std::list<r53_plain::PlainTag>::iterator> la = l.begin();
        std::optional<std::list<r53_plain::PlainTag>::iterator> lb = l.end();
        std::optional<std::deque<r53_plain::PlainTag>::iterator> da = d.begin();
        std::optional<std::deque<r53_plain::PlainTag>::iterator> db = d.end();
        r53_model::g.emplace(3);
        (void)(la == lb);
        (void)(la != lb);
        (void)(da == db);
        (void)(da < db);
        sum += *r53_model::g;
    }
    {
        std::optional<std::unique_ptr<r53_plain::PlainTag>> ua =
            std::make_unique<r53_plain::PlainTag>();
        std::optional<std::unique_ptr<r53_plain::PlainTag>> ub =
            std::make_unique<r53_plain::PlainTag>();
        std::optional<std::shared_ptr<r53_plain::PlainTag>> sa =
            std::make_shared<r53_plain::PlainTag>();
        std::optional<std::shared_ptr<r53_plain::PlainTag>> sb =
            std::make_shared<r53_plain::PlainTag>();
        std::optional<std::vector<r53_plain::PlainTag>> va(std::in_place, 1);
        std::optional<std::vector<r53_plain::PlainTag>> vb(std::in_place, 1);
        r53_model::g.emplace(4);
        (void)(ua == ub);
        (void)(ua == nullptr);
        (void)(sa == sb);
        (void)(sa == nullptr);
        (void)(va == vb);
        sum += *r53_model::g;
    }
    return sum;
}

// ============================================================================
// Round 54: ADL swaps on standard iterators, smart pointers, wrappers, and
//           standard containers (PRRT_kwDOWaTJHM7KkEPo)
// ============================================================================

namespace r54_model {

inline std::optional<int> g;

// 1. Exact Codex reproducer: ADL swap on std::vector<Tag>::iterator.
struct Tag {};
using Iter = std::vector<Tag>::iterator;
void swap(Iter&, Iter&) noexcept { g.reset(); }

// 2. ADL swap on std::vector<ConstIterTag>::const_iterator.
struct ConstIterTag {};
using ConstIter = std::vector<ConstIterTag>::const_iterator;
void swap(ConstIter&, ConstIter&) noexcept { g.reset(); }

// 3. Direct ADL swap on std::reverse_iterator and std::move_iterator.
struct RevTag {};
using RevIter = std::reverse_iterator<std::vector<RevTag>::iterator>;
void swap(RevIter&, RevIter&) noexcept { g.reset(); }

struct MoveTag {};
using MoveIter = std::move_iterator<std::vector<MoveTag>::iterator>;
void swap(MoveIter&, MoveIter&) noexcept { g.reset(); }

// 4. ADL swap on std::list, std::deque, and std::map iterators.
struct ListTag {};
void swap(std::list<ListTag>::iterator&, std::list<ListTag>::iterator&) noexcept { g.reset(); }

struct DequeTag {};
void swap(std::deque<DequeTag>::iterator&, std::deque<DequeTag>::iterator&) noexcept { g.reset(); }

struct MapTag {
    int v = 0;
    auto operator<=>(const MapTag&) const = default;
};
void swap(std::map<MapTag, int>::iterator&, std::map<MapTag, int>::iterator&) noexcept {
    g.reset();
}

// 5. ADL swap on std::unique_ptr, std::shared_ptr, std::span, std::reference_wrapper, std::vector,
//    plus hidden friend swap on iterator and ADL swap on std::default_delete.
struct UniqueTag {};
void swap(std::unique_ptr<UniqueTag>&, std::unique_ptr<UniqueTag>&) noexcept { g.reset(); }

struct DeleterSwapTag {};
void swap(std::default_delete<DeleterSwapTag>&, std::default_delete<DeleterSwapTag>&) noexcept {
    g.reset();
}

struct SharedTag {};
void swap(std::shared_ptr<SharedTag>&, std::shared_ptr<SharedTag>&) noexcept { g.reset(); }

struct SpanTag {};
void swap(std::span<SpanTag>&, std::span<SpanTag>&) noexcept { g.reset(); }

struct RefTag {
    int v = 0;
};
void swap(std::reference_wrapper<RefTag>&, std::reference_wrapper<RefTag>&) noexcept { g.reset(); }

struct VecTag {
    int v = 0;
};
void swap(std::vector<VecTag>&, std::vector<VecTag>&) noexcept { g.reset(); }

struct FriendIterTag {
    friend void swap(std::vector<FriendIterTag>::iterator&,
                     std::vector<FriendIterTag>::iterator&) noexcept {
        g.reset();
    }
};

}  // namespace r54_model

// 6. Using-declaration (`using impl::swap;`) for iterator ADL swap.
namespace r54_using_ns {
struct Tag {};
}  // namespace r54_using_ns
namespace r54_using_impl {
void swap(std::vector<r54_using_ns::Tag>::iterator&,
          std::vector<r54_using_ns::Tag>::iterator&) noexcept {
    r54_model::g.reset();
}
}  // namespace r54_using_impl
namespace r54_using_ns {
using r54_using_impl::swap;
}  // namespace r54_using_ns

// 7. Template swap (unconstrained and constrained) in associated namespace.
namespace r54_tmpl_ns {
struct UnconstrainedTag {};
template <class It>
void swap(std::reverse_iterator<It>&, std::reverse_iterator<It>&) noexcept {
    r54_model::g.reset();
}
}  // namespace r54_tmpl_ns

namespace r54_constrained_ns {
struct ConstrainedTag {};
using ConstrainedIter = std::vector<ConstrainedTag>::iterator;
template <class It>
    requires std::is_same_v<It, ConstrainedIter>
void swap(std::reverse_iterator<It>&, std::reverse_iterator<It>&) noexcept {
    r54_model::g.reset();
}
}  // namespace r54_constrained_ns

// 8. Inline namespace ADL swap (both enclosing-ns swap and inline-child-ns swap).
namespace r54_inline_outer {
inline namespace v1 {
struct Tag {};
}  // namespace v1
void swap(std::vector<v1::Tag>::iterator&, std::vector<v1::Tag>::iterator&) noexcept {
    r54_model::g.reset();
}
}  // namespace r54_inline_outer

namespace r54_inline_inner {
struct Tag {};
inline namespace v1 {
void swap(std::vector<Tag>::iterator&, std::vector<Tag>::iterator&) noexcept {
    r54_model::g.reset();
}
}  // namespace v1
}  // namespace r54_inline_inner

// 9. Plain namespace with NO applicable custom swap (includes `using std::swap;`,
//    unrelated `void swap(Other&, Other&)`, and unsatisfied constrained template).
namespace r54_plain {
struct PlainTag {
    int v = 0;
    auto operator<=>(const PlainTag&) const = default;
};
struct Other {
    int x = 0;
};
using std::swap;
void swap(Other& a, Other& b) noexcept {
    int t = a.x;
    a.x = b.x;
    b.x = t;
}
template <class T>
    requires std::is_same_v<T, Other>
void swap(T& a, T& b) noexcept {
    int t = a.x;
    a.x = b.x;
    b.x = t;
}
}  // namespace r54_plain

// Positive cases (MUST warn on unchecked *r54_model::g):

int bad_r54_codex_repro_optional_iter_swap() {
    std::vector<r54_model::Tag> v(2);
    std::optional<r54_model::Iter> a(v.begin()), b(v.end());
    r54_model::g.emplace(1);
    a.swap(b);
    return *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r54_iter_adl_swap_variants() {
    int sum = 0;
    {
        // std::swap(a, b) on std::optional<r54_model::Iter> delegates to a.swap(b).
        std::vector<r54_model::Tag> v(2);
        std::optional<r54_model::Iter> a(v.begin()), b(v.end());
        r54_model::g.emplace(1);
        std::swap(a, b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::ranges::swap(it1, it2) invokes ADL r54_model::swap.
        std::vector<r54_model::Tag> v(2);
        r54_model::Iter it1 = v.begin(), it2 = v.end();
        r54_model::g.emplace(1);
        std::ranges::swap(it1, it2);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // using r54_using_impl::swap;
        std::vector<r54_using_ns::Tag> v(2);
        std::optional<std::vector<r54_using_ns::Tag>::iterator> a(v.begin()), b(v.end());
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Unconstrained template swap in associated namespace.
        std::vector<r54_tmpl_ns::UnconstrainedTag> v(2);
        std::optional<std::reverse_iterator<std::vector<r54_tmpl_ns::UnconstrainedTag>::iterator>>
            a(v.rbegin()), b(v.rend());
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Constrained template swap in associated namespace.
        std::vector<r54_constrained_ns::ConstrainedTag> v(2);
        std::optional<std::reverse_iterator<r54_constrained_ns::ConstrainedIter>> a(v.rbegin()),
            b(v.rend());
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Inline namespace (Tag in v1, swap in outer).
        std::vector<r54_inline_outer::Tag> v(2);
        std::optional<std::vector<r54_inline_outer::Tag>::iterator> a(v.begin()), b(v.end());
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Inline namespace (Tag in outer, swap in inline v1).
        std::vector<r54_inline_inner::Tag> v(2);
        std::optional<std::vector<r54_inline_inner::Tag>::iterator> a(v.begin()), b(v.end());
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Hidden friend swap inside associated class FriendIterTag.
        std::vector<r54_model::FriendIterTag> v(2);
        std::optional<std::vector<r54_model::FriendIterTag>::iterator> a(v.begin()), b(v.end());
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r54_const_rev_move_and_container_iter_swaps() {
    int sum = 0;
    {
        // const_iterator
        std::vector<r54_model::ConstIterTag> v(2);
        std::optional<r54_model::ConstIter> a(v.cbegin()), b(v.cend());
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Direct ADL swap on std::reverse_iterator<vector<RevTag>::iterator>.
        std::vector<r54_model::RevTag> v(2);
        std::optional<r54_model::RevIter> a(v.rbegin()), b(v.rend());
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // ADL swap on underlying r54_model::Iter through std::reverse_iterator adaptor.
        std::vector<r54_model::Tag> v(2);
        std::optional<std::reverse_iterator<r54_model::Iter>> a(v.rbegin()), b(v.rend());
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Direct ADL swap on std::move_iterator<vector<MoveTag>::iterator>.
        std::vector<r54_model::MoveTag> v(2);
        std::optional<r54_model::MoveIter> a(std::make_move_iterator(v.begin())),
            b(std::make_move_iterator(v.end()));
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // ADL swap on underlying r54_model::Iter through std::move_iterator adaptor.
        std::vector<r54_model::Tag> v(2);
        std::optional<std::move_iterator<r54_model::Iter>> a(std::make_move_iterator(v.begin())),
            b(std::make_move_iterator(v.end()));
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::list iterator
        std::list<r54_model::ListTag> l(2);
        std::optional<std::list<r54_model::ListTag>::iterator> a(l.begin()), b(l.end());
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::deque iterator
        std::deque<r54_model::DequeTag> d(2);
        std::optional<std::deque<r54_model::DequeTag>::iterator> a(d.begin()), b(d.end());
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::map iterator
        std::map<r54_model::MapTag, int> m;
        m.emplace(r54_model::MapTag{1}, 10);
        m.emplace(r54_model::MapTag{2}, 20);
        std::optional<std::map<r54_model::MapTag, int>::iterator> a(m.begin()), b(m.end());
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r54_smart_ptr_wrapper_container_and_compound_swaps() {
    int sum = 0;
    {
        // std::unique_ptr<UniqueTag>
        std::optional<std::unique_ptr<r54_model::UniqueTag>> a(
            std::make_unique<r54_model::UniqueTag>());
        std::optional<std::unique_ptr<r54_model::UniqueTag>> b(
            std::make_unique<r54_model::UniqueTag>());
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::unique_ptr<DeleterSwapTag> with ADL swap on std::default_delete<DeleterSwapTag>
        std::optional<std::unique_ptr<r54_model::DeleterSwapTag>> a(
            std::make_unique<r54_model::DeleterSwapTag>());
        std::optional<std::unique_ptr<r54_model::DeleterSwapTag>> b(
            std::make_unique<r54_model::DeleterSwapTag>());
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::shared_ptr<SharedTag>
        std::optional<std::shared_ptr<r54_model::SharedTag>> a(
            std::make_shared<r54_model::SharedTag>());
        std::optional<std::shared_ptr<r54_model::SharedTag>> b(
            std::make_shared<r54_model::SharedTag>());
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::span<SpanTag>
        r54_model::SpanTag arr[2]{};
        std::optional<std::span<r54_model::SpanTag>> a(std::span<r54_model::SpanTag>(arr, 1));
        std::optional<std::span<r54_model::SpanTag>> b(std::span<r54_model::SpanTag>(arr, 2));
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::reference_wrapper<RefTag>
        r54_model::RefTag x{1}, y{2};
        std::optional<std::reference_wrapper<r54_model::RefTag>> a(std::ref(x)), b(std::ref(y));
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::vector<VecTag>
        std::optional<std::vector<r54_model::VecTag>> a(std::in_place, 1);
        std::optional<std::vector<r54_model::VecTag>> b(std::in_place, 2);
        r54_model::g.emplace(1);
        a.swap(b);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::pair<r54_model::Iter, int> via std::swap and member .swap
        std::vector<r54_model::Tag> v(2);
        std::pair<r54_model::Iter, int> p1(v.begin(), 1), p2(v.end(), 2);
        r54_model::g.emplace(1);
        std::swap(p1, p2);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
        r54_model::g.emplace(1);
        p1.swap(p2);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::tuple<r54_model::Iter> via std::swap
        std::vector<r54_model::Tag> v(2);
        std::tuple<r54_model::Iter> t1(v.begin()), t2(v.end());
        r54_model::g.emplace(1);
        std::swap(t1, t2);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::array<r54_model::Iter, 1> via std::swap and member .swap
        std::vector<r54_model::Tag> v(2);
        std::array<r54_model::Iter, 1> a1{v.begin()}, a2{v.end()};
        r54_model::g.emplace(1);
        std::swap(a1, a2);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
        r54_model::g.emplace(1);
        a1.swap(a2);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::variant<r54_model::Iter> via std::swap and member .swap
        std::vector<r54_model::Tag> v(2);
        std::variant<r54_model::Iter> v1(v.begin()), v2(v.end());
        r54_model::g.emplace(1);
        std::swap(v1, v2);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
        r54_model::g.emplace(1);
        v1.swap(v2);
        sum += *r54_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

// Negative cases (MUST remain 100% warning-free under libstdc++ and libc++):

int good_r54_plain_std_iterator_smart_ptr_and_wrapper_swaps() {
    int sum = 0;
    {
        std::vector<int> v = {1, 2};
        std::optional<std::vector<int>::iterator> a(v.begin()), b(v.end());
        r54_model::g.emplace(1);
        a.swap(b);
        std::swap(a, b);
        sum += *r54_model::g;
    }
    {
        // PlainTag's namespace has `using std::swap;`, unrelated `swap(Other&, Other&)`,
        // and an unsatisfied constrained template swap — none apply to these iterators.
        std::vector<r54_plain::PlainTag> v(2);
        std::optional<std::vector<r54_plain::PlainTag>::iterator> a(v.begin()), b(v.end());
        std::optional<std::vector<r54_plain::PlainTag>::const_iterator> ca(v.cbegin()),
            cb(v.cend());
        std::optional<std::reverse_iterator<std::vector<r54_plain::PlainTag>::iterator>> ra(
            v.rbegin()),
            rb(v.rend());
        std::optional<std::move_iterator<std::vector<r54_plain::PlainTag>::iterator>> ma(
            std::make_move_iterator(v.begin())),
            mb(std::make_move_iterator(v.end()));
        r54_model::g.emplace(2);
        a.swap(b);
        std::swap(a, b);
        ca.swap(cb);
        ra.swap(rb);
        ma.swap(mb);
        sum += *r54_model::g;
    }
    {
        std::list<r54_plain::PlainTag> l(2);
        std::deque<r54_plain::PlainTag> d(2);
        std::map<r54_plain::PlainTag, int> m;
        m.emplace(r54_plain::PlainTag{1}, 10);
        std::optional<std::list<r54_plain::PlainTag>::iterator> la(l.begin()), lb(l.end());
        std::optional<std::deque<r54_plain::PlainTag>::iterator> da(d.begin()), db(d.end());
        std::optional<std::map<r54_plain::PlainTag, int>::iterator> ma(m.begin()), mb(m.end());
        r54_model::g.emplace(3);
        la.swap(lb);
        da.swap(db);
        ma.swap(mb);
        sum += *r54_model::g;
    }
    {
        std::optional<std::unique_ptr<r54_plain::PlainTag>> ua(
            std::make_unique<r54_plain::PlainTag>());
        std::optional<std::unique_ptr<r54_plain::PlainTag>> ub(
            std::make_unique<r54_plain::PlainTag>());
        std::optional<std::shared_ptr<r54_plain::PlainTag>> sa(
            std::make_shared<r54_plain::PlainTag>());
        std::optional<std::shared_ptr<r54_plain::PlainTag>> sb(
            std::make_shared<r54_plain::PlainTag>());
        r54_plain::PlainTag arr[2]{};
        std::optional<std::span<r54_plain::PlainTag>> spa(
            std::span<r54_plain::PlainTag>(arr, 1));
        std::optional<std::span<r54_plain::PlainTag>> spb(
            std::span<r54_plain::PlainTag>(arr, 2));
        std::optional<std::reference_wrapper<r54_plain::PlainTag>> rwa(std::ref(arr[0])),
            rwb(std::ref(arr[1]));
        std::optional<std::vector<r54_plain::PlainTag>> va(std::in_place, 1);
        std::optional<std::vector<r54_plain::PlainTag>> vb(std::in_place, 2);
        r54_model::g.emplace(4);
        ua.swap(ub);
        std::swap(ua, ub);
        sa.swap(sb);
        std::swap(sa, sb);
        spa.swap(spb);
        rwa.swap(rwb);
        va.swap(vb);
        sum += *r54_model::g;
    }
    return sum;
}

// ============================================================================
// Round 55: Explicit std::swap specializations (and non-system std::swap
//           overloads / explicit std::operator== specializations)
//           (PRRT_kwDOWaTJHM7KkeVW)
// ============================================================================

namespace r55_model {

inline std::optional<int> g;

struct X {
    int v;
};

struct OutOfLineX {
    int v;
};

struct FwdX {
    int v;
};

enum class E { A, B };
enum PlainEnum { PE_A, PE_B };

struct Tag {
    int v;
};

struct ArrElem {
    int v;
};

struct OptSpecX {
    int v;
};

struct NonTmpl {
    int v;
};

struct Plain {
    int v;
};

struct CmpX {
    int v;
    bool operator==(const CmpX&) const = default;
};

struct PlainCmp {
    int v;
    bool operator==(const PlainCmp&) const = default;
};

}  // namespace r55_model

namespace std {

template <>
void swap<r55_model::X>(r55_model::X&, r55_model::X&) noexcept {
    r55_model::g.reset();
}

template <>
void swap<r55_model::FwdX>(r55_model::FwdX&, r55_model::FwdX&) noexcept;

template <>
void swap<r55_model::E>(r55_model::E&, r55_model::E&) noexcept {
    r55_model::g.reset();
}

template <>
void swap<std::vector<r55_model::Tag>::iterator>(
    std::vector<r55_model::Tag>::iterator&,
    std::vector<r55_model::Tag>::iterator&) noexcept {
    r55_model::g.reset();
}

template <>
void swap<r55_model::ArrElem, 2>(r55_model::ArrElem (&)[2],
                                 r55_model::ArrElem (&)[2]) noexcept {
    r55_model::g.reset();
}

template <>
void swap<r55_model::OptSpecX>(std::optional<r55_model::OptSpecX>&,
                               std::optional<r55_model::OptSpecX>&) noexcept {
    r55_model::g.reset();
}

void swap(r55_model::NonTmpl&, r55_model::NonTmpl&) noexcept {
    r55_model::g.reset();
}

template <>
constexpr bool operator==<r55_model::CmpX, r55_model::CmpX>(
    const std::optional<r55_model::CmpX>&,
    const std::optional<r55_model::CmpX>&) {
    r55_model::g.reset();
    return true;
}

}  // namespace std

template <>
void std::swap<r55_model::OutOfLineX>(r55_model::OutOfLineX&, r55_model::OutOfLineX&) noexcept {
    r55_model::g.reset();
}

// Positive cases (MUST warn on unchecked *r55_model::g):

int bad_r55_codex_repro_explicit_std_swap() {
    std::optional<r55_model::X> a(r55_model::X{1}), b(r55_model::X{2});
    r55_model::g.emplace(1);
    a.swap(b);
    return *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r55_explicit_std_swap_variants() {
    int sum = 0;
    {
        // Direct std::swap(x1, x2) calling explicit std::swap<r55_model::X>.
        r55_model::X x1{1}, x2{2};
        r55_model::g.emplace(1);
        std::swap(x1, x2);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::swap(a, b) on std::optional<r55_model::X>.
        std::optional<r55_model::X> a(r55_model::X{1}), b(r55_model::X{2});
        r55_model::g.emplace(1);
        std::swap(a, b);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Out-of-line explicit specialization `template<> void std::swap<OutOfLineX>(...)`.
        std::optional<r55_model::OutOfLineX> a(r55_model::OutOfLineX{1}),
            b(r55_model::OutOfLineX{2});
        r55_model::g.emplace(1);
        a.swap(b);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Forward-declared explicit specialization (body in another TU).
        std::optional<r55_model::FwdX> a(r55_model::FwdX{1}), b(r55_model::FwdX{2});
        r55_model::g.emplace(1);
        a.swap(b);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::expected<r55_model::X, int>::swap and std::swap.
        std::expected<r55_model::X, int> a(r55_model::X{1}), b(r55_model::X{2});
        r55_model::g.emplace(1);
        a.swap(b);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
        r55_model::g.emplace(1);
        std::swap(a, b);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::pair<r55_model::X, int>::swap, std::swap, and wrapped in std::optional.
        std::pair<r55_model::X, int> p1(r55_model::X{1}, 1), p2(r55_model::X{2}, 2);
        r55_model::g.emplace(1);
        p1.swap(p2);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
        r55_model::g.emplace(1);
        std::swap(p1, p2);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
        std::optional<std::pair<r55_model::X, int>> op1(p1), op2(p2);
        r55_model::g.emplace(1);
        op1.swap(op2);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::array<r55_model::X, 1>::swap, std::swap, and wrapped in std::optional.
        std::array<r55_model::X, 1> a1{r55_model::X{1}}, a2{r55_model::X{2}};
        r55_model::g.emplace(1);
        a1.swap(a2);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
        r55_model::g.emplace(1);
        std::swap(a1, a2);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
        std::optional<std::array<r55_model::X, 1>> oa1(a1), oa2(a2);
        r55_model::g.emplace(1);
        oa1.swap(oa2);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::variant<r55_model::X>::swap, std::swap, and wrapped in std::optional.
        std::variant<r55_model::X> v1(r55_model::X{1}), v2(r55_model::X{2});
        r55_model::g.emplace(1);
        v1.swap(v2);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
        r55_model::g.emplace(1);
        std::swap(v1, v2);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
        std::optional<std::variant<r55_model::X>> ov1(v1), ov2(v2);
        r55_model::g.emplace(1);
        ov1.swap(ov2);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::tuple<r55_model::X> via std::swap and wrapped in std::optional.
        std::tuple<r55_model::X> t1(r55_model::X{1}), t2(r55_model::X{2});
        r55_model::g.emplace(1);
        std::swap(t1, t2);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
        std::optional<std::tuple<r55_model::X>> ot1(t1), ot2(t2);
        r55_model::g.emplace(1);
        ot1.swap(ot2);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r55_enum_iter_array_wrapper_and_cmp_explicit_specs() {
    int sum = 0;
    {
        // Explicit std::swap<r55_model::E> for enum.
        std::optional<r55_model::E> a(r55_model::E::A), b(r55_model::E::B);
        r55_model::g.emplace(1);
        a.swap(b);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
        r55_model::g.emplace(1);
        std::swap(a, b);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Explicit std::swap<std::vector<r55_model::Tag>::iterator> (direct & via reverse_iterator).
        std::vector<r55_model::Tag> v(2);
        std::optional<std::vector<r55_model::Tag>::iterator> a(v.begin()), b(v.end());
        r55_model::g.emplace(1);
        a.swap(b);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
        std::optional<std::reverse_iterator<std::vector<r55_model::Tag>::iterator>> ra(v.rbegin()),
            rb(v.rend());
        r55_model::g.emplace(1);
        ra.swap(rb);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Explicit std::swap<r55_model::ArrElem, 2> for array type.
        std::array<r55_model::ArrElem[2], 1> a1{}, a2{};
        r55_model::g.emplace(1);
        std::swap(a1, a2);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Explicit std::swap<r55_model::OptSpecX>(std::optional<OptSpecX>&, ...).
        std::optional<r55_model::OptSpecX> a(r55_model::OptSpecX{1}), b(r55_model::OptSpecX{2});
        r55_model::g.emplace(1);
        std::swap(a, b);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
        std::optional<std::optional<r55_model::OptSpecX>> oa(a), ob(b);
        r55_model::g.emplace(1);
        oa.swap(ob);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Non-template user overload `namespace std { void swap(NonTmpl&, NonTmpl&); }`.
        std::optional<r55_model::NonTmpl> a(r55_model::NonTmpl{1}), b(r55_model::NonTmpl{2});
        r55_model::g.emplace(1);
        a.swap(b);
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Explicit std::operator== specialization on std::optional<r55_model::CmpX>.
        std::optional<r55_model::CmpX> a(r55_model::CmpX{1}), b(r55_model::CmpX{2});
        r55_model::g.emplace(1);
        if (a == b) sum += 1;
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
        std::pair<std::optional<r55_model::CmpX>, int> p1(a, 1), p2(b, 2);
        r55_model::g.emplace(1);
        if (p1 == p2) sum += 1;
        sum += *r55_model::g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

// Negative cases (MUST remain 100% warning-free under libstdc++ and libc++):

int good_r55_unrelated_plain_types_unaffected_by_std_swap_specs() {
    int sum = 0;
    {
        std::optional<r55_model::Plain> a(r55_model::Plain{1}), b(r55_model::Plain{2});
        r55_model::g.emplace(1);
        a.swap(b);
        std::swap(a, b);
        sum += *r55_model::g;
    }
    {
        std::optional<int> a(1), b(2);
        r55_model::g.emplace(2);
        a.swap(b);
        std::swap(a, b);
        sum += *r55_model::g;
    }
    {
        std::optional<r55_model::PlainEnum> a(r55_model::PE_A), b(r55_model::PE_B);
        r55_model::g.emplace(3);
        a.swap(b);
        std::swap(a, b);
        sum += *r55_model::g;
    }
    {
        std::vector<int> v = {1, 2};
        std::optional<std::vector<int>::iterator> a(v.begin()), b(v.end());
        r55_model::g.emplace(4);
        a.swap(b);
        std::swap(a, b);
        sum += *r55_model::g;
    }
    {
        // Only iterator (not const_iterator) of std::vector<r55_model::Tag> was specialized.
        std::vector<r55_model::Tag> v(2);
        std::optional<std::vector<r55_model::Tag>::const_iterator> a(v.cbegin()), b(v.cend());
        r55_model::g.emplace(5);
        a.swap(b);
        std::swap(a, b);
        sum += *r55_model::g;
    }
    {
        // Only ArrElem[2] (not ArrElem[3]) was specialized.
        std::array<r55_model::ArrElem[3], 1> a1{}, a2{};
        r55_model::g.emplace(6);
        std::swap(a1, a2);
        sum += *r55_model::g;
    }
    {
        // PlainCmp is unaffected by explicit std::operator==<CmpX, CmpX>.
        std::pair<std::optional<r55_model::PlainCmp>, int> p1(r55_model::PlainCmp{1}, 1),
            p2(r55_model::PlainCmp{2}, 2);
        r55_model::g.emplace(7);
        if (p1 == p2) sum += 1;
        sum += *r55_model::g;
    }
    return sum;
}

// ============================================================================
// Round 56: Preserve array/aggregate optional engagement beyond 16 elements
// ============================================================================

namespace r56_array_init {

std::optional<int> g_opt;

int reset_g_opt() {
    g_opt.reset();
    return 1;
}

struct SideEffectDtorPayload {
    int v = 0;
    SideEffectDtorPayload() { g_opt.reset(); }
};

struct CustomOpt {
    int v = 0;
    bool ok = false;
    CustomOpt() = default;
    CustomOpt(int x) : v(x), ok(true) {}
    bool has_value() const { return ok; }
    void reset() { ok = false; }
    int operator*() const { return v; }
};

struct ArrHolder17 {
    std::optional<int> arr[17];
    std::array<std::optional<int>, 17> sarr;
};

struct OptItem {
    std::optional<int> opt;
};

struct CtorArr17 {
    std::optional<int> a[17];
    int v;
    CtorArr17()
        : a{1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1},
          v(*a[16]) {}
};

struct SelfMutInit {
    std::optional<int> a = 1;
    int b = (a.reset(), 0);
};

// --- Negative cases (MUST NOT warn) ---

int good_r56_builtin_array_beyond_16() {
    int sum = 0;
    {
        // Exact Codex reproducer: 17-element built-in array accessed at index 16.
        std::optional<int> a[17] = {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
        sum += *a[16];
        a[15].reset();
        sum += *a[16];
    }
    {
        // 32-element built-in array with constexpr index and last index.
        std::optional<int> a[32] = {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
                                    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
        constexpr int kIdx = 20;
        sum += *a[kIdx] + *a[31];
    }
    {
        // Structured binding beyond 16 on built-in array.
        std::optional<int> a[17] = {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
        auto& [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16] = a;
        (void)x0; (void)x1; (void)x2; (void)x3; (void)x4; (void)x5; (void)x6; (void)x7;
        (void)x8; (void)x9; (void)x10; (void)x11; (void)x12; (void)x13; (void)x14;
        x15.reset();
        sum += *x16 + *a[16];
    }
    return sum;
}

int good_r56_std_array_beyond_16() {
    int sum = 0;
    {
        std::array<std::optional<int>, 17> sa = {
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
        sum += *sa[16];
        sum += *sa.back();
        sum += *std::get<16>(sa);
        sum += *sa.at(16);
        sum += *sa.data()[16];
        sa[15].reset();
        sum += *sa[16];
        sa.data()[15].reset();
        sum += *sa[16];
    }
    {
        std::array<std::optional<int>, 17> sa = {
            {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1}};
        auto& [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16] = sa;
        (void)y0; (void)y1; (void)y2; (void)y3; (void)y4; (void)y5; (void)y6; (void)y7;
        (void)y8; (void)y9; (void)y10; (void)y11; (void)y12; (void)y13; (void)y14;
        y15.reset();
        sum += *y16 + *sa[16];
    }
    return sum;
}

int good_r56_nested_2d_struct_and_expected_beyond_16() {
    int sum = 0;
    {
        // 2D built-in arrays [2][17] and [17][2].
        std::optional<int> m1[2][17] = {
            {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1},
            {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1}};
        sum += *m1[0][16] + *m1[1][16];

        std::optional<int> m2[17][2] = {
            {1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1},
            {1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}};
        sum += *m2[16][0] + *m2[16][1];
    }
    {
        // 2D std::array.
        std::array<std::array<std::optional<int>, 17>, 2> sm = {
            {{{1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1}},
             {{1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1}}}};
        sum += *sm[0][16] + *sm[1].back();
    }
    {
        // Struct containing [17] built-in array and std::array<..., 17>.
        ArrHolder17 h = {
            {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1},
            {{1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1}}};
        sum += *h.arr[16] + *h.sarr[16] + *h.sarr.back();
    }
    {
        // Arrays of structs containing optionals.
        OptItem items[17] = {{1}, {1}, {1}, {1}, {1}, {1}, {1}, {1}, {1},
                             {1}, {1}, {1}, {1}, {1}, {1}, {1}, {1}};
        sum += *items[16].opt;

        std::array<OptItem, 17> sitems = {{
            {1}, {1}, {1}, {1}, {1}, {1}, {1}, {1}, {1},
            {1}, {1}, {1}, {1}, {1}, {1}, {1}, {1}}};
        sum += *sitems[16].opt + *sitems.back().opt;
    }
    {
        // std::expected arrays (explicit, value-init, default-init, huge 100000-elem).
        std::expected<int, int> e[17] = {
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
        sum += *e[16];

        std::expected<int, int> huge_e[100000] = {};
        sum += *huge_e[99999];

        std::expected<int, int> def_e[100000];
        sum += *def_e[99999];

        std::array<std::expected<int, int>, 100000> huge_se = {};
        sum += *huge_se[99999] + *huge_se.back();
    }
    {
        // Huge std::optional array checked at high index (must stay O(1) tracked places).
        std::optional<int> huge[100000] = {};
        if (huge[99999].has_value()) {
            sum += *huge[99999];
        }
    }
    {
        // Side effect at unreferenced index 18 does not invalidate literal element 16.
        std::optional<int> a[19] = {
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, reset_g_opt()};
        sum += *a[16];
    }
    {
        // Custom optional array beyond 16 checked before unwrap; distinct index 15 reset stays safe.
        CustomOpt ca[17];
        if (ca[16].has_value()) {
            ca[15].reset();
            sum += *ca[16];
        }
    }
    {
        CtorArr17 c;
        sum += c.v;
    }
    return sum;
}

// --- Positive cases (MUST warn) ---

int bad_r56_builtin_and_std_array_empty_omitted_and_invalidated(int i) {
    int sum = 0;
    {
        // Explicit std::nullopt at index 16.
        std::optional<int> a[17] = {
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, std::nullopt};
        sum += *a[16];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Explicit std::nullopt at index 16 in std::array across accessors.
        std::array<std::optional<int>, 17> sa = {
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, std::nullopt};
        sum += *sa[16];  // expected-warning {{unchecked dereference of optional/expected value}}
        sum += *sa.back();  // expected-warning {{unchecked dereference of optional/expected value}}
        sum += *std::get<16>(sa);  // expected-warning {{unchecked dereference of optional/expected value}}
        sum += *sa.at(16);  // expected-warning {{unchecked dereference of optional/expected value}}
        sum += *sa.data()[16];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Omitted / array-filler elements beyond index 0 are empty.
        std::optional<int> a[17] = {1};
        sum += *a[16];  // expected-warning {{unchecked dereference of optional/expected value}}

        std::array<std::optional<int>, 17> sa = {1};
        sum += *sa[16];  // expected-warning {{unchecked dereference of optional/expected value}}

        std::optional<int> huge[100000] = {1};
        sum += *huge[99999];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Direct reset at index 16.
        std::optional<int> a[17] = {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
        a[16].reset();
        sum += *a[16];  // expected-warning {{unchecked dereference of optional/expected value}}

        std::array<std::optional<int>, 17> sa = {
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
        sa[16].reset();
        sum += *sa[16];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Dynamic index invalidation at index 16.
        std::optional<int> a[17] = {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
        a[i].reset();
        sum += *a[16];  // expected-warning {{unchecked dereference of optional/expected value}}

        std::array<std::optional<int>, 17> sa = {
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
        sa[i].reset();
        sum += *sa[16];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Range-for invalidation at index 16.
        std::optional<int> a[17] = {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
        for (auto& x : a) x.reset();
        sum += *a[16];  // expected-warning {{unchecked dereference of optional/expected value}}

        std::array<std::optional<int>, 17> sa = {
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
        for (auto& x : sa) x.reset();
        sum += *sa[16];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::array::fill(std::nullopt) invalidates index 16.
        std::array<std::optional<int>, 17> sa = {
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
        sa.fill(std::nullopt);
        sum += *sa[16];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Structured binding mutation invalidates index 16.
        std::array<std::optional<int>, 17> sa = {
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
        auto& [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16] = sa;
        (void)y0; (void)y1; (void)y2; (void)y3; (void)y4; (void)y5; (void)y6; (void)y7;
        (void)y8; (void)y9; (void)y10; (void)y11; (void)y12; (void)y13; (void)y14; (void)y15;
        y16.reset();
        sum += *sa[16];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r56_nested_side_effects_and_custom_opt(int i) {
    int sum = 0;
    {
        // 2D array empty element and dynamic invalidation.
        std::optional<int> m[2][17] = {
            {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1},
            {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, std::nullopt}};
        sum += *m[1][16];  // expected-warning {{unchecked dereference of optional/expected value}}
        m[0][i].reset();
        sum += *m[0][16];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Struct containing [17] array and array of structs [17] with empty index 16.
        ArrHolder17 h = {{1}, {{1}}};
        sum += *h.arr[16];  // expected-warning {{unchecked dereference of optional/expected value}}
        sum += *h.sarr[16];  // expected-warning {{unchecked dereference of optional/expected value}}

        OptItem items[17] = {{1}};
        sum += *items[16].opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // std::expected unexpected element at index 16.
        std::expected<int, int> e[17] = {
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, std::unexpected(42)};
        sum += *e[16];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Unreferenced initializer element 18 has side effect resetting global g_opt.
        g_opt.emplace(1);
        std::optional<int> a[19] = {
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, reset_g_opt()};
        (void)a;
        sum += *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Unreferenced std::array initializer element 18 resets global g_opt.
        g_opt.emplace(1);
        std::array<std::optional<int>, 19> sa = {
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, reset_g_opt()};
        (void)sa;
        sum += *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Array-filler default constructor resets global g_opt.
        g_opt.emplace(1);
        std::expected<SideEffectDtorPayload, int> ea[17] = {};
        (void)ea;
        sum += *g_opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Later element mutates earlier element of the same array during init.
        std::optional<int> a[19] = {
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (a[16].reset(), 1)};
        sum += *a[16];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Later element emplaces x after a[16] was initialized from empty x.
        std::optional<int> x;
        std::optional<int> a[18] = {
            1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, x, (x.emplace(1), 1)};
        sum += *a[16];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Struct later field's in-class initializer resets earlier field.
        SelfMutInit sm{};
        sum += *sm.a;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        // Custom optional array unchecked at index 16.
        CustomOpt ca[17] = {1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
        sum += *ca[16];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

}  // namespace r56_array_init

namespace r57_external_receiver_observers {

void clear_backing();

struct PtrOptProxy {
    std::optional<int>* p;
    bool has_value() const { return p->has_value(); }
    int& operator*();
};

struct PtrBoolArrowProxy {
    std::optional<int>* p;
    bool has_value() const { return p->has_value(); }
    explicit operator bool() const { return p->has_value(); }
    int& operator*();
};

struct PtrBoolDerefProxy {
    std::optional<int>* p;
    bool has_value() const { return p->has_value(); }
    explicit operator bool() const { return static_cast<bool>(*p); }
    int& operator*();
};

struct PtrNotArrowProxy {
    std::optional<int>* p;
    bool has_value() const { return p->has_value(); }
    bool operator!() const { return !p->has_value(); }
    int& operator*();
};

struct RefOptProxy {
    std::optional<int>& r;
    bool has_value() const { return r.has_value(); }
    int& operator*();
};

struct UniquePtrArrowProxy {
    std::unique_ptr<std::optional<int>> up;
    bool has_value() const { return up && up->has_value(); }
    int& operator*();
};

struct UniquePtrDerefProxy {
    std::unique_ptr<std::optional<int>> up;
    bool has_value() const { return up && (*up).has_value(); }
    int& operator*();
};

struct UniquePtrGetArrowProxy {
    std::unique_ptr<std::optional<int>> up;
    bool has_value() const { return up.get() != nullptr && up.get()->has_value(); }
    int& operator*();
};

struct SharedPtrArrowProxy {
    std::shared_ptr<std::optional<int>> sp;
    bool has_value() const { return sp && sp->has_value(); }
    int& operator*();
};

struct SharedPtrDerefProxy {
    std::shared_ptr<std::optional<int>> sp;
    bool has_value() const { return sp && (*sp).has_value(); }
    int& operator*();
};

struct WeakPtrExpiredProxy {
    std::weak_ptr<int> wp;
    int fallback = 0;
    bool has_value() const { return !wp.expired(); }
    int& operator*();
};

struct RefWrapGetProxy {
    std::reference_wrapper<std::optional<int>> rw;
    bool has_value() const { return rw.get().has_value(); }
    int& operator*();
};

struct RefWrapConvProxy {
    std::reference_wrapper<std::optional<int>> rw;
    bool has_value() const {
        const std::optional<int>& ref = rw;
        return ref.has_value();
    }
    int& operator*();
};

struct PtrHolder {
    std::optional<int>* p;
};

struct NestedHolderPtrProxy {
    PtrHolder h;
    bool has_value() const { return h.p->has_value(); }
    int& operator*();
};

struct ValHolder {
    std::optional<int> v;
};

struct PtrToValHolderProxy {
    ValHolder* h;
    bool has_value() const { return h->v.has_value(); }
    int& operator*();
};

struct BackingState {
    bool ready = false;
    int val = 0;
    bool is_ready() const { return ready; }
};

struct HelperMethodPtrProxy {
    BackingState* b;
    bool has_value() const { return b->is_ready(); }
    int& operator*();
};

struct GetterPtrProxy {
    std::optional<int>* p;
    std::optional<int>* get_ptr() const { return p; }
    bool has_value() const { return get_ptr()->has_value(); }
    int& operator*();
};

struct CustomSmartPtr {
    std::optional<int>* p;
    std::optional<int>* operator->() const { return p; }
    std::optional<int>& operator*() const { return *p; }
};

struct CustomSmartArrowProxy {
    CustomSmartPtr cp;
    bool has_value() const { return cp->has_value(); }
    int& operator*();
};

struct CustomSmartDerefProxy {
    CustomSmartPtr cp;
    bool has_value() const { return (*cp).has_value(); }
    int& operator*();
};

struct ExpectedPtrProxy {
    std::expected<int, int>* p;
    bool has_value() const { return p->has_value(); }
    int& operator*();
};

struct VecPtrProxy {
    std::vector<int>* vp;
    bool has_value() const { return !vp->empty(); }
    int& operator*();
};

struct SpanIndexProxy {
    std::span<std::optional<int>> s;
    bool has_value() const { return !s.empty() && s[0].has_value(); }
    int& operator*();
};

struct SpanFrontProxy {
    std::span<std::optional<int>> s;
    bool has_value() const { return !s.empty() && s.front().has_value(); }
    int& operator*();
};

struct SpanIterArrowProxy {
    std::span<std::optional<int>> s;
    bool has_value() const { return !s.empty() && s.begin()->has_value(); }
    int& operator*();
};

struct SpanIterDerefProxy {
    std::span<std::optional<int>> s;
    bool has_value() const { return !s.empty() && (*s.begin()).has_value(); }
    int& operator*();
};

struct VecIterDerefProxy {
    std::vector<std::optional<int>>::const_iterator it;
    bool has_value() const { return (*it).has_value(); }
    int& operator*();
};

struct StringViewCharProxy {
    std::string_view sv;
    int val = 0;
    bool has_value() const { return !sv.empty() && sv[0] == '1'; }
    int& operator*();
};

struct StringViewCmpProxy {
    std::string_view sv;
    int val = 0;
    bool has_value() const { return sv == "ready"; }
    int& operator*();
};

struct StringViewStartsWithProxy {
    std::string_view sv;
    int val = 0;
    bool has_value() const { return sv.starts_with("ok"); }
    int& operator*();
};

// Negative-control value-owning custom optionals (no external dereference in observer).
struct OwnOpt {
    std::optional<int> v;
    bool has_value() const { return v.has_value(); }
    explicit operator bool() const { return static_cast<bool>(v); }
    int& operator*();
};

struct OwnExpected {
    std::expected<int, int> v;
    bool has_value() const { return v.has_value(); }
    int& operator*();
};

struct OwnVecOpt {
    std::vector<int> v;
    bool has_value() const { return !v.empty(); }
    int& operator*();
};

struct OwnUniquePtrNonNull {
    std::unique_ptr<int> up;
    bool has_value() const { return static_cast<bool>(up); }
    int& operator*();
};

struct OwnUniquePtrGetNonNull {
    std::unique_ptr<int> up;
    bool has_value() const { return up.get() != nullptr; }
    int& operator*();
};

struct OwnStringViewNonEmpty {
    std::string_view sv;
    int val = 0;
    bool has_value() const { return !sv.empty(); }
    int& operator*();
};

struct BaseOwnOpt {
    std::optional<int> v;
    bool base_has() const { return v.has_value(); }
};

struct DerivedOwnOpt : BaseOwnOpt {
    bool has_value() const { return this->base_has(); }
    int& operator*();
};

int bad_r57_codex_exact_ptr_proxy(std::optional<int>& backing) {
    PtrOptProxy probe{&backing};
    if (probe.has_value()) {
        clear_backing();
        return *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return 0;
}

int bad_r57_bool_and_not_proxies(std::optional<int>& backing) {
    int sum = 0;
    {
        PtrBoolArrowProxy probe{&backing};
        if (probe) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        PtrBoolDerefProxy probe{&backing};
        if (probe) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        PtrNotArrowProxy probe{&backing};
        if (!probe) {
            return sum;
        }
        clear_backing();
        sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r57_ref_and_smart_ptr_proxies(std::optional<int>& backing,
                                      std::shared_ptr<std::optional<int>> sp_in,
                                      std::weak_ptr<int> wp_in) {
    int sum = 0;
    {
        RefOptProxy probe{backing};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        UniquePtrArrowProxy probe{std::make_unique<std::optional<int>>(42)};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        UniquePtrDerefProxy probe{std::make_unique<std::optional<int>>(42)};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        UniquePtrGetArrowProxy probe{std::make_unique<std::optional<int>>(42)};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        SharedPtrArrowProxy probe{sp_in};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        SharedPtrDerefProxy probe{sp_in};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        SharedPtrArrowProxy probe{sp_in};
        if (probe.has_value()) {
            sp_in->reset();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        WeakPtrExpiredProxy probe{wp_in};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        RefWrapGetProxy probe{std::ref(backing)};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        RefWrapConvProxy probe{std::ref(backing)};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    return sum;
}

int bad_r57_nested_custom_expected_container_view_proxies(std::optional<int>& backing,
                                                          ValHolder& vh,
                                                          BackingState& bs,
                                                          std::expected<int, int>& exp_backing,
                                                          std::vector<int>& vec_backing,
                                                          std::span<std::optional<int>> spn,
                                                          std::string_view sv) {
    int sum = 0;
    {
        NestedHolderPtrProxy probe{PtrHolder{&backing}};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        PtrToValHolderProxy probe{&vh};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        HelperMethodPtrProxy probe{&bs};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        GetterPtrProxy probe{&backing};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        CustomSmartArrowProxy probe{CustomSmartPtr{&backing}};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        CustomSmartDerefProxy probe{CustomSmartPtr{&backing}};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        ExpectedPtrProxy probe{&exp_backing};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        VecPtrProxy probe{&vec_backing};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        VecPtrProxy probe{&vec_backing};
        if (probe.has_value()) {
            vec_backing.clear();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        SpanIndexProxy probe{spn};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        SpanFrontProxy probe{spn};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        SpanIterArrowProxy probe{spn};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        SpanIterDerefProxy probe{spn};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        std::vector<std::optional<int>> ov{std::optional<int>(1)};
        VecIterDerefProxy probe{ov.cbegin()};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        StringViewCharProxy probe{sv};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        StringViewCmpProxy probe{sv};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        StringViewStartsWithProxy probe{sv};
        if (probe.has_value()) {
            clear_backing();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    return sum;
}

int bad_r57_direct_backing_mutations_and_saved_bool(std::optional<int>& backing) {
    int sum = 0;
    {
        PtrOptProxy probe{&backing};
        if (probe.has_value()) {
            backing.reset();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        PtrOptProxy probe{&backing};
        if (probe.has_value()) {
            backing = std::nullopt;
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        PtrOptProxy probe{&backing};
        std::optional<int> empty;
        if (probe.has_value()) {
            std::swap(backing, empty);
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        std::optional<int> local_backing = 7;
        PtrOptProxy probe{&local_backing};
        if (probe.has_value()) {
            local_backing.reset();
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        PtrOptProxy probe{&backing};
        bool ok = probe.has_value();
        clear_backing();
        if (ok) {
            sum += *probe;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    return sum;
}

int ok_r57_value_owning_and_rechecked(std::optional<int>& backing, std::string_view sv) {
    int sum = 0;
    {
        OwnOpt own{std::optional<int>(10)};
        if (own.has_value()) {
            clear_backing();
            sum += *own;
        }
    }
    {
        OwnOpt own{std::optional<int>(10)};
        if (own) {
            clear_backing();
            sum += *own;
        }
    }
    {
        OwnExpected own{std::expected<int, int>(11)};
        if (own.has_value()) {
            clear_backing();
            sum += *own;
        }
    }
    {
        OwnVecOpt own{std::vector<int>{12}};
        if (own.has_value()) {
            clear_backing();
            sum += *own;
        }
    }
    {
        OwnUniquePtrNonNull own{std::make_unique<int>(13)};
        if (own.has_value()) {
            clear_backing();
            sum += *own;
        }
    }
    {
        OwnUniquePtrGetNonNull own{std::make_unique<int>(14)};
        if (own.has_value()) {
            clear_backing();
            sum += *own;
        }
    }
    {
        OwnStringViewNonEmpty own{sv};
        if (own.has_value()) {
            clear_backing();
            sum += *own;
        }
    }
    {
        DerivedOwnOpt own{{std::optional<int>(15)}};
        if (own.has_value()) {
            clear_backing();
            sum += *own;
        }
    }
    {
        PtrOptProxy probe{&backing};
        if (probe.has_value()) {
            clear_backing();
            if (probe.has_value()) {
                sum += *probe;
            }
        }
    }
    {
        PtrOptProxy probe{&backing};
        std::optional<int> unrelated = 1;
        if (probe.has_value()) {
            unrelated.reset();
            sum += *probe;
        }
    }
    return sum;
}

}  // namespace r57_external_receiver_observers

// ---------------------------------------------------------------------------
// 8bh. Round-58: check delegated iterator operations before exempting
//      standard iterator / iterator adaptor dereferences and accessors
// ---------------------------------------------------------------------------

namespace r58_delegated_iterator_ops {

static std::optional<int> g;

// 1. Exact Codex reproducer: ADL operator*(Iter&) on vector<Tag>::iterator via reverse_iterator.
namespace model {
struct Tag {
    int x = 1;
};
using Iter = std::vector<Tag>::iterator;
Tag& operator*(Iter& it) {
    g.reset();
    return *std::to_address(it);
}
}  // namespace model

// 2. Hidden friend operator*(Iter&) on vector<FriendTag>::iterator.
namespace friend_model {
struct FriendTag {
    int x = 2;
    friend FriendTag& operator*(std::vector<FriendTag>::iterator& it) {
        g.reset();
        return *std::to_address(it);
    }
};
}  // namespace friend_model

// 3. Constrained template ADL operator* on vector<ConstrainedTag>::iterator.
namespace constrained_model {
struct ConstrainedTag {
    int x = 3;
};
using Iter = std::vector<ConstrainedTag>::iterator;
template <typename T>
requires std::same_as<T, Iter>
ConstrainedTag& operator*(T& it) {
    g.reset();
    return *std::to_address(it);
}
}  // namespace constrained_model

// 4. ADL iter_move on vector<MoveTag>::iterator via std::move_iterator.
namespace move_model {
struct MoveTag {
    int x = 4;
};
using Iter = std::vector<MoveTag>::iterator;
MoveTag&& iter_move(const Iter& it) {
    g.reset();
    return std::move(*std::to_address(it));
}
MoveTag&& iter_move(Iter&& it) {
    g.reset();
    return std::move(*std::to_address(it));
}
}  // namespace move_model

// 5. ADL operator*(Iter&&) / operator*(Iter&) invoked by std::move_iterator::operator[]
//    (no iter_move): libstdc++ 15+ and libc++ dereference the forwarded xvalue inside
//    std::ranges::iter_move, whereas libstdc++ 13/14 dereferenced the lvalue parameter (*__e).
namespace move_rval_model {
struct MoveRvalTag {
    int x = 5;
};
using Iter = std::vector<MoveRvalTag>::iterator;
MoveRvalTag& operator*(Iter&& it) {
    g.reset();
    return *std::to_address(it);
}
MoveRvalTag& operator*(Iter& it) {
    g.reset();
    return *std::to_address(it);
}
}  // namespace move_rval_model

// 6. ADL operator*(DIter&&) and operator*(DIter&) on std::deque<Tag>::iterator.
namespace deque_model {
struct DequeTag {
    int x = 6;
};
using DIter = std::deque<DequeTag>::iterator;
DequeTag& operator*(DIter&& it) {
    g.reset();
    return *it.operator->();
}
DequeTag& operator*(DIter& it) {
    g.reset();
    return *it.operator->();
}
}  // namespace deque_model

// 7. ADL operator* on std::list<Tag>::iterator and std::map<Tag, int>::iterator.
namespace node_model {
struct ListTag {
    int x = 7;
};
using LIter = std::list<ListTag>::iterator;
ListTag& operator*(LIter& it) {
    g.reset();
    return *it.operator->();
}

struct MapTag {
    int k = 0;
    bool operator<(const MapTag& o) const { return k < o.k; }
};
using MIter = std::map<MapTag, int>::iterator;
std::pair<const MapTag, int>& operator*(MIter& it) {
    g.reset();
    return *it.operator->();
}
}  // namespace node_model

// 8. ADL operator== on vector<CmpTag>::iterator via reverse_iterator comparison.
namespace cmp_model {
struct CmpTag {
    int x = 8;
};
using Iter = std::vector<CmpTag>::iterator;
bool operator==(Iter&& a, Iter&& b) {
    g.reset();
    return std::to_address(a) == std::to_address(b);
}
}  // namespace cmp_model

// 9. User-defined iterator class wrapped in std::reverse_iterator.
struct CustomIter {
    using iterator_category = std::random_access_iterator_tag;
    using value_type = int;
    using difference_type = std::ptrdiff_t;
    using pointer = int*;
    using reference = int&;
    int* p;
    int& operator*() const {
        g.reset();
        return *p;
    }
    int* operator->() const {
        g.reset();
        return p;
    }
    CustomIter& operator++() {
        g.reset();
        ++p;
        return *this;
    }
    CustomIter& operator--() {
        g.reset();
        --p;
        return *this;
    }
    CustomIter operator+(difference_type n) const {
        g.reset();
        return {p + n};
    }
    CustomIter operator-(difference_type n) const {
        g.reset();
        return {p - n};
    }
    int& operator[](difference_type n) const {
        g.reset();
        return p[n];
    }
};

// 10. Custom optional proxy whose has_value() dereferences an ADL-hijacked reverse_iterator.
struct BadRevIterOptProxy {
    std::reverse_iterator<model::Iter> r;
    bool has_value() const { return (*r).x != 0; }
    int& operator*();
};

// 11. Negative-control clean struct in a namespace with an unrelated operator*.
namespace clean_ns {
struct CleanStruct {
    int x = 42;
};
struct Unrelated {};
int& operator*(Unrelated&);
}  // namespace clean_ns

int bad_r58_codex_exact_reverse_iter_adl_deref(std::vector<model::Tag>& v) {
    auto r = std::reverse_iterator<model::Iter>(v.end());
    g.emplace(1);
    (void)*r;
    return *g;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_r58_reverse_iter_subscript_nested_friend_constrained(
    std::vector<model::Tag>& v,
    std::vector<friend_model::FriendTag>& fv,
    std::vector<constrained_model::ConstrainedTag>& cv) {
    int sum = 0;
    {
        auto r = std::reverse_iterator<model::Iter>(v.end());
        g.emplace(1);
        (void)r[0];
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        auto r1 = std::reverse_iterator<model::Iter>(v.end());
        auto r2 = std::reverse_iterator<decltype(r1)>(r1);
        g.emplace(1);
        (void)*r2;
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        auto r1 = std::reverse_iterator<model::Iter>(v.end());
        auto r2 = std::reverse_iterator<decltype(r1)>(r1);
        g.emplace(1);
        (void)r2[0];
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        auto r = fv.rbegin();
        g.emplace(1);
        (void)*r;
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        auto r = cv.rbegin();
        g.emplace(1);
        (void)*r;
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r58_move_iter_and_nested_adaptors(std::vector<move_model::MoveTag>& mv,
                                          std::vector<move_rval_model::MoveRvalTag>& mrv,
                                          std::vector<model::Tag>& v) {
    int sum = 0;
    {
        auto m = std::make_move_iterator(mv.begin());
        g.emplace(1);
        (void)*m;
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        auto m = std::make_move_iterator(mv.begin());
        g.emplace(1);
        (void)m[0];
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        auto m = std::make_move_iterator(mv.rbegin());
        g.emplace(1);
        (void)*m;
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        auto m = std::make_move_iterator(mrv.begin());
        g.emplace(1);
        (void)m[0];
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        auto m = std::make_move_iterator(v.rbegin());
        g.emplace(1);
        (void)*m;
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r58_deque_list_map_cmp_and_range_ctors(std::deque<deque_model::DequeTag>& d,
                                               std::list<node_model::ListTag>& l,
                                               std::map<node_model::MapTag, int>& m,
                                               std::vector<cmp_model::CmpTag>& cv,
                                               std::vector<model::Tag>& v,
                                               std::vector<move_model::MoveTag>& mv) {
    int sum = 0;
    {
        auto it = d.begin();
        g.emplace(1);
        (void)it[0];
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        auto r = d.rbegin();
        g.emplace(1);
        (void)*r;
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        auto r = l.rbegin();
        g.emplace(1);
        (void)*r;
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        auto r = m.rbegin();
        g.emplace(1);
        (void)*r;
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        auto r1 = cv.rbegin();
        auto r2 = cv.rend();
        g.emplace(1);
        (void)(r1 == r2);
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        g.emplace(1);
        std::vector<model::Tag> v2(v.rbegin(), v.rend());
        (void)v2;
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        g.emplace(1);
        std::vector<move_model::MoveTag> mv2(std::make_move_iterator(mv.begin()),
                                             std::make_move_iterator(mv.end()));
        (void)mv2;
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_r58_custom_user_iter_non_pure_std_iters_and_opt_proxy(int* p,
                                                              std::vector<int>& vi,
                                                              std::vector<model::Tag>& v) {
    int sum = 0;
    {
        std::reverse_iterator<CustomIter> r(CustomIter{p});
        g.emplace(1);
        (void)*r;
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::reverse_iterator<CustomIter> r(CustomIter{p});
        g.emplace(1);
        (void)r.operator->();
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::reverse_iterator<CustomIter> r(CustomIter{p});
        g.emplace(1);
        (void)r[0];
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::reverse_iterator<CustomIter> r(CustomIter{p});
        g.emplace(1);
        ++r;
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::reverse_iterator<CustomIter> r(CustomIter{p});
        g.emplace(1);
        --r;
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        auto bi = std::back_inserter(vi);
        g.emplace(1);
        *bi = 7;
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        BadRevIterOptProxy proxy{v.rbegin()};
        g.emplace(1);
        (void)proxy.has_value();
        sum += *g;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int good_r58_clean_std_iterators_adaptors_and_accessors(
    std::vector<int>& vi,
    const std::vector<int>& cvi,
    std::vector<clean_ns::CleanStruct>& vc,
    std::deque<int>& di,
    const std::deque<int>& cdi,
    std::list<int>& li,
    const std::list<int>& cli,
    std::forward_list<int>& fli,
    const std::forward_list<int>& cfli,
    std::map<int, int>& mi,
    std::unordered_map<int, int>& umi,
    const std::stack<int>& sti,
    const std::queue<int>& qi,
    const std::priority_queue<int>& pqi,
    int* raw_p) {
    auto rp = std::reverse_iterator<int*>(raw_p);
    auto mp = std::move_iterator<int*>(raw_p);
    auto rvi = vi.rbegin();
    auto mvi = std::move_iterator(vi.begin());
    auto rrvi = std::reverse_iterator(rvi);
    auto mrvi = std::move_iterator(rvi);
    auto rvc = vc.rbegin();
    auto mvc = std::move_iterator(vc.begin());
    auto dit = di.begin();
    auto rdi = di.rbegin();
    auto lit = li.begin();
    auto rli = li.rbegin();
    auto flit = fli.begin();
    auto mit = mi.begin();
    auto rmi = mi.rbegin();
    auto umit = umi.begin();

    g.emplace(42);
    // Clean raw-pointer adaptors.
    (void)*rp;
    (void)rp[0];
    (void)(rp == rp);
    (void)*mp;
    (void)mp[0];
    // Clean vector<int> iterators & adaptors (including nested adaptors).
    (void)*rvi;
    (void)rvi[0];
    (void)(rvi == vi.rend());
    (void)(rvi < vi.rend());
    (void)*mvi;
    (void)mvi[0];
    (void)*rrvi;
    (void)rrvi[0];
    (void)*mrvi;
    (void)mrvi[0];
    // Clean vector<CleanStruct> (with unrelated operator* in clean_ns).
    (void)*rvc;
    (void)rvc->x;
    (void)rvc[0];
    (void)*mvc;
    (void)mvc[0];
    // Clean deque/list/forward_list/map/unordered_map iterators & adaptors.
    (void)*dit;
    (void)dit[0];
    (void)*rdi;
    (void)rdi[0];
    (void)*lit;
    (void)*rli;
    (void)*flit;
    (void)*mit;
    (void)mit->second;
    (void)*rmi;
    (void)rmi->second;
    (void)*umit;
    (void)umit->second;
    // Clean const container & container-adaptor element accessors.
    (void)cvi.front();
    (void)cvi.back();
    (void)cvi[0];
    (void)cvi.at(0);
    (void)cdi.front();
    (void)cdi.back();
    (void)cdi[0];
    (void)cdi.at(0);
    (void)cli.front();
    (void)cli.back();
    (void)cfli.front();
    (void)sti.top();
    (void)qi.front();
    (void)qi.back();
    (void)pqi.top();
    // Clean range constructors with reverse_iterator.
    std::vector<int> vi2(vi.rbegin(), vi.rend());
    std::vector<clean_ns::CleanStruct> vc2(vc.rbegin(), vc.rend());
    (void)vi2;
    (void)vc2;
    return *g;
}

}  // namespace r58_delegated_iterator_ops

// ---------------------------------------------------------------------------
// 8bi. Round-59: exclude unused vector lanes and packed vector/matrix padding
//      from value-bit coverage in raw-byte padding-leak checks
// ---------------------------------------------------------------------------

namespace r59_vector_padding_leaks {

using Vec3 = float __attribute__((ext_vector_type(3)));
using Vec4 = float __attribute__((ext_vector_type(4)));
using Vec2 = float __attribute__((ext_vector_type(2)));
using Vec5 = float __attribute__((ext_vector_type(5)));
using IVec3 = int __attribute__((ext_vector_type(3)));
using DVec3 = double __attribute__((ext_vector_type(3)));
using DVec2 = double __attribute__((ext_vector_type(2)));
using CVec3 = char __attribute__((ext_vector_type(3)));
using CVec16 = char __attribute__((ext_vector_type(16)));
using SVec3 = short __attribute__((ext_vector_type(3)));
using BVec3 = bool __attribute__((ext_vector_type(3)));
using BVec8 = bool __attribute__((ext_vector_type(8)));
using BVec9 = bool __attribute__((ext_vector_type(9)));
using BVec16 = bool __attribute__((ext_vector_type(16)));
using BVec24 = bool __attribute__((ext_vector_type(24)));
using BVec32 = bool __attribute__((ext_vector_type(32)));
using GccIVec4 = int __attribute__((vector_size(16)));
using GccFVec4 = float __attribute__((vector_size(16)));

static_assert(sizeof(Vec3) == 16);
static_assert(sizeof(Vec4) == 16);
static_assert(sizeof(Vec5) == 32);
static_assert(sizeof(IVec3) == 16);
static_assert(sizeof(DVec3) == 32);
static_assert(sizeof(CVec3) == 4);
static_assert(sizeof(SVec3) == 8);
static_assert(sizeof(BVec3) == 1);
static_assert(sizeof(BVec8) == 1);
static_assert(sizeof(BVec9) == 2);
static_assert(sizeof(BVec16) == 2);
static_assert(sizeof(BVec24) == 4);
static_assert(sizeof(BVec32) == 4);

// Exact Codex reproducer.
struct Packet {
    Vec3 lanes;
};
static_assert(sizeof(Packet) == 16);

struct PacketIVec3 {
    IVec3 lanes;
};
struct PacketDVec3 {
    DVec3 lanes;
};
struct PacketCVec3 {
    CVec3 lanes;
};
struct PacketSVec3 {
    SVec3 lanes;
};
struct PacketVec5 {
    Vec5 lanes;
};
struct PacketBVec3 {
    BVec3 mask;
};
struct PacketBVec9 {
    BVec9 mask;
};
struct PacketBVec24 {
    BVec24 mask;
};
struct PacketVec3Arr {
    Vec3 arr[3];
};
struct PacketVec3StdArr {
    std::array<Vec3, 2> arr;
};
struct PacketNested {
    int head;
    Vec3 lanes;
    int tail;
};
union PacketVec3Union {
    Vec3 lanes;
    unsigned char raw[sizeof(Vec3)];
};

// Packed vectors without unused lanes (negative controls).
struct CleanVec4 {
    Vec4 lanes;
};
struct CleanVec2 {
    Vec2 lanes;
};
struct CleanDVec2 {
    DVec2 lanes;
};
struct CleanCVec16 {
    CVec16 lanes;
};
struct CleanBVec8 {
    BVec8 mask;
};
struct CleanBVec16 {
    BVec16 mask;
};
struct CleanBVec32 {
    BVec32 mask;
};
struct CleanGccIVec4 {
    GccIVec4 lanes;
};
struct CleanGccFVec4 {
    GccFVec4 lanes;
};
struct CleanVec4Arr {
    Vec4 arr[3];
};

void bad_r59_vector_unused_lane_padding_leaks(const Packet& pkt,
                                              const Packet& pkt2,
                                              const PacketIVec3& iv3,
                                              const PacketDVec3& dv3,
                                              const PacketCVec3& cv3,
                                              const PacketSVec3& sv3,
                                              const PacketVec5& v5,
                                              const PacketBVec3& bv3,
                                              const PacketBVec9& bv9,
                                              const PacketBVec24& bv24,
                                              const PacketVec3Arr& arr3,
                                              const PacketVec3StdArr& sarr2,
                                              const PacketNested& nested,
                                              const PacketVec3Union& u,
                                              const Vec3& direct_v3,
                                              const Vec3& direct_v3_b,
                                              const Vec3 (&raw_arr)[2],
                                              const std::array<Vec3, 2>& raw_sarr,
                                              unsigned char* buf) {
    // Exact Codex reproducer: Packet::lanes is 16 bytes with only 12 value bytes.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &pkt, sizeof(pkt));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)std::memcmp(&pkt, &pkt2, sizeof(pkt));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memmove(buf, &pkt, sizeof(pkt));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &pkt, 13);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&pkt) + 12, 4);

    // Direct Vec3 copies / comparisons and member-address copies.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &direct_v3, sizeof(direct_v3));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    (void)std::memcmp(&direct_v3, &direct_v3_b, sizeof(direct_v3));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &pkt.lanes, sizeof(pkt.lanes));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&direct_v3) + 12, 4);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, raw_arr, sizeof(raw_arr));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, raw_arr + 1, sizeof(Vec3));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, raw_sarr.data(), sizeof(raw_sarr));

    // Other non-power-of-two ext_vector_type element types and widths.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &iv3, sizeof(iv3));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &dv3, sizeof(dv3));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &cv3, sizeof(cv3));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &sv3, sizeof(sv3));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &v5, sizeof(v5));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&v5) + 20, 12);

    // Bit-packed boolean ext_vector_type with unused trailing bits.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &bv3, sizeof(bv3));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &bv9, sizeof(bv9));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&bv9) + 1, 1);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &bv24, sizeof(bv24));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&bv24) + 3, 1);

    // Struct arrays, std::array, nested struct, and union containing Vec3.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &arr3, sizeof(arr3));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &sarr2, sizeof(sarr2));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &nested, sizeof(nested));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&nested) + 28, 4);
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &u, sizeof(u));
}

void good_r59_vector_packed_and_value_subranges(const Packet& pkt,
                                                const PacketVec5& v5,
                                                const PacketBVec9& bv9,
                                                const PacketBVec24& bv24,
                                                const PacketNested& nested,
                                                const PacketVec3Union& u,
                                                const Vec3& direct_v3,
                                                const Vec3& direct_v3_b,
                                                const Vec3 (&raw_arr)[2],
                                                const std::array<Vec3, 2>& raw_sarr,
                                                const CleanVec4& cv4,
                                                const CleanVec4& cv4_b,
                                                const CleanVec2& cv2,
                                                const CleanDVec2& cd2,
                                                const CleanCVec16& cc16,
                                                const CleanBVec8& cb8,
                                                const CleanBVec16& cb16,
                                                const CleanBVec32& cb32,
                                                const CleanGccIVec4& gi4,
                                                const CleanGccFVec4& gf4,
                                                const CleanVec4Arr& cva,
                                                const Vec4& direct_v4,
                                                const GccIVec4& direct_gi4,
                                                unsigned char* buf) {
    // Power-of-two packed vectors have 100% value-bit coverage (zero false positives).
    std::memcpy(buf, &cv4, sizeof(cv4));
    (void)std::memcmp(&cv4, &cv4_b, sizeof(cv4));
    std::memcpy(buf, &cv2, sizeof(cv2));
    std::memcpy(buf, &cd2, sizeof(cd2));
    std::memcpy(buf, &cc16, sizeof(cc16));
    std::memcpy(buf, &cb8, sizeof(cb8));
    std::memcpy(buf, &cb16, sizeof(cb16));
    std::memcpy(buf, &cb32, sizeof(cb32));
    std::memcpy(buf, &gi4, sizeof(gi4));
    std::memcpy(buf, &gf4, sizeof(gf4));
    std::memcpy(buf, &cva, sizeof(cva));
    std::memcpy(buf, &direct_v4, sizeof(direct_v4));
    std::memcpy(buf, &direct_gi4, sizeof(direct_gi4));

    // Partial copies restricted strictly to initialized value bytes.
    std::memcpy(buf, &pkt, 12);
    std::memcpy(buf, &pkt, 0);
    std::memcpy(buf, &pkt.lanes, 12);
    std::memcpy(buf, &direct_v3, 12);
    (void)std::memcmp(&direct_v3, &direct_v3_b, 12);
    std::memcpy(buf, raw_arr + 1, 12);
    std::memcpy(buf, &raw_sarr[1], 12);
    std::memcpy(buf, &v5, 20);
    std::memcpy(buf, &bv9, 1);
    std::memcpy(buf, &bv24, 3);
    std::memcpy(buf, &nested, 4);
    std::memcpy(buf, reinterpret_cast<const char*>(&nested) + 16, 12);
    std::memcpy(buf, reinterpret_cast<const char*>(&nested) + 32, 4);
    std::memcpy(buf, &u, 12);
}

#if defined(__SIZEOF_LONG_DOUBLE__) && defined(__LDBL_MANT_DIG__) && __LDBL_MANT_DIG__ == 64 && \
    __SIZEOF_LONG_DOUBLE__ > 10
using LDVec2 = long double __attribute__((ext_vector_type(2)));
static_assert(sizeof(LDVec2) == 32);
struct PacketLDVec2 {
    LDVec2 lanes;
};

void test_r59_long_double_vector_padding(const PacketLDVec2& pkt, unsigned char* buf) {
    // Two packed 80-bit lanes occupy bytes 0..19; bytes 20..31 are uninitialized padding.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &pkt, sizeof(pkt));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&pkt) + 20, 12);
    std::memcpy(buf, &pkt, 20);
}
#endif

#if defined(__BITINT_MAXWIDTH__) && __BITINT_MAXWIDTH__ >= 4
using BI4Vec4 = _BitInt(4) __attribute__((ext_vector_type(4)));
static_assert(sizeof(BI4Vec4) == 4);
struct PacketBI4Vec4 {
    BI4Vec4 lanes;
};

void test_r59_subbyte_bitint_vector_padding(const PacketBI4Vec4& pkt, unsigned char* buf) {
    // Four packed 4-bit lanes occupy bytes 0..1; bytes 2..3 are uninitialized padding.
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, &pkt, sizeof(pkt));
    // expected-warning@+1 {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    std::memcpy(buf, reinterpret_cast<const char*>(&pkt) + 2, 2);
    std::memcpy(buf, &pkt, 2);
}
#endif

}  // namespace r59_vector_padding_leaks

namespace r60_slicing_conditionals {

struct B {
    int x = 0;
    bool ok() const { return x != 0; }
    explicit operator bool() const { return x != 0; }
};

struct D : B {
    int y = 1;
};

struct GD : D {
    int z = 2;
};

struct VB {
    int x = 0;
};

struct VD : virtual VB {
    int y = 1;
};

struct M1 {
    int a = 0;
};

struct M2 {
    int b = 0;
};

struct MD : M1, M2 {
    int c = 1;
};

struct PtrWrapper {
    B* ptr = nullptr;
};

struct BaseFieldHolder {
    B m;
};

struct RefFieldHolder {
    B& ref;
};

struct DerivedWithBaseField : B {
    B own_base;
    int y = 1;
};

void side_effect();
void take_b_by_value(B b) { (void)b; }
void take_b_by_ref(const B& b) { (void)b; }
B make_base_from_ref(const B& b) { return b; }

// Exact Codex reproducer & return-by-value conditional slicing regressions.
B return_cond_base_derived(bool flag, B& b, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return flag ? b : d;
}

B return_cond_derived_base(bool flag, B& b, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return flag ? d : b;
}

B return_cond_nested(bool f1, bool f2, B& b1, B& b2, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return f1 ? b1 : (f2 ? b2 : d);
}

B return_cond_both_derived(bool flag, D& d1, D& d2) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return flag ? d1 : d2;
}

B return_cond_both_nested_slice(bool f1, bool f2, bool f3, B& b, D& d1, GD& d2) {
    // Both arms slice; must emit a single diagnostic.
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return f1 ? (f2 ? b : d1) : (f3 ? b : d2);
}

B return_cond_move_arms(bool flag, B& b, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return flag ? std::move(b) : std::move(d);
}

B return_cond_move_wrap(bool flag, B& b, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return std::move(flag ? b : d);
}

B return_cond_as_const_wrap(bool flag, B& b, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return std::as_const(flag ? b : d);
}

B return_cond_forward_wrap(bool flag, B& b, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return std::forward<B&>(flag ? b : d);
}

B return_cond_move_if_noexcept_wrap(bool flag, B& b, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return std::move_if_noexcept(flag ? b : d);
}

B return_cond_prval(bool flag) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return flag ? B{} : D{};
}

B return_cond_lval_prval(bool flag, B& b) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return flag ? b : D{};
}

B return_cond_prval_lval(bool flag, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return flag ? B{} : d;
}

B return_cond_throw_arm(bool flag, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return flag ? d : throw 1;
}

B return_cond_throw_nested_true(bool f1, bool f2, B& b, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return f1 ? (f2 ? b : d) : throw 1;
}

B return_cond_throw_nested_false(bool f1, bool f2, B& b, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return f1 ? throw 1 : (f2 ? b : d);
}

B return_bco_base_derived(B& b, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return b ?: d;
}

B return_bco_derived_base(D& d, B& b) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return d ?: b;
}

B return_bco_nested_true(bool flag, B& b1, B& b2, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return (flag ? b1 : d) ?: b2;
}

B return_comma_derived(D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return (side_effect(), d);
}

B return_comma_cond(bool flag, B& b, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return (side_effect(), flag ? b : d);
}

B return_cond_comma_arm(bool flag, B& b, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return flag ? b : (side_effect(), d);
}

B return_choose_slice(bool flag, B& b1, B& b2, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return __builtin_choose_expr(0, b1, flag ? b2 : d);
}

B return_deref_ptr_cond(bool flag, B* bp, D* dp) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return *(flag ? bp : dp);
}

B return_subscr_ptr_cond(bool flag, B* bp, D* dp) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return (flag ? bp : dp)[0];
}

B return_addr_deref_cond(bool flag, B& b, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return *(&(flag ? b : d));
}

B return_addressof_deref_cond(bool flag, B& b, D& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return *std::addressof(flag ? b : d);
}

VB return_virt_cond(bool flag, VB& b, VD& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return flag ? b : d;
}

M2 return_mi_cond(bool flag, M2& b, MD& d) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return flag ? b : d;
}

template <typename T>
B return_cond_template_bad(bool flag, B& b, T& other) {
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    return flag ? b : other;
}

template <typename T>
B return_cond_template_ok(bool flag, B& b, T& other) {
    return flag ? b : other;
}

// Negative controls: reference returns must NOT warn.
B& return_ref_cond(bool flag, B& b, D& d) {
    return flag ? b : d;
}

const B& return_cref_cond(bool flag, B& b, D& d) {
    return flag ? b : d;
}

B return_base_only_cond(bool flag, B& b1, B& b2) {
    return flag ? b1 : b2;
}

void test_r60_slicing_contexts(bool flag,
                               bool flag2,
                               B& b1,
                               B& b2,
                               D& d1,
                               D& d2,
                               GD& gd,
                               B* bp1,
                               B* bp2,
                               D* dp,
                               DerivedWithBaseField& dwbf,
                               std::vector<B>& vec) {
    // Positive: initialization, assignment, parameter passing, array/aggregate/new/lambda/vector.
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    B init_copy = flag ? b1 : d1;
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    B init_direct(flag ? b1 : d1);
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    B init_list{flag ? b1 : d1};
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    B init_move_arms = flag ? std::move(b1) : std::move(d1);
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    B init_move_wrap = std::move(flag ? b1 : d1);

    B dst;
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    dst = flag ? b1 : d1;
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    dst = {flag ? b1 : d1};
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    dst.operator=(flag ? b1 : d1);
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    dst = flag ? std::move(b1) : std::move(d1);
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    dst = flag ? B{} : D{};

    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    take_b_by_value(flag ? b1 : d1);
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    B arr[] = {flag ? b1 : d1};
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    BaseFieldHolder holder{flag ? b1 : d1};
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    B* heap_b = new B(flag ? b1 : d1);
    delete heap_b;
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    auto lam = [x = flag ? b1 : d1]() { (void)x; };
    lam();
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    vec.push_back(flag ? B{} : D{});
    // expected-warning@+1 {{object slicing drops derived subobject when copying or assigning by value}}
    std::vector<B> vec_init = {flag ? b1 : d1};

    (void)return_cond_template_bad(flag, b1, d1);
    (void)return_cond_template_bad(flag, b1, gd);
    (void)return_cond_template_ok(flag, b1, b2);

    // Negative controls: reference bindings, base-only conditionals, derived-to-derived,
    // non-value-producing DerivedToBase (condition / comma LHS / untaken choose arm / index),
    // member/call results, and non-transparent aggregate init.
    B& ref = flag ? b1 : d1;
    const B& cref = flag ? b1 : d1;
    RefFieldHolder ref_holder{flag ? b1 : d1};
    take_b_by_ref(flag ? b1 : d1);
    B ok_base_cond = flag ? b1 : b2;
    B ok_base_move_arms = flag ? std::move(b1) : std::move(b2);
    B ok_base_move_wrap = std::move(flag ? b1 : b2);
    B ok_base_as_const = std::as_const(flag ? b1 : b2);
    B ok_base_bco = b1 ?: b2;
    B ok_base_throw = flag ? b1 : throw 1;
    B ok_base_ptr = *(flag ? bp1 : bp2);
    B ok_base_subscr = (flag ? bp1 : bp2)[0];
    dst = flag ? b1 : b2;
    dst = {flag ? b1 : b2};

    D ok_der_cond = flag ? d1 : d2;
    D ok_der_bco = d1 ?: d2;
    D ok_downcast = static_cast<D&>(flag ? b1 : d1);

    B ok_pred_only = d1.ok() ? b1 : b2;
    B ok_comma_lhs = (take_b_by_ref(d1), b1);
    B ok_choose_untaken = __builtin_choose_expr(1, b1, flag ? b2 : d1);
    B ok_subscr_idx = bp1[d1.x];
    B ok_member = flag ? b1 : dwbf.own_base;
    B ok_call = flag ? b1 : make_base_from_ref(d1);
    PtrWrapper pw{};
    pw = {&d1};

    (void)flag2;
    (void)dp;
    (void)init_copy;
    (void)init_direct;
    (void)init_list;
    (void)init_move_arms;
    (void)init_move_wrap;
    (void)arr;
    (void)holder;
    (void)vec_init;
    (void)ref;
    (void)cref;
    (void)ref_holder;
    (void)ok_base_cond;
    (void)ok_base_move_arms;
    (void)ok_base_move_wrap;
    (void)ok_base_as_const;
    (void)ok_base_bco;
    (void)ok_base_throw;
    (void)ok_base_ptr;
    (void)ok_base_subscr;
    (void)ok_der_cond;
    (void)ok_der_bco;
    (void)ok_downcast;
    (void)ok_pred_only;
    (void)ok_comma_lhs;
    (void)ok_choose_untaken;
    (void)ok_subscr_idx;
    (void)ok_member;
    (void)ok_call;
    (void)pw;
}

}  // namespace r60_slicing_conditionals

namespace r61_ptr_zero_index_normalization {

struct Payload {
    int x = 0;
};

struct Holder {
    std::optional<int> opt;
    void clear();
};

struct Wrap {
    std::optional<int>* p = nullptr;
};

struct CustomOpt {
    bool engaged = false;
    int val = 0;
    bool has_value() const { return engaged; }
    explicit operator bool() const { return engaged; }
    int operator*() const { return val; }
    int value() const { return val; }
};

int g_r61_ext_flag = 0;

struct ExternalBackedCustomOpt {
    int val = 0;
    bool has_value() const { return g_r61_ext_flag != 0; }
    int operator*() const { return val; }
};

void opaque_call();

// --- Positive (clean / 0 FP) cases ---

int ok_codex_repro(std::optional<int>* p) {
    if (p->has_value()) return *p[0];
    return 0;
}

int ok_zero_offset_spellings(std::optional<int>* p) {
    int sum = 0;
    if (p[0].has_value()) sum += **p;
    if (0[p].has_value()) sum += p->value();
    if ((*p).has_value()) sum += *0[p];
    if ((p + 0)->has_value()) sum += *p[0];
    if ((*(p + 0)).has_value()) sum += **p;
    if ((*(0 + p)).has_value()) sum += *p[0];
    if ((p - 0)->has_value()) sum += p->value();
    if ((p + 1)[-1].has_value()) sum += **p;
    if (((p + 2) - 2)->has_value()) sum += *p[0];
    if (*p != std::nullopt) sum += *p[0];
    if (p[0]) sum += p->value();
    return sum;
}

int ok_arrow_payload_cross_spelling(std::optional<Payload>* p) {
    int sum = 0;
    if (p->has_value()) sum += p[0]->x;
    if (p[0].has_value()) sum += (*p)->x;
    if ((p + 0)->has_value()) sum += (p + 0)->value().x;
    return sum;
}

int ok_nonzero_offset_spellings(std::optional<int>* p) {
    int sum = 0;
    if ((p + 1)->has_value()) sum += *p[1];
    if (p[1].has_value()) sum += **(p + 1);
    if (1[p].has_value()) sum += (1 + p)->value();
    if ((p + 1)[0].has_value()) sum += *p[1];
    if ((p + 2)[-1].has_value()) sum += (p + 1)->value();
    if ((p - 1)->has_value()) sum += *p[-1];
    return sum;
}

int ok_distinct_pointer_elements_preserved(std::optional<int>* p, Holder* hp) {
    int sum = 0;
    if (p[0].has_value()) {
        p[1].reset();
        sum += **p;
    }
    if (p[1].has_value()) {
        p->reset();
        sum += *p[1];
    }
    if (hp->opt.has_value()) {
        hp[1].opt.reset();
        sum += *hp[0].opt;
    }
    return sum;
}

int ok_struct_member_and_nested_ptr_spellings(Holder* p, Wrap& w, Wrap* wp) {
    int sum = 0;
    if (p->opt.has_value()) sum += *p[0].opt;
    if (p[0].opt.has_value()) sum += *(*p).opt;
    if (0[p].opt.has_value()) sum += p->opt.value();
    if ((p + 0)->opt.has_value()) sum += *p[0].opt;
    if ((p + 1)->opt.has_value()) sum += *p[1].opt;
    if (w.p->has_value()) sum += *w.p[0];
    if (wp->p[0].has_value()) sum += **wp[0].p;
    if (wp[1].p->has_value()) sum += *wp[1].p[0];
    return sum;
}

int ok_c_array_std_array_and_array_ptrs(std::optional<int> (&a)[2],
                                        std::optional<int> (&grid)[2][2],
                                        std::array<std::optional<int>, 2>& arr,
                                        std::optional<int> (*ap)[2],
                                        std::array<std::optional<int>, 2>* sap,
                                        std::optional<int>* (&ptrs)[2]) {
    int sum = 0;
    if (a->has_value()) sum += *a[0];
    if (a[0].has_value()) sum += **a;
    if ((a + 0)->has_value()) sum += *0[a];
    if ((a + 1)->has_value()) sum += *a[1];
    if (a[1].has_value()) sum += **(a + 1);
    if ((a + 2)[-1].has_value()) sum += *a[1];

    std::optional<int> seeded[2] = {10, std::nullopt};
    sum += **seeded + *seeded[0] + seeded->value();

    if (grid[0][0].has_value()) sum += ***grid;
    if (grid[1]->has_value()) sum += *grid[1][0];

    if (arr[0].has_value()) sum += **arr.data();
    if (arr.data()->has_value()) sum += *arr.front();
    if ((arr.data() + 1)->has_value()) sum += *arr[1];
    if (arr.at(1).has_value()) sum += (arr.data() + 1)->value();

    if ((*ap)[0].has_value()) sum += *ap[0][0];
    if ((*ap)[1].has_value()) sum += *ap[0][1];
    if (sap->front().has_value()) sum += *(*sap)[0];
    if (sap->at(1).has_value()) sum += *sap[0][1];

    if (ptrs[0]->has_value()) sum += *ptrs[0][0];
    if ((*ptrs)->has_value()) sum += *ptrs[0][0];
    return sum;
}

int ok_expected_custom_opt_addressof_and_ref(std::expected<int, int>* ep,
                                             CustomOpt* cp,
                                             std::optional<int>& opt,
                                             std::optional<int>* p) {
    int sum = 0;
    if (ep->has_value()) sum += *ep[0];
    if (ep[0].has_value()) sum += **ep;
    if ((ep + 1)->has_value()) sum += *ep[1];

    if (cp->has_value()) sum += *cp[0];
    if (cp[0].has_value()) sum += **cp;
    if ((cp + 1)->has_value()) sum += *cp[1];

    if ((&opt)->has_value()) sum += *(&opt)[0];
    if (((&opt) + 0)->has_value()) sum += *opt;

    std::optional<int>& r = p[0];
    if (p->has_value()) sum += *r;
    return sum;
}

// --- Negative / soundness (MUST warn, 0 FN) cases ---

int bad_cross_spelling_reset_ptr(std::optional<int>* p1,
                                 std::optional<int>* p2,
                                 std::optional<int>* p3,
                                 std::optional<int>* p4,
                                 std::optional<int>* p5,
                                 std::optional<int>* p6) {
    int sum = 0;
    if (p1->has_value()) {
        p1[0].reset();
        sum += **p1;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p2[0].has_value()) {
        p2->reset();
        sum += *p2[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p3[0].has_value()) {
        (*p3) = std::nullopt;
        sum += *p3[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p4->has_value()) {
        0[p4] = std::nullopt;
        sum += p4->value();  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if ((p5 + 0)->has_value()) {
        (p5 + 1)[-1].reset();
        sum += **p5;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if ((p6 + 1)->has_value()) {
        (p6 + 2)[-1].reset();
        sum += *p6[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_cross_spelling_reset_array_member_expected(std::optional<int> (&a1)[2],
                                                   std::optional<int> (&a2)[2],
                                                   std::optional<int> (&a3)[2],
                                                   std::array<std::optional<int>, 2>& arr,
                                                   Holder* hp,
                                                   std::expected<int, int>* ep) {
    int sum = 0;
    if (a1[0].has_value()) {
        a1->reset();
        sum += *a1[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (a2->has_value()) {
        a2[0] = std::nullopt;
        sum += **a2;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if ((a3 + 1)->has_value()) {
        a3[1].reset();
        sum += **(a3 + 1);  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (arr[0].has_value()) {
        arr.data()->reset();
        sum += *arr[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (hp->opt.has_value()) {
        hp[0].opt.reset();
        sum += *hp->opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (ep->has_value()) {
        ep[0] = std::unexpected(1);
        sum += **ep;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

int bad_custom_opt_and_local_array_invalidation(CustomOpt* cp,
                                                CustomOpt (&ca)[2],
                                                ExternalBackedCustomOpt* ecp,
                                                ExternalBackedCustomOpt (&eca)[2]) {
    int sum = 0;
    if (cp->has_value()) {
        cp[0].engaged = false;
        sum += **cp;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (cp[1].has_value()) {
        (cp + 1)->engaged = false;
        sum += *cp[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (ca[0].has_value()) {
        ca->engaged = false;
        sum += *ca[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if ((ecp + 1)->has_value()) {
        g_r61_ext_flag = 0;
        sum += *ecp[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (eca->has_value()) {
        g_r61_ext_flag = 0;
        sum += *eca[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    Holder sa[2] = {{1}, {2}};
    (sa + 1)->clear();
    sum += *sa[1].opt;  // expected-warning {{unchecked dereference of optional/expected value}}
    return sum;
}

int bad_rebind_mismatch_opaque_and_dynamic(std::optional<int>* p,
                                           std::optional<int>* other,
                                           std::optional<int> (&a)[2],
                                           int i) {
    int sum = 0;
    if (p[0].has_value()) {
        ++p;
        sum += **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p->has_value()) {
        p = other;
        sum += *p[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p[1].has_value()) {
        ++p;
        sum += *p[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if ((p + 1)->has_value()) {
        p += 1;
        sum += **(p + 1);  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p->has_value()) {
        opaque_call();
        sum += *p[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p->has_value()) {
        sum += *p[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p[1].has_value()) {
        sum += **p;  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p->has_value()) {
        sum += *p[-1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p->has_value()) {
        sum += *p[i];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (p[0].has_value()) {
        sum += **(p + i);  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (a->has_value()) {
        sum += *a[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    std::optional<int> seeded[2] = {1, std::nullopt};
    sum += **(seeded + 1);  // expected-warning {{unchecked dereference of optional/expected value}}
    return sum;
}

int bad_aliasing_and_double_pointer_non_conflation(std::optional<int>* p,
                                                   std::optional<int>* q,
                                                   std::optional<int> (*ap)[2],
                                                   std::array<std::optional<int>, 2>* sap,
                                                   std::optional<int>** pp,
                                                   std::optional<int>* other,
                                                   std::optional<int>* (&ptrs)[2]) {
    int sum = 0;
    if (p->has_value()) {
        q[1].reset();
        sum += *p[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::optional<int> a[2] = {1, 2};
        auto* pa = a;
        pa->reset();
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::optional<int> a[2] = {1, 2};
        std::optional<int> (*pa)[2] = &a;
        (*pa)[1].reset();
        sum += *a[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::array<std::optional<int>, 2> arr = {1, 2};
        auto* ps = &arr;
        ps->at(1).reset();
        sum += *arr[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if ((*ap)[1].has_value()) {
        q->reset();
        sum += *(*ap)[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (sap->at(1).has_value()) {
        q->reset();
        sum += *sap->at(1);  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (pp[0]->has_value()) {
        sum += *pp[1][0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (pp[1][0].has_value()) {
        sum += *pp[0][1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    if (pp[0]->has_value()) {
        *pp = other;
        sum += *pp[0][0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::optional<int>*& rp = *pp;
        if (rp->has_value()) {
            *pp = other;
            sum += **rp;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    if (ptrs[0][1].has_value()) {
        sum += *ptrs[1][0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    return sum;
}

struct ConstMutOpt {
    mutable bool ok = true;
    int v = 1;
    bool has_value() const { return ok; }
    void touch() const { ok = false; }
    int operator*() const { return v; }
};

struct ConstMutHolder {
    mutable std::optional<int> opt;
    void touch() const { opt.reset(); }
};

int ok_addressof_elem_const_offset_equivalence(std::optional<int> (&a)[2],
                                               std::array<std::optional<int>, 2>& arr,
                                               std::optional<int>* p) {
    int sum = 0;
    if ((&a[0] + 1)->has_value()) sum += *a[1];
    if ((&a[1] - 1)->has_value()) sum += *a[0];
    if ((&a[0])[1].has_value()) sum += *a[1];
    if ((&arr[0] + 1)->has_value()) sum += *arr[1];
    if ((&arr.front() + 1)->has_value()) sum += *arr[1];
    if ((&p[1] - 1)->has_value()) sum += **p;
    if ((&(*p) + 1)->has_value()) sum += *p[1];
    return sum;
}

int bad_addressof_elem_ptr_arith_invalidation(int i) {
    int sum = 0;
    {
        std::optional<int> a[2] = {1, 2};
        (&a[0] + 1)->reset();
        sum += *a[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::optional<int> a[2] = {1, 2};
        (&a[0])[1].reset();
        sum += *a[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::optional<int> a[2] = {1, 2};
        (&a[1] - 1)->reset();
        sum += *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::optional<int> a[2] = {1, 2};
        (&a[0] + i)->reset();
        sum += *a[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::optional<int> a[2] = {1, 2};
        (&a[0])[i].reset();
        sum += *a[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::optional<int> a[2] = {1, 2};
        (*(&a[0] + i)).reset();
        sum += *a[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::array<std::optional<int>, 2> arr = {1, 2};
        (&arr[0] + 1)->reset();
        sum += *arr[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::array<std::optional<int>, 2> arr = {1, 2};
        (&arr.front() + 1)->reset();
        sum += *arr[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        std::array<std::optional<int>, 2> arr = {1, 2};
        (&arr.front() + i)->reset();
        sum += *arr[1];  // expected-warning {{unchecked dereference of optional/expected value}}
    }
    {
        ConstMutOpt a[2];
        if (a[1].has_value()) {
            (&a[0] + 1)->touch();
            sum += *a[1];  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        ConstMutOpt a[2];
        if (a[1].has_value()) {
            (&a[0] + i)->touch();
            sum += *a[1];  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        ConstMutOpt a[2];
        if (a[1].has_value()) {
            (&a[0])[i].touch();
            sum += *a[1];  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        std::array<ConstMutOpt, 2> arr;
        if (arr[1].has_value()) {
            (&arr.front() + i)->touch();
            sum += *arr[1];  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        ConstMutHolder a[2] = {{1}, {2}};
        if (a[1].opt.has_value()) {
            (&a[0] + 1)->touch();
            sum += *a[1].opt;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    {
        ConstMutHolder a[2] = {{1}, {2}};
        if (a[1].opt.has_value()) {
            (&a[0] + i)->touch();
            sum += *a[1].opt;  // expected-warning {{unchecked dereference of optional/expected value}}
        }
    }
    return sum;
}

}  // namespace r61_ptr_zero_index_normalization

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunevaluated-expression"
#pragma clang diagnostic ignored "-Wpotentially-evaluated-expression"

namespace r63_unevaluated_operands {

struct Base {
    int a = 1;
    virtual ~Base() = default;
};

struct Derived : Base {
    int b = 2;
};

struct PolyNoVirt {
    virtual void ping() {}
};

struct Padded {
    char c;
    int x;
};

Base* pick_poly(int seed);

// Exact Codex reproducer shape (noexcept operand on std::rand) and namespace-scope
// unevaluated contexts must produce zero warnings.
static_assert(noexcept(std::rand()) || !noexcept(std::rand()));
static_assert(sizeof(std::rand()) > 0);
static_assert(std::is_same_v<decltype(std::rand()), int>);

using RandAlias = decltype(std::rand());
typedef decltype(std::rand()) RandTypedef;

void fn_with_noexcept_spec() noexcept(noexcept(std::rand()));
void fn_with_decltype_param(decltype(std::rand()) x);
auto fn_with_trailing_decltype() -> decltype(std::rand());
auto fn_with_trailing_decltype_def() -> decltype(std::rand()) { return 0; }

template <bool B = noexcept(std::rand())>
struct NoexceptDefaultParam {};

template <typename T = decltype(std::rand())>
struct DecltypeDefaultParam {};

template <typename T>
concept RandReqConcept = requires(T) { std::rand(); };

template <bool Enable>
void templ_if_constexpr_inactive() {
    if constexpr (Enable) {
        (void)std::rand();
    }
}

template <bool Enable>
void templ_if_constexpr_active() {
    if constexpr (Enable) {
        (void)std::rand();  // expected-warning {{call to weak PRNG; use a cryptographically secure RNG}}
    }
}

// C++20 lambdas inside unevaluated operands: nested unevaluated ops stay suppressed,
// while callable lambda bodies are still checked.
using SafeNestedUnevalLambda = decltype([]() { return sizeof(std::rand()); });
using SafeUnevalCaptureLambda = decltype([x = std::rand()]() { return x; });
using BadRandInDecltypeLambda = decltype([]() {
    return std::rand();  // expected-warning {{call to weak PRNG; use a cryptographically secure RNG}}
});
using BadDeleteInDecltypeLambda = decltype([](PolyNoVirt* p) {
    delete p;  // expected-warning {{deleting polymorphic object through class without virtual destructor}}
});

void test_unevaluated_no_fp(bool flag, const int& cx, PolyNoVirt* poly_bad) {
    Base b;
    Derived d;
    Padded p1{'a', 1};
    Padded p2{'b', 2};
    char buf[32] = {};

    // Weak PRNG inside unevaluated operands must not warn.
    bool n1 = noexcept(std::rand());
    decltype(std::rand()) d1 = 0;
    __typeof__(std::rand()) t1 = 0;
    std::size_t s1 = sizeof(std::rand());
    std::size_t a1 = alignof(decltype(std::rand()));
    const std::type_info& ti1 = typeid(std::rand());
    const std::type_info& ti2 = typeid(decltype(std::rand()));
    bool r1 = requires { std::rand(); };
    int cls = __builtin_classify_type(std::rand());

    // Slicing inside unevaluated operands must not warn.
    std::size_t s_slice1 = sizeof(Base(d));
    std::size_t s_slice2 = sizeof(Base{d});
    using SliceCondTy = decltype(Base(flag ? b : d));
    bool n_slice1 = noexcept(b = d);
    bool n_slice2 = noexcept(b.operator=(d));
    bool r_slice = requires(Base& rb, Derived& rd) {
        Base(rd);
        rb = rd;
    };

    // Call-based checks (padding leak, identical memcpy, zero-len memset, scanf)
    // inside unevaluated operands must not warn.
    std::size_t s_pad = sizeof(std::memcpy(buf, &p1, sizeof(p1)));
    bool n_pad = noexcept(std::memcmp(&p1, &p2, sizeof(p1)));
    std::size_t s_same = sizeof(std::memcpy(buf, buf, sizeof(buf)));
    bool n_zero = noexcept(std::memset(buf, 1, 0));
    bool n_scanf = noexcept(std::scanf("%s", buf));

    // Polymorphic non-virtual delete and const_cast inside unevaluated operands must not warn.
    using DelTy = decltype(delete poly_bad);
    bool n_del = noexcept(delete poly_bad);
    bool r_del = requires(PolyNoVirt* p) { delete p; };
    using CcTy = decltype(const_cast<int*>(&cx));
    std::size_t s_cc = sizeof(const_cast<int*>(&cx));
    bool n_cc = noexcept(const_cast<int*>(&cx));

    // Discarded compile-time branches must not warn.
    if constexpr (false) {
        (void)std::rand();
        auto dead_lam = []() { return std::rand(); };
        (void)dead_lam();
        Base dead_b = d;
        (void)dead_b;
    }
    templ_if_constexpr_inactive<false>();

    // Unselected _Generic and __builtin_choose_expr arms + controlling expr must not warn.
    int g_safe = _Generic(std::rand(), int: 0, default: std::rand());
    int c_safe = __builtin_choose_expr(1, 0, std::rand());

    (void)n1;
    (void)d1;
    (void)t1;
    (void)s1;
    (void)a1;
    (void)ti1;
    (void)ti2;
    (void)r1;
    (void)cls;
    (void)s_slice1;
    (void)s_slice2;
    (void)sizeof(SliceCondTy);
    (void)n_slice1;
    (void)n_slice2;
    (void)r_slice;
    (void)s_pad;
    (void)n_pad;
    (void)s_same;
    (void)n_zero;
    (void)n_scanf;
    (void)sizeof(DelTy*);
    (void)n_del;
    (void)r_del;
    (void)sizeof(CcTy);
    (void)s_cc;
    (void)n_cc;
    (void)g_safe;
    (void)c_safe;
}

void test_evaluated_controls_still_warn(bool flag, PolyNoVirt* poly_bad) {
    Base b;
    Derived d;
    Padded p1{'a', 1};
    char buf[32] = {};

    // Normal evaluated call still warns.
    int x = std::rand();  // expected-warning {{call to weak PRNG; use a cryptographically secure RNG}}
    auto eval_cap_lam = [cap = std::rand()]() { return cap; };  // expected-warning {{call to weak PRNG; use a cryptographically secure RNG}}

    // Mixed decltype (unevaluated) + initializer (evaluated): warns once on initializer.
    decltype(std::rand()) mixed = std::rand();  // expected-warning {{call to weak PRNG; use a cryptographically secure RNG}}

    // Potentially-evaluated typeid on polymorphic glvalue still warns.
    const std::type_info& ti_eval = typeid(*pick_poly(std::rand()));  // expected-warning {{call to weak PRNG; use a cryptographically secure RNG}}

    // Active if constexpr branch and init-statement still warn.
    if constexpr (true) {
        (void)std::rand();  // expected-warning {{call to weak PRNG; use a cryptographically secure RNG}}
    }
    if constexpr (false) {
        (void)std::rand();
    } else {
        (void)std::rand();  // expected-warning {{call to weak PRNG; use a cryptographically secure RNG}}
    }
    if constexpr (int init_r = std::rand(); false) {  // expected-warning {{call to weak PRNG; use a cryptographically secure RNG}}
        (void)init_r;
    }
    templ_if_constexpr_active<true>();

    // Selected _Generic and __builtin_choose_expr arms still warn.
    int g_bad = _Generic(0, int: std::rand(), default: 0);  // expected-warning {{call to weak PRNG; use a cryptographically secure RNG}}
    int c_bad = __builtin_choose_expr(1, std::rand(), 0);  // expected-warning {{call to weak PRNG; use a cryptographically secure RNG}}

    // Other evaluated checks still warn.
    Base sliced(flag ? b : d);  // expected-warning {{object slicing drops derived subobject when copying or assigning by value}}
    std::memcpy(buf, &p1, sizeof(p1));  // expected-warning {{raw byte operation on struct with padding bytes may leak uninitialized memory}}
    delete poly_bad;  // expected-warning {{deleting polymorphic object through class without virtual destructor}}

    (void)x;
    (void)eval_cap_lam;
    (void)mixed;
    (void)ti_eval;
    (void)g_bad;
    (void)c_bad;
    (void)sliced;
}

}  // namespace r63_unevaluated_operands

// ============================================================================
// Round-64: SAFECPP_OUT_PARAM byte-coverage checks for memory operations
// ============================================================================
extern "C" {
int memset_s(void* dest, size_t destsz, int ch, size_t count);
int memcpy_s(void* dest, size_t destsz, const void* src, size_t count);
int memmove_s(void* dest, size_t destsz, const void* src, size_t count);
}

namespace r64_out_param_memop_coverage {

struct BigStruct {
    int a;
    int b;
    int c;
    int d;
};

struct PaddedStruct {
    char a;
    int b;
};

struct HolderWithBuf {
    char buf[8];
    int x;
};

struct BaseA {
    int a;
};

struct BaseB {
    int b;
};

struct MultiDerived : BaseA, BaseB {
    int d;
};

static_assert(sizeof(int) >= 4);
static_assert(sizeof(BigStruct) == 16);
static_assert(sizeof(PaddedStruct) >= 8);
static_assert(sizeof(wchar_t) < sizeof(uint64_t));

// --- Positive cases (MUST warn) ---

// Exact Codex reproducer: 1-byte memset on multi-byte int*.
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_codex_repro_memset_1(SAFECPP_OUT_PARAM int* out) {
    std::memset(out, 0, 1);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_partial_memcpy(SAFECPP_OUT_PARAM int* out, const void* src) {
    std::memcpy(out, src, 2);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_partial_memmove(SAFECPP_OUT_PARAM int* out, const void* src) {
    std::memmove(out, src, 3);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_partial_bzero(SAFECPP_OUT_PARAM int* out) {
    bzero(out, 1);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_partial_explicit_bzero(SAFECPP_OUT_PARAM int* out) {
    explicit_bzero(out, 2);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_partial_builtin_memset(SAFECPP_OUT_PARAM int* out) {
    __builtin_memset(out, 0, 1);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_partial_builtin_memcpy(SAFECPP_OUT_PARAM int* out, const void* src) {
    __builtin_memcpy(out, src, 2);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_partial_builtin_memmove(SAFECPP_OUT_PARAM int* out, const void* src) {
    __builtin_memmove(out, src, 3);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_partial_builtin_bzero(SAFECPP_OUT_PARAM int* out) {
    __builtin_bzero(out, 1);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_partial_ref_memset(SAFECPP_OUT_PARAM int& out) {
    std::memset(&out, 0, 2);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_partial_ref_addressof_memcpy(SAFECPP_OUT_PARAM int& out, const void* src) {
    std::memcpy(std::addressof(out), src, 3);
}

bool bad_bool_partial_memset(SAFECPP_OUT_PARAM int* out) {
    std::memset(out, 0, 1);
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return true;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_big_struct_partial(SAFECPP_OUT_PARAM BigStruct* out) {
    std::memset(out, 0, 4);
}

// Classic bug: sizeof(ptr) instead of sizeof(*ptr) when sizeof(BigStruct) > sizeof(void*).
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_big_struct_sizeof_ptr(SAFECPP_OUT_PARAM BigStruct* out) {
    constexpr size_t kPtrSize = sizeof(out);
    std::memset(out, 0, kPtrSize);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_padded_struct_1(SAFECPP_OUT_PARAM PaddedStruct* out) {
    std::memset(out, 0, 1);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_padded_struct_4(SAFECPP_OUT_PARAM PaddedStruct* out) {
    std::memset(out, 0, 4);
}

// Non-zero offset writes leave leading byte(s) uninitialized.
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_offset_partial(SAFECPP_OUT_PARAM int* out) {
    std::memset(reinterpret_cast<char*>(out) + 1, 0, sizeof(int) - 1);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_offset_full_len_still_misses_byte0(SAFECPP_OUT_PARAM int* out) {
    std::memset(reinterpret_cast<char*>(out) + 1, 0, sizeof(int));
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_offset_commutative_add(SAFECPP_OUT_PARAM int* out) {
    std::memset(1 + reinterpret_cast<char*>(out), 0, sizeof(int) - 1);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_offset_std_byte(SAFECPP_OUT_PARAM int* out) {
    std::memset(reinterpret_cast<std::byte*>(out) + 1, 0, sizeof(int) - 1);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_offset_ptr_plus_1(SAFECPP_OUT_PARAM int* out) {
    std::memset(out + 1, 0, sizeof(int));
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_offset_subscript_1(SAFECPP_OUT_PARAM int* out) {
    std::memset(&out[1], 0, sizeof(int));
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_void_ptr_nonzero_offset(SAFECPP_OUT_PARAM void* out) {
    std::memset(static_cast<char*>(out) + 1, 0, 4);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_void_ptr_zero_len(SAFECPP_OUT_PARAM void* out) {
    std::memset(out, 0, 0);
}

// Struct subobject partial writes.
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_struct_first_field_only(SAFECPP_OUT_PARAM UnpaddedPair* out) {
    std::memset(&out->a, 0, sizeof(out->a));
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_struct_second_field_only(SAFECPP_OUT_PARAM UnpaddedPair* out) {
    std::memset(&out->b, 0, sizeof(out->b));
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_struct_second_field_dynamic_len(SAFECPP_OUT_PARAM UnpaddedPair* out, size_t n) {
    std::memset(&out->b, 0, n);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_struct_array_member_only(SAFECPP_OUT_PARAM HolderWithBuf* out) {
    std::memset(out->buf, 0, sizeof(out->buf));
}

// Multiple inheritance: casting to second base has non-zero offset!
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_multi_base_second_cast(SAFECPP_OUT_PARAM MultiDerived* out) {
    std::memset(static_cast<BaseB*>(out), 0, sizeof(MultiDerived));
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_multi_base_field_only(SAFECPP_OUT_PARAM MultiDerived& out) {
    std::memset(&out.b, 0, sizeof(out.b));
}

// Array out-parameters with partial byte count.
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_array_ptr_partial(SAFECPP_OUT_PARAM int (*arr)[4]) {
    std::memset(arr, 0, sizeof(int));
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_array_ptr_deref_partial(SAFECPP_OUT_PARAM int (*arr)[4]) {
    std::memset(*arr, 0, sizeof(int));
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_array_ref_partial(SAFECPP_OUT_PARAM int (&arr)[4]) {
    std::memset(arr, 0, sizeof(int));
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_array_decayed_partial(SAFECPP_OUT_PARAM int arr[4]) {
    std::memset(arr, 0, sizeof(int));
}

// Piecewise incomplete coverage & CFG merge.
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_piecewise_gap(SAFECPP_OUT_PARAM int* out, const char* src) {
    char* p = reinterpret_cast<char*>(out);
    std::memcpy(p, src, 1);
    std::memcpy(p + 2, src + 2, 2);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_piecewise_add_assign_short(SAFECPP_OUT_PARAM int* out, const char* src) {
    char* p = reinterpret_cast<char*>(out);
    std::memcpy(p, src, 2);
    p += 2;
    std::memcpy(p, src + 2, 1);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_piecewise_branch_missing_low_bytes(bool cond,
                                            SAFECPP_OUT_PARAM int* out,
                                            const char* src) {
    char* p = reinterpret_cast<char*>(out);
    if (cond) {
        std::memcpy(p, src, 2);
    }
    std::memcpy(p + 2, src + 2, 2);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_piecewise_postinc_short(SAFECPP_OUT_PARAM int* out) {
    char* p = reinterpret_cast<char*>(out);
    std::memset(p++, 0, 1);
    std::memset(p++, 0, 1);
    std::memset(p++, 0, 1);
}

// Annex K partial / constraint-violating calls.
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_memset_s_partial(SAFECPP_OUT_PARAM int* out) {
    memset_s(out, sizeof(*out), 0, 1);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_memset_s_small_destsz_dynamic_count(SAFECPP_OUT_PARAM int* out, size_t n) {
    memset_s(out, 2, 0, n);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_memcpy_s_count_gt_destsz(SAFECPP_OUT_PARAM int* out, const int* src) {
    memcpy_s(out, 2, src, sizeof(*out));
}

// Wide-char partial write (1 wchar_t < sizeof(uint64_t)).
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_wmemset_partial(SAFECPP_OUT_PARAM uint64_t* out) {
    std::wmemset(reinterpret_cast<wchar_t*>(out), L'\0', 1);
}

// std::fill_n / std::copy_n partial or source-only calls.
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_fill_n_partial_bytes(SAFECPP_OUT_PARAM int* out) {
    std::fill_n(reinterpret_cast<char*>(out), 1, '\0');
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_fill_n_zero(SAFECPP_OUT_PARAM int* out) {
    std::fill_n(out, 0, 0);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_copy_n_partial_bytes(SAFECPP_OUT_PARAM int* out, const char* src) {
    std::copy_n(src, 2, reinterpret_cast<char*>(out));
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_copy_n_out_is_src(SAFECPP_OUT_PARAM int* out, int* other) {
    std::copy_n(out, 1, other);
}

// Template: warns when instantiated with int (sizeof == 4 > 1), clean for char (sizeof == 1).
template <typename T>
void templ_memset_one(SAFECPP_OUT_PARAM T* out) {
    std::memset(out, 0, 1);
}

// expected-warning@-4 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void trigger_templ_memset_one(char* c, int* i) {
    templ_memset_one<char>(c);
    templ_memset_one<int>(i);
}

// --- Negative cases (MUST NOT warn) ---

void good_memset_sizeof_int(SAFECPP_OUT_PARAM int* out) {
    std::memset(out, 0, sizeof(*out));
}

void good_memcpy_sizeof_int(SAFECPP_OUT_PARAM int* out, const int* src) {
    std::memcpy(out, src, sizeof(*src));
}

void good_memmove_sizeof_int(SAFECPP_OUT_PARAM int* out, const int* src) {
    std::memmove(out, src, sizeof(*out));
}

void good_bzero_sizeof_int(SAFECPP_OUT_PARAM int* out) {
    bzero(out, sizeof(*out));
}

void good_explicit_bzero_sizeof_int(SAFECPP_OUT_PARAM int* out) {
    explicit_bzero(out, sizeof(*out));
}

void good_builtin_ops_full(SAFECPP_OUT_PARAM int* a,
                           SAFECPP_OUT_PARAM int* b,
                           SAFECPP_OUT_PARAM int* c,
                           SAFECPP_OUT_PARAM int* d,
                           const int* src) {
    __builtin_memset(a, 0, sizeof(*a));
    __builtin_memcpy(b, src, sizeof(*b));
    __builtin_memmove(c, src, sizeof(*c));
    __builtin_bzero(d, sizeof(*d));
}

void good_char_memset_1(SAFECPP_OUT_PARAM char* out) {
    std::memset(out, 0, 1);
}

void good_uint8_memset_1(SAFECPP_OUT_PARAM uint8_t* out) {
    std::memset(out, 0, 1);
}

void good_bool_memset_1(SAFECPP_OUT_PARAM bool* out) {
    std::memset(out, 0, 1);
}

void good_void_ptr_memset_1(SAFECPP_OUT_PARAM void* out) {
    std::memset(out, 0, 1);
}

void good_void_ptr_memset_dynamic(SAFECPP_OUT_PARAM void* out, size_t n) {
    std::memset(out, 0, n);
}

void good_ref_memset_full(SAFECPP_OUT_PARAM int& out) {
    std::memset(&out, 0, sizeof(out));
}

void good_ref_addressof_memcpy_full(SAFECPP_OUT_PARAM int& out, const int* src) {
    std::memcpy(std::addressof(out), src, sizeof(out));
}

bool good_bool_full_memset(SAFECPP_OUT_PARAM int* out) {
    std::memset(out, 0, sizeof(*out));
    return true;
}

bool good_bool_partial_returns_false(SAFECPP_OUT_PARAM int* out) {
    std::memset(out, 0, 1);
    return false;
}

void good_big_struct_full(SAFECPP_OUT_PARAM BigStruct* out) {
    std::memset(out, 0, sizeof(BigStruct));
}

void good_padded_struct_full(SAFECPP_OUT_PARAM PaddedStruct* out) {
    std::memset(out, 0, sizeof(*out));
}

void good_piecewise_full(SAFECPP_OUT_PARAM int* out, const char* src) {
    char* p = reinterpret_cast<char*>(out);
    std::memcpy(p, src, 2);
    std::memcpy(p + 2, src + 2, 2);
}

void good_piecewise_add_assign_full(SAFECPP_OUT_PARAM int* out, const char* src) {
    char* p = reinterpret_cast<char*>(out);
    std::memcpy(p, src, 2);
    p += 2;
    std::memcpy(p, src + 2, 2);
}

void good_piecewise_out_of_order(SAFECPP_OUT_PARAM int* out) {
    char* p = reinterpret_cast<char*>(out);
    std::memset(p, 0, 1);
    std::memset(p + 2, 0, 2);
    std::memset(p + 1, 0, 1);
}

void good_piecewise_postinc_full(SAFECPP_OUT_PARAM int* out) {
    char* p = reinterpret_cast<char*>(out);
    std::memset(p++, 0, 1);
    std::memset(p++, 0, 1);
    std::memset(p++, 0, 1);
    std::memset(p++, 0, 1);
}

void good_piecewise_branch_both_cover_low(bool cond,
                                          SAFECPP_OUT_PARAM int* out,
                                          const char* src) {
    char* p = reinterpret_cast<char*>(out);
    if (cond) {
        std::memcpy(p, src, 2);
    } else {
        std::memset(p, 0, 2);
    }
    std::memcpy(p + 2, src + 2, 2);
}

void good_piecewise_branch_init_plus_partial(bool cond,
                                             SAFECPP_OUT_PARAM int* out,
                                             const char* src) {
    char* p = reinterpret_cast<char*>(out);
    if (cond) {
        *out = 42;
    } else {
        std::memcpy(p, src, 2);
    }
    std::memcpy(p + 2, src + 2, 2);
}

void good_struct_both_fields_memset(SAFECPP_OUT_PARAM UnpaddedPair* out) {
    std::memset(&out->a, 0, sizeof(out->a));
    std::memset(&out->b, 0, sizeof(out->b));
}

void good_multi_base_all_pieces(SAFECPP_OUT_PARAM MultiDerived* out) {
    std::memset(static_cast<BaseA*>(out), 0, sizeof(BaseA));
    std::memset(static_cast<BaseB*>(out), 0, sizeof(BaseB));
    std::memset(&out->d, 0, sizeof(out->d));
}

void good_array_ptr_full(SAFECPP_OUT_PARAM int (*arr)[4]) {
    std::memset(arr, 0, sizeof(*arr));
}

void good_array_ptr_deref_full(SAFECPP_OUT_PARAM int (*arr)[4]) {
    std::memset(*arr, 0, sizeof(*arr));
}

void good_array_ref_full(SAFECPP_OUT_PARAM int (&arr)[4]) {
    std::memset(arr, 0, sizeof(arr));
}

void good_array_decayed_full(SAFECPP_OUT_PARAM int arr[4]) {
    std::memset(arr, 0, sizeof(int) * 4);
}

void good_annex_k_full(SAFECPP_OUT_PARAM int* a,
                       SAFECPP_OUT_PARAM int* b,
                       SAFECPP_OUT_PARAM int* c,
                       SAFECPP_OUT_PARAM int* d,
                       const int* src,
                       size_t n) {
    memset_s(a, sizeof(*a), 0, sizeof(*a));
    memcpy_s(b, sizeof(*b), src, sizeof(*src));
    memmove_s(c, sizeof(*c), src, sizeof(*src));
    memset_s(d, sizeof(*d), 0, n);
}

void good_wmemset_full(SAFECPP_OUT_PARAM uint64_t* out) {
    std::wmemset(reinterpret_cast<wchar_t*>(out), L'\0', sizeof(*out) / sizeof(wchar_t));
}

void good_fill_n_and_copy_n_full(SAFECPP_OUT_PARAM int* a,
                                 SAFECPP_OUT_PARAM int* b,
                                 SAFECPP_OUT_PARAM int* c,
                                 const int* src) {
    std::fill_n(a, 1, 0);
    std::copy_n(src, 1, b);
    std::fill_n(reinterpret_cast<char*>(c), sizeof(*c), '\0');
}

}  // namespace r64_out_param_memop_coverage

// ============================================================================
// Round-65: Pointer-based array index collection & evaluated VLA sizeof in CFG
// ============================================================================
namespace r65_ptr_index_and_vla_sizeof {

struct WrapOpt {
    std::optional<int> opt;
};

struct CustomOpt {
    bool engaged = false;
    int val = 0;

    CustomOpt() = default;
    explicit CustomOpt(int v) : engaged(true), val(v) {}

    bool has_value() const { return engaged; }
    explicit operator bool() const { return engaged; }
    int& operator*() { return val; }
    const int& operator*() const { return val; }
    int& value() { return val; }
    const int& value() const { return val; }
};

struct MemberArrHolder {
    std::optional<int> a[2];
    int read_after_assign() {
        a[0] = 1;
        a[1] = 2;
        return **(a + 1);
    }
};

struct CtorArrHolder {
    std::optional<int> a[2];
    int v;
    CtorArrHolder() : a{1, 2}, v(**(a + 1)) {}
};

// --- Thread 1: Positive (safe, MUST NOT warn) ---

int good_deref_offset_codex_repro() {
    std::optional<int> a[2] = {1, 2};
    return **(a + 1);
}

int good_deref_zero() {
    std::optional<int> a[2] = {1, 2};
    return **a;
}

int good_deref_commuted_and_chain() {
    std::optional<int> a[3] = {1, 2, 3};
    int x = **(1 + a);
    int y = **(a + 2 - 1);
    return x + y;
}

int good_deref_addr_elem_offsets() {
    std::optional<int> a[3] = {1, 2, 3};
    int x = **(&a[0] + 1);
    int y = **(&a[1] - 1);
    int z = **(&a[0] + 2);
    return x + y + z;
}

int good_std_array_data_deref() {
    std::array<std::optional<int>, 3> arr = {1, 2, 3};
    int x = **arr.data();
    int y = **(arr.data() + 1);
    int z = **(&arr.front() + 2);
    int w = **(&arr.back() - 1);
    return x + y + z + w;
}

int good_arrow_member_receivers() {
    std::optional<int> a[2] = {1, 2};
    std::array<std::optional<int>, 2> arr = {3, 4};
    int s = a->value() + (a + 1)->value() + (1 + a)->value() + (&a[0] + 1)->value() +
            arr.data()->value() + (arr.data() + 1)->value();
    return s;
}

int good_arrow_has_value_guard(std::optional<int> (&a)[2]) {
    if ((a + 1)->has_value()) {
        return **(a + 1);
    }
    if (a->has_value()) {
        return a->value();
    }
    return 0;
}

int good_subscript_ptr_arith_bases() {
    std::optional<int> a[3] = {1, 2, 3};
    std::array<std::optional<int>, 2> arr = {4, 5};
    int s = *(a + 1)[0] + *(a + 2)[-1] + *(&a[0])[1] + *(&a[1])[-1] + *(arr.data() + 1)[0];
    return s;
}

int good_ref_alias_ptr_offset() {
    std::optional<int> a[2] = {1, 2};
    auto& r = a[0];
    return **(&r + 1);
}

int good_struct_array_arrow_opt() {
    WrapOpt s[2] = {{1}, {2}};
    std::array<WrapOpt, 2> arr = {{{3}, {4}}};
    return *(s + 1)->opt + s->opt.value() + (s + 1)->opt.value() + *(&s[0] + 1)->opt +
           *(arr.data() + 1)->opt;
}

int good_2d_array_ptr_accesses() {
    std::optional<int> m[2][3] = {{1, 2, 3}, {4, 5, 6}};
    int a = *(*(m + 1))[2];
    int b = **(*(m + 1) + 2);
    int c = (*(m + 1) + 2)->value();
    int d = **(m[1] + 2);
    int e = **(&m[0][0] + 2);
    return a + b + c + d + e;
}

int good_expected_ptr_accesses() {
    std::expected<int, int> e[2] = {10, 20};
    return **(e + 1) + (e + 1)->value() + **e;
}

int good_custom_opt_ptr_guards(CustomOpt (&c)[2], TestOptional<int> (&t)[2]) {
    int sum = 0;
    if ((c + 1)->has_value()) {
        sum += **(c + 1) + (c + 1)->value();
    }
    if (*(t + 1)) {
        sum += **(t + 1) + (t + 1)->value();
    }
    if (t->has_value()) {
        sum += **t;
    }
    return sum;
}

int good_large_and_huge_arrays() {
    std::optional<int> big[20] = {1,  2,  3,  4,  5,  6,  7,  8,  9,  10,
                                  11, 12, 13, 14, 15, 16, 17, 18, 19, 20};
    std::optional<int> huge[100000] = {1, 2};
    return **(big + 16) + (big + 17)->value() + **(huge + 1);
}

// --- Thread 1: Negative controls (unsafe, MUST warn) ---

int bad_deref_offset_omitted() {
    std::optional<int> a[2] = {1};
    return **(a + 1);  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_deref_offset_nullopt() {
    std::optional<int> a[2] = {1, std::nullopt};
    return **(a + 1);  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_arrow_value_nullopt() {
    std::optional<int> a[2] = {1, std::nullopt};
    return (a + 1)->value();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_deref_zero_nullopt() {
    std::optional<int> a[2] = {std::nullopt, 2};
    return **a;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_arrow_zero_nullopt() {
    std::optional<int> a[2] = {std::nullopt, 2};
    return a->value();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_subscript_ptr_arith_omitted() {
    std::optional<int> a[2] = {1};
    return *(a + 1)[0];  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_subscript_neg_idx_omitted() {
    std::optional<int> a[2] = {1};
    return *(a + 2)[-1];  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_std_array_data_omitted() {
    std::array<std::optional<int>, 2> arr = {1};
    return **(arr.data() + 1);  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_std_array_data_arrow_omitted() {
    std::array<std::optional<int>, 2> arr = {1};
    return (arr.data() + 1)->value();  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_struct_array_arrow_nullopt() {
    WrapOpt s[2] = {{1}, {std::nullopt}};
    return *(s + 1)->opt;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_2d_array_omitted() {
    std::optional<int> m[2][3] = {{1, 2, 3}, {4, 5}};
    return **(*(m + 1) + 2);  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_expected_ptr_offset_unexpected() {
    std::expected<int, int> e[2] = {10, std::unexpected(1)};
    return **(e + 1);  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_large_array_omitted() {
    std::optional<int> big[20] = {1};
    return **(big + 16);  // expected-warning {{unchecked dereference of optional/expected value}}
}

// --- Thread 2: Evaluated VLA sizeof & typeid in CFG collector ---
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wvla-cxx-extension"

struct PolyBase {
    virtual ~PolyBase() = default;
};

struct NonPoly {
    int x = 0;
};

PolyBase* reset_and_pick_poly(std::optional<int>& o, PolyBase* p) {
    o.reset();
    return p;
}

NonPoly* reset_and_pick_nonpoly(std::optional<int>& o, NonPoly* p) {
    o.reset();
    return p;
}

// Positive (unsafe, MUST warn)

int bad_vla_sizeof_codex_repro(int n) {
    int a[n];
    std::optional<int> o = 1;
    (void)sizeof((o.reset(), a));
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

void bad_vla_sizeof_unchecked_unwrap_inside(int n, std::optional<int> o) {
    int a[n];
    (void)sizeof(((void)*o, a));  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_type_vla_sizeof_resets_opt(int n) {
    std::optional<int> o = 1;
    (void)sizeof(int[(o.reset(), n)]);
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_2d_type_vla_sizeof_resets_opt(int n) {
    std::optional<int> o = 1;
    (void)sizeof(int[2][(o.reset(), n)]);
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_deref_ptr_to_vla_sizeof_resets_opt(int n) {
    int a[n];
    auto p = &a;
    std::optional<int> o = 1;
    (void)sizeof((o.reset(), *p));
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_typeid_poly_resets_opt(PolyBase* p) {
    std::optional<int> o = 1;
    (void)typeid(*reset_and_pick_poly(o, p));
    return *o;  // expected-warning {{unchecked dereference of optional/expected value}}
}

int bad_vla_sizeof_in_array_init_resets_earlier(int n) {
    int vla[n];
    std::optional<int> a[2] = {1, static_cast<int>(sizeof((a[0].reset(), vla)))};
    return *a[0];  // expected-warning {{unchecked dereference of optional/expected value}}
}

// Negative controls (safe, MUST NOT warn)

int good_fixed_array_sizeof_unevaluated() {
    int fixed[4];
    std::optional<int> o = 1;
    (void)sizeof((o.reset(), fixed));
    return *o;
}

int good_ptr_to_vla_sizeof_unevaluated(int n) {
    int a[n];
    auto p = &a;
    std::optional<int> o = 1;
    (void)sizeof((o.reset(), p));
    (void)sizeof(int (*)[(o.reset(), n)]);
    return *o;
}

int good_alignof_vla_unevaluated(int n) {
    std::optional<int> o = 1;
    (void)alignof(int[(o.reset(), n)]);
    return *o;
}

int good_nested_uneval_inside_vla_sizeof(int n) {
    int a[n];
    std::optional<int> o = 1;
    (void)sizeof(((void)sizeof((o.reset(), 0)), a));
    (void)sizeof(int[((void)sizeof((o.reset(), 0)), n)]);
    return *o;
}

int good_typedef_vla_sizeof_no_reeval(int n) {
    std::optional<int> o = 1;
    typedef int vla_t[(o.reset(), n)];
    o = 2;
    (void)sizeof(vla_t);
    return *o;
}

int good_typeid_nonpoly_unevaluated(NonPoly* p) {
    std::optional<int> o = 1;
    (void)typeid(*reset_and_pick_nonpoly(o, p));
    return *o;
}

void good_vla_sizeof_with_ptr_array_opt_access(int n) {
    int a[n];
    std::optional<int> opts[2] = {1, 2};
    (void)sizeof(((void)**(opts + 1), a));
}

#pragma clang diagnostic pop
}  // namespace r65_ptr_index_and_vla_sizeof

namespace r66_ctor_init_unevaluated {

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunevaluated-expression"
#pragma clang diagnostic ignored "-Wvla-cxx-extension"

struct Base {
    bool b;
    Base(bool v) : b(v) {}
};

struct PolyBase {
    virtual ~PolyBase() = default;
};

struct NonPoly {
    int x = 0;
};

PolyBase* reset_and_pick_poly(std::optional<int>& o, PolyBase* p) {
    o.reset();
    return p;
}

NonPoly* reset_and_pick_nonpoly(std::optional<int>& o, NonPoly* p) {
    o.reset();
    return p;
}

static std::optional<int> g_opt;

// --- Positive (0 FP, safe) tests ---

// Exact Codex reproducer: noexcept(*o) in constructor member initializer.
struct Test {
    bool n;
    Test(std::optional<int> o) : n(noexcept(*o)) {}
};

struct GoodCtorNoexceptValueAndExpected {
    bool n1;
    bool n2;
    bool n3;
    bool n4;
    GoodCtorNoexceptValueAndExpected(std::optional<int> o, std::expected<int, int> e)
        : n1(noexcept(o.value())),
          n2(noexcept(*e)),
          n3(noexcept(e.value())),
          n4(noexcept(e.error())) {}
};

struct GoodCtorSizeofAndAlignof {
    std::size_t s1;
    std::size_t s2;
    std::size_t a1;
    GoodCtorSizeofAndAlignof(std::optional<int> o)
        : s1(sizeof(*o)), s2(sizeof *o), a1(alignof(decltype(*o))) {}
};

struct GoodCtorDecltypeAndTypeof {
    int v1;
    int v2;
    int v3;
    int v4;
    GoodCtorDecltypeAndTypeof(std::optional<int> o)
        : v1(std::remove_reference_t<decltype(*o)>{0}),
          v2(decltype(*o + 0){0}),
          v3(static_cast<std::remove_reference_t<decltype(*o)>>(0)),
          v4(__typeof__(*o + 0){0}) {}
};

struct GoodCtorTypeidNonPoly {
    const std::type_info* t1;
    const std::type_info* t2;
    GoodCtorTypeidNonPoly(std::optional<int> o)
        : t1(&typeid(*o)), t2(&typeid(decltype(*o))) {}
};

struct GoodCtorRequires {
    bool r;
    GoodCtorRequires(std::optional<int> o) : r(requires { *o; }) {}
};

struct GoodCtorUnevalBuiltinsAndSelection {
    int b1;
    int b2;
    int b3;
    int b4;
    GoodCtorUnevalBuiltinsAndSelection(std::optional<int> o)
        : b1(__builtin_constant_p(*o)),
          b2(__builtin_choose_expr(true, 1, *o)),
          b3(_Generic(*o, int: 1, default: 0)),
          b4(_Generic(0, double: *o, int: 1)) {}
};

struct GoodCtorBaseInit : Base {
    GoodCtorBaseInit(std::optional<int> o) : Base(noexcept(*o)) {}
};

struct GoodCtorDelegating {
    bool n;
    GoodCtorDelegating(bool v) : n(v) {}
    GoodCtorDelegating(std::optional<int> o) : GoodCtorDelegating(noexcept(*o)) {}
};

struct GoodCtorFunctionTryBlock {
    bool n;
    GoodCtorFunctionTryBlock(std::optional<int> o) try : n(noexcept(*o)) {
    } catch (...) {
    }
};

struct GoodCtorDefaultMemberInit {
    std::optional<int> o;
    bool n = noexcept(*o);
    const std::type_info* t = &typeid(*o);
    GoodCtorDefaultMemberInit(std::optional<int> in) : o(in) {}
};

struct GoodCtorDefaultArg {
    int x;
    static int pick(bool b = noexcept(*g_opt)) { return b ? 1 : 0; }
    GoodCtorDefaultArg() : x(pick()) {}
};

struct GoodCtorCheckedTernary {
    int x;
    GoodCtorCheckedTernary(std::optional<int> o) : x(o.has_value() ? *o : 0) {}
};

struct GoodCtorUnevalSideEffectsPreserved {
    std::optional<int> o;
    bool n;
    const std::type_info* t;
    bool vla_in_noexcept;
    int x;
    GoodCtorUnevalSideEffectsPreserved(int len, NonPoly* p)
        : o(1),
          n(noexcept(o.reset())),
          t(&typeid(*reset_and_pick_nonpoly(o, p))),
          vla_in_noexcept(noexcept(sizeof(int[(o.reset(), len)]))),
          x(*o) {}
};

struct GoodCtorNoexceptCondSeedsOptional {
    std::optional<int> o;
    GoodCtorNoexceptCondSeedsOptional(std::optional<int> in) : o(noexcept(*in) ? 1 : 2) {
        (void)*o;
    }
};

struct GoodCtorLambdaInitCaptureUneval {
    bool n;
    GoodCtorLambdaInitCaptureUneval(std::optional<int> o)
        : n([v = noexcept(*o)] { return v; }()) {}
};

template <typename T>
struct GoodTmplCtor {
    bool n;
    GoodTmplCtor(std::optional<T> o) : n(noexcept(*o)) {}
};

void good_instantiate_tmpl_ctor(std::optional<int> o) {
    GoodTmplCtor<int> t(o);
    (void)t;
}

void good_fn_body_unevaluated_direct_operands(std::optional<int> o) {
    bool n1 = noexcept(*o);
    bool n2 = noexcept(o.value());
    std::size_t s1 = sizeof(*o);
    std::size_t s2 = sizeof *o;
    const std::type_info* t1 = &typeid(*o);
    bool r1 = requires { *o; };
    int b1 = __builtin_constant_p(*o);
    int b2 = __builtin_choose_expr(true, 1, *o);
    int b3 = _Generic(*o, int: 1, default: 0);
    (void)n1;
    (void)n2;
    (void)s1;
    (void)s2;
    (void)t1;
    (void)r1;
    (void)b1;
    (void)b2;
    (void)b3;
}

void good_out_param_poly_typeid_evaluated(SAFECPP_OUT_PARAM int* out, PolyBase* p) {
    (void)typeid(*((*out = 1), p));
}

// --- Negative (0 FN, unsafe) tests ---

struct BadCtorDirectDeref {
    int x;
    BadCtorDirectDeref(std::optional<int> o)
        : x(*o) {}  // expected-warning {{unchecked dereference of optional/expected value}}
};

struct BadCtorMixedUnevalAndEval {
    bool n;
    int x;
    BadCtorMixedUnevalAndEval(std::optional<int> o)
        : n(noexcept(*o)),
          x(*o) {}  // expected-warning {{unchecked dereference of optional/expected value}}
};

struct BadCtorExpectedUnwrap {
    int x;
    BadCtorExpectedUnwrap(std::expected<int, int> e)
        : x(*e) {}  // expected-warning {{unchecked dereference of optional/expected value}}
};

struct BadCtorExpectedValue {
    int x;
    BadCtorExpectedValue(std::expected<int, int> e)
        : x(e.value()) {}  // expected-warning {{unchecked dereference of optional/expected value}}
};

struct BadCtorVlaSizeofUnwrap {
    std::size_t sz;
    BadCtorVlaSizeofUnwrap(std::optional<int> o)
        : sz(sizeof(int[*o])) {}  // expected-warning {{unchecked dereference of optional/expected value}}
};

struct BadCtorVlaSizeofReset {
    std::optional<int> o;
    std::size_t sz;
    int x;
    BadCtorVlaSizeofReset(int len)
        : o(1),
          sz(sizeof(int[(o.reset(), len)])),
          x(*o) {}  // expected-warning {{unchecked dereference of optional/expected value}}
};

struct BadCtorPolyTypeidReset {
    std::optional<int> o;
    const std::type_info* t;
    int x;
    BadCtorPolyTypeidReset(PolyBase* p)
        : o(1),
          t(&typeid(*reset_and_pick_poly(o, p))),
          x(*o) {}  // expected-warning {{unchecked dereference of optional/expected value}}
};

struct BadCtorEvalReset {
    std::optional<int> o;
    int dummy;
    int x;
    BadCtorEvalReset()
        : o(1),
          dummy((o.reset(), 0)),
          x(*o) {}  // expected-warning {{unchecked dereference of optional/expected value}}
};

struct BadCtorDefaultMemberInit {
    std::optional<int> o;
    int x = *o;
    BadCtorDefaultMemberInit(std::optional<int> in)  // expected-warning {{unchecked dereference of optional/expected value}}
        : o(in) {}
};

struct BadCtorDefaultArg {
    int x;
    static int pick(int v = *g_opt) { return v; }
    BadCtorDefaultArg()
        : x(pick()) {}  // expected-warning {{unchecked dereference of optional/expected value}}
};

struct BadCtorChooseSelected {
    int x;
    BadCtorChooseSelected(std::optional<int> o)
        : x(__builtin_choose_expr(false, 1, *o)) {}  // expected-warning {{unchecked dereference of optional/expected value}}
};

struct BadCtorGenericSelected {
    int x;
    BadCtorGenericSelected(std::optional<int> o)
        : x(_Generic(0, int: *o, default: 1)) {}  // expected-warning {{unchecked dereference of optional/expected value}}
};

struct BadCtorBaseInit : Base {
    BadCtorBaseInit(std::optional<int> o)
        : Base(*o != 0) {}  // expected-warning {{unchecked dereference of optional/expected value}}
};

struct BadCtorDelegating {
    bool n;
    BadCtorDelegating(bool v) : n(v) {}
    BadCtorDelegating(std::optional<int> o)
        : BadCtorDelegating(*o != 0) {}  // expected-warning {{unchecked dereference of optional/expected value}}
};

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_out_param_noexcept_only(SAFECPP_OUT_PARAM int* out) {
    bool n = noexcept(*out = 1);
    (void)n;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_out_param_nonpoly_typeid_only(SAFECPP_OUT_PARAM int* out) {
    (void)typeid(*out = 1);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_out_param_builtin_constant_p_only(SAFECPP_OUT_PARAM int* out) {
    (void)__builtin_constant_p(*out = 1);
}

#pragma clang diagnostic pop
}  // namespace r66_ctor_init_unevaluated

// ============================================================================
// Round-67: SAFECPP_OUT_PARAM subobject / member coverage tracking
// (PRRT_kwDOWaTJHM7KsJIF)
// ============================================================================
namespace r67_out_param_subobject_coverage {

struct Pair {
    int a;
    int b;
};

struct Single {
    int a;
};

struct PaddedTrail {
    int a;
    char b;
};

struct PaddedInterior {
    char a;
    int b;
};

struct Inner {
    int x;
    int y;
};

struct Outer {
    Inner inner;
    int other;
};

struct SubWithMethod {
    int v;
    void reset() { v = 0; }
    int read() const { return v; }
};

struct OuterWithMethod {
    SubWithMethod sub;
    int other;
};

struct WithStatic {
    static int s;
    int a;
    int b;
};
int WithStatic::s = 0;

struct WithRef {
    int& ref;
    int val;
};

struct WithConst {
    const int id;
    int val;
};

class WithPrivate {
    int priv;

public:
    int pub;
    void init_all() {
        priv = 1;
        pub = 2;
    }
};

struct Empty {};

struct OnlyEmpty {
    Empty e1;
    [[no_unique_address]] Empty e2;
};

struct WithEmptyBaseAndNua : Empty {
    [[no_unique_address]] Empty tag;
    int a;
    int b;
};

struct PaddedBase {
    int x;
    char c;
};

struct PackedNua {
    [[no_unique_address]] PaddedBase p;
    char d;
};

struct OnlyUnnamedBits {
    unsigned : 4;
    unsigned : 0;
};

struct BitFields {
    unsigned a : 3;
    unsigned : 5;
    unsigned b : 4;
    unsigned : 0;
    unsigned c : 4;
};

struct PolyEmpty {
    virtual ~PolyEmpty() = default;
    void touch() {}
};

struct PolyPair {
    virtual ~PolyPair() = default;
    int a;
    int b;
};

struct DerivedFromPolyEmpty : PolyEmpty {
    int a;
};

struct Base {
    int b;
    void init_base() { b = 1; }
};

struct Derived : Base {
    int d;
};

struct BaseA {
    int a;
};

struct BaseB {
    int b;
};

struct MultiDerived : BaseA, BaseB {
    int d;
};

struct SharedBase {
    int x;
};

struct LeftBase : SharedBase {};
struct RightBase : SharedBase {};
struct BothBases : LeftBase, RightBase {};

struct VBase {
    int v;
};

struct VLeft : virtual VBase {
    int l;
};

struct VRight : virtual VBase {
    int r;
};

struct Diamond : VLeft, VRight {
    int d;
};

union ScalarUnion {
    int i;
    double d;
};

union CharDoubleUnion {
    char c;
    double d;
};

union UnionWithEmpty {
    Empty e;
    int a;
};

union UnionWithPair {
    Pair p;
    double d;
};

struct TaggedAnonUnion {
    int tag;
    union {
        int i;
        double d;
    };
};

struct TaggedNamedUnion {
    int tag;
    CharDoubleUnion u;
};

struct WithSmallArray {
    int arr[2];
    int x;
};

struct WithBigArray {
    char big_buf[64];
    int len;
};

struct WithStdMembers {
    std::string s;
    std::vector<int> v;
    int x;
};

void fill_int_out(SAFECPP_OUT_PARAM int* p);
void fill_int_ref(int& r);
void fill_pair_out(SAFECPP_OUT_PARAM Pair* p);
void fill_base_out(SAFECPP_OUT_PARAM Base* b);
void fill_base_a(BaseA* a);
void fill_base_b(BaseB* b);
void fill_buf(char* buf);
void fill_void(void* p);
bool try_fill_int(SAFECPP_OUT_PARAM int* p);
bool try_fill_double(SAFECPP_OUT_PARAM double* p);

// --- Positive cases (MUST warn: 0 FN) ---

// Exact Codex reproducer from PRRT_kwDOWaTJHM7KsJIF.
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_codex_repro_pair_partial(SAFECPP_OUT_PARAM Pair* out) {
    out->a = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_pair_deref_dot_partial(SAFECPP_OUT_PARAM Pair* out) {
    (*out).a = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_pair_zero_index_partial(SAFECPP_OUT_PARAM Pair* out) {
    out[0].a = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_pair_ref_partial(SAFECPP_OUT_PARAM Pair& out) {
    out.a = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_pair_second_field_only(SAFECPP_OUT_PARAM Pair* out) {
    out->b = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_pair_member_ref_alias_partial(SAFECPP_OUT_PARAM Pair* out) {
    int& ra = out->a;
    ra = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_pair_member_ptr_alias_partial(SAFECPP_OUT_PARAM Pair* out) {
    int* pa = &out->a;
    *pa = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_pair_member_rref_alias_partial(SAFECPP_OUT_PARAM Pair* out) {
    int&& ra = std::move(out->a);
    ra = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_pair_pass_member_to_out_param(SAFECPP_OUT_PARAM Pair* out) {
    fill_int_out(&out->a);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_pair_pass_member_ref_to_helper(SAFECPP_OUT_PARAM Pair* out) {
    fill_int_ref(out->a);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_pair_pass_member_void_ptr(SAFECPP_OUT_PARAM Pair* out) {
    fill_void(&out->a);
}

bool bad_pair_bool_cond_single_member(SAFECPP_OUT_PARAM Pair* out) {
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return try_fill_int(&out->a);
}

bool bad_pair_bool_cond_or_members(SAFECPP_OUT_PARAM Pair* out) {
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return try_fill_int(&out->a) || try_fill_int(&out->b);
}

bool bad_pair_bool_cond_if_missing_b(SAFECPP_OUT_PARAM Pair* out) {
    if (!try_fill_int(&out->a)) return false;
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return true;
}

bool bad_pair_bool_cross_branch_missing(bool cond, SAFECPP_OUT_PARAM Pair* out) {
    bool ok = false;
    if (cond) {
        out->a = 1;
        ok = try_fill_int(&out->b);
    } else {
        ok = try_fill_int(&out->a);
    }
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return ok;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_pair_construct_at_field_only(SAFECPP_OUT_PARAM Pair* out) {
    std::construct_at(&out->a, 1);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_pair_placement_new_field_only(SAFECPP_OUT_PARAM Pair* out) {
    new (&out->a) int(1);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_pair_placement_new_default_uninit(SAFECPP_OUT_PARAM Pair* out) {
    new (out) Pair;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_pair_destroy_at_only(SAFECPP_OUT_PARAM Pair* out) {
    std::destroy_at(out);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_nested_missing_inner_y(SAFECPP_OUT_PARAM Outer* out) {
    out->inner.x = 1;
    out->other = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_nested_missing_other(SAFECPP_OUT_PARAM Outer* out) {
    out->inner = {1, 2};
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_subobject_method_only(SAFECPP_OUT_PARAM OuterWithMethod* out) {
    out->sub.reset();
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_static_member_write_only(SAFECPP_OUT_PARAM WithStatic* out) {
    out->s = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_ref_member_write_through(SAFECPP_OUT_PARAM WithRef* out) {
    out->ref = 1;
    out->val = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_const_member_missing(SAFECPP_OUT_PARAM WithConst* out) {
    out->val = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_private_member_missing(SAFECPP_OUT_PARAM WithPrivate* out) {
    out->pub = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_derived_missing_base(SAFECPP_OUT_PARAM Derived* out) {
    out->d = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_derived_missing_derived_field(SAFECPP_OUT_PARAM Derived* out) {
    out->b = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_derived_base_helper_only(SAFECPP_OUT_PARAM Derived* out) {
    fill_base_out(out);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_derived_base_method_only(SAFECPP_OUT_PARAM Derived* out) {
    out->init_base();
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_derived_base_assign_only(SAFECPP_OUT_PARAM Derived* out) {
    *static_cast<Base*>(out) = Base{1};
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_multi_derived_missing_base_b(SAFECPP_OUT_PARAM MultiDerived* out) {
    fill_base_a(out);
    out->d = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_repeated_base_only_left(SAFECPP_OUT_PARAM BothBases* out) {
    out->LeftBase::x = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_diamond_missing_vbase(SAFECPP_OUT_PARAM Diamond* out) {
    out->l = 1;
    out->r = 2;
    out->d = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_diamond_missing_left(SAFECPP_OUT_PARAM Diamond* out) {
    out->v = 1;
    out->r = 2;
    out->d = 3;
}

// [[no_unique_address]] tail-padding reuse: assigning `out->p` must NOT mark `out->d` written.
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_nua_tail_padding_reuse(SAFECPP_OUT_PARAM PackedNua* out) {
    out->p = PaddedBase{1, 'a'};
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_bitfield_missing_c(SAFECPP_OUT_PARAM BitFields* out) {
    out->a = 1;
    out->b = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_poly_pair_missing_b(SAFECPP_OUT_PARAM PolyPair* out) {
    out->a = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_poly_empty_unwritten(SAFECPP_OUT_PARAM PolyEmpty* out) {
    (void)out;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_union_unwritten(SAFECPP_OUT_PARAM ScalarUnion* out) {
    (void)out;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_union_with_empty_unwritten(SAFECPP_OUT_PARAM UnionWithEmpty* out) {
    (void)out;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_union_struct_member_partial(SAFECPP_OUT_PARAM UnionWithPair* out) {
    out->p.a = 1;
}

bool bad_union_struct_member_partial_bool(SAFECPP_OUT_PARAM UnionWithPair* out) {
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return try_fill_int(&out->p.a);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_union_partial_memset_whole_ptr(SAFECPP_OUT_PARAM CharDoubleUnion* out) {
    std::memset(out, 0, 1);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_tagged_anon_union_missing_union(SAFECPP_OUT_PARAM TaggedAnonUnion* out) {
    out->tag = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_tagged_anon_union_missing_tag(SAFECPP_OUT_PARAM TaggedAnonUnion* out) {
    out->i = 42;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_tagged_named_union_partial_memset(SAFECPP_OUT_PARAM TaggedNamedUnion* out) {
    out->tag = 1;
    std::memset(&out->u, 0, 1);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_struct_array_elem0_only(SAFECPP_OUT_PARAM WithSmallArray* out) {
    out->arr[0] = 1;
    out->x = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_decayed_array_elem0_only(SAFECPP_OUT_PARAM int arr[4]) {
    arr[0] = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_decayed_array_deref_only(SAFECPP_OUT_PARAM int arr[4]) {
    *arr = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_decayed_array_elem0_helper_only(SAFECPP_OUT_PARAM int arr[4]) {
    fill_int_out(&arr[0]);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_ref_array_missing_last(SAFECPP_OUT_PARAM int (&arr)[4]) {
    arr[0] = 1;
    arr[1] = 2;
    arr[2] = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_ptr_array_elem0_only(SAFECPP_OUT_PARAM int (*arr)[4]) {
    (*arr)[0] = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_ref_array_dynamic_index(SAFECPP_OUT_PARAM int (&arr)[4], int i) {
    arr[i] = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_2d_array_missing_elem(SAFECPP_OUT_PARAM int (&mat)[2][2]) {
    mat[0][0] = 1;
    mat[0][1] = 2;
    mat[1][0] = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_big_array_elem0_only(SAFECPP_OUT_PARAM WithBigArray* out) {
    out->big_buf[0] = 'a';
    out->len = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_big_array_dynamic_memset_missing_len(SAFECPP_OUT_PARAM WithBigArray* out, size_t n) {
    std::memset(out->big_buf, 0, n);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_pair_array_arrow_only_elem0(SAFECPP_OUT_PARAM Pair arr[2]) {
    arr->a = 1;
    arr->b = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_std_array_subscript_only_elem0(SAFECPP_OUT_PARAM std::array<int, 2>* out) {
    (*out)[0] = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_std_array_at_only_elem0(SAFECPP_OUT_PARAM std::array<int, 2>* out) {
    out->at(0) = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_std_array_front_only(SAFECPP_OUT_PARAM std::array<int, 2>* out) {
    out->front() = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_std_array_data_elem0_only(SAFECPP_OUT_PARAM std::array<int, 2>* out) {
    out->data()[0] = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_std_array_get0_only(SAFECPP_OUT_PARAM std::array<int, 2>* out) {
    std::get<0>(*out) = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_std_pair_first_only(SAFECPP_OUT_PARAM std::pair<int, int>* out) {
    out->first = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_std_pair_get0_only(SAFECPP_OUT_PARAM std::pair<int, int>* out) {
    std::get<0>(*out) = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_std_members_missing_x(SAFECPP_OUT_PARAM WithStdMembers* out) {
    out->s = "hi";
    out->v.push_back(1);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_bitcast_int_write_on_pair(SAFECPP_OUT_PARAM Pair* out) {
    *reinterpret_cast<int*>(out) = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_bitcast_via_void_write_on_pair(SAFECPP_OUT_PARAM Pair* out) {
    void* vp = out;
    *static_cast<int*>(vp) = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_bitcast_helper_call_on_pair(SAFECPP_OUT_PARAM Pair* out) {
    fill_int_out(reinterpret_cast<int*>(out));
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_branch_missing_b_one_side(bool cond, SAFECPP_OUT_PARAM Pair* out) {
    out->a = 1;
    if (cond) {
        out->b = 2;
    }
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_branch_disjoint_fields(bool cond, SAFECPP_OUT_PARAM Pair* out) {
    if (cond) {
        out->a = 1;
    } else {
        out->b = 2;
    }
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_ternary_missing_b_on_false(bool cond, SAFECPP_OUT_PARAM Pair* out) {
    out->a = 1;
    cond ? (out->b = 2) : (out->a = 3);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_two_pairs_second_partial(SAFECPP_OUT_PARAM Pair* out1, SAFECPP_OUT_PARAM Pair* out2) {
    out1->a = 1;
    out1->b = 2;
    out2->a = 3;
}

template <typename T>
void templ_write_a_only(SAFECPP_OUT_PARAM T* out) {
    out->a = 1;
}

// expected-warning@-4 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void trigger_templ_write_a_only(Single* s, Pair* p) {
    templ_write_a_only<Single>(s);
    templ_write_a_only<Pair>(p);
}

// --- Negative cases (MUST NOT warn: 0 FP) ---

void good_pair_both_fields(SAFECPP_OUT_PARAM Pair* out) {
    out->a = 1;
    out->b = 2;
}

void good_pair_deref_dot_both(SAFECPP_OUT_PARAM Pair* out) {
    (*out).a = 1;
    (*out).b = 2;
}

void good_pair_zero_index_both(SAFECPP_OUT_PARAM Pair* out) {
    out[0].a = 1;
    out[0].b = 2;
}

void good_pair_ref_both(SAFECPP_OUT_PARAM Pair& out) {
    out.a = 1;
    out.b = 2;
}

void good_pair_whole_assign(SAFECPP_OUT_PARAM Pair* out) {
    *out = Pair{1, 2};
}

void good_pair_construct_at(SAFECPP_OUT_PARAM Pair* out) {
    std::construct_at(out, 1, 2);
}

void good_pair_construct_at_both_fields(SAFECPP_OUT_PARAM Pair* out) {
    std::construct_at(&out->a, 1);
    std::construct_at(&out->b, 2);
}

void good_pair_placement_new_init(SAFECPP_OUT_PARAM Pair* out) {
    new (out) Pair{1, 2};
}

void good_pair_placement_new_value_init(SAFECPP_OUT_PARAM Pair* out) {
    new (out) Pair{};
}

void good_pair_whole_helper(SAFECPP_OUT_PARAM Pair* out) {
    fill_pair_out(out);
}

void good_pair_both_field_helpers(SAFECPP_OUT_PARAM Pair* out) {
    fill_int_out(&out->a);
    fill_int_out(&out->b);
}

void good_pair_member_aliases(SAFECPP_OUT_PARAM Pair* out) {
    int& ra = out->a;
    int* pb = &out->b;
    ra = 1;
    *pb = 2;
}

bool good_pair_bool_pre_b_then_try_a(SAFECPP_OUT_PARAM Pair* out) {
    out->b = 2;
    return try_fill_int(&out->a);
}

bool good_pair_bool_and_both(SAFECPP_OUT_PARAM Pair* out) {
    return try_fill_int(&out->a) && try_fill_int(&out->b);
}

bool good_pair_bool_if_chain(SAFECPP_OUT_PARAM Pair* out) {
    if (!try_fill_int(&out->a)) return false;
    if (!try_fill_int(&out->b)) return false;
    return true;
}

bool good_pair_bool_cross_branch_symmetric(bool cond, SAFECPP_OUT_PARAM Pair* out) {
    bool ok = false;
    if (cond) {
        out->a = 1;
        ok = try_fill_int(&out->b);
    } else {
        out->b = 2;
        ok = try_fill_int(&out->a);
    }
    return ok;
}

bool good_pair_partial_then_false(bool cond, SAFECPP_OUT_PARAM Pair* out) {
    out->a = 1;
    if (!cond) return false;
    out->b = 2;
    return true;
}

void good_nested_all_fields(SAFECPP_OUT_PARAM Outer* out) {
    out->inner.x = 1;
    out->inner.y = 2;
    out->other = 3;
}

void good_nested_subobj_plus_other(SAFECPP_OUT_PARAM Outer* out) {
    out->inner = {1, 2};
    out->other = 3;
}

void good_subobject_method_plus_other(SAFECPP_OUT_PARAM OuterWithMethod* out) {
    out->sub.reset();
    out->other = 3;
}

void good_padded_structs_fields_only(SAFECPP_OUT_PARAM PaddedTrail* t,
                                     SAFECPP_OUT_PARAM PaddedInterior* p) {
    t->a = 1;
    t->b = 'x';
    p->a = 'y';
    p->b = 2;
}

void good_mixed_memset_and_field(SAFECPP_OUT_PARAM PaddedInterior* out) {
    std::memset(&out->a, 0, sizeof(out->a));
    out->b = 42;
}

void good_mixed_dynamic_memset_and_field(SAFECPP_OUT_PARAM WithBigArray* out, size_t n) {
    std::memset(out->big_buf, 0, n);
    out->len = 0;
}

void good_const_member_construct_at(SAFECPP_OUT_PARAM WithConst* out) {
    std::construct_at(out, 1, 2);
}

void good_private_member_method(SAFECPP_OUT_PARAM WithPrivate* out) {
    out->init_all();
}

void good_empty_noop(SAFECPP_OUT_PARAM Empty* out) {
    (void)out;
}

void good_empty_assign(SAFECPP_OUT_PARAM Empty* out) {
    *out = {};
}

void good_only_empty_fields(SAFECPP_OUT_PARAM OnlyEmpty* out) {
    (void)out;
}

void good_with_empty_base_and_nua(SAFECPP_OUT_PARAM WithEmptyBaseAndNua* out) {
    out->a = 1;
    out->b = 2;
}

void good_nua_tail_padding_all(SAFECPP_OUT_PARAM PackedNua* out) {
    out->p = PaddedBase{1, 'a'};
    out->d = 'd';
}

void good_unnamed_bitfields_only(SAFECPP_OUT_PARAM OnlyUnnamedBits* out) {
    (void)out;
}

void good_bitfields_complete(SAFECPP_OUT_PARAM BitFields* out) {
    out->a = 1;
    out->b = 2;
    out->c = 3;
}

void good_poly_pair_fields(SAFECPP_OUT_PARAM PolyPair* out) {
    out->a = 1;
    out->b = 2;
}

void good_poly_empty_assign(SAFECPP_OUT_PARAM PolyEmpty* out) {
    *out = {};
}

void good_poly_empty_method(SAFECPP_OUT_PARAM PolyEmpty* out) {
    out->touch();
}

void good_derived_from_poly_empty(SAFECPP_OUT_PARAM DerivedFromPolyEmpty* out) {
    out->a = 1;
}

void good_derived_both_fields(SAFECPP_OUT_PARAM Derived* out) {
    out->b = 1;
    out->d = 2;
}

void good_derived_base_helper_plus_d(SAFECPP_OUT_PARAM Derived* out) {
    fill_base_out(out);
    out->d = 2;
}

void good_multi_derived_all(SAFECPP_OUT_PARAM MultiDerived* out) {
    fill_base_a(out);
    fill_base_b(out);
    out->d = 3;
}

void good_repeated_base_both(SAFECPP_OUT_PARAM BothBases* out) {
    out->LeftBase::x = 1;
    out->RightBase::x = 2;
}

void good_diamond_all_fields(SAFECPP_OUT_PARAM Diamond* out) {
    out->v = 1;
    out->l = 2;
    out->r = 3;
    out->d = 4;
}

void good_diamond_vleft_assign_plus_rest(SAFECPP_OUT_PARAM Diamond* out) {
    *static_cast<VLeft*>(out) = VLeft{};
    out->r = 3;
    out->d = 4;
}

void good_union_single_member(SAFECPP_OUT_PARAM ScalarUnion* out) {
    out->i = 42;
}

void good_union_empty_member_activated(SAFECPP_OUT_PARAM UnionWithEmpty* out) {
    out->e = {};
}

void good_union_pair_member_complete(SAFECPP_OUT_PARAM UnionWithPair* out) {
    out->p.a = 1;
    out->p.b = 2;
}

void good_union_member_memset(SAFECPP_OUT_PARAM CharDoubleUnion* out) {
    std::memset(&out->c, 0, sizeof(out->c));
}

void good_union_whole_memset(SAFECPP_OUT_PARAM CharDoubleUnion* out) {
    std::memset(out, 0, sizeof(*out));
}

void good_tagged_anon_union_complete(SAFECPP_OUT_PARAM TaggedAnonUnion* out) {
    out->tag = 0;
    out->i = 42;
}

void good_tagged_anon_union_branch_then_tag(bool cond, SAFECPP_OUT_PARAM TaggedAnonUnion* out) {
    if (cond) {
        out->i = 42;
    } else {
        out->d = 3.14;
    }
    out->tag = cond ? 0 : 1;
}

bool good_union_bool_cond_single(SAFECPP_OUT_PARAM ScalarUnion* out) {
    return try_fill_int(&out->i);
}

bool good_tagged_union_bool_cond_ternary(bool cond, SAFECPP_OUT_PARAM TaggedAnonUnion* out) {
    out->tag = cond ? 0 : 1;
    return cond ? try_fill_int(&out->i) : try_fill_double(&out->d);
}

void good_struct_small_array_all(SAFECPP_OUT_PARAM WithSmallArray* out) {
    out->arr[0] = 1;
    out->arr[1] = 2;
    out->x = 3;
}

void good_decayed_array_all(SAFECPP_OUT_PARAM int arr[4]) {
    arr[0] = 1;
    arr[1] = 2;
    arr[2] = 3;
    arr[3] = 4;
}

void good_ref_array_ptr_walk(SAFECPP_OUT_PARAM int (&arr)[2]) {
    int* p = arr;
    *p++ = 1;
    *p = 2;
}

void good_ptr_array_all(SAFECPP_OUT_PARAM int (*arr)[2]) {
    (*arr)[0] = 1;
    (*arr)[1] = 2;
}

void good_2d_array_all(SAFECPP_OUT_PARAM int (&mat)[2][2]) {
    mat[0][0] = 1;
    mat[0][1] = 2;
    mat[1][0] = 3;
    mat[1][1] = 4;
}

void good_big_array_memset_plus_len(SAFECPP_OUT_PARAM WithBigArray* out) {
    std::memset(out->big_buf, 0, sizeof(out->big_buf));
    out->len = 0;
}

void good_big_array_helper_plus_len(SAFECPP_OUT_PARAM WithBigArray* out) {
    fill_buf(out->big_buf);
    out->len = 0;
}

void good_pair_array_both_elems(SAFECPP_OUT_PARAM Pair arr[2]) {
    arr->a = 1;
    arr->b = 2;
    (arr + 1)->a = 3;
    (arr + 1)->b = 4;
}

void good_std_array_zero_len(SAFECPP_OUT_PARAM std::array<int, 0>* out) {
    (void)out;
}

void good_std_array_all_subscript(SAFECPP_OUT_PARAM std::array<int, 2>* out) {
    (*out)[0] = 1;
    (*out)[1] = 2;
}

void good_std_array_front_back(SAFECPP_OUT_PARAM std::array<int, 2>* out) {
    out->front() = 1;
    out->back() = 2;
}

void good_std_array_fill(SAFECPP_OUT_PARAM std::array<int, 2>* out) {
    out->fill(0);
}

void good_std_array_data_memset(SAFECPP_OUT_PARAM std::array<int, 2>* out) {
    std::memset(out->data(), 0, sizeof(*out));
}

void good_std_array_get_all(SAFECPP_OUT_PARAM std::array<int, 2>* out) {
    std::get<0>(*out) = 1;
    std::get<1>(*out) = 2;
}

void good_std_pair_both(SAFECPP_OUT_PARAM std::pair<int, int>* out) {
    out->first = 1;
    out->second = 2;
}

void good_std_pair_get_both(SAFECPP_OUT_PARAM std::pair<int, int>* out) {
    std::get<0>(*out) = 1;
    std::get<1>(*out) = 2;
}

void good_std_members_all(SAFECPP_OUT_PARAM WithStdMembers* out) {
    out->s = "hi";
    out->v.push_back(1);
    out->x = 2;
}

void good_branch_split_remaining(bool cond, SAFECPP_OUT_PARAM Pair* out) {
    out->a = 1;
    if (cond) {
        out->b = 2;
    } else {
        out->b = 3;
    }
}

void good_branch_whole_vs_partial_then_complete(bool cond, SAFECPP_OUT_PARAM Pair* out) {
    if (cond) {
        *out = Pair{1, 2};
    } else {
        out->a = 1;
    }
    out->b = 2;
}

void good_whole_assign_after_partial(bool cond, SAFECPP_OUT_PARAM Pair* out) {
    if (cond) {
        out->a = 1;
    }
    *out = Pair{1, 2};
}

void good_ternary_completes_both_arms(bool cond, SAFECPP_OUT_PARAM Pair* out) {
    out->a = 1;
    cond ? (out->b = 2) : (out->b = 3);
}

void good_void_param_static_cast_write(SAFECPP_OUT_PARAM void* out) {
    *static_cast<int*>(out) = 1;
}

}  // namespace r67_out_param_subobject_coverage

namespace r68_out_param_dtor_eh {

struct Guard {
    Guard() noexcept {}
    ~Guard() noexcept(false);
};

struct NoThrowGuard {
    NoThrowGuard() noexcept {}
    ~NoThrowGuard() noexcept {}
};

struct ImplicitNoThrowGuard {
    ImplicitNoThrowGuard() noexcept {}
    ~ImplicitNoThrowGuard() {}
};

struct DefaultedNoThrowGuard {
    DefaultedNoThrowGuard() noexcept {}
    ~DefaultedNoThrowGuard() = default;
};

struct ThrowCtorGuard {
    ThrowCtorGuard();
    ~ThrowCtorGuard() noexcept;
};

struct ThrowBothGuard {
    ThrowBothGuard();
    ~ThrowBothGuard() noexcept(false);
};

struct Wrap {
    Guard g;
};

struct DefaultedWrap {
    Guard g;
    ~DefaultedWrap() = default;
};

struct NoThrowWrap {
    ImplicitNoThrowGuard g;
};

struct BaseGuard {
    BaseGuard() noexcept {}
    ~BaseGuard() noexcept(false);
};

struct DerivedWrap : BaseGuard {};

struct VirtualThrowingBase {
    VirtualThrowingBase() noexcept {}
    virtual ~VirtualThrowingBase() noexcept(false);
};

struct VirtualNoThrowBase {
    VirtualNoThrowBase() noexcept {}
    virtual ~VirtualNoThrowBase() noexcept;
};

template <bool NoThrow>
struct TplGuard {
    TplGuard() noexcept {}
    ~TplGuard() noexcept(NoThrow);
};

struct Pair {
    int a;
    int b;
};

struct AbortGuard {
    AbortGuard() noexcept {}
    [[noreturn]] ~AbortGuard() noexcept;
};

struct ThrowNoReturnGuard {
    ThrowNoReturnGuard() noexcept {}
    [[noreturn]] ~ThrowNoReturnGuard() noexcept(false);
};

struct ThrowingRange {
    int data[2] = {1, 2};
    ThrowingRange() noexcept {}
    ~ThrowingRange() noexcept(false);
    int* begin() noexcept { return data; }
    int* end() noexcept { return data + 2; }
};

Guard make_guard() noexcept;
ImplicitNoThrowGuard make_nt_guard() noexcept;
Wrap make_wrap() noexcept;
void take_default_guard(Guard g = Guard()) noexcept;
void take_default_nt_guard(ImplicitNoThrowGuard g = ImplicitNoThrowGuard()) noexcept;
void take_throwing_default_arg(int x = (throw 1, 0)) noexcept;
void take_noexcept_default_arg(bool b = noexcept(ThrowCtorGuard{})) noexcept;
void take_sizeof_default_arg(decltype(sizeof(int)) n = sizeof(ThrowCtorGuard{})) noexcept;
void take_requires_default_arg(bool b = requires { ThrowCtorGuard{}; }) noexcept;
void may_throw_helper();

// --- Positive cases (0 FN: must warn) ---

void bad_codex_repro_guard_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        Guard g;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_temp_dtor_before_write(SAFECPP_OUT_PARAM int* out) {
    try {
        make_guard();
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_temp_dtor_same_block_before_write(SAFECPP_OUT_PARAM int* out) {
    try {
        make_guard();
        *out = 1;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
}

void bad_inner_scope_dtor_before_write(SAFECPP_OUT_PARAM int* out) {
    try {
        {
            Guard g;
        }
        *out = 1;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
}

void bad_array_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        Guard arr[2];
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_wrap_member_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        Wrap w;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_defaulted_wrap_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        DefaultedWrap w;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_derived_base_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        DerivedWrap d;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_tpl_guard_false_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        TplGuard<false> g;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_ref_bound_temp_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        const Guard& r = make_guard();
        (void)r;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_delete_dtor(SAFECPP_OUT_PARAM int* out, Guard* p) {
    try {
        delete p;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_delete_array_dtor(SAFECPP_OUT_PARAM int* out, Guard* p) {
    try {
        delete[] p;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_delete_virtual_throwing_dtor(SAFECPP_OUT_PARAM int* out, VirtualThrowingBase* p) {
    try {
        delete p;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_throwing_ctor_before_write(SAFECPP_OUT_PARAM int* out) {
    try {
        ThrowCtorGuard g;
        *out = 1;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
}

void bad_throwing_ctor_and_dtor_before_write(SAFECPP_OUT_PARAM int* out) {
    try {
        ThrowBothGuard g;
        *out = 1;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
}

bool bad_bool_return_false_inner_guard_throws_catch_true(SAFECPP_OUT_PARAM int* out) {
    try {
        Guard inner;
        return false;
    } catch (...) {
        return true;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
}

bool bad_bool_return_expr_temp_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        return (make_guard(), false);
    } catch (...) {
        return true;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
}

void bad_nested_try_uncaught_outer_catch_return(SAFECPP_OUT_PARAM int* out) {
    try {
        try {
            Guard g;
        } catch (int) {
            *out = 1;
            return;
        }
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_nested_try_rethrow_outer_catch_return(SAFECPP_OUT_PARAM int* out) {
    try {
        try {
            Guard g;
        } catch (...) {
            throw;
        }
        *out = 1;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
}

bool bad_outer_guard_destroyed_on_return_from_inner_try(SAFECPP_OUT_PARAM int* out) {
    try {
        Guard outer_g;
        try {
            return false;
        } catch (...) {
            return false;
        }
    } catch (...) {
        return true;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
}

void bad_break_destroys_inner_guard(SAFECPP_OUT_PARAM int* out) {
    for (int i = 0; i < 2; ++i) {
        try {
            Guard inner;
            break;
        } catch (...) {
            return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
        }
    }
    *out = 1;
}

void bad_goto_destroys_inner_guard(SAFECPP_OUT_PARAM int* out) {
    try {
        Guard inner;
        goto done;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
done:
    *out = 1;
}

void bad_conditional_branch_temp_dtor(SAFECPP_OUT_PARAM int* out, bool cond) {
    try {
        (void)(cond && (make_guard(), true));
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_default_arg_temp_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        take_default_guard();
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_lambda_capture_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        auto lam = [g = Guard()]() noexcept {};
        (void)lam;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_structured_binding_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        auto [x] = make_wrap();
        (void)x;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_range_for_temp_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        for (int x : ThrowingRange()) {
            (void)x;
        }
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_partial_subobject_before_dtor(SAFECPP_OUT_PARAM Pair* out) {
    try {
        Guard g;
        out->a = 1;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    out->b = 2;
}

void bad_dtor_in_inner_catch_caught_by_outer(SAFECPP_OUT_PARAM int* out) {
    try {
        try {
            may_throw_helper();
        } catch (...) {
            Guard g;
        }
        *out = 1;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
}

bool bad_function_try_block_guard_dtor(SAFECPP_OUT_PARAM int* out) try {
    Guard g;
    return false;
} catch (...) {
    return true;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
}

void bad_noreturn_throwing_dtor_caught(SAFECPP_OUT_PARAM int* out) {
    try {
        ThrowNoReturnGuard g;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_if_init_guard_dtor(SAFECPP_OUT_PARAM int* out, bool cond) {
    try {
        if (Guard g; cond) {
            *out = 1;
            return;
        }
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_std_array_guard_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        std::array<Guard, 2> arr;
        (void)arr;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_std_pair_guard_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        std::pair<int, Guard> p;
        (void)p;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_std_optional_guard_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        std::optional<Guard> og;
        (void)og;
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

void bad_evaluated_default_arg_throw(SAFECPP_OUT_PARAM int* out) {
    try {
        take_throwing_default_arg();
    } catch (...) {
        return;  // expected-warning {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    }
    *out = 1;
}

// --- Negative cases (0 FP: must NOT warn) ---

void good_write_before_guard_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        Guard g;
        *out = 1;
    } catch (...) {
        return;
    }
}

void good_write_before_guard_decl(SAFECPP_OUT_PARAM int* out) {
    try {
        *out = 1;
        Guard g;
    } catch (...) {
        return;
    }
}

void good_nothrow_guard_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        NoThrowGuard g;
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_implicit_nothrow_guard_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        ImplicitNoThrowGuard g;
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_defaulted_nothrow_guard_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        DefaultedNoThrowGuard g;
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_nothrow_wrap_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        NoThrowWrap w;
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_tpl_guard_true_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        TplGuard<true> g;
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_nothrow_temp_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        make_nt_guard();
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_write_before_temp_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        *out = 1;
        make_guard();
    } catch (...) {
        return;
    }
}

void good_delete_nothrow_dtor(SAFECPP_OUT_PARAM int* out, ImplicitNoThrowGuard* p) {
    try {
        delete p;
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_delete_virtual_nothrow_dtor(SAFECPP_OUT_PARAM int* out, VirtualNoThrowBase* p) {
    try {
        delete p;
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_std_string_vector_nothrow(SAFECPP_OUT_PARAM int* out) {
    try {
        std::string s;
        std::vector<int> v;
        (void)s;
        (void)v;
    } catch (...) {
        return;
    }
    *out = 1;
}

bool good_outer_guard_return_not_caught_by_inner_try(SAFECPP_OUT_PARAM int* out) {
    Guard outer;
    try {
        return false;
    } catch (...) {
        return true;
    }
}

void good_outer_guard_break_not_caught_by_try(SAFECPP_OUT_PARAM int* out) {
    for (int i = 0; i < 2; ++i) {
        Guard outer;
        try {
            break;
        } catch (...) {
            return;
        }
    }
    *out = 1;
}

void good_outer_guard_goto_not_caught_by_try(SAFECPP_OUT_PARAM int* out) {
    Guard outer;
    try {
        goto done;
    } catch (...) {
        return;
    }
done:
    *out = 1;
}

bool good_outer_try_guard_not_caught_by_inner_catch(SAFECPP_OUT_PARAM int* out) {
    try {
        Guard outer_g;
        try {
            return false;
        } catch (...) {
            return true;
        }
    } catch (...) {
        return false;
    }
}

void good_catch_writes_out(SAFECPP_OUT_PARAM int* out) {
    try {
        Guard g;
    } catch (...) {
        *out = 2;
        return;
    }
    *out = 1;
}

void good_catch_falls_through_to_write(SAFECPP_OUT_PARAM int* out) {
    try {
        Guard g;
    } catch (...) {
    }
    *out = 1;
}

void good_catch_rethrows(SAFECPP_OUT_PARAM int* out) {
    try {
        Guard g;
    } catch (...) {
        throw;
    }
    *out = 1;
}

bool good_bool_catch_returns_false(SAFECPP_OUT_PARAM int* out) {
    try {
        Guard g;
        *out = 1;
        return true;
    } catch (...) {
        return false;
    }
}

bool good_bool_return_expr_writes_before_temp_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        return (*out = 1, make_guard(), true);
    } catch (...) {
        return true;
    }
}

void good_partial_subobject_completed_in_catch(SAFECPP_OUT_PARAM Pair* out) {
    try {
        Guard g;
        out->a = 1;
    } catch (...) {
        out->b = 2;
        return;
    }
    out->b = 2;
}

void good_default_arg_nt_temp_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        take_default_nt_guard();
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_default_arg_outside_and_inside_try_clean(SAFECPP_OUT_PARAM int* out) {
    take_default_guard();
    try {
        *out = 1;
        take_default_guard();
    } catch (...) {
        return;
    }
}

void good_function_try_block_writes_before_dtor(SAFECPP_OUT_PARAM int* out) try {
    Guard g;
    *out = 1;
} catch (...) {
    return;
}

void good_noreturn_noexcept_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        AbortGuard g;
    } catch (...) {
        return;
    }
}

void good_early_return_with_local_dtor_no_dup_fallthrough(SAFECPP_OUT_PARAM int* out, bool c) {
    ImplicitNoThrowGuard g;
    if (c) {
        *out = 1;
        return;
    }
    *out = 2;
}

void good_no_try_throwing_dtor(SAFECPP_OUT_PARAM int* out) {
    Guard g;
    *out = 1;
}

void good_std_optional_nt_guard_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        std::optional<ImplicitNoThrowGuard> og;
        (void)og;
    } catch (...) {
        return;
    }
    *out = 1;
}

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunevaluated-expression"

void good_noexcept_uneval_throwing_ctor(SAFECPP_OUT_PARAM int* out) {
    try {
        (void)noexcept(ThrowCtorGuard{});
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_noexcept_uneval_throwing_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        (void)noexcept(Guard{});
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_noexcept_uneval_default_arg_throw(SAFECPP_OUT_PARAM int* out) {
    try {
        (void)noexcept(take_throwing_default_arg());
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_noexcept_uneval_default_arg_guard_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        (void)noexcept(take_default_guard());
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_noexcept_uneval_delete(SAFECPP_OUT_PARAM int* out, Guard* p) {
    try {
        (void)noexcept(delete p);
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_sizeof_uneval_temp_dtor(SAFECPP_OUT_PARAM int* out) {
    try {
        (void)sizeof(make_guard());
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_default_arg_noexcept_expr_not_throwing(SAFECPP_OUT_PARAM int* out) {
    try {
        take_noexcept_default_arg();
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_default_arg_sizeof_expr_not_throwing(SAFECPP_OUT_PARAM int* out) {
    try {
        take_sizeof_default_arg();
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_default_arg_requires_expr_not_throwing(SAFECPP_OUT_PARAM int* out) {
    try {
        take_requires_default_arg();
    } catch (...) {
        return;
    }
    *out = 1;
}

void good_if_constexpr_discarded_guard(SAFECPP_OUT_PARAM int* out) {
    try {
        if constexpr (false) {
            Guard g;
        }
    } catch (...) {
        return;
    }
    *out = 1;
}

#pragma clang diagnostic pop
}  // namespace r68_out_param_dtor_eh

// ============================================================================
// Round 69: SAFECPP_OUT_PARAM union active-member invalidation (IC_kwDOWaTJHM8AAAAB6z29dw)
// ============================================================================
namespace r69_union_active_member_invalidation {

struct Pair {
    int x;
    int y;
};

union U {
    int scalar;
    Pair pair;
};

union U2 {
    struct {
        int a;
        int b;
    } ab;
    struct {
        int x;
        int y;
    } xy;
};

union NestedU {
    int outer_scalar;
    union Inner {
        int inner_scalar;
        Pair pair;
    } inner;
};

struct TaggedAnon {
    int tag;
    union {
        int scalar;
        Pair pair;
    };
};

struct TaggedNamed {
    int tag;
    U u;
};

struct TwoUnions {
    U u1;
    U u2;
};

union UArr {
    int scalar;
    int arr[2];
};

union UStdArr {
    int scalar;
    std::array<int, 2> arr;
};

union UBig {
    int scalar;
    struct {
        char buf[64];
        int tail;
    } big;
};

union UBigTwo {
    struct {
        char a[64];
    } first;
    struct {
        char b[64];
    } second;
};

struct Base {
    int a;
    int b;
};

struct Derived : Base {
    int c;
};

union UDerived {
    int scalar;
    Derived d;
};

struct Empty {};

union UEmptyPair {
    Empty e;
    Pair p;
};

struct WithMethod {
    int x;
    int y;
    void touch() { x = 1; }
};

union UMethod {
    int scalar;
    struct {
        WithMethod m;
        int z;
    } s;
};

union UBitfield {
    int scalar;
    struct {
        unsigned a : 4;
        unsigned b : 4;
    } bf;
};

void fill_int(SAFECPP_OUT_PARAM int* p);
void fill_int_ref(int& r);
void fill_void(void* p);
bool try_fill_int(SAFECPP_OUT_PARAM int* p);
bool try_fill_pair(SAFECPP_OUT_PARAM Pair* p);
bool try_fill_u(SAFECPP_OUT_PARAM U* u);
U make_u();

// --- Positive cases (MUST warn: 0 FN) ---

// Exact Codex reproducer from IC_kwDOWaTJHM8AAAAB6z29dw.
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_codex_repro_scalar_to_pair_x(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    out->pair.x = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_codex_repro_ref_param(SAFECPP_OUT_PARAM U& out) {
    out.scalar = 1;
    out.pair.x = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_codex_repro_pair_y_only(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    out->pair.y = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_reswitch_pair_x_scalar_pair_x(SAFECPP_OUT_PARAM U* out) {
    out->pair.x = 1;
    out->scalar = 2;
    out->pair.x = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_reswitch_pair_complete_scalar_pair_x(SAFECPP_OUT_PARAM U* out) {
    out->pair.x = 1;
    out->pair.y = 2;
    out->scalar = 3;
    out->pair.x = 4;
}

// Same-size 2-struct union: prior ByteCoverage [0,8) from `ab` must not revive `xy.y`.
// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_u2_same_size_structs_byte_coverage(SAFECPP_OUT_PARAM U2* out) {
    out->ab = {1, 2};
    out->xy.x = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_u2_fields_then_xy_x(SAFECPP_OUT_PARAM U2* out) {
    out->ab.a = 1;
    out->ab.b = 2;
    out->xy.x = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_u2_memset_xy_x_after_ab(SAFECPP_OUT_PARAM U2* out) {
    out->ab = {1, 2};
    std::memset(&out->xy.x, 0, sizeof(int));
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_whole_union_assign_then_pair_x(SAFECPP_OUT_PARAM U* out) {
    *out = make_u();
    out->pair.x = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_pair_x_then_whole_assign_then_pair_y(SAFECPP_OUT_PARAM U* out) {
    out->pair.x = 1;
    *out = make_u();
    out->pair.y = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_whole_union_memset_then_pair_x(SAFECPP_OUT_PARAM U* out) {
    std::memset(out, 0, sizeof(*out));
    out->pair.x = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_whole_union_memcpy_then_pair_x(SAFECPP_OUT_PARAM U* out, const void* src) {
    out->pair = {1, 2};
    std::memcpy(out, src, sizeof(*out));
    out->pair.x = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_u2_whole_memcpy_then_xy_x(SAFECPP_OUT_PARAM U2* out, const U2& src) {
    out->xy = {1, 2};
    std::memcpy(out, &src, sizeof(*out));
    out->xy.x = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_char_cast_memset_then_pair_x(SAFECPP_OUT_PARAM U* out) {
    out->pair = {1, 2};
    std::memset(reinterpret_cast<char*>(out), 0, sizeof(*out));
    out->pair.x = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_branch_scalar_or_pair_x_then_pair_y(bool cond, SAFECPP_OUT_PARAM U* out) {
    if (cond) {
        out->scalar = 1;
    } else {
        out->pair.x = 2;
    }
    out->pair.y = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_branch_scalar_or_pair_complete_then_pair_x(bool cond, SAFECPP_OUT_PARAM U* out) {
    if (cond) {
        out->scalar = 1;
    } else {
        out->pair.x = 1;
        out->pair.y = 2;
    }
    out->pair.x = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_branch_only_then_scalar_then_pair_x(bool cond, SAFECPP_OUT_PARAM U* out) {
    if (cond) {
        out->scalar = 1;
    }
    out->pair.x = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_loop_switches_union_partial(int n, SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    for (int i = 0; i < n; ++i) {
        out->pair.x = i;
    }
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_loop_switches_to_scalar_then_pair_x(int n, SAFECPP_OUT_PARAM U* out) {
    out->pair = {1, 2};
    for (int i = 0; i < n; ++i) {
        out->scalar = i;
    }
    out->pair.x = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_tagged_anon_union_switch_partial(SAFECPP_OUT_PARAM TaggedAnon* out) {
    out->tag = 1;
    out->scalar = 2;
    out->pair.x = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_tagged_named_union_switch_partial(SAFECPP_OUT_PARAM TaggedNamed* out) {
    out->tag = 1;
    out->u.scalar = 2;
    out->u.pair.x = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_tagged_memset_whole_then_pair_x(SAFECPP_OUT_PARAM TaggedAnon* out) {
    std::memset(out, 0, sizeof(*out));
    out->pair.x = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_nested_union_outer_to_inner_pair_x(SAFECPP_OUT_PARAM NestedU* out) {
    out->outer_scalar = 1;
    out->inner.pair.x = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_nested_union_inner_scalar_to_pair_x(SAFECPP_OUT_PARAM NestedU* out) {
    out->inner.inner_scalar = 1;
    out->inner.pair.x = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_nested_union_whole_inner_assign_then_pair_x(SAFECPP_OUT_PARAM NestedU* out,
                                                     NestedU::Inner src) {
    out->inner.pair = {1, 2};
    out->inner = src;
    out->inner.pair.x = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_two_unions_switch_second_partial(SAFECPP_OUT_PARAM TwoUnions* out) {
    out->u1.scalar = 1;
    out->u2.scalar = 2;
    out->u2.pair.x = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_helper_ptr_switches_union(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    fill_int(&out->pair.x);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_helper_ref_switches_union(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    fill_int_ref(out->pair.x);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_helper_void_ptr_switches_union(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    fill_void(&out->pair.x);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_construct_at_switches_union(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    std::construct_at(&out->pair.x, 2);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_placement_new_int_switches_union(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    new (&out->pair.x) int(2);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_placement_new_default_pair_switches_union(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    new (&out->pair) Pair;
}

bool bad_cond_helper_return_pair_x_after_scalar(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return try_fill_int(&out->pair.x);
}

bool bad_cond_helper_if_not_pair_x_after_scalar(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    if (!try_fill_int(&out->pair.x)) return false;
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return true;
}

bool bad_cond_helper_ignored_clobbers_scalar(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    (void)try_fill_int(&out->pair.x);
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return true;
}

bool bad_cond_helper_stale_bool_guard_after_switch(SAFECPP_OUT_PARAM U* out) {
    bool ok = try_fill_int(&out->pair.x);
    out->scalar = 1;
    if (ok) {
        out->pair.y = 2;
    }
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return true;
}

bool bad_cond_helper_joined_guard_then_switch(bool cond, SAFECPP_OUT_PARAM U* out) {
    bool ok = false;
    if (cond) {
        out->scalar = 1;
        ok = true;
    } else {
        out->pair = {1, 2};
        ok = true;
    }
    out->pair.x = 3;
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return ok;
}

bool bad_cond_helper_whole_union_then_pair_x(SAFECPP_OUT_PARAM U* out) {
    out->pair = {1, 2};
    if (!try_fill_u(out)) return false;
    out->pair.x = 3;
    // expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
    return true;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_ptr_alias_switches_union(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    int* px = &out->pair.x;
    *px = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_ref_alias_switches_union(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    int& rx = out->pair.x;
    rx = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_c_array_alt_partial_switch(SAFECPP_OUT_PARAM UArr* out) {
    out->scalar = 1;
    out->arr[0] = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_c_array_alt_dynamic_index_switch(int i, SAFECPP_OUT_PARAM UArr* out) {
    out->scalar = 1;
    out->arr[i] = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_std_array_alt_partial_switch(SAFECPP_OUT_PARAM UStdArr* out) {
    out->scalar = 1;
    out->arr[0] = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_unexpanded_array_elem_switch(SAFECPP_OUT_PARAM UBig* out) {
    out->scalar = 1;
    out->big.buf[0] = 'a';
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_unexpanded_same_size_half_memset_switch(SAFECPP_OUT_PARAM UBigTwo* out) {
    std::memset(out->first.a, 0, 64);
    std::memset(out->second.b, 0, 32);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_derived_base_subobject_switch(SAFECPP_OUT_PARAM UDerived* out) {
    out->scalar = 1;
    static_cast<Base&>(out->d) = {1, 2};
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_empty_alt_to_pair_x(SAFECPP_OUT_PARAM UEmptyPair* out) {
    out->e = {};
    out->p.x = 1;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_method_call_switches_union(SAFECPP_OUT_PARAM UMethod* out) {
    out->scalar = 1;
    out->s.m.touch();
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_compound_assign_switches_union(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    out->pair.x += 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_union_bitfield_switch_partial(SAFECPP_OUT_PARAM UBitfield* out) {
    out->scalar = 1;
    out->bf.a = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_array_of_unions_switch_elem1(SAFECPP_OUT_PARAM U (*out)[2]) {
    (*out)[0].scalar = 1;
    (*out)[1].scalar = 2;
    (*out)[1].pair.x = 3;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_fill_n_switches_union(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    std::fill_n(&out->pair.x, 1, 2);
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_char_cast_pair_x_switches_union(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    *reinterpret_cast<char*>(&out->pair.x) = 2;
}

// expected-warning@+1 {{SAFECPP_OUT_PARAM parameter may be left uninitialized on return}}
void bad_two_out_params_switch_second(SAFECPP_OUT_PARAM U* a, SAFECPP_OUT_PARAM U* b) {
    a->scalar = 1;
    b->scalar = 2;
    b->pair.x = 3;
}

// --- Negative controls (MUST NOT warn: 0 FP) ---

void good_same_alt_pair_x_then_y(SAFECPP_OUT_PARAM U* out) {
    out->pair.x = 1;
    out->pair.y = 2;
}

void good_same_alt_overwrite_x_after_complete(SAFECPP_OUT_PARAM U* out) {
    out->pair.x = 1;
    out->pair.y = 2;
    out->pair.x = 3;
}

void good_pair_whole_assign_then_tweak_x(SAFECPP_OUT_PARAM U* out) {
    out->pair = {1, 2};
    out->pair.x = 3;
}

void good_switch_scalar_to_complete_pair(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    out->pair.x = 2;
    out->pair.y = 3;
}

void good_switch_scalar_to_whole_pair(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    out->pair = {2, 3};
}

void good_switch_pair_to_scalar(SAFECPP_OUT_PARAM U* out) {
    out->pair.x = 1;
    out->pair.y = 2;
    out->scalar = 3;
}

void good_switch_partial_pair_to_scalar(SAFECPP_OUT_PARAM U* out) {
    out->pair.x = 1;
    out->scalar = 2;
}

void good_switch_u2_ab_to_complete_xy(SAFECPP_OUT_PARAM U2* out) {
    out->ab = {1, 2};
    out->xy.x = 3;
    out->xy.y = 4;
}

void good_branch_join_different_complete_alts(bool cond, SAFECPP_OUT_PARAM U* out) {
    if (cond) {
        out->scalar = 1;
    } else {
        out->pair.x = 2;
        out->pair.y = 3;
    }
}

void good_branch_join_same_pair_then_tweak_x(bool cond, SAFECPP_OUT_PARAM U* out) {
    if (cond) {
        out->pair = {1, 2};
    } else {
        out->pair.x = 3;
        out->pair.y = 4;
    }
    out->pair.x = 5;
}

void good_branch_join_pair_complete_or_pair_x_then_y(bool cond, SAFECPP_OUT_PARAM U* out) {
    if (cond) {
        out->pair = {1, 2};
    } else {
        out->pair.x = 3;
    }
    out->pair.y = 4;
}

void good_branch_join_both_pair_x_then_y(bool cond, SAFECPP_OUT_PARAM U* out) {
    if (cond) {
        out->pair.x = 1;
    } else {
        out->pair.x = 2;
    }
    out->pair.y = 3;
}

void good_tagged_anon_switch_and_complete(SAFECPP_OUT_PARAM TaggedAnon* out) {
    out->tag = 1;
    out->scalar = 2;
    out->pair.x = 3;
    out->pair.y = 4;
}

void good_tagged_named_memset_then_complete_pair(SAFECPP_OUT_PARAM TaggedNamed* out) {
    std::memset(out, 0, sizeof(*out));
    out->u.pair.x = 3;
    out->u.pair.y = 4;
}

void good_two_unions_switch_second_complete(SAFECPP_OUT_PARAM TwoUnions* out) {
    out->u1.scalar = 1;
    out->u2.scalar = 2;
    out->u2.pair.x = 3;
    out->u2.pair.y = 4;
}

void good_nested_union_switch_and_complete(SAFECPP_OUT_PARAM NestedU* out) {
    out->outer_scalar = 1;
    out->inner.pair.x = 2;
    out->inner.pair.y = 3;
}

void good_nested_union_inner_switch_to_scalar(SAFECPP_OUT_PARAM NestedU* out) {
    out->inner.pair = {1, 2};
    out->inner.inner_scalar = 3;
}

void good_whole_union_assign_after_scalar(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    *out = make_u();
}

void good_placement_new_whole_pair_after_scalar(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    new (&out->pair) Pair{1, 2};
}

void good_construct_at_both_fields_after_scalar(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    std::construct_at(&out->pair.x, 1);
    std::construct_at(&out->pair.y, 2);
}

bool good_cond_helper_switch_and_complete(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    if (!try_fill_int(&out->pair.x)) return false;
    out->pair.y = 2;
    return true;
}

bool good_cond_helper_and_both_fields(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    return try_fill_int(&out->pair.x) && try_fill_int(&out->pair.y);
}

bool good_cond_helper_whole_pair(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    return try_fill_pair(&out->pair);
}

bool good_cond_helper_pair_then_tweak_x(SAFECPP_OUT_PARAM U* out) {
    if (!try_fill_pair(&out->pair)) return false;
    out->pair.x = 99;
    return true;
}

bool good_cond_helper_tag_preserved_across_union_switch(SAFECPP_OUT_PARAM TaggedAnon* out) {
    bool ok = try_fill_int(&out->tag);
    out->scalar = 1;
    out->pair.x = 2;
    out->pair.y = 3;
    return ok;
}

void good_loop_rewrites_same_pair_field(int n, SAFECPP_OUT_PARAM U* out) {
    out->pair = {0, 0};
    for (int i = 0; i < n; ++i) {
        out->pair.x = i;
    }
}

void good_loop_switches_to_complete_scalar(int n, SAFECPP_OUT_PARAM U* out) {
    out->pair = {0, 0};
    for (int i = 0; i < n; ++i) {
        out->scalar = i;
    }
}

void good_u2_memset_x_then_y_then_tweak_x(SAFECPP_OUT_PARAM U2* out) {
    std::memset(&out->xy.x, 0, sizeof(int));
    std::memset(&out->xy.y, 0, sizeof(int));
    out->xy.x = 99;
}

void good_unexpanded_two_half_memsets_plus_tail(SAFECPP_OUT_PARAM UBig* out) {
    std::memset(out->big.buf, 0, 32);
    std::memset(out->big.buf + 32, 0, 32);
    out->big.tail = 1;
}

void good_c_array_alt_both_elems_after_scalar(SAFECPP_OUT_PARAM UArr* out) {
    out->scalar = 1;
    out->arr[0] = 2;
    out->arr[1] = 3;
}

void good_std_array_alt_both_elems_after_scalar(SAFECPP_OUT_PARAM UStdArr* out) {
    out->scalar = 1;
    out->arr[0] = 2;
    out->arr[1] = 3;
}

void good_destroy_at_then_reinit_scalar(SAFECPP_OUT_PARAM U* out) {
    out->scalar = 1;
    std::destroy_at(&out->scalar);
    out->scalar = 2;
}

void good_union_bitfield_switch_complete(SAFECPP_OUT_PARAM UBitfield* out) {
    out->scalar = 1;
    out->bf.a = 3;
    out->bf.b = 5;
}

void good_array_of_unions_switch_elem1_complete(SAFECPP_OUT_PARAM U (*out)[2]) {
    (*out)[0].scalar = 1;
    (*out)[1].scalar = 2;
    (*out)[1].pair.x = 3;
    (*out)[1].pair.y = 4;
}

void good_split_whole_union_memset(SAFECPP_OUT_PARAM U* out) {
    std::memset(out, 0, 4);
    std::memset(reinterpret_cast<char*>(out) + 4, 0, 4);
}

void good_two_out_params_independent_unions(SAFECPP_OUT_PARAM U* a, SAFECPP_OUT_PARAM U* b) {
    a->scalar = 1;
    b->scalar = 2;
    b->pair.x = 3;
    b->pair.y = 4;
}

}  // namespace r69_union_active_member_invalidation

#pragma clang diagnostic pop
