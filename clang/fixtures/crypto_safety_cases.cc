#include "safecpp/crypto_safety.h"

#include <array>
#include <algorithm>
#include <initializer_list>
#include <new>
#include <string_view>
#include <span>

extern "C" {
int memcmp(const void*, const void*, unsigned long);
int bcmp(const void*, const void*, unsigned long);
int strcmp(const char*, const char*);
int strncmp(const char*, const char*, unsigned long);
int strcasecmp(const char*, const char*);
int strncasecmp(const char*, const char*, unsigned long);
void* memset(void*, int, unsigned long);
void bzero(void*, unsigned long);
void* memcpy(void*, const void*, unsigned long);
void* memmove(void*, const void*, unsigned long);
void explicit_bzero(void*, unsigned long);
void OPENSSL_cleanse(void*, unsigned long);
void sodium_memzero(void*, unsigned long);
void memset_explicit(void*, int, unsigned long);
int memset_s(void*, unsigned long, int, unsigned long);
}

// Fake global/extern-"C" helpers matching safecpp names must NOT be trusted for Rules B/D.
void secure_zero(void* p, unsigned long n) {
    unsigned char* b = static_cast<unsigned char*>(p);
    for (unsigned long i = 0; i < n; ++i) b[i] = 0;
}
extern "C" void explicit_zero(void* p, unsigned long n) { (void)p; (void)n; }

struct CustomPlacementArg {
    const unsigned char* source;
};
static unsigned char custom_new_storage;
void* operator new(::size_t, CustomPlacementArg) noexcept { return &custom_new_storage; }
void operator delete(void*, CustomPlacementArg) noexcept {}

namespace crypto_cases {

using safecpp::u8;
using safecpp::u32;
using safecpp::u64;
using ::size_t;

namespace ranges {
struct equal_fn {
    bool operator()(const u8*, const u8*, const u8*, const u8*) const;
};
inline constexpr equal_fn equal{};
struct fill_fn {
    void operator()(u8*, u8*, u8) const;
};
inline constexpr fill_fn fill{};
}  // namespace ranges

struct HmacTag {};

struct SAFECPP_SENSITIVE RawKey {
    u8 bytes[32]{};
};

struct SAFECPP_SENSITIVE RaiiKey {
    u8 bytes[32]{};
    ~RaiiKey() noexcept { safecpp::secure_zero(bytes, sizeof(bytes)); }
};

struct SAFECPP_SENSITIVE CustomAnnotatedWipeKey {
    u8 bytes[32]{};
    SAFECPP_SECURE_ZERO void clear() noexcept {
        volatile u8* p = bytes;
        for (size_t i = 0; i < sizeof(bytes); ++i) p[i] = 0;
    }
};

void fill_bytes(u8* dst, size_t len);
void read_bytes(const u8* src, size_t len);

// --- Positive (clean) cases ---

bool good_constant_time_apis(const safecpp::sensitive_value<HmacTag>& a,
                             const safecpp::sensitive_value<HmacTag>& b,
                             const safecpp::secret_buffer<32>& sa,
                             const safecpp::secret_buffer<32>& sb,
                             const u8* raw_secret SAFECPP_SENSITIVE,
                             const u8* expected,
                             size_t len) {
    // Pointer null checks and metadata checks are allowed.
    if (raw_secret == nullptr || expected == nullptr) return false;
    if (!raw_secret) return false;
    if (a.empty() || sa.size() == 0) return false;
    if (a.redact().original_size == 0) return false;

    bool eq1 = safecpp::constant_time_equal(raw_secret, expected, len);
    bool eq2 = safecpp::constant_time_equal(a, b);
    bool eq3 = safecpp::constant_time_equal(sa, sb);
    bool z1 = safecpp::constant_time_is_zero(raw_secret, len);
    bool z2 = safecpp::constant_time_is_zero(sa);
    if (eq1 && eq2 && eq3 && !z1 && !z2) return true;
    return false;
}

u8 good_constant_time_select_and_branch_metadata(bool pub_cond, u8 a, u8 b,
                                                 const safecpp::sensitive_value<HmacTag>& sv) {
    safecpp::origin_authority orig{2, 0x1234u, 443};
    const u8* p = nullptr;
    size_t n = 0;
    if (sv.try_forward(orig, orig, safecpp::forward_policy::SameOriginOnly, &p, &n) ==
        safecpp::forward_outcome::Forwarded) {
        if (p != nullptr && n > 0) {
            return safecpp::constant_time_select(pub_cond, a, b);
        }
    }
    return 0;
}

SAFECPP_CONSTANT_TIME bool good_custom_ct_equal(const u8* a SAFECPP_SENSITIVE,
                                                const u8* b,
                                                size_t len) {
    u32 diff = 0;
    for (size_t i = 0; i < len; ++i) {
        diff |= static_cast<u32>(a[i] ^ b[i]);
    }
    return ((diff - 1u) >> 31) != 0u;
}

void good_use_custom_ct_equal(const u8* a SAFECPP_SENSITIVE, const u8* b, size_t len, int* out) {
    if (good_custom_ct_equal(a, b, len)) {
        *out = 1;
    }
}

void good_ct_select_on_sensitive_cond(bool sflag SAFECPP_SENSITIVE, u8 a, u8 b, u8* out) {
    // constant_time_select accepts sensitive condition without triggering Rule C.
    *out = safecpp::constant_time_select(sflag, a, b);
}

void bad_rule_c_ct_select_result_in_branch(bool sflag SAFECPP_SENSITIVE, u8 a, u8 b, int* out) {
    u8 picked = safecpp::constant_time_select(sflag, a, b);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (picked) *out = 1;
}

void good_custom_annotated_wipe_method() {
    CustomAnnotatedWipeKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
    k.clear();
}

void good_throw_exit_not_rule_d(bool fail) {
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    if (fail) throw 1;
    safecpp::secure_zero(key, sizeof(key));
}

void good_ct_select_with_bool_verdict(const u8* a SAFECPP_SENSITIVE, const u8* b, size_t n,
                                      u8 x, u8 y, u8* out) {
    bool same = safecpp::constant_time_equal(a, b, n);
    *out = safecpp::constant_time_select(same, x, y);
}

void good_secret_erasure_methods() {
    SAFECPP_SENSITIVE u8 k1[32]{};
    fill_bytes(k1, sizeof(k1));
    safecpp::explicit_zero(k1, sizeof(k1));

    SAFECPP_SENSITIVE u8 k2[32]{};
    fill_bytes(k2, sizeof(k2));
    safecpp::secure_zero(k2, sizeof(k2));

    SAFECPP_SENSITIVE u8 k3[32]{};
    fill_bytes(k3, sizeof(k3));
    safecpp::secure_zero_object(k3);

    SAFECPP_SENSITIVE u8 k4[32]{};
    fill_bytes(k4, sizeof(k4));
    explicit_bzero(k4, sizeof(k4));

    SAFECPP_SENSITIVE u8 k5[32]{};
    fill_bytes(k5, sizeof(k5));
    OPENSSL_cleanse(k5, sizeof(k5));

    SAFECPP_SENSITIVE u8 k6[32]{};
    fill_bytes(k6, sizeof(k6));
    sodium_memzero(k6, sizeof(k6));

    SAFECPP_SENSITIVE u8 k7[32]{};
    fill_bytes(k7, sizeof(k7));
    memset_explicit(k7, 0, sizeof(k7));

    // Aliased full wipe clears dirty state.
    SAFECPP_SENSITIVE u8 k8[32]{};
    fill_bytes(k8, sizeof(k8));
    u8* alias = k8;
    safecpp::secure_zero(alias, sizeof(k8));

    // RAII secret_buffer and custom wiping-dtor struct do not warn on exit.
    safecpp::secret_buffer<32> sb;
    u8 src[32]{1};
    (void)sb.try_assign(src, sizeof(src));

    RaiiKey rk{};
    fill_bytes(rk.bytes, sizeof(rk.bytes));

    // Never-written zero-initialized raw sensitive buffer does not warn.
    SAFECPP_SENSITIVE u8 untouched[32]{};
    read_bytes(untouched, sizeof(untouched));
}

void good_volatile_loop_allowed(u8* key SAFECPP_SENSITIVE, size_t n) {
    volatile u8* vp = key;
    for (size_t i = 0; i < n; ++i) {
        vp[i] = 0;
    }
}

SAFECPP_SECURE_ZERO void good_custom_secure_zero_helper(u8* key SAFECPP_SENSITIVE, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        key[i] = 0;
    }
}

void good_overwrite_clears_taint(const u8* secret SAFECPP_SENSITIVE, const u8* pub,
                                 const u8* other, bool cond) {
    const u8* p = secret;
    p = pub;
    (void)memcmp(p, other, 16);

    u8 byte = secret[0];
    byte = 7;
    if (byte) {
        (void)cond;
    }
}

void good_public_code_untouched(const u8* pub_a, const u8* pub_b, u8* pub_buf,
                                const u8* table, u8 idx) {
    if (memcmp(pub_a, pub_b, 16) == 0) {
        memset(pub_buf, 0, 16);
    }
    for (size_t i = 0; i < 16; ++i) pub_buf[i] = 0;
    if (idx) {
        (void)table[idx];
    }
}

void good_early_return_before_write(bool abort_early) {
    SAFECPP_SENSITIVE u8 key[32]{};
    if (abort_early) return;
    fill_bytes(key, sizeof(key));
    safecpp::secure_zero(key, sizeof(key));
}

void good_struct_wipe_and_nrvo() {
    RawKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
    safecpp::secure_zero_object(k);
}

RawKey good_return_struct_by_value() {
    RawKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
    return k;
}

// --- Rule A: Non-constant-time comparisons (CWE-208) ---

int bad_rule_a_lib_calls(const u8* secret SAFECPP_SENSITIVE,
                         const u8* expected,
                         const char* sec_str SAFECPP_SENSITIVE,
                         const char* pub_str) {
    int r = 0;
    // expected-warning@+1 {{[crypto] non-constant-time comparison 'memcmp' on sensitive data}}
    r += memcmp(secret, expected, 32);
    // expected-warning@+1 {{[crypto] non-constant-time comparison '__builtin_memcmp' on sensitive data}}
    r += __builtin_memcmp(secret, expected, 32);
    // expected-warning@+1 {{[crypto] non-constant-time comparison 'bcmp' on sensitive data}}
    r += bcmp(secret, expected, 32);
    // expected-warning@+1 {{[crypto] non-constant-time comparison 'strcmp' on sensitive data}}
    r += strcmp(sec_str, pub_str);
    // expected-warning@+1 {{[crypto] non-constant-time comparison 'strncmp' on sensitive data}}
    r += strncmp(sec_str, pub_str, 16);
    // expected-warning@+1 {{[crypto] non-constant-time comparison 'strcasecmp' on sensitive data}}
    r += strcasecmp(sec_str, pub_str);
    // expected-warning@+1 {{[crypto] non-constant-time comparison 'strncasecmp' on sensitive data}}
    r += strncasecmp(sec_str, pub_str, 16);
    // expected-warning@+1 {{[crypto] non-constant-time comparison 'equal' on sensitive data}}
    r += std::equal(secret, secret + 16, expected) ? 1 : 0;
    // expected-warning@+1 {{[crypto] non-constant-time comparison 'lexicographical_compare' on sensitive data}}
    r += std::lexicographical_compare(secret, secret + 16, expected, expected + 16) ? 1 : 0;
    return r;
}

bool bad_rule_a_ranges_function_object(const u8* secret SAFECPP_SENSITIVE,
                                       const u8* expected) {
    // expected-warning@+1 {{[crypto] non-constant-time comparison 'equal' on sensitive data}}
    return std::ranges::equal(secret, secret + 32, expected, expected + 32);
}

bool bad_rule_a_ranges_containers(std::span<const u8> key SAFECPP_SENSITIVE,
                                  std::span<const u8> expected) {
    // expected-warning@+1 {{[crypto] non-constant-time comparison 'equal' on sensitive data}}
    return std::ranges::equal(key, expected);
}

bool bad_rule_a_ranges_lexicographical(std::span<const u8> key SAFECPP_SENSITIVE,
                                       std::span<const u8> expected) {
    // expected-warning@+1 {{[crypto] non-constant-time comparison 'lexicographical_compare' on sensitive data}}
    return std::ranges::lexicographical_compare(key, expected);
}

bool good_rule_a_ranges_function_object(const u8* a, const u8* b) {
    return std::ranges::equal(a, a + 32, b, b + 32);
}

bool good_rule_a_unrelated_ranges_object(const u8* secret SAFECPP_SENSITIVE,
                                         const u8* expected) {
    return ranges::equal(secret, secret + 32, expected, expected + 32);
}

bool bad_rule_a_direct_ops(u8 s SAFECPP_SENSITIVE, u8 guess,
                           const u8* sp SAFECPP_SENSITIVE, const u8* gp) {
    bool ok = false;
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    ok |= (s == guess);
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    ok |= (s != guess);
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    ok |= (s < guess);
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    ok |= (s <= guess);
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    ok |= (s > guess);
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    ok |= (s >= guess);
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    ok |= (sp[0] == gp[0]);
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    ok |= (*sp == 0);
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    ok |= (sp == gp);
    return ok;
}

void bad_rule_a_std_sv_compare(std::string_view sec_sv SAFECPP_SENSITIVE,
                               std::string_view pub_sv) {
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    (void)(sec_sv == pub_sv);
}

SAFECPP_CONSTANT_TIME void bad_rule_a_in_ct_fn_still_rejects_memcmp(const u8* a SAFECPP_SENSITIVE,
                                                                     const u8* b) {
    // expected-warning@+1 {{[crypto] non-constant-time comparison 'memcmp' on sensitive data}}
    (void)memcmp(a, b, 16);
}

SAFECPP_CONSTANT_TIME bool bad_rule_a_ranges_in_ct_fn(const u8* a SAFECPP_SENSITIVE,
                                                       const u8* b) {
    // expected-warning@+1 {{[crypto] non-constant-time comparison 'equal' on sensitive data}}
    return std::ranges::equal(a, a + 16, b, b + 16);
}

SAFECPP_CONSTANT_TIME bool good_rule_a_ranges_in_ct_fn_public(const u8* a, const u8* b) {
    return std::ranges::equal(a, a + 16, b, b + 16);
}

// --- Rule B: DSE-vulnerable secret erasure (CWE-14 / CWE-226) ---

void bad_rule_b_erasure_calls(u8* key SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] DSE-vulnerable erasure 'memset' on sensitive data}}
    memset(key, 0, 32);
    // expected-warning@+1 {{[crypto] DSE-vulnerable erasure '__builtin_memset' on sensitive data}}
    __builtin_memset(key, 0, 32);
    // expected-warning@+1 {{[crypto] DSE-vulnerable erasure 'bzero' on sensitive data}}
    bzero(key, 32);
    // expected-warning@+1 {{[crypto] DSE-vulnerable erasure '__builtin_bzero' on sensitive data}}
    __builtin_bzero(key, 32);
    // expected-warning@+1 {{[crypto] DSE-vulnerable erasure 'fill' on sensitive data}}
    std::fill(key, key + 32, u8{0});
    // expected-warning@+1 {{[crypto] DSE-vulnerable erasure 'fill_n' on sensitive data}}
    std::fill_n(key, 32, u8{0});
}

void bad_rule_b_ranges_function_object(u8* key SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] DSE-vulnerable erasure 'fill' on sensitive data}}
    std::ranges::fill(key, key + 32, u8{0});
}

void bad_rule_b_ranges_container(std::span<u8> key SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] DSE-vulnerable erasure 'fill' on sensitive data}}
    std::ranges::fill(key, u8{0});
}

void bad_rule_b_ranges_fill_n(u8* key SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] DSE-vulnerable erasure 'fill_n' on sensitive data}}
    std::ranges::fill_n(key, 32, u8{0});
}

void good_rule_b_ranges_function_object(u8* key) {
    std::ranges::fill(key, key + 32, u8{0});
}

void good_rule_b_unrelated_ranges_object(u8* key SAFECPP_SENSITIVE) {
    ranges::fill(key, key + 32, u8{0});
}

void bad_rule_b_non_volatile_loops() {
    SAFECPP_SENSITIVE u8 key1[32]{};
    fill_bytes(key1, sizeof(key1));
    for (size_t i = 0; i < sizeof(key1); ++i) {
        // expected-warning@+1 {{[crypto] DSE-vulnerable non-volatile zeroing loop on sensitive buffer}}
        key1[i] = 0;
    }
    safecpp::secure_zero(key1, sizeof(key1));

    SAFECPP_SENSITIVE u8 key2[32]{};
    fill_bytes(key2, sizeof(key2));
    u8* p = key2;
    for (size_t i = 0; i < sizeof(key2); ++i) {
        // expected-warning@+1 {{[crypto] DSE-vulnerable non-volatile zeroing loop on sensitive buffer}}
        *p++ = 0;
    }
    safecpp::secure_zero(key2, sizeof(key2));

    SAFECPP_SENSITIVE u8 key3[32]{};
    fill_bytes(key3, sizeof(key3));
    for (u8& b : key3) {
        // expected-warning@+1 {{[crypto] DSE-vulnerable non-volatile zeroing loop on sensitive buffer}}
        b = 0;
    }
    safecpp::secure_zero(key3, sizeof(key3));
}

// --- Rule C: Secret-dependent control flow & cache-timing lookup (CWE-208) ---

using UInt4 = unsigned int __attribute__((ext_vector_type(4)));
using UShort4 = unsigned short __attribute__((ext_vector_type(4)));

void bad_rule_c_convertvector(bool* out, UInt4 secret SAFECPP_SENSITIVE) {
    UShort4 converted = __builtin_convertvector(secret, UShort4);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (converted[0]) *out = true;
}

void bad_rule_c_extvector_component(bool* out, UInt4 secret SAFECPP_SENSITIVE) {
    const unsigned component = secret.x;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (component) *out = true;
}

void bad_rule_c_extvector_swizzle(bool* out, UInt4 secret SAFECPP_SENSITIVE) {
    const UInt4 components = secret.wzyx;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (components[0]) *out = true;
}

void good_rule_c_extvector_component_public(bool* out, UInt4 value) {
    const unsigned component = value.x;
    if (component) *out = true;
}

void bad_rule_c_extvector_component_write(u32 secret SAFECPP_SENSITIVE) {
    UInt4 out{};
    out.x = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out[0]) {}
}

void bad_rule_c_extvector_swizzle_write(UInt4 secret SAFECPP_SENSITIVE) {
    UInt4 out{};
    out.xy = secret.zw;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out[0]) {}
}

void good_rule_c_extvector_component_write_public(u32 value) {
    UInt4 out{};
    out.x = value;
    if (out[0]) {}
}

void good_rule_c_convertvector_public(bool* out, UInt4 value) {
    UShort4 converted = __builtin_convertvector(value, UShort4);
    if (converted[0]) *out = true;
}

int bad_rule_c_branches(u8 secret SAFECPP_SENSITIVE, const u8* sbox) {
    int out = 0;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (secret) {
        out += 1;
    }
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    while (secret) {
        out += 2;
        break;
    }
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    switch (secret) {
    case 0:
        out += 3;
        break;
    default:
        out += 4;
        break;
    }
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    out += secret ? 5 : 6;
    // expected-warning@+1 {{[crypto] secret-dependent array subscript (cache-timing side-channel)}}
    out += sbox[secret];
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    out += *(sbox + secret);
    return out;
}

u8 bad_rule_c_std_array_sbox(u8 secret SAFECPP_SENSITIVE, const std::array<u8, 256>& sbox) {
    u8 derived = static_cast<u8>(secret ^ 0x5AU);
    // expected-warning@+1 {{[crypto] secret-dependent array subscript (cache-timing side-channel)}}
    return sbox[derived];
}

int bad_rule_c_initializer_list(u8 secret SAFECPP_SENSITIVE) {
    std::initializer_list<u8> values{secret};
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (*values.begin()) return 1;
    return 0;
}

int good_rule_c_public_initializer_list(u8 public_value) {
    std::initializer_list<u8> values{public_value};
    if (*values.begin()) return 1;
    return 0;
}

// --- Rule D: Unwiped local sensitive buffers exiting scope (CWE-14 / CWE-226) ---

void bad_rule_d_unwiped_array() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
}

void bad_rule_d_early_exit_skips_wipe(bool err) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    if (err) return;
    safecpp::secure_zero(key, sizeof(key));
}

void bad_rule_d_partial_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    safecpp::secure_zero(key, 16);
}

void bad_rule_d_ambiguous_alias_wipe(bool pick_other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    u8 other[32]{};
    fill_bytes(key, sizeof(key));
    u8* target = key;
    if (pick_other) target = other;
    safecpp::secure_zero(target, sizeof(key));
}

void bad_rule_d_atomic_exchange_return_is_weak_alias() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    u8* old = __atomic_exchange_n(&p, static_cast<u8*>(nullptr), __ATOMIC_RELAXED);
    safecpp::secure_zero(old, sizeof(key));
}

void bad_rule_d_atomic_exchange_return_tracks_late_write() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    u8* old = __atomic_exchange_n(&p, static_cast<u8*>(nullptr), __ATOMIC_RELAXED);
    safecpp::secure_zero(key, sizeof(key));
    fill_bytes(old, sizeof(key));
}

void bad_rule_d_unwiped_struct() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('raw')}}
    RawKey raw{};
    fill_bytes(raw.bytes, sizeof(raw.bytes));
}

void bad_rule_d_memset_does_not_satisfy_erasure() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    // expected-warning@+1 {{[crypto] DSE-vulnerable erasure 'memset' on sensitive data}}
    memset(key, 0, sizeof(key));
}

// --- CFG joins, aliases, try_forward out-params, memcpy, lambdas ---

unsigned default_destination_out;

void copy_to_default_destination(unsigned value, unsigned* dst = &default_destination_out) {
    *dst = value;
}

void bad_rule_c_default_destination_out_param(unsigned secret SAFECPP_SENSITIVE) {
    default_destination_out = 0;
    copy_to_default_destination(secret);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (default_destination_out) {}
}

void good_rule_c_default_destination_public(unsigned value) {
    default_destination_out = 0;
    copy_to_default_destination(value);
    if (default_destination_out) {}
}

void bad_cfg_join_and_copy(const u8* secret SAFECPP_SENSITIVE, const u8* pub,
                           const u8* expected, bool branch) {
    const u8* chosen = pub;
    if (branch) chosen = secret;
    // expected-warning@+1 {{[crypto] non-constant-time comparison 'memcmp' on sensitive data}}
    (void)memcmp(chosen, expected, 16);

    u8 copy[16]{};
    memcpy(copy, secret, 16);
    // expected-warning@+1 {{[crypto] non-constant-time comparison 'memcmp' on sensitive data}}
    (void)memcmp(copy, expected, 16);
}

void bad_try_forward_out_param(const safecpp::sensitive_value<HmacTag>& sv, const u8* expected) {
    safecpp::origin_authority orig{2, 0x1234u, 443};
    const u8* out = nullptr;
    size_t len = 0;
    if (sv.try_forward(orig, orig, safecpp::forward_policy::SameOriginOnly, &out, &len) ==
        safecpp::forward_outcome::Forwarded) {
        if (out != nullptr && len > 0) {
            // expected-warning@+1 {{[crypto] non-constant-time comparison 'memcmp' on sensitive data}}
            (void)memcmp(out, expected, len);
        }
    }
}

void bad_lambda_capture(const u8* secret SAFECPP_SENSITIVE, const u8* expected) {
    auto fn = [secret, expected]() {
        // expected-warning@+1 {{[crypto] non-constant-time comparison 'memcmp' on sensitive data}}
        return memcmp(secret, expected, 16) == 0;
    };
    (void)fn();
}

void bad_short_circuit_allows_null_check(const u8* sp SAFECPP_SENSITIVE, int* out) {
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (sp != nullptr && sp[0]) {
        *out = 1;
    }
}

SAFECPP_CONSTANT_TIME void bad_sensitive_var_in_ct_fn_still_rejects_branch(u8 s SAFECPP_SENSITIVE,
                                                                          const u8* sbox,
                                                                          int* out) {
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (s) {
        // expected-warning@+1 {{[crypto] secret-dependent array subscript (cache-timing side-channel)}}
        *out = sbox[s];
    }
}

// --- Regression tests for Sol review findings 1..7 + cleanups ---

// Finding 1: comparisons inside SAFECPP_CONSTANT_TIME used in branch conditions must fail Rule C.
SAFECPP_CONSTANT_TIME int bad_ct_fn_branch_on_comparison(u8 s SAFECPP_SENSITIVE,
                                                         const u8* a SAFECPP_SENSITIVE,
                                                         const u8* b,
                                                         size_t i) {
    int out = 0;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (s == 0) out += 1;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (a[i] != b[i]) out += 2;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    while (s > 0) {
        out += 3;
        break;
    }
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    out += (s == 0) ? 4 : 5;
    return out;
}

// Finding 2: generic lambdas (both captured secret and annotated auto param) must be checked.
void bad_generic_lambda_capture(const u8* secret SAFECPP_SENSITIVE, const u8* expected) {
    auto cmp = [secret](auto other) {
        // expected-warning@+1 {{[crypto] non-constant-time comparison 'memcmp' on sensitive data}}
        return memcmp(secret, other, 16) == 0;
    };
    (void)cmp(expected);
}

void bad_generic_lambda_annotated_param(u8 secret SAFECPP_SENSITIVE) {
    auto check = [](auto s SAFECPP_SENSITIVE) {
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (s) return 1;
        return 0;
    };
    (void)check(secret);
}

// Finding 3: try/catch that catches an exception and exits normally must still warn on Rule D.
void may_throw();
void bad_try_catch_exits_without_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    try {
        fill_bytes(key, sizeof(key));
        may_throw();
        safecpp::secure_zero(key, sizeof(key));
    } catch (...) {
        return;
    }
}

void good_try_catch_wipes_in_catch() {
    SAFECPP_SENSITIVE u8 key[32]{};
    try {
        fill_bytes(key, sizeof(key));
        may_throw();
    } catch (...) {
        safecpp::secure_zero(key, sizeof(key));
        return;
    }
    safecpp::secure_zero(key, sizeof(key));
}

// Finding 4: path-insensitive / partial / incomplete destructors must NOT be exempt from Rule D.
struct SAFECPP_SENSITIVE CondWipeDtorKey {
    bool do_wipe = false;
    u8 bytes[32]{};
    ~CondWipeDtorKey() noexcept {
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (do_wipe) safecpp::secure_zero(bytes, sizeof(bytes));
    }
};

struct SAFECPP_SENSITIVE ShortWipeDtorKey {
    u8 bytes[32]{};
    ~ShortWipeDtorKey() noexcept { safecpp::secure_zero(bytes, 16); }
};

struct SAFECPP_SENSITIVE HalfWipeDtorKey {
    u8 k1[32]{};
    u8 k2[32]{};
    ~HalfWipeDtorKey() noexcept { safecpp::secure_zero(k1, sizeof(k1)); }
};

struct SAFECPP_SENSITIVE NonZeroDtorKey {
    u8 bytes[32]{};
    ~NonZeroDtorKey() noexcept { memset_explicit(bytes, 0xAA, sizeof(bytes)); }
};

extern bool dtor_branch_mode;
struct SAFECPP_SENSITIVE BothBranchWipeDtorKey {
    u8 bytes[32]{};
    ~BothBranchWipeDtorKey() noexcept {
        if (dtor_branch_mode)
            safecpp::secure_zero(bytes, sizeof(bytes));
        else
            safecpp::secure_zero(bytes, sizeof(bytes));
    }
};

struct SAFECPP_SENSITIVE WholeObjWipeDtorKey {
    bool tag = false;
    u8 bytes[32]{};
    ~WholeObjWipeDtorKey() noexcept { safecpp::secure_zero_object(*this); }
};

void bad_rule_d_unsafe_dtors() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('c')}}
    CondWipeDtorKey c{};
    fill_bytes(c.bytes, sizeof(c.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('s')}}
    ShortWipeDtorKey s{};
    fill_bytes(s.bytes, sizeof(s.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('h')}}
    HalfWipeDtorKey h{};
    fill_bytes(h.k1, sizeof(h.k1));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('nz')}}
    NonZeroDtorKey nz{};
    fill_bytes(nz.bytes, sizeof(nz.bytes));
}

void good_rule_d_all_branch_dtor() {
    BothBranchWipeDtorKey ok{};
    fill_bytes(ok.bytes, sizeof(ok.bytes));

    WholeObjWipeDtorKey ok2{};
    fill_bytes(ok2.bytes, sizeof(ok2.bytes));
}

// Finding 5: fake global/extern-"C" secure_zero/explicit_zero must NOT satisfy Rule D.
void bad_fake_global_secure_zero_not_trusted() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[32]{};
    fill_bytes(k1, sizeof(k1));
    ::secure_zero(k1, sizeof(k1));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[32]{};
    fill_bytes(k2, sizeof(k2));
    ::explicit_zero(k2, sizeof(k2));
}

// Finding 6: unproven runtime counts and non-zero fill bytes must NOT satisfy Rule D.
void bad_rule_d_runtime_count_and_nonzero_fill(size_t n) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[32]{};
    fill_bytes(k1, sizeof(k1));
    safecpp::secure_zero(k1, n);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[32]{};
    fill_bytes(k2, sizeof(k2));
    memset_explicit(k2, 0xAA, sizeof(k2));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    SAFECPP_SENSITIVE u8 k3[32]{};
    fill_bytes(k3, sizeof(k3));
    memset_s(k3, 16, 0, sizeof(k3));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    SAFECPP_SENSITIVE u8 k4[32]{};
    fill_bytes(k4, sizeof(k4));
    memset_s(k4, sizeof(k4), 1, sizeof(k4));
}

void good_rule_d_memset_s_zero_full() {
    SAFECPP_SENSITIVE u8 k[32]{};
    fill_bytes(k, sizeof(k));
    memset_s(k, sizeof(k), 0, sizeof(k));
}

// Multi-statement tainted pointer offset lookup (`p = sbox + secret; return *p;`).
u8 bad_multi_stmt_tainted_offset(const u8* sbox, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = sbox + secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

u8 bad_compound_assign_tainted_offset(const u8* sbox, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = sbox;
    p += secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return p[0];
}

u8 good_tainted_offset_cleared_by_overwrite(const u8* sbox, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = sbox + secret;
    p = sbox;
    return *p;
}

// --- Codex review regression tests ---

// Finding 1 (PRRT_kwDOWaTJHM7JZq28): preserve class-level sensitivity for accesses via `this`.
struct UnannotatedBase {
    u8 base_byte = 0;
};

struct SAFECPP_SENSITIVE SensitiveClass : UnannotatedBase {
    u8 bytes[32]{};
    struct Inner {
        u8 val = 0;
    } inner{};

    int bad_this_memcmp(const u8* expected) const {
        // expected-warning@+1 {{[crypto] non-constant-time comparison 'memcmp' on sensitive data}}
        return memcmp(bytes, expected, sizeof(bytes));
    }

    int bad_this_explicit_branch() const {
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (this->bytes[0]) return 1;
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (inner.val) return 2;
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (base_byte) return 3;
        return 0;
    }

    void bad_this_memset() {
        // expected-warning@+1 {{[crypto] DSE-vulnerable erasure 'memset' on sensitive data}}
        memset(this->bytes, 0, sizeof(bytes));
    }

    int bad_this_ptr_alias(const u8* expected) {
        u8* p = this->bytes;
        // expected-warning@+1 {{[crypto] non-constant-time comparison 'memcmp' on sensitive data}}
        return memcmp(p, expected, sizeof(bytes));
    }

    int bad_this_lambda_capture(const u8* expected) const {
        auto fn = [this, expected]() {
            // expected-warning@+1 {{[crypto] non-constant-time comparison 'memcmp' on sensitive data}}
            return memcmp(bytes, expected, sizeof(bytes));
        };
        return fn();
    }

    bool good_this_constant_time(const u8* expected) const {
        return safecpp::constant_time_equal(bytes, expected, sizeof(bytes));
    }
};

// Finding 2 (PRRT_kwDOWaTJHM7JZq2_): invalidate destructor wipe proofs on subsequent writes.
struct SAFECPP_SENSITIVE WipeThenAssignKey {
    u8 bytes[32]{};
    ~WipeThenAssignKey() noexcept {
        safecpp::secure_zero(bytes, sizeof(bytes));
        bytes[0] = 1;
    }
};

struct SAFECPP_SENSITIVE WipeThenCompoundAssignKey {
    u8 bytes[32]{};
    ~WipeThenCompoundAssignKey() noexcept {
        safecpp::secure_zero_object(*this);
        bytes[0] ^= 0x5A;
    }
};

struct SAFECPP_SENSITIVE WipeThenIncKey {
    u8 bytes[32]{};
    ~WipeThenIncKey() noexcept {
        safecpp::secure_zero(bytes, sizeof(bytes));
        ++bytes[0];
    }
};

struct SAFECPP_SENSITIVE WipeThenMemcpyKey {
    u8 bytes[32]{};
    ~WipeThenMemcpyKey() noexcept {
        u8 src[32]{1};
        safecpp::secure_zero(bytes, sizeof(bytes));
        memcpy(bytes, src, sizeof(bytes));
    }
};

struct SAFECPP_SENSITIVE WipeThenMutatingMethodKey {
    u8 bytes[32]{};
    void dirty() noexcept;
    ~WipeThenMutatingMethodKey() noexcept {
        safecpp::secure_zero(bytes, sizeof(bytes));
        dirty();
    }
};

struct SAFECPP_SENSITIVE WipeThenMutatingFreeCallKey {
    u8 bytes[32]{};
    ~WipeThenMutatingFreeCallKey() noexcept {
        safecpp::secure_zero(bytes, sizeof(bytes));
        fill_bytes(bytes, sizeof(bytes));
    }
};

struct SAFECPP_SENSITIVE WipeThenAliasWriteKey {
    u8 bytes[32]{};
    ~WipeThenAliasWriteKey() noexcept {
        u8* p = bytes;
        safecpp::secure_zero(bytes, sizeof(bytes));
        p[0] = 1;
    }
};

struct SAFECPP_SENSITIVE WipeThenPlacementNewKey {
    u8 bytes[32]{};
    ~WipeThenPlacementNewKey() noexcept {
        safecpp::secure_zero(bytes, sizeof(bytes));
        ::new (static_cast<void*>(bytes)) u8(1);
    }
};

struct SAFECPP_SENSITIVE WipeThenRewipeKey {
    u8 bytes[32]{};
    ~WipeThenRewipeKey() noexcept {
        safecpp::secure_zero(bytes, sizeof(bytes));
        bytes[0] = 1;
        safecpp::secure_zero(bytes, sizeof(bytes));
    }
};

struct SAFECPP_SENSITIVE WipeThenReadOnlyCallKey {
    u8 bytes[32]{};
    ~WipeThenReadOnlyCallKey() noexcept {
        safecpp::secure_zero(bytes, sizeof(bytes));
        read_bytes(bytes, sizeof(bytes));
    }
};

void bad_rule_d_wipe_then_write_dtors() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('a')}}
    WipeThenAssignKey a{};
    fill_bytes(a.bytes, sizeof(a.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('c')}}
    WipeThenCompoundAssignKey c{};
    fill_bytes(c.bytes, sizeof(c.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('i')}}
    WipeThenIncKey i{};
    fill_bytes(i.bytes, sizeof(i.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('m')}}
    WipeThenMemcpyKey m{};
    fill_bytes(m.bytes, sizeof(m.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('mm')}}
    WipeThenMutatingMethodKey mm{};
    fill_bytes(mm.bytes, sizeof(mm.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('fc')}}
    WipeThenMutatingFreeCallKey fc{};
    fill_bytes(fc.bytes, sizeof(fc.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('aw')}}
    WipeThenAliasWriteKey aw{};
    fill_bytes(aw.bytes, sizeof(aw.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('pn')}}
    WipeThenPlacementNewKey pn{};
    fill_bytes(pn.bytes, sizeof(pn.bytes));
}

void good_rule_d_rewipe_and_readonly_dtors() {
    WipeThenRewipeKey rw{};
    fill_bytes(rw.bytes, sizeof(rw.bytes));

    WipeThenReadOnlyCallKey ro{};
    fill_bytes(ro.bytes, sizeof(ro.bytes));
}

// Codex round 2, Finding 1 (PRRT_kwDOWaTJHM7JZwb8): preserve pointer-offset taint in member fields.
struct OffsetHolder {
    const u8* p = nullptr;
};

u8 bad_field_tainted_offset_assign(OffsetHolder& holder, const u8* sbox, u8 secret SAFECPP_SENSITIVE) {
    holder.p = sbox + secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *holder.p;
}

u8 bad_field_tainted_offset_compound(OffsetHolder& holder, const u8* sbox, u8 secret SAFECPP_SENSITIVE) {
    holder.p = sbox;
    holder.p += secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return holder.p[0];
}

u8 bad_field_tainted_offset_agg_init(const u8* sbox, u8 secret SAFECPP_SENSITIVE) {
    OffsetHolder h{sbox + secret};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *h.p;
}

u8 good_field_tainted_offset_cleared(OffsetHolder& holder, const u8* sbox, u8 secret SAFECPP_SENSITIVE) {
    holder.p = sbox + secret;
    holder.p = sbox;
    return *holder.p;
}

// Codex round 2, Finding 2 (PRRT_kwDOWaTJHM7JZwb-): exempt arrays whose elements have wiping dtors.
void good_rule_d_array_of_wiping_dtors() {
    safecpp::secret_buffer<32> keys[2];
    u8 src[32]{1};
    (void)keys[0].try_assign(src, sizeof(src));

    safecpp::secret_buffer<32> grid[2][2];
    (void)grid[1][0].try_assign(src, sizeof(src));

    BothBranchWipeDtorKey user_keys[2]{};
    fill_bytes(user_keys[0].bytes, sizeof(user_keys[0].bytes));
}

void bad_rule_d_array_of_raw_sensitive_structs() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('keys')}}
    RawKey keys[2]{};
    fill_bytes(keys[0].bytes, sizeof(keys[0].bytes));
}

// Codex round 3, Finding 1 (PRRT_kwDOWaTJHM7JZ0oY): preserve whole-record taint on member reads.
struct ByteHolder {
    u8 byte;
};

struct PtrHolder {
    const u8* p;
};

int bad_whole_record_taint_member_read(u8 secret SAFECPP_SENSITIVE) {
    ByteHolder h{secret};
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (h.byte) return 1;
    ByteHolder h2 = h;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (h2.byte) return 2;
    return 0;
}

int bad_whole_record_taint_ptr_member(const u8* secret_ptr SAFECPP_SENSITIVE, const u8* other) {
    PtrHolder ph{secret_ptr};
    // expected-warning@+1 {{[crypto] non-constant-time comparison 'memcmp' on sensitive data}}
    return memcmp(ph.p, other, 16);
}

// Codex round 3, Finding 2 (PRRT_kwDOWaTJHM7JZ0ob): reject converting-ctor returns for Rule D.
struct ConvertedResult {
    int summary = 0;
    ConvertedResult(const RawKey&) noexcept : summary(1) {}
};

ConvertedResult bad_return_converting_ctor() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k')}}
    RawKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
    return k;
}

RawKey good_return_same_type() {
    RawKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
    return k;
}

// Codex round 4, Finding 1 (PRRT_kwDOWaTJHM7JZ7Kd): include caught EH paths in dtor wipe checks.
struct SAFECPP_SENSITIVE TryCatchMissingWipeDtorKey {
    u8 bytes[32]{};
    ~TryCatchMissingWipeDtorKey() noexcept {
        try {
            may_throw();
            safecpp::secure_zero(bytes, sizeof(bytes));
        } catch (...) {
        }
    }
};

struct SAFECPP_SENSITIVE TryCatchWipesInCatchDtorKey {
    u8 bytes[32]{};
    ~TryCatchWipesInCatchDtorKey() noexcept {
        try {
            may_throw();
            safecpp::secure_zero(bytes, sizeof(bytes));
        } catch (...) {
            safecpp::secure_zero(bytes, sizeof(bytes));
        }
    }
};

void bad_rule_d_dtor_try_catch_missing_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k')}}
    TryCatchMissingWipeDtorKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
}

void good_rule_d_dtor_try_catch_wipes_in_catch() {
    TryCatchWipesInCatchDtorKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
}

// Codex round 4, Finding 2 (PRRT_kwDOWaTJHM7JZ7Kh): propagate sensitivity through structured bindings.
#if __cplusplus >= 201703L
struct SecretPair {
    u8 x;
    u8 y;
};

int bad_structured_binding_ref(const SecretPair& secret_pair SAFECPP_SENSITIVE) {
    const auto& [x, y] = secret_pair;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (x) return 1;
    (void)y;
    return 0;
}

int bad_structured_binding_copy(const SecretPair& secret_pair SAFECPP_SENSITIVE) {
    auto [a, b] = secret_pair;
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    if (a == b) return 1;
    return 0;
}

int bad_raw_array_structured_binding_copy(const u8 (&secret SAFECPP_SENSITIVE)[2]) {
    auto [a, b] = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (a) return 1;
    (void)b;
    return 0;
}

int good_raw_array_structured_binding_copy(const u8 (&public_values)[2]) {
    auto [a, b] = public_values;
    if (a) return 1;
    (void)b;
    return 0;
}

u8 bad_structured_binding_tainted_offset(const u8* sbox, u8 secret SAFECPP_SENSITIVE) {
    OffsetHolder h{sbox + secret};
    auto [p] = h;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}
#endif

// Codex round 5, Finding 1 (PRRT_kwDOWaTJHM7JZ_1Z): preserve pointer aliases in record inits/copies.
struct MutPtrHolder {
    u8* p = nullptr;
};

void bad_rule_d_ptr_field_agg_init() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    MutPtrHolder h{key};
    fill_bytes(h.p, sizeof(key));
}

void bad_rule_d_ptr_field_copy_init() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    MutPtrHolder h{key};
    MutPtrHolder h2 = h;
    fill_bytes(h2.p, sizeof(key));
}

void good_rule_d_ptr_field_agg_init_wiped() {
    SAFECPP_SENSITIVE u8 key[32]{};
    MutPtrHolder h{key};
    fill_bytes(h.p, sizeof(key));
    safecpp::secure_zero(key, sizeof(key));
}

// Codex round 5, Finding 2 (PRRT_kwDOWaTJHM7JZ_1b): restrict Rule D obligations to owning function.
void good_rule_d_lambda_ref_capture_wiped_in_owner() {
    SAFECPP_SENSITIVE u8 key[32]{};
    auto fill = [&] { fill_bytes(key, sizeof(key)); };
    fill();
    safecpp::secure_zero(key, sizeof(key));
}

void bad_rule_d_lambda_ref_capture_unwiped_in_owner() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    auto fill = [&] { fill_bytes(key, sizeof(key)); };
    fill();
}

// Codex round 6 (PRRT_kwDOWaTJHM7JaERB): recognize complete volatile zeroing loops for Rule D.
void good_rule_d_complete_volatile_loop_ptr() {
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    volatile u8* p = key;
    for (size_t i = 0; i < sizeof(key); ++i) p[i] = 0;

    SAFECPP_SENSITIVE u8 key2[32]{};
    fill_bytes(key2, sizeof(key2));
    volatile u8* p2 = &key2[0];
    for (size_t i = 0; i < sizeof(key2); ++i) *p2++ = 0;
}

void good_rule_d_complete_volatile_loop_cast() {
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    for (size_t i = 0; i < sizeof(key); ++i) reinterpret_cast<volatile u8*>(key)[i] = 0;
}

void bad_rule_d_partial_volatile_loop() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[32]{};
    fill_bytes(k1, sizeof(k1));
    volatile u8* p1 = k1;
    for (size_t i = 0; i < 16; ++i) p1[i] = 0;

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[32]{};
    fill_bytes(k2, sizeof(k2));
    volatile u8* p2 = k2;
    for (size_t i = 1; i < sizeof(k2); ++i) p2[i] = 0;
}

void bad_rule_d_nonzero_volatile_loop() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    volatile u8* p = key;
    for (size_t i = 0; i < sizeof(key); ++i) p[i] = 1;
}

void bad_rule_d_conditional_volatile_loop(bool flag) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    volatile u8* p = key;
    for (size_t i = 0; i < sizeof(key); ++i) {
        if (flag) p[i] = 0;
    }
}

void bad_rule_d_preinc_and_offset_volatile_loops() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[32]{};
    fill_bytes(k1, sizeof(k1));
    volatile u8* p1 = k1;
    for (size_t i = 0; i < sizeof(k1); ++i) *++p1 = 0;

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[32]{};
    fill_bytes(k2, sizeof(k2));
    volatile u8* p2 = k2;
    ++p2;
    for (size_t i = 0; i < sizeof(k2); ++i) p2[i] = 0;

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    SAFECPP_SENSITIVE u8 k3[32]{};
    fill_bytes(k3, sizeof(k3));
    volatile u8* p3 = k3;
    p3 += 1;
    for (size_t i = 0; i < sizeof(k3); ++i) p3[i] = 0;

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    SAFECPP_SENSITIVE u8 k4[32]{};
    fill_bytes(k4, sizeof(k4));
    volatile u8* p4 = k4;
    for (size_t i = 0; i < sizeof(k4); ++i) *p4++ = 0;
    fill_bytes(k4, sizeof(k4));
    for (size_t i = 0; i < sizeof(k4); ++i) *p4++ = 0;

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k5')}}
    SAFECPP_SENSITIVE u8 k5[32]{};
    fill_bytes(k5, sizeof(k5));
    volatile u8* p5 = k5;
    for (unsigned char i = 0; i <= 255; ++i) p5[i] = 0;
}

// Codex round 7 (PRRT_kwDOWaTJHM7JaK_l): check secret-dependent offsets on arrow member accesses.
struct LookupEntry {
    u8 value;
};

u8 bad_arrow_tainted_offset_read(const LookupEntry* table, u8 secret SAFECPP_SENSITIVE) {
    const LookupEntry* p = table + secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return p->value;
}

u8 bad_arrow_inline_tainted_offset_read(const LookupEntry* table, u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return (table + secret)->value;
}

void good_arrow_sensitive_ptr_read(const LookupEntry* secret_entry_ptr SAFECPP_SENSITIVE) {
    const LookupEntry* p = secret_entry_ptr;
    (void)p->value;
}

// Codex round 7 (PRRT_kwDOWaTJHM7JaK_o): honor SAFECPP_CONSTANT_TIME on overloaded comparison ops.
struct SAFECPP_SENSITIVE CtComparableKey {
    u8 bytes[16];
    SAFECPP_CONSTANT_TIME bool operator==(const CtComparableKey& other) const noexcept {
        return safecpp::constant_time_equal(bytes, other.bytes);
    }
};

struct SAFECPP_SENSITIVE NonCtComparableKey {
    u8 bytes[16];
    bool operator==(const NonCtComparableKey& other) const noexcept {
        return safecpp::constant_time_equal(bytes, other.bytes);
    }
};

int good_ct_overloaded_eq(const CtComparableKey& a, const CtComparableKey& b) {
    if (a == b) return 1;
#if __cplusplus >= 202002L
    if (a != b) return 3;
#endif
    bool eq = (a == b);
    return eq ? 2 : 0;
}

SAFECPP_CONSTANT_TIME int good_ct_overloaded_eq_inside_ct(const CtComparableKey& a,
                                                          const CtComparableKey& b) {
    if (a == b) return 1;
    return 0;
}

int bad_non_ct_overloaded_eq(const NonCtComparableKey& a, const NonCtComparableKey& b) {
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    if (a == b) return 1;
    return 0;
}

// Codex round 8 (PRRT_kwDOWaTJHM7JaQrH): preserve null alternatives when merging pointer targets.
void bad_rule_d_ptr_null_branch_wipe(bool skip) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    if (skip) p = nullptr;
    safecpp::secure_zero(p, sizeof(key));
}

void bad_rule_d_ptr_init_null_cond_wipe(bool cond) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = nullptr;
    if (cond) p = key;
    safecpp::secure_zero(p, sizeof(key));
}

void good_rule_d_ptr_both_branches_same_key(bool cond) {
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = nullptr;
    if (cond)
        p = key;
    else
        p = key;
    safecpp::secure_zero(p, sizeof(key));
}

void bad_rule_d_ptr_null_guarded_wipe(bool skip) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    if (skip) p = nullptr;
    if (p != nullptr) safecpp::secure_zero(p, sizeof(key));
}

void good_rule_d_ptr_null_branch_wiped_directly(bool skip) {
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    if (skip) {
        p = nullptr;
        safecpp::secure_zero(key, sizeof(key));
    } else {
        safecpp::secure_zero(p, sizeof(key));
    }
}

// Codex round 8 (PRRT_kwDOWaTJHM7JaQrJ): refresh reference-capture taint when invoking lambdas.
void use_public(int);

void bad_lambda_ref_capture_tainted_after_creation(u8 secret SAFECPP_SENSITIVE) {
    u8 value = 0;
    auto check = [&] {
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (value) use_public(1);
    };
    value = secret;
    check();
}

void good_lambda_ref_capture_never_tainted() {
    u8 value = 0;
    auto check = [&] {
        if (value) use_public(1);
    };
    value = 1;
    check();
}

void good_lambda_copy_capture_tainted_after_creation(u8 secret SAFECPP_SENSITIVE) {
    u8 value = 0;
    auto check = [value] {
        if (value) use_public(1);
    };
    value = secret;
    check();
}

// Codex round 9 (PRRT_kwDOWaTJHM7JaW5v): invalidate pointer aliases after mutable out-param calls.
void redirect_ptr(u8*& p, u8* other);
void redirect_ptr_pp(u8** pp, u8* other);
void redirect_holder(MutPtrHolder& h);
void redirect_holder_ptr(MutPtrHolder* h);
void observe_ptr_const_ref(u8* const& p);

struct RedirectableHolder {
    u8* p;
    void redirect();
};

void bad_rule_d_ptr_redirect_ref(u8* other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    redirect_ptr(p, other);
    safecpp::secure_zero(p, sizeof(key));
}

void bad_rule_a_after_ptr_redirect_preserves_taint(u8* other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    redirect_ptr(p, other);
    // expected-warning@+1 {{[crypto] non-constant-time comparison 'memcmp' on sensitive data}}
    (void)memcmp(p, other, 16);
}

void bad_rule_d_ptr_redirect_pp(u8* other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    redirect_ptr_pp(&p, other);
    safecpp::secure_zero(p, sizeof(key));
}

void bad_rule_d_struct_ptr_redirect_ref() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    MutPtrHolder h{key};
    redirect_holder(h);
    safecpp::secure_zero(h.p, sizeof(key));
}

void bad_rule_d_struct_ptr_redirect_ptr() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    MutPtrHolder h{key};
    redirect_holder_ptr(&h);
    safecpp::secure_zero(h.p, sizeof(key));
}

void bad_rule_d_struct_ptr_redirect_method() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    RedirectableHolder h{key};
    h.redirect();
    safecpp::secure_zero(h.p, sizeof(key));
}

void bad_rule_d_struct_ptr_memcpy_overwrite(u8* other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    MutPtrHolder h{key};
    MutPtrHolder h2{other};
    memcpy(&h, &h2, sizeof(h));
    safecpp::secure_zero(h.p, sizeof(key));
}

void good_rule_d_ptr_redirect_then_reassign(u8* other) {
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    redirect_ptr(p, other);
    p = key;
    safecpp::secure_zero(p, sizeof(key));
}

void good_rule_d_ptr_const_ref_unchanged() {
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    observe_ptr_const_ref(p);
    safecpp::secure_zero(p, sizeof(key));
}

// Codex round 9 (PRRT_kwDOWaTJHM7JaW5z): propagate unconditional lambda wipes to owning function.
void good_rule_d_lambda_unconditional_wipe() {
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    auto wipe = [&] { safecpp::secure_zero(key, sizeof(key)); };
    wipe();
}

void bad_rule_d_lambda_conditional_expression_wipe(bool cond) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    auto wipe = [&](bool c) {
        int n = c ? (safecpp::secure_zero(key, sizeof(key)), 0) : 0;
        (void)n;
    };
    wipe(cond);
}

void good_rule_d_lambda_iife_wipe() {
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    ([&] { safecpp::secure_zero(key, sizeof(key)); })();
}

void bad_rule_d_lambda_conditional_wipe(bool cond) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    auto wipe = [&](bool c) {
        if (c) safecpp::secure_zero(key, sizeof(key));
    };
    wipe(cond);
}

void bad_rule_d_lambda_wipe_then_rewrite() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    auto wipe = [&] {
        safecpp::secure_zero(key, sizeof(key));
        key[0] = 1;
    };
    wipe();
}

void bad_rule_d_lambda_uninvoked_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    auto wipe = [&] { safecpp::secure_zero(key, sizeof(key)); };
    (void)wipe;
}

void bad_rule_d_lambda_conditionally_invoked_wipe(bool cond) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    auto wipe = [&] { safecpp::secure_zero(key, sizeof(key)); };
    if (cond) wipe();
}

void bad_rule_d_lambda_copy_capture_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    auto wipe = [key]() mutable { safecpp::secure_zero(key, sizeof(key)); };
    wipe();
}

void bad_rule_d_lambda_try_catch_missing_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    auto wipe = [&] {
        may_throw();
        safecpp::secure_zero(key, sizeof(key));
    };
    try {
        wipe();
    } catch (...) {
    }
}

void bad_lambda_wipes_pointee_not_sensitive_ptr(u8* other) {
    // Note: `is_rule_d_tracked_local` currently tracks only arrays/records (not pointer
    // locals), so Rule D does not warn on `p`; `resolve_full_wipe_arg_var` still rejects
    // `secure_zero(p, sizeof(p))` so it can never be credited as wiping `p` itself.
    SAFECPP_SENSITIVE u8* p = other;
    p = other;
    auto wipe = [&] { safecpp::secure_zero(p, sizeof(p)); };
    wipe();
}

void good_lambda_wipes_sensitive_ptr_addr(u8* other) {
    SAFECPP_SENSITIVE u8* p = other;
    p = other;
    auto wipe = [&] { safecpp::secure_zero(&p, sizeof(p)); };
    wipe();
}

void good_lambda_secure_zero_object_array() {
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    auto wipe = [&] { safecpp::secure_zero_object(key); };
    wipe();
}

void redirect_holder_ptr_ref(MutPtrHolder*& hp);

void bad_rule_d_struct_ptr_ref_redirect_pointee() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    MutPtrHolder h{key};
    MutPtrHolder* hp = &h;
    redirect_holder_ptr_ref(hp);
    safecpp::secure_zero(h.p, sizeof(key));
}

// Codex round 10 (PRRT_kwDOWaTJHM7Jaf3T): recognize wiping member/base dtors in wrapper records.
struct SAFECPP_SENSITIVE GoodSecretWrapper {
    safecpp::secret_buffer<32> key;
};

struct SAFECPP_SENSITIVE GoodSecretWrapperDefaulted {
    safecpp::secret_buffer<32> key;
    ~GoodSecretWrapperDefaulted() = default;
};

struct SAFECPP_SENSITIVE GoodTwoSecretKeys {
    safecpp::secret_buffer<32> enc;
    safecpp::secret_buffer<32> mac;
};

struct SAFECPP_SENSITIVE GoodSecretArrayWrapper {
    safecpp::secret_buffer<16> keys[2];
};

struct SAFECPP_SENSITIVE GoodDerivedSecretWrapper : safecpp::secret_buffer<32> {};

struct SAFECPP_SENSITIVE GoodNestedSecretWrapper {
    GoodSecretWrapper inner;
};

struct SAFECPP_SENSITIVE BadPartialSecretWrapper {
    safecpp::secret_buffer<32> key;
    u8 raw[16];
};

struct SAFECPP_SENSITIVE BadDerivedWithRawWrapper : safecpp::secret_buffer<32> {
    u8 raw[16];
};

union SAFECPP_SENSITIVE BadUnionSecretWrapper {
    safecpp::secret_buffer<32> key;
    u8 raw[32];
    BadUnionSecretWrapper() {}
    ~BadUnionSecretWrapper() {}
};

struct SAFECPP_SENSITIVE BadEmptySecretWrapper {};

void good_rule_d_wiping_member_wrappers(const u8* src, size_t len) {
    GoodSecretWrapper w1;
    (void)w1.key.try_assign(src, len);

    GoodSecretWrapperDefaulted w2;
    (void)w2.key.try_assign(src, len);

    GoodTwoSecretKeys w3;
    (void)w3.enc.try_assign(src, len);
    (void)w3.mac.try_assign(src, len);

    GoodSecretArrayWrapper w4;
    (void)w4.keys[0].try_assign(src, len);

    GoodDerivedSecretWrapper w5;
    (void)w5.try_assign(src, len);

    GoodNestedSecretWrapper w6;
    (void)w6.inner.key.try_assign(src, len);
}

void bad_rule_d_partial_or_invalid_wrappers(const u8* src, size_t len) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('w1')}}
    BadPartialSecretWrapper w1;
    (void)w1.key.try_assign(src, len);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('w2')}}
    BadDerivedWithRawWrapper w2;
    (void)w2.try_assign(src, len);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('w3')}}
    BadUnionSecretWrapper w3;
    fill_bytes(w3.raw, sizeof(w3.raw));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('w4')}}
    BadEmptySecretWrapper w4{};
    fill_bytes(reinterpret_cast<u8*>(&w4), 1);
}

// Codex round 11 (PRRT_kwDOWaTJHM7Jakpj): invalidate ptr aliases mutated by ref-capturing lambdas.
void bad_rule_d_lambda_redirects_ptr(u8* other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    auto redirect = [&] { p = other; };
    redirect();
    safecpp::secure_zero(p, sizeof(key));
}

void bad_rule_d_lambda_redirects_holder_ptr(u8* other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    MutPtrHolder h{key};
    auto redirect = [&] { h.p = other; };
    redirect();
    safecpp::secure_zero(h.p, sizeof(key));
}

void bad_rule_d_lambda_redirects_ptr_out_param(u8* other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    auto redirect = [&] { redirect_ptr(p, other); };
    redirect();
    safecpp::secure_zero(p, sizeof(key));
}

u8 bad_rule_c_lambda_taints_ptr_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = table;
    auto shift = [&] { p = table + secret; };
    shift();
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

void good_rule_d_lambda_readonly_ptr_capture() {
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    auto peek = [&] { return p[0]; };
    (void)peek();
    safecpp::secure_zero(p, sizeof(key));
}

// Codex round 11 (PRRT_kwDOWaTJHM7Jakpm): preserve pointer-offset taint through indirect assigns.
u8 bad_indirect_ptr_offset_assign(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = table;
    const u8** pp = &p;
    *pp = table + secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

u8 bad_indirect_ptr_offset_compound(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = table;
    const u8** pp = &p;
    *pp += secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

struct MultiPtrHolder {
    const u8* p;
    const u8* clean;
};

u8 bad_arrow_field_indirect_tainted_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    MultiPtrHolder h{table, table};
    MultiPtrHolder* hp = &h;
    hp->p = table + secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *h.p;
}

u8 good_arrow_field_untainted_sibling(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    MultiPtrHolder h{table, table};
    MultiPtrHolder* hp = &h;
    hp->p = table + secret;
    return *h.clean;
}

u8 good_indirect_ptr_untainted_assign(const u8* table) {
    const u8* p = table;
    const u8** pp = &p;
    *pp = table;
    return *p;
}

// Codex round 12 (PRRT_kwDOWaTJHM7JaqD8): propagate scalar/field taint written by ref-capturing lambdas.
void bad_rule_c_lambda_taints_ref_scalar(u8 secret SAFECPP_SENSITIVE) {
    u8 value = 0;
    auto set = [&] { value = secret; };
    set();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (value) use_public(1);
}

void bad_rule_c_lambda_taints_ref_struct_field(u8 secret SAFECPP_SENSITIVE) {
    struct Box {
        u8 v;
    };
    Box b{0};
    auto set = [&] { b.v = secret; };
    set();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (b.v) use_public(1);
}

struct ThisTaintBox {
    u8 v = 0;
    void bad_lambda_taints_this_field(u8 secret SAFECPP_SENSITIVE) {
        [this, secret] { this->v = secret; }();
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (this->v) use_public(1);
    }
#if __cplusplus >= 201703L
    void good_star_this_copy_does_not_taint_outer(u8 secret SAFECPP_SENSITIVE) {
        [*this, secret]() mutable { this->v = secret; }();
        if (this->v) use_public(1);
    }
#endif
};

void bad_rule_c_nested_lambda_taints_ref_scalar(u8 secret SAFECPP_SENSITIVE) {
    u8 value = 0;
    auto outer = [&] {
        auto inner = [&] { value = secret; };
        inner();
    };
    outer();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (value) use_public(1);
}

void good_rule_c_lambda_writes_public_scalar() {
    u8 value = 0;
    auto set = [&] { value = 1; };
    set();
    if (value) use_public(1);
}

// Codex round 12 (PRRT_kwDOWaTJHM7JaqD9): resolve pointer-offset taint through indirect pointer reads.
u8 bad_rule_c_double_ptr_deref_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = table + secret;
    const u8** pp = &p;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return **pp;
}

u8 bad_rule_c_double_ptr_copy_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = table + secret;
    const u8** pp = &p;
    const u8* q = *pp;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *q;
}

u8 bad_rule_c_double_ptr_subscript_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = table + secret;
    const u8** pp = &p;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return pp[0][0];
}

u8 bad_rule_c_arrow_ptr_field_read_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    MultiPtrHolder h{table + secret, table};
    MultiPtrHolder* hp = &h;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *(hp->p);
}

u8 good_rule_c_arrow_ptr_field_untainted_sibling(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    MultiPtrHolder h{table + secret, table};
    MultiPtrHolder* hp = &h;
    return *(hp->clean);
}

u8 good_rule_c_double_ptr_untainted(const u8* table) {
    const u8* p = table;
    const u8** pp = &p;
    return **pp;
}

// Codex round 13 (PRRT_kwDOWaTJHM7JaviD): include base and member ctors in zero-init proofs.
struct SecretLoadingBase {
    u8 raw[16];
    SecretLoadingBase() { fill_bytes(raw, sizeof(raw)); }
};

struct SAFECPP_SENSITIVE DerivedDefaultCtorKey : SecretLoadingBase {
    DerivedDefaultCtorKey() = default;
};

struct SAFECPP_SENSITIVE MemberCtorKey {
    SecretLoadingBase b;
    MemberCtorKey() = default;
};

#if __cplusplus >= 201703L
struct SAFECPP_SENSITIVE DerivedAggSecretBaseKey : SecretLoadingBase {
    u8 extra[16];
};
#endif

struct NonZeroBase {
    u8 raw[16] = {1};
};

struct SAFECPP_SENSITIVE DerivedNonZeroBaseKey : NonZeroBase {
    DerivedNonZeroBaseKey() = default;
};

struct ZeroBase {
    u8 raw[16]{};
};

struct SAFECPP_SENSITIVE ZeroDerivedKey : ZeroBase {
    ZeroDerivedKey() = default;
};

void bad_rule_d_derived_default_ctor_loads_secret() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k')}}
    DerivedDefaultCtorKey k{};
    (void)k;
}

void bad_rule_d_member_ctor_loads_secret() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k')}}
    MemberCtorKey k{};
    (void)k;
}

#if __cplusplus >= 201703L
void bad_rule_d_derived_agg_init_base_loads_secret() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k')}}
    DerivedAggSecretBaseKey k{};
    (void)k;
}
#endif

void bad_rule_d_derived_nonzero_base_init() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k')}}
    DerivedNonZeroBaseKey k{};
    (void)k;
}

void good_rule_d_derived_trivial_zero_init() {
    ZeroDerivedKey k{};
    (void)k;
}

// Codex round 14 (PRRT_kwDOWaTJHM7Ja10q): propagate writes through by-value pointer captures.
void bad_rule_d_lambda_byval_ptr_fill() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* p = key;
    auto fill = [p] { fill_bytes(p, 32); };
    fill();
}

void bad_rule_c_lambda_byval_ptr_taints_scalar(u8 secret SAFECPP_SENSITIVE) {
    u8 value = 0;
    u8* p = &value;
    auto set = [p, secret] { *p = secret; };
    set();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (value) use_public(1);
}

void bad_rule_d_lambda_byval_ptr_to_ptr_redirects(u8* other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    u8** pp = &p;
    auto r = [pp, other] { *pp = other; };
    r();
    safecpp::secure_zero(p, sizeof(key));
}

void good_rule_d_lambda_byval_ptr_reassign_local_copy(u8* other) {
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    auto r = [p, other]() mutable { p = other; };
    r();
    safecpp::secure_zero(p, sizeof(key));
}

// Codex round 14 (PRRT_kwDOWaTJHM7Ja10s): apply mutable argument effects to constructor exprs.
struct KeyLoader {
    explicit KeyLoader(RawKey& k) { fill_bytes(k.bytes, sizeof(k.bytes)); }
};

struct KeyPtrLoader {
    explicit KeyPtrLoader(RawKey* k) { fill_bytes(k->bytes, sizeof(k->bytes)); }
};

struct PtrRedirector {
    PtrRedirector(u8*& p, u8* other) { p = other; }
};

struct SecretCopier {
    SecretCopier(u8 secret, u8& out) { out = secret; }
};

struct KeyReader {
    explicit KeyReader(const RawKey& k) { (void)k.bytes[0]; }
};

void bad_rule_d_ctor_mut_ref_fills_key() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    RawKey key{};
    KeyLoader loader(key);
    (void)loader;
}

void bad_rule_d_ctor_mut_ptr_fills_key() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    RawKey key{};
    KeyPtrLoader loader(&key);
    (void)loader;
}

void bad_rule_d_ctor_mut_ptr_ref_redirects(u8* other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    PtrRedirector r(p, other);
    (void)r;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    safecpp::secure_zero(p, sizeof(key));
}

void bad_rule_c_ctor_taints_mut_out_param(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    SecretCopier c(secret, out);
    (void)c;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void good_rule_d_ctor_const_ref_does_not_dirty() {
    RawKey key{};
    KeyReader reader(key);
    (void)reader;
}

// Codex round 15 (PRRT_kwDOWaTJHM7Ja8ng): resolve pointer aliases from lambda init-captures.
void bad_rule_d_lambda_init_capture_ptr() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    auto fill = [p = key] { fill_bytes(p, 32); };
    fill();
}

u8 bad_rule_c_lambda_init_capture_ptr_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    auto read = [p = table + secret] {
        // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
        return *p;
    };
    return read();
}

void bad_rule_d_lambda_init_capture_ref() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    auto fill = [&r = key] { fill_bytes(r, 32); };
    fill();
}

void bad_rule_d_lambda_init_capture_holder() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    auto fill = [h = MutPtrHolder{key}] { fill_bytes(h.p, 32); };
    fill();
}

void good_rule_d_lambda_init_capture_copy_array_unrelated() {
    u8 pub[32]{};
    auto f = [p = pub] { fill_bytes(p, 32); };
    f();
}

// Codex round 15 (PRRT_kwDOWaTJHM7Ja8nk): track mutations through non-const rvalue-ref params.
void fill_key_rv(RawKey&& k);
void redirect_rv(u8*&& p, u8* other);
void extract_rv(u8 secret, u8&& out);
void observe_rv(const RawKey&& k);

void bad_rule_d_rvalue_ref_param_fills_key() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    RawKey key{};
    fill_key_rv(static_cast<RawKey&&>(key));
}

void bad_rule_d_rvalue_ref_ptr_redirects(u8* other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    redirect_rv(static_cast<u8*&&>(p), other);
    safecpp::secure_zero(p, sizeof(key));
}

void bad_rule_c_rvalue_ref_out_taints(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    extract_rv(secret, static_cast<u8&&>(out));
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void good_rule_d_const_rvalue_ref_does_not_dirty() {
    RawKey key{};
    observe_rv(static_cast<const RawKey&&>(key));
}

// Codex round 16 (PRRT_kwDOWaTJHM7JbDNN): resolve pointer-valued derefs in pointer target map.
void bad_rule_d_double_ptr_fill() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* p = key;
    u8** pp = &p;
    fill_bytes(*pp, sizeof(key));
}

void bad_rule_d_double_ptr_subscript_fill() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* p = key;
    u8** pp = &p;
    fill_bytes(pp[0], sizeof(key));
}

void bad_rule_d_arrow_holder_ptr_fill() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    MutPtrHolder h{key};
    MutPtrHolder* hp = &h;
    fill_bytes(hp->p, sizeof(key));
}

void good_rule_d_double_ptr_fill_and_wipe() {
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* p = key;
    u8** pp = &p;
    fill_bytes(*pp, sizeof(key));
    safecpp::secure_zero(key, sizeof(key));
}

// Codex round 16 (PRRT_kwDOWaTJHM7JbDNQ): copy/refresh this pointer-offset and alias state.
struct ThisPtrOffsetBox {
    const u8* p = nullptr;
    u8* mp = nullptr;

    u8 bad_rule_c_this_capture_late_tainted_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
        auto read = [this] {
            // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
            return *p;
        };
        p = table + secret;
        return read();
    }

    u8 bad_rule_c_this_capture_init_tainted_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
        p = table + secret;
        auto read = [this] {
            // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
            return *p;
        };
        return read();
    }

    void bad_rule_d_this_capture_ptr_fill() {
        // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
        SAFECPP_SENSITIVE u8 key[32]{};
        mp = key;
        auto fill = [this] { fill_bytes(this->mp, sizeof(key)); };
        fill();
    }

#if __cplusplus >= 201703L
    u8 good_rule_c_star_this_copy_late_tainted_offset(const u8* table,
                                                      u8 secret SAFECPP_SENSITIVE) {
        p = table;
        auto read = [*this] { return *p; };
        p = table + secret;
        return read();
    }
#endif
};

// Codex round 17 (PRRT_kwDOWaTJHM7JbIOL): apply receiver mutation effects to member operators.
struct SAFECPP_SENSITIVE RawKeyWithOp {
    u8 bytes[32]{};
    RawKeyWithOp& operator+=(u8 v) {
        bytes[0] ^= v;
        return *this;
    }
    u8 operator+(u8 v) const { return static_cast<u8>(bytes[0] + v); }
};

struct MutPtrHolderWithOp {
    u8* p;
    MutPtrHolderWithOp& operator+=(u8* other) {
        p = other;
        return *this;
    }
};

struct UnannotatedOpBox {
    u8 v = 0;
    UnannotatedOpBox& operator+=(u8 x) {
        v = x;
        return *this;
    }
};

void bad_rule_d_member_op_plus_eq_dirties_key() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    RawKeyWithOp key{};
    key += 1;
}

void bad_rule_d_member_op_redirects_holder_ptr(u8* other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    MutPtrHolderWithOp h{key};
    h += other;
    safecpp::secure_zero(h.p, sizeof(key));
}

void bad_rule_c_member_op_taints_receiver(u8 secret SAFECPP_SENSITIVE) {
    UnannotatedOpBox b{};
    b += secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (b.v) use_public(1);
}

void good_rule_d_const_member_op_does_not_dirty() {
    RawKeyWithOp key{};
    (void)(key + 1);
}

// Codex round 17 (PRRT_kwDOWaTJHM7JbIOO): preserve pointee aliases in pointer-array initializers.
void bad_rule_d_ptr_array_init_fill() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* ptrs[] = {key};
    fill_bytes(ptrs[0], sizeof(key));
}

void bad_rule_d_ptr_array_multi_elem_no_false_wipe(u8* other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* ptrs[] = {key, other};
    safecpp::secure_zero(ptrs[0], sizeof(key));
}

u8 bad_rule_c_ptr_array_tainted_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* ptrs[] = {table + secret};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *ptrs[0];
}

void good_rule_d_ptr_array_fill_and_wipe_direct() {
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* ptrs[] = {key};
    fill_bytes(ptrs[0], sizeof(key));
    safecpp::secure_zero(key, sizeof(key));
}

// Codex round 18 (PRRT_kwDOWaTJHM7JbNnJ): merge pointee aliases on indirect pointer writes.
void bad_rule_d_indirect_ptr_assign_fill() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* p = nullptr;
    u8** pp = &p;
    *pp = key;
    fill_bytes(p, sizeof(key));
}

void bad_rule_d_ptr_array_elem_assign_fill() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* ptrs[1] = {nullptr};
    ptrs[0] = key;
    fill_bytes(ptrs[0], sizeof(key));
}

void bad_rule_d_ptr_array_multi_elem_assign_fill_and_no_false_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* ptrs[2]{};
    ptrs[0] = key;
    fill_bytes(ptrs[0], sizeof(key));
    safecpp::secure_zero(ptrs[0], sizeof(key));
}

void bad_rule_d_arrow_holder_ptr_assign_fill() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    MutPtrHolder h{nullptr};
    MutPtrHolder* hp = &h;
    hp->p = key;
    fill_bytes(h.p, sizeof(key));
}

void bad_rule_d_multi_target_indirect_assign_no_false_wipe(bool cond, u8* other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* p1 = other;
    u8* p2 = other;
    u8** pp = cond ? &p1 : &p2;
    *pp = key;
    fill_bytes(p1, sizeof(key));
    safecpp::secure_zero(p1, sizeof(key));
}

u8 bad_rule_c_indirect_assign_key_plus_secret(u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = nullptr;
    u8** pp = &p;
    *pp = key + secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

void good_rule_d_indirect_ptr_assign_wiped_directly() {
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* p = nullptr;
    u8** pp = &p;
    *pp = key;
    fill_bytes(p, sizeof(key));
    safecpp::secure_zero(key, sizeof(key));
}

// Codex round 19 (PRRT_kwDOWaTJHM7JbShM): derive mutable-ref effects from indirect call protos.
void bad_rule_d_indirect_fn_ptr_mut_ref(void (*fill)(RawKey&)) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    RawKey key{};
    fill(key);
}

void bad_rule_d_indirect_fn_ref_mut_rv(void (&fill)(RawKey&&)) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    RawKey key{};
    fill(static_cast<RawKey&&>(key));
}

void bad_rule_d_indirect_fn_ptr_redirect_ref(void (*redir)(u8*&, u8*), u8* other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    redir(p, other);
    safecpp::secure_zero(p, sizeof(key));
}

void bad_rule_c_indirect_fn_ptr_out_taints(void (*extract)(u8, u8&), u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    extract(secret, out);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void bad_rule_d_pmf_call_mutates_receiver(void (RawKey::*pmf)()) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    RawKey key{};
    (key.*pmf)();
}

void bad_rule_d_pmf_call_mut_ref_arg(void (RawKey::*pmf)(RawKey&) const) {
    RawKey reader{};
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    RawKey key{};
    (reader.*pmf)(key);
}

void good_rule_d_indirect_fn_ptr_const_ref(void (*observe)(const RawKey&)) {
    RawKey key{};
    observe(key);
}

// Codex round 19 (PRRT_kwDOWaTJHM7JbShP): track pointee writes through const refs to pointers.
void fill_via_cref_ptr(u8* const& p);
void redirect_via_cref_pp(u8** const& pp, u8* other);
void observe_via_cref_const_ptr(const u8* const& p);

void bad_rule_d_const_ref_to_mut_ptr_fill() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* p = key;
    fill_via_cref_ptr(p);
}

void bad_rule_d_indirect_const_ref_to_mut_ptr_fill(void (*fill)(u8* const&)) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* p = key;
    fill(p);
}

void bad_rule_d_const_ref_to_pp_redirect(u8* other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = key;
    u8** pp = &p;
    redirect_via_cref_pp(pp, other);
    safecpp::secure_zero(p, sizeof(key));
}

void good_rule_d_const_ref_to_mut_ptr_still_wipes_via_p() {
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* p = key;
    fill_via_cref_ptr(p);
    safecpp::secure_zero(p, sizeof(key));
}

void good_rule_d_const_ref_to_const_ptr_does_not_dirty() {
    SAFECPP_SENSITIVE u8 key[32]{};
    const u8* p = key;
    observe_via_cref_const_ptr(p);
}

// Codex round 20 (PRRT_kwDOWaTJHM7JbYup): invalidate dtor wipe proofs on mutating constructors.
struct BufLoader {
    explicit BufLoader(u8* dst) { fill_bytes(dst, 32); }
};

struct BufRefLoader {
    explicit BufRefLoader(u8 (&dst)[32]) { fill_bytes(dst, 32); }
};

struct SAFECPP_SENSITIVE DtorWipeThenCtorLoaderKey {
    u8 bytes[32]{};
    ~DtorWipeThenCtorLoaderKey() {
        safecpp::secure_zero(bytes, sizeof(bytes));
        BufLoader l(bytes);
        (void)l;
    }
};

struct SAFECPP_SENSITIVE DtorWipeThenTempCtorKey {
    u8 bytes[32]{};
    ~DtorWipeThenTempCtorKey() {
        safecpp::secure_zero(bytes, sizeof(bytes));
        (void)BufRefLoader(bytes);
    }
};

struct BufReader {
    explicit BufReader(const u8* src) { (void)src[0]; }
};

struct SAFECPP_SENSITIVE DtorWipeThenConstCtorKey {
    u8 bytes[32]{};
    ~DtorWipeThenConstCtorKey() {
        safecpp::secure_zero(bytes, sizeof(bytes));
        BufReader r(bytes);
        (void)r;
    }
};

void bad_rule_d_dtor_wipe_then_mut_ctor() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    DtorWipeThenCtorLoaderKey k1{};
    fill_bytes(k1.bytes, sizeof(k1.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    DtorWipeThenTempCtorKey k2{};
    fill_bytes(k2.bytes, sizeof(k2.bytes));
}

void good_rule_d_dtor_wipe_then_const_ctor() {
    DtorWipeThenConstCtorKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
}

// Codex round 20 (PRRT_kwDOWaTJHM7JbYuu): propagate pointer-offset taint via mutable out-params.
void advance_const_ptr_ref(const u8*& p, u8 offset);
void advance_const_ptr_pp(const u8** pp, u8 offset);
void advance_holder_ref(MutPtrHolder& h, u8 offset);
void write_secret_byte(u8* buf, u8 secret);

u8 bad_rule_c_out_param_advances_ptr_ref(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = table;
    advance_const_ptr_ref(p, secret);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

u8 bad_rule_c_out_param_advances_ptr_pp(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = table;
    advance_const_ptr_pp(&p, secret);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

u8 bad_rule_c_out_param_advances_holder(u8* table, u8 secret SAFECPP_SENSITIVE) {
    MutPtrHolder h{table};
    advance_holder_ref(h, secret);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *h.p;
}

u8 good_rule_c_out_param_byte_buf_not_offset_tainted(u8 secret SAFECPP_SENSITIVE) {
    u8 buf[32]{};
    write_secret_byte(buf, secret);
    // Reading buf[0] is reading secret data (not a secret-dependent table offset dereference).
    return buf[0];
}

// Codex round 21 (PRRT_kwDOWaTJHM7Jbeia): include implicit/temporary dtors in MUST-wipe proofs.
struct RestoreGuard {
    u8* dst;
    ~RestoreGuard() { dst[0] = 1; }
};

struct SAFECPP_SENSITIVE DtorImplicitRestoreKey {
    u8 bytes[32]{};
    ~DtorImplicitRestoreKey() {
        RestoreGuard guard{bytes};
        safecpp::secure_zero(bytes, sizeof(bytes));
        (void)guard;
    }
};

struct SAFECPP_SENSITIVE DtorTempRestoreKey {
    u8 bytes[32]{};
    ~DtorTempRestoreKey() {
        safecpp::secure_zero(bytes, sizeof(bytes));
        (void)RestoreGuard{bytes};
    }
};

struct TrivialGuard {
    u8* dst;
};

struct SAFECPP_SENSITIVE DtorTrivialGuardKey {
    u8 bytes[32]{};
    ~DtorTrivialGuardKey() {
        TrivialGuard guard{bytes};
        safecpp::secure_zero(bytes, sizeof(bytes));
        (void)guard;
    }
};

void bad_rule_d_dtor_implicit_restore_guard() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    DtorImplicitRestoreKey k1{};
    fill_bytes(k1.bytes, sizeof(k1.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    DtorTempRestoreKey k2{};
    fill_bytes(k2.bytes, sizeof(k2.bytes));
}

void bad_rule_d_lambda_implicit_restore_guard() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    auto wipe = [&] {
        RestoreGuard guard{key};
        safecpp::secure_zero(key, sizeof(key));
        (void)guard;
    };
    wipe();
}

void good_rule_d_dtor_trivial_guard() {
    DtorTrivialGuardKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
}

// Codex round 21 (PRRT_kwDOWaTJHM7Jbeic): propagate sensitive args into mutable member receivers.
struct SetterHolder {
    u8 value = 0;
    void set(u8 x) { value = x; }
};

struct PtrAdvancerHolder {
    const u8* p = nullptr;
    void advance(u8 off) { p += off; }
};

void bad_rule_c_member_setter_taints_receiver(u8 secret SAFECPP_SENSITIVE) {
    SetterHolder h{};
    h.set(secret);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (h.value) use_public(1);
}

u8 bad_rule_c_member_advances_ptr_field(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    PtrAdvancerHolder h{table};
    h.advance(secret);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *h.p;
}

void bad_rule_c_pmf_setter_taints_receiver(void (SetterHolder::*pmf)(u8),
                                           u8 secret SAFECPP_SENSITIVE) {
    SetterHolder h{};
    (h.*pmf)(secret);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (h.value) use_public(1);
}

void good_rule_c_member_setter_public_arg() {
    SetterHolder h{};
    h.set(1);
    if (h.value) use_public(1);
}

// Codex round 22 (PRRT_kwDOWaTJHM7JblFd): apply CFGInitializer taint during ctor analysis.
struct CtorTaintHolder {
    u8 value;
    explicit CtorTaintHolder(u8 secret SAFECPP_SENSITIVE) : value(secret) {
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (value) use_public(1);
    }
    explicit CtorTaintHolder(u8 pub, int) : value(pub) {
        if (value) use_public(1);
    }
};

struct CtorPtrOffsetHolder {
    const u8* p;
    u8 out = 0;
    CtorPtrOffsetHolder(const u8* table, u8 secret SAFECPP_SENSITIVE) : p(table + secret) {
        // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
        out = *p;
    }
};

struct CtorPtrOffsetRead {
    const u8* p;
    u8 out;
    CtorPtrOffsetRead(const u8* table, u8 secret SAFECPP_SENSITIVE)
        : p(table + secret),
          // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
          out(*p) {}
};

struct CtorCondInitHolder {
    u8 value;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    explicit CtorCondInitHolder(u8 secret SAFECPP_SENSITIVE) : value(secret ? 1 : 0) {}
};

struct CtorBaseInitCheck {
    u8 value;
    explicit CtorBaseInitCheck(u8 v) : value(v) {}
};

struct CtorDerivedCondInit : CtorBaseInitCheck {
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    explicit CtorDerivedCondInit(u8 secret SAFECPP_SENSITIVE) : CtorBaseInitCheck(secret ? 1 : 0) {}
};

// Codex round 22 (PRRT_kwDOWaTJHM7JblFg): invalidate dtor wipe proofs for mutable pointer aliases.
struct SAFECPP_SENSITIVE DtorAliasFillKey {
    u8 bytes[32]{};
    ~DtorAliasFillKey() {
        u8* p = bytes;
        safecpp::secure_zero(bytes, sizeof(bytes));
        fill_bytes(p, sizeof(bytes));
    }
};

struct SAFECPP_SENSITIVE DtorAliasOffsetFillKey {
    u8 bytes[32]{};
    ~DtorAliasOffsetFillKey() {
        u8* p = bytes;
        safecpp::secure_zero(bytes, sizeof(bytes));
        fill_bytes(p + 1, sizeof(bytes) - 1);
    }
};

struct SAFECPP_SENSITIVE DtorAliasMemsetKey {
    u8 bytes[32]{};
    ~DtorAliasMemsetKey() {
        u8* p = bytes;
        safecpp::secure_zero(bytes, sizeof(bytes));
        // expected-warning@+1 {{[crypto] DSE-vulnerable erasure '__builtin_memset' on sensitive data (use safecpp::secure_zero or safecpp::explicit_zero)}}
        __builtin_memset(p, 1, sizeof(bytes));
    }
};

struct SAFECPP_SENSITIVE DtorPtrArrayAliasFillKey {
    u8 bytes[32]{};
    ~DtorPtrArrayAliasFillKey() {
        u8* ptrs[1] = {bytes};
        safecpp::secure_zero(bytes, sizeof(bytes));
        fill_bytes(ptrs[0], sizeof(bytes));
    }
};

static void write_int_scalar(int* out) { *out = 1; }

struct SAFECPP_SENSITIVE DtorSafeLocalScratchKey {
    u8 bytes[32]{};
    ~DtorSafeLocalScratchKey() {
        int tmp = 0;
        u8 scratch[4]{};
        safecpp::secure_zero(bytes, sizeof(bytes));
        write_int_scalar(&tmp);
        fill_bytes(scratch, sizeof(scratch));
    }
};

void bad_rule_d_dtor_mutable_ptr_aliases() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    DtorAliasFillKey k1{};
    fill_bytes(k1.bytes, sizeof(k1.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    DtorAliasOffsetFillKey k2{};
    fill_bytes(k2.bytes, sizeof(k2.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    DtorAliasMemsetKey k3{};
    fill_bytes(k3.bytes, sizeof(k3.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    DtorPtrArrayAliasFillKey k4{};
    fill_bytes(k4.bytes, sizeof(k4.bytes));
}

void good_rule_d_dtor_safe_local_scratch() {
    DtorSafeLocalScratchKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
}

static void mutate_via_pp(u8** pp) { (*pp)[0] = 1; }

void bad_rule_d_lambda_pp_alias_write() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    auto wipe = [&] {
        u8* p = key;
        safecpp::secure_zero(key, sizeof(key));
        mutate_via_pp(&p);
    };
    wipe();
}

// Codex round 23 (PRRT_kwDOWaTJHM7JbrLh): propagate sensitive receivers into scalar out-params.
struct SAFECPP_SENSITIVE SecretOutHolder {
    u8 value = 0;
    const u8* ptr = nullptr;
    void read_ref(u8& out) const { out = value; }
    void read_ptr(u8* out) const { *out = value; }
    void read_addr(const u8*& out_p) const { out_p = ptr; }
    void operator>>(u8& out) const { out = value; }
};

struct PublicOutHolder {
    u8 value = 0;
    void read_ref(u8& out) const { out = value; }
};

void bad_rule_c_sensitive_receiver_scalar_out_params(const SecretOutHolder& h) {
    u8 out_ref = 0;
    h.read_ref(out_ref);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out_ref) use_public(1);

    u8 out_ptr = 0;
    h.read_ptr(&out_ptr);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out_ptr) use_public(1);

    u8 out_op = 0;
    h >> out_op;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out_op) use_public(1);
}

u8 bad_rule_c_sensitive_receiver_ptr_offset_out_param(const SecretOutHolder& h, const u8* table) {
    const u8* out_p = table;
    h.read_addr(out_p);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *out_p;
}

void bad_rule_c_sensitive_receiver_pmf_out_param(const SecretOutHolder& h,
                                                 void (SecretOutHolder::*pmf)(u8&) const) {
    u8 out = 0;
    (h.*pmf)(out);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void good_rule_c_public_receiver_scalar_out_param(const PublicOutHolder& h) {
    u8 out = 0;
    h.read_ref(out);
    if (out) use_public(1);
}

void bad_rule_c_tainted_unannotated_receiver_scalar_out_param(u8 secret SAFECPP_SENSITIVE) {
    PublicOutHolder h{};
    h.value = secret;
    u8 out = 0;
    h.read_ref(out);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

// Codex round 23 (PRRT_kwDOWaTJHM7JbrLn): apply call effects to user-defined operator=.
extern const u8 g_assign_lookup_table[256];

struct UserAssignPtrHolder {
    const u8* p = nullptr;
    UserAssignPtrHolder& operator=(u8 offset) {
        p = g_assign_lookup_table + offset;
        return *this;
    }
};

struct SAFECPP_SENSITIVE UserAssignKey {
    u8 bytes[32]{};
    UserAssignKey& operator=(const UserAssignKey& other) {
        bytes[0] = other.bytes[0];
        return *this;
    }
};

u8 bad_rule_c_user_assign_op_taints_ptr_offset(u8 secret SAFECPP_SENSITIVE) {
    UserAssignPtrHolder h{};
    h = secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *h.p;
}

void bad_rule_d_user_copy_assign_dirties_key(const UserAssignKey& other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k')}}
    UserAssignKey k{};
    k = other;
}

u8 good_rule_c_user_assign_op_public_rhs() {
    UserAssignPtrHolder h{};
    h = 1;
    return *h.p;
}

// Codex round 24 (PRRT_kwDOWaTJHM7Jbxk-): propagate sensitivity from lambda return values.
void bad_rule_c_lambda_return_sensitive(u8 secret SAFECPP_SENSITIVE) {
    auto get_ref = [&] { return secret; };
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (get_ref()) use_public(1);

    auto get_val = [=] { return secret; };
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (get_val()) use_public(1);

    auto get_init = [s = secret] { return s; };
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (get_init()) use_public(1);

    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if ([&] { return secret; }()) use_public(1);
}

void bad_rule_c_lambda_return_tainted_after_creation(u8 secret SAFECPP_SENSITIVE) {
    u8 x = 0;
    auto get_later = [&] { return x; };
    x = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (get_later()) use_public(1);

    u8 y = 0;
    auto get_y = [&] { return y; };
    y = secret;
    u8 copy = get_y();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (copy) use_public(1);
}

u8 bad_rule_c_lambda_return_tainted_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    auto get_ptr = [&] { return table + secret; };
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *get_ptr();
}

void good_rule_c_lambda_return_public_and_ct(const u8* a SAFECPP_SENSITIVE, const u8* b,
                                             u8 pub) {
    auto get_pub = [&] { return pub; };
    if (get_pub()) use_public(1);

    auto cmp = [&] { return safecpp::constant_time_equal(a, b, 16); };
    if (cmp()) use_public(1);
}

// Codex round 24 (PRRT_kwDOWaTJHM7JbxlC): preserve pointer-offset taint through calls.
static const u8* ptr_identity(const u8* p) { return p; }
static const u8* ptr_advance(const u8* base, u8 off) { return base + off; }

u8 bad_rule_c_identity_call_tainted_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = ptr_identity(table + secret);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

u8 bad_rule_c_advance_call_sensitive_integer(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *ptr_advance(table, secret);
}

u8 good_rule_c_identity_call_public_or_sensitive_ptr(const u8* table,
                                                     const u8* secret_buf SAFECPP_SENSITIVE) {
    const u8* p = ptr_identity(table);
    const u8* q = ptr_identity(secret_buf);
    return static_cast<u8>(*p ^ *q);
}

// Codex round 25 (PRRT_kwDOWaTJHM7Jb5WZ): include implicit/temporary dtor effects in Rule D.
struct ScopeRestoreAgg {
    u8* dst;
    u8 saved;
    ~ScopeRestoreAgg() { dst[0] = saved; }
};

struct ScopeRestoreCtor {
    u8* dst;
    u8 saved;
    ScopeRestoreCtor(u8* d, u8 s) : dst(d), saved(s) {}
    ~ScopeRestoreCtor() { dst[0] = saved; }
};

struct ConstObserverGuard {
    const u8* src;
    explicit ConstObserverGuard(const u8* s) : src(s) {}
    ~ConstObserverGuard() { (void)src; }
};

struct UnrelatedNonTrivialGuard {
    int token;
    ~UnrelatedNonTrivialGuard() { (void)token; }
};

void bad_rule_d_implicit_dtor_restores_key(u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[32]{};
    ScopeRestoreAgg g1{k1, secret};
    safecpp::secure_zero(k1, sizeof(k1));
    (void)g1;

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[32]{};
    ScopeRestoreCtor g2(k2, secret);
    safecpp::secure_zero(k2, sizeof(k2));
    (void)g2;
}

void bad_rule_d_temp_dtor_restores_key(u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    (safecpp::secure_zero(key, sizeof(key)), (void)ScopeRestoreCtor(key, secret));
}

void good_rule_d_const_observer_and_unrelated_dtor() {
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    ConstObserverGuard obs(key);
    UnrelatedNonTrivialGuard unrelated{1};
    safecpp::secure_zero(key, sizeof(key));
    (void)obs;
    (void)unrelated;
}

// Codex round 25 (PRRT_kwDOWaTJHM7Jb5Wc): propagate pointer-field offset taint via converting ctors.
extern const u8 g_ctor_lookup_table[256];

struct ConvertingCtorPtrHolder {
    const u8* p;
    explicit ConvertingCtorPtrHolder(u8 offset) : p(g_ctor_lookup_table + offset) {}
};

struct ConvertingCtorPtrHolderImplicit {
    const u8* p;
    ConvertingCtorPtrHolderImplicit(u8 offset) : p(g_ctor_lookup_table + offset) {}
};

struct SafePtrCtorWrapper {
    const u8* data;
    explicit SafePtrCtorWrapper(const u8* p) : data(p) {}
};

u8 bad_rule_c_converting_ctor_ptr_offset(u8 secret SAFECPP_SENSITIVE) {
    ConvertingCtorPtrHolder h(secret);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *h.p;
}

u8 bad_rule_c_converting_ctor_copy_init_ptr_offset(u8 secret SAFECPP_SENSITIVE) {
    ConvertingCtorPtrHolderImplicit h = secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *h.p;
}

u8 good_rule_c_converting_ctor_public_or_plain_secret_ptr(const u8* secret_ptr SAFECPP_SENSITIVE) {
    ConvertingCtorPtrHolder h(1);
    SafePtrCtorWrapper w(secret_ptr);
    return static_cast<u8>(*h.p ^ *w.data);
}

// Sol r24 note: __builtin_addressof on a sensitive scalar must not be treated as offset taint.
u8 good_rule_c_addressof_sensitive_scalar(u8 secret SAFECPP_SENSITIVE) {
    const u8* p = __builtin_addressof(secret);
    return *p;
}

// Sol r25 fixups: temporary converting ctor offset taint, aggregate ref guard, nested addressof.
u8 bad_rule_c_temp_converting_ctor_ptr_offset(u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *ConvertingCtorPtrHolder(secret).p;
}

u8 good_rule_c_temp_safe_ptr_ctor(const u8* secret_ptr SAFECPP_SENSITIVE) {
    return *SafePtrCtorWrapper(secret_ptr).data;
}

struct ScopeRestoreRefAgg {
    u8& dst;
    u8 saved;
    ~ScopeRestoreRefAgg() { dst = saved; }
};

void bad_rule_d_agg_ref_guard(u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    ScopeRestoreRefAgg g{key[0], secret};
    safecpp::secure_zero(key, sizeof(key));
    (void)g;
}

struct NestedAddrEntry {
    u8 inner;
    struct {
        u8 leaf;
    } sub;
};

u8 bad_rule_c_addressof_nested_member_tainted_offset(const NestedAddrEntry* table,
                                                     u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] secret-dependent array subscript (cache-timing side-channel)}}
    const u8* p = __builtin_addressof(table[secret].sub.leaf);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

u8 bad_rule_c_addressof_arrow_nested_member_tainted_offset(const NestedAddrEntry* table,
                                                           u8 secret SAFECPP_SENSITIVE) {
    const NestedAddrEntry* e = table + secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8* p = __builtin_addressof(e->sub.leaf);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

// Codex round 26 (PRRT_kwDOWaTJHM7JcFaW): resolve pointer-reference aliases for offset taint.
struct PtrGetterHolder {
    const u8* p;
    const u8* get() const { return p; }
    const u8* operator()() const { return p; }
};

struct OuterPtrGetterHolder {
    PtrGetterHolder inner;
};

struct SessionWithPubPtr {
    const u8* pub;
    SAFECPP_SENSITIVE u8 key[32];
    const u8* get_pub() const { return pub; }
};

static const u8* extract_holder_ptr(const PtrGetterHolder& h) { return h.p; }

u8 bad_rule_c_ptr_member_ref_alias_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    PtrGetterHolder h{table + secret};
    const u8*& r = h.p;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *r;
}

u8 bad_rule_c_ptr_member_const_ref_chain_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    PtrGetterHolder h{table + secret};
    const u8*& r = h.p;
    const u8* const& r2 = r;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *r2;
}

u8 bad_rule_c_ptr_temp_const_ref_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* const& r = table + secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *r;
}

u8 good_rule_c_ptr_member_ref_cleared(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    PtrGetterHolder h{table + secret};
    const u8*& r = h.p;
    r = table;
    return *r;
}

// Codex round 26 (PRRT_kwDOWaTJHM7JcFaY): include receiver pointer fields in getter taint.
u8 bad_rule_c_getter_tainted_offset_field(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    PtrGetterHolder h{table + secret};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *h.get();
}

u8 bad_rule_c_getter_via_ref_and_ptr(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    PtrGetterHolder h{table + secret};
    PtrGetterHolder& hr = h;
    PtrGetterHolder* hp = &h;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 a = *hr.get();
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 b = *hp->get();
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 c = *h();
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 d = *extract_holder_ptr(h);
    return static_cast<u8>(a ^ b ^ c ^ d);
}

u8 bad_rule_c_nested_getter_tainted_offset_field(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    OuterPtrGetterHolder o{{table + secret}};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *o.inner.get();
}

u8 bad_rule_c_getter_deref_arrow_and_agg_temp(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    PtrGetterHolder h{table + secret};
    PtrGetterHolder* hp = &h;
    OuterPtrGetterHolder o{{table + secret}};
    OuterPtrGetterHolder* op = &o;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 a = *(*hp).get();
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 b = *extract_holder_ptr(*hp);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 c = *op->inner.get();
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 d = *extract_holder_ptr(op->inner);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 e = *PtrGetterHolder{table + secret}.get();
    return static_cast<u8>(a ^ b ^ c ^ d ^ e);
}

u8 good_rule_c_getter_clean_and_session_pub(const u8* table, const SessionWithPubPtr& s) {
    PtrGetterHolder h{table};
    const u8 a = *SessionWithPubPtr{table, {}}.get_pub();
    return static_cast<u8>(*h.get() ^ *s.get_pub() ^ a);
}

// Codex round 27 (PRRT_kwDOWaTJHM7JcPmD): invalidate dtor wipe proofs on captured lambda/functor calls.
struct SAFECPP_SENSITIVE DtorLambdaRestoreKey {
    u8 bytes[32]{};
    ~DtorLambdaRestoreKey() {
        auto restore = [this] { bytes[0] = 1; };
        safecpp::secure_zero(bytes, sizeof(bytes));
        restore();
    }
};

struct SAFECPP_SENSITIVE DtorIIFELambdaRestoreKey {
    u8 bytes[32]{};
    ~DtorIIFELambdaRestoreKey() {
        safecpp::secure_zero(bytes, sizeof(bytes));
        [this] { bytes[0] = 1; }();
    }
};

struct SAFECPP_SENSITIVE DtorCapturedPtrLambdaKey {
    u8 bytes[32]{};
    ~DtorCapturedPtrLambdaKey() {
        safecpp::secure_zero(bytes, sizeof(bytes));
        [p = bytes] { p[0] = 1; }();
    }
};

struct DtorRestorerFunctor {
    u8* p;
    void operator()() const { p[0] = 1; }
};

struct SAFECPP_SENSITIVE DtorFunctorRestoreKey {
    u8 bytes[32]{};
    ~DtorFunctorRestoreKey() {
        DtorRestorerFunctor r{bytes};
        safecpp::secure_zero(bytes, sizeof(bytes));
        r();
    }
};

struct SAFECPP_SENSITIVE DtorCapturelessLambdaKey {
    u8 bytes[32]{};
    ~DtorCapturelessLambdaKey() {
        auto noop = [] { return 0; };
        safecpp::secure_zero(bytes, sizeof(bytes));
        (void)noop();
    }
};

void bad_rule_d_dtor_lambda_and_functor_restore() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    DtorLambdaRestoreKey k1{};
    fill_bytes(k1.bytes, sizeof(k1.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    DtorIIFELambdaRestoreKey k2{};
    fill_bytes(k2.bytes, sizeof(k2.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    DtorCapturedPtrLambdaKey k3{};
    fill_bytes(k3.bytes, sizeof(k3.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    DtorFunctorRestoreKey k4{};
    fill_bytes(k4.bytes, sizeof(k4.bytes));
}

void good_rule_d_dtor_captureless_lambda() {
    DtorCapturelessLambdaKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
}

// Codex round 27 (PRRT_kwDOWaTJHM7JcPmJ): merge new pointee targets from ref-capturing lambdas.
void bad_rule_d_lambda_binds_ptr_to_key() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* p = nullptr;
    auto bind = [&] { p = key; };
    bind();
    fill_bytes(p, sizeof(key));
}

void bad_rule_d_lambda_init_ref_binds_ptr_to_key() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* p = nullptr;
    [&rp = p, &key] { rp = key; }();
    fill_bytes(p, sizeof(key));
}

void bad_rule_d_lambda_binds_struct_ptr_field_to_key() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    MutPtrHolder h{nullptr};
    auto bind = [&] { h.p = key; };
    bind();
    fill_bytes(h.p, sizeof(key));
}

void bad_rule_d_lambda_conditional_bind_no_false_wipe(bool cond) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p = nullptr;
    auto bind = [&] {
        if (cond) p = key;
    };
    bind();
    safecpp::secure_zero(p, sizeof(key));
}

void good_rule_d_lambda_binds_ptr_and_key_wiped() {
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* p = nullptr;
    auto bind = [&] { p = key; };
    bind();
    fill_bytes(p, sizeof(key));
    safecpp::secure_zero(key, sizeof(key));
}

// Codex round 28 (PRRT_kwDOWaTJHM7JcWt6): propagate dtor-derived taint to captured outputs.
struct DtorScalarOutGuard {
    u8& out;
    u8 saved;
    ~DtorScalarOutGuard() { out = saved; }
};

struct DtorPtrOutGuard {
    u8* out;
    u8 saved;
    ~DtorPtrOutGuard() { *out = saved; }
};

struct DtorPtrRefOutGuard {
    const u8*& out;
    const u8* saved;
    ~DtorPtrRefOutGuard() { out = saved; }
};

struct DtorPtrPtrOutGuard {
    const u8** out;
    const u8* saved;
    ~DtorPtrPtrOutGuard() { *out = saved; }
};

void bad_rule_c_dtor_taints_scalar_ref_out(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    {
        DtorScalarOutGuard g{out, secret};
        (void)g;
    }
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void bad_rule_c_dtor_taints_scalar_after_field_write(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    {
        DtorScalarOutGuard g{out, 0};
        g.saved = secret;
    }
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void bad_rule_c_temp_dtor_taints_scalar_ref_out(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    (void)DtorScalarOutGuard{out, secret};
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void bad_rule_c_dtor_taints_ptr_out(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    {
        DtorPtrOutGuard g{&out, secret};
        (void)g;
    }
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

u8 bad_rule_c_dtor_taints_ptr_offset_out(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = table;
    {
        DtorPtrRefOutGuard g{p, table + secret};
        (void)g;
    }
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

u8 bad_rule_c_temp_dtor_taints_ptr_offset_out(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = table;
    (void)DtorPtrRefOutGuard{p, table + secret};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

u8 bad_rule_c_dtor_taints_ptr_ptr_offset_out(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = table;
    {
        DtorPtrPtrOutGuard g{&p, table + secret};
        (void)g;
    }
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

u8 good_rule_c_dtor_public_guard_clean(const u8* table, u8 pub) {
    u8 out = 0;
    {
        DtorScalarOutGuard g{out, pub};
        (void)g;
    }
    if (out) use_public(1);

    const u8* p = table;
    {
        DtorPtrRefOutGuard pg{p, table};
        (void)pg;
    }
    return *p;
}

// Codex round 29 (PRRT_kwDOWaTJHM7JcdJ_): propagate member-call writes to receiver pointees.
struct PtrWriter {
    u8* dst;
    void fill() { dst[0] = 1; }
    void fill_const() const { dst[0] = 1; }
};

struct RefWriter {
    u8& dst;
    void fill() { dst = 1; }
};

struct ConstPtrReader {
    const u8* src;
    void inspect() const { (void)src[0]; }
};

void bad_rule_d_member_call_writes_receiver_pointees() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[32]{};
    PtrWriter w1{k1};
    w1.fill();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[32]{};
    RefWriter w2{k2[0]};
    w2.fill();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    SAFECPP_SENSITIVE u8 k3[32]{};
    PtrWriter w3{k3};
    w3.fill_const();
}

void good_rule_d_const_reader_and_wiped_writer() {
    SAFECPP_SENSITIVE u8 k1[32]{};
    ConstPtrReader r{k1};
    r.inspect();

    SAFECPP_SENSITIVE u8 k2[32]{};
    PtrWriter w{k2};
    w.fill();
    safecpp::secure_zero(k2, sizeof(k2));
}

// Codex round 29 (PRRT_kwDOWaTJHM7JcdKC): preserve external effects of self-wiping dtors.
struct SelfWipingRestore {
    u8* dst;
    u8 saved[32]{};
    ~SelfWipingRestore() {
        dst[0] = saved[0];
        safecpp::secure_zero(saved, sizeof(saved));
    }
};

struct SelfWipingScalarRestore {
    u8& out;
    u8 saved;
    ~SelfWipingScalarRestore() {
        out = saved;
        safecpp::secure_zero(&saved, sizeof(saved));
    }
};

void bad_rule_d_and_c_self_wiping_dtor_external_effects(u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    SelfWipingRestore g{key, {secret}};
    safecpp::secure_zero(key, sizeof(key));
    (void)g;

    u8 out = 0;
    {
        SelfWipingScalarRestore sg{out, secret};
        (void)sg;
    }
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void good_rule_d_secret_buffer_self_wipe_still_clean(const u8* src, size_t len) {
    safecpp::secret_buffer<32> buf;
    (void)buf.try_assign(src, len);
}

// Sol r29 fixups: temp wrapper receivers and receiver sensitivity/offset taint in flush methods.
struct RestoreWriter {
    u8* dst;
    u8 saved;
    void flush() { *dst = saved; }
};

struct PtrRestoreWriter {
    const u8*& out;
    const u8* saved;
    void flush() { out = saved; }
};

void bad_rule_d_temp_wrapper_receiver_writes() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[32]{};
    PtrWriter{k1}.fill();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[32]{};
    RefWriter{k2[0]}.fill();
}

void bad_rule_c_receiver_flush_taints_scalar_out(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    RestoreWriter w{&out, secret};
    w.flush();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);

    u8 out2 = 0;
    RestoreWriter{&out2, secret}.flush();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out2) use_public(1);
}

u8 bad_rule_c_receiver_flush_taints_ptr_offset_out(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = table;
    PtrRestoreWriter pw{p, table + secret};
    pw.flush();
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 a = *p;

    const u8* p2 = table;
    PtrRestoreWriter{p2, table + secret}.flush();
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 b = *p2;
    return static_cast<u8>(a ^ b);
}

u8 good_rule_c_receiver_flush_public(const u8* table, u8 pub) {
    u8 out = 0;
    RestoreWriter w{&out, pub};
    w.flush();
    if (out) use_public(1);

    const u8* p = table;
    PtrRestoreWriter pw{p, table};
    pw.flush();
    return *p;
}

// Codex round 30 (PRRT_kwDOWaTJHM7JcmfJ): propagate writes through pointer/ref fields of record args.
static void fill_holder_ref(PtrWriter& h) { h.dst[0] = 1; }
static void fill_holder_cref(const PtrWriter& h) { h.dst[0] = 1; }
static void fill_holder_val(PtrWriter h) { h.dst[0] = 1; }
static void fill_holder_ptr(const PtrWriter* h) { h->dst[0] = 1; }
static void fill_ref_holder(RefWriter& h) { h.dst = 1; }
static void flush_restore_holder(RestoreWriter& h) { *h.dst = h.saved; }
static void inspect_const_holder(const ConstPtrReader& h) { (void)h.src[0]; }

void bad_rule_d_record_arg_pointer_and_ref_fields() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[32]{};
    PtrWriter w1{k1};
    fill_holder_ref(w1);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[32]{};
    PtrWriter w2{k2};
    fill_holder_cref(w2);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    SAFECPP_SENSITIVE u8 k3[32]{};
    PtrWriter w3{k3};
    fill_holder_val(w3);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    SAFECPP_SENSITIVE u8 k4[32]{};
    PtrWriter w4{k4};
    fill_holder_ptr(&w4);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k5')}}
    SAFECPP_SENSITIVE u8 k5[32]{};
    RefWriter w5{k5[0]};
    fill_ref_holder(w5);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k6')}}
    SAFECPP_SENSITIVE u8 k6[32]{};
    fill_holder_val(PtrWriter{k6});
}

void bad_rule_c_record_arg_flush_taints_pointee(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    RestoreWriter h{&out, secret};
    flush_restore_holder(h);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void good_rule_d_const_holder_arg_and_wiped_ref_arg() {
    SAFECPP_SENSITIVE u8 k1[32]{};
    ConstPtrReader ch{k1};
    inspect_const_holder(ch);

    SAFECPP_SENSITIVE u8 k2[32]{};
    PtrWriter w{k2};
    fill_holder_ref(w);
    safecpp::secure_zero(k2, sizeof(k2));
}

// Codex round 30 (PRRT_kwDOWaTJHM7JcmfO): invalidate wipe proofs for const helpers that mutate storage.
struct SAFECPP_SENSITIVE MutableConstHelperKey {
    mutable u8 bytes[32]{};
    void restore() const { bytes[0] = 1; }
    ~MutableConstHelperKey() {
        safecpp::secure_zero(bytes, sizeof(bytes));
        restore();
    }
};

struct SAFECPP_SENSITIVE ConstCastHelperKey {
    u8 bytes[32]{};
    void restore() const { const_cast<u8*>(bytes)[0] = 1; }
    ~ConstCastHelperKey() {
        safecpp::secure_zero(bytes, sizeof(bytes));
        restore();
    }
};

struct MutableFreeKey;
static void mutate_const_key(const MutableFreeKey& k);

struct SAFECPP_SENSITIVE MutableFreeKey {
    mutable u8 bytes[32]{};
    ~MutableFreeKey() {
        safecpp::secure_zero(bytes, sizeof(bytes));
        mutate_const_key(*this);
    }
};

static void mutate_const_key(const MutableFreeKey& k) { k.bytes[0] = 1; }

struct SAFECPP_SENSITIVE WipeHelperKey {
    u8 bytes[32]{};
    void wipe_impl() { safecpp::secure_zero(bytes, sizeof(bytes)); }
    ~WipeHelperKey() { wipe_impl(); }
};

void bad_rule_d_dtor_const_helper_mutates_storage() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    MutableConstHelperKey k1{};
    fill_bytes(k1.bytes, sizeof(k1.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    ConstCastHelperKey k2{};
    fill_bytes(k2.bytes, sizeof(k2.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    MutableFreeKey k3{};
    fill_bytes(k3.bytes, sizeof(k3.bytes));
}

void good_rule_d_dtor_verified_wipe_helper() {
    WipeHelperKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
}

// Codex round 31 (PRRT_kwDOWaTJHM7Jcswk): resolve pointer receivers before collecting mutable fields.
struct OuterPtrWriter {
    PtrWriter inner;
};

void bad_rule_d_pointer_receiver_mutable_fields() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[32]{};
    PtrWriter w1{k1};
    PtrWriter* p1 = &w1;
    p1->fill();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[32]{};
    PtrWriter w2{k2};
    PtrWriter* p2 = &w2;
    (*p2).fill();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    SAFECPP_SENSITIVE u8 k3[32]{};
    PtrWriter w3{k3};
    const PtrWriter* cp3 = &w3;
    cp3->fill_const();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    SAFECPP_SENSITIVE u8 k4[32]{};
    PtrWriter w4{k4};
    PtrWriter* p4 = &w4;
    fill_holder_ptr(p4);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k5')}}
    SAFECPP_SENSITIVE u8 k5[32]{};
    RefWriter rw5{k5[0]};
    RefWriter* rwp5 = &rw5;
    rwp5->fill();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k6')}}
    SAFECPP_SENSITIVE u8 k6[32]{};
    OuterPtrWriter o6{{k6}};
    OuterPtrWriter* op6 = &o6;
    op6->inner.fill();
}

void bad_rule_c_pointer_receiver_flush(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    RestoreWriter w{&out, secret};
    RestoreWriter* p = &w;
    p->flush();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void good_rule_d_const_reader_pointer_receiver() {
    SAFECPP_SENSITIVE u8 k[32]{};
    ConstPtrReader r{k};
    ConstPtrReader* rp = &r;
    rp->inspect();
}

// Codex round 32 (PRRT_kwDOWaTJHM7Jc2ct): track writes to mutable storage through const calls.
struct SAFECPP_SENSITIVE MutStorageKey {
    mutable u8 bytes[32]{};
    void fill(u8 x) const { bytes[0] = x; }
    void operator+=(u8 x) const { bytes[0] = x; }
};

struct MutStorageScalar {
    mutable u8 val = 0;
    void store(u8 x) const { val = x; }
};

static void fill_mut_const_ref(const MutStorageKey& k, u8 x) { k.bytes[0] = x; }
static void fill_mut_const_ptr(const MutStorageKey* k, u8 x) { k->bytes[0] = x; }

void bad_rule_d_mutable_storage_const_calls(u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    MutStorageKey k1{};
    k1.fill(secret);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    MutStorageKey k2{};
    k2 += secret;

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    MutStorageKey k3{};
    fill_mut_const_ref(k3, secret);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    MutStorageKey k4{};
    fill_mut_const_ptr(&k4, secret);
}

void bad_rule_c_mutable_scalar_const_call(u8 secret SAFECPP_SENSITIVE) {
    MutStorageScalar s{};
    s.store(secret);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (s.val) use_public(1);
}

void good_rule_d_mutable_storage_wiped_and_plain_const(u8 secret SAFECPP_SENSITIVE) {
    MutStorageKey k{};
    k.fill(secret);
    safecpp::secure_zero(k.bytes, sizeof(k.bytes));
}

// Codex round 32 (PRRT_kwDOWaTJHM7Jc2cy): propagate receiver-pointee effects for PMF calls.
void bad_rule_d_pmf_receiver_pointee_effects(u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[32]{};
    PtrWriter w1{k1};
    void (PtrWriter::*fn)() = &PtrWriter::fill;
    (w1.*fn)();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[32]{};
    PtrWriter w2{k2};
    PtrWriter* wp2 = &w2;
    (wp2->*fn)();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    SAFECPP_SENSITIVE u8 k3[32]{};
    PtrWriter w3{k3};
    void (PtrWriter::*cfn)() const = &PtrWriter::fill_const;
    (w3.*cfn)();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    MutStorageKey k4{};
    void (MutStorageKey::*mfn)(u8) const = &MutStorageKey::fill;
    (k4.*mfn)(secret);

    // Sol r31 minor: (*op).inner.fill()
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k5')}}
    SAFECPP_SENSITIVE u8 k5[32]{};
    OuterPtrWriter o5{{k5}};
    OuterPtrWriter* op5 = &o5;
    (*op5).inner.fill();
}

void bad_rule_c_pmf_receiver_flush(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    RestoreWriter w{&out, secret};
    void (RestoreWriter::*rfn)() = &RestoreWriter::flush;
    (w.*rfn)();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

// Codex round 33 (PRRT_kwDOWaTJHM7Jc-5E): resolve pointer-reference snapshots when collecting pointees.
void bad_rule_d_ptr_ref_snapshot_indirect_fill() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[32]{};
    u8* p1 = k1;
    u8** pp1 = &p1;
    u8*& r1 = *pp1;
    fill_bytes(r1, sizeof(k1));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[32]{};
    u8* p2 = k2;
    u8** pp2 = &p2;
    u8* const& r2 = *pp2;
    fill_bytes(r2, sizeof(k2));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    SAFECPP_SENSITIVE u8 k3[32]{};
    u8* p3 = k3;
    u8** pp3 = &p3;
    u8*& r3a = *pp3;
    u8*& r3b = r3a;
    fill_bytes(r3b, sizeof(k3));
}

void bad_rule_d_ptr_ref_snapshot_ambiguous_no_false_wipe(bool cond, u8* other) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    u8* p1 = key;
    u8* p2 = other;
    u8** pp = cond ? &p1 : &p2;
    u8*& r = *pp;
    safecpp::secure_zero(r, sizeof(key));
}

void good_rule_d_ptr_ref_snapshot_wiped() {
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* p = key;
    u8** pp = &p;
    u8*& r = *pp;
    fill_bytes(r, sizeof(key));
    safecpp::secure_zero(key, sizeof(key));
}

// Codex round 33 (PRRT_kwDOWaTJHM7Jc-5I): invalidate lambda MUST-wipe proofs on const receiver mutations.
struct SAFECPP_SENSITIVE MutStorageOpKey {
    mutable u8 bytes[32]{};
    void restore() const { bytes[0] = 1; }
    int operator+() const {
        bytes[0] = 1;
        return 0;
    }
};

void bad_rule_d_lambda_wipe_then_const_restore(u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    MutStorageKey k1{};
    fill_bytes(k1.bytes, sizeof(k1.bytes));
    auto w1 = [&] {
        safecpp::secure_zero_object(k1);
        k1.fill(secret);
    };
    w1();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    MutStorageOpKey k2{};
    fill_bytes(k2.bytes, sizeof(k2.bytes));
    auto w2 = [&] {
        safecpp::secure_zero_object(k2);
        (void)(+k2);
    };
    w2();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    MutStorageKey k3{};
    fill_bytes(k3.bytes, sizeof(k3.bytes));
    auto w3 = [&] {
        safecpp::secure_zero_object(k3);
        fill_mut_const_ref(k3, secret);
    };
    w3();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    MutStorageKey k4{};
    fill_bytes(k4.bytes, sizeof(k4.bytes));
    auto w4 = [&] {
        safecpp::secure_zero_object(k4);
        fill_mut_const_ptr(&k4, secret);
    };
    w4();
}

void bad_rule_d_lambda_wipe_then_const_cast_restore() {
    struct SAFECPP_SENSITIVE CastKey {
        u8 bytes[32]{};
        void restore() const { const_cast<u8*>(bytes)[0] = 1; }
    };
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k')}}
    CastKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
    auto w = [&] {
        safecpp::secure_zero_object(k);
        k.restore();
    };
    w();
}

void bad_rule_d_dtor_wipe_then_const_op_mutates() {
    struct SAFECPP_SENSITIVE DtorOpKey {
        mutable u8 bytes[32]{};
        int operator+() const {
            bytes[0] = 1;
            return 0;
        }
        ~DtorOpKey() {
            safecpp::secure_zero(bytes, sizeof(bytes));
            (void)(+*this);
        }
    };
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k')}}
    DtorOpKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
}

void good_rule_d_lambda_unconditional_wipe_only() {
    MutStorageKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
    auto w = [&] { safecpp::secure_zero_object(k); };
    w();
}

// Codex round 34 (PRRT_kwDOWaTJHM7JdH3h): preserve offset taint through pointer inc/dec & assigns.
u8 bad_rule_c_ptr_inc_dec_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = table + secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 a = *++p;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 b = *p++;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 c = *--p;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 d = *p--;
    return static_cast<u8>(a ^ b ^ c ^ d);
}

u8 bad_rule_c_ptr_assign_compound_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = table;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 a = *(p = table + secret);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 b = *(p += 1);
    const u8* q = table;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 c = *(q += secret);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 d = *(use_public(1), p);
    return static_cast<u8>(a ^ b ^ c ^ d);
}

u8 good_rule_c_clean_ptr_inc(const u8* table) {
    const u8* p = table;
    const u8 a = *++p;
    const u8 b = *p++;
    const u8 c = *(p += 1);
    return static_cast<u8>(a ^ b ^ c);
}

// Codex round 34 (PRRT_kwDOWaTJHM7JdH3l): retain pointer-field offset taint in arrays of records.
struct OuterArrayHolder {
    PtrGetterHolder arr[2];
};

u8 bad_rule_c_record_array_offset(const u8* table, u8 secret SAFECPP_SENSITIVE, size_t idx) {
    PtrGetterHolder h1[1]{{table + secret}};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 a = *h1[0].p;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 b = *(*h1).p;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 c = *h1->p;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 d = *h1[0].get();

    PtrGetterHolder h2[2]{{table}, {table + secret}};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 e = *h2[idx].p;
    // Weak overwrite of h2[0].p must not clear h2[1].p's taint.
    h2[0].p = table;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 f = *h2[1].p;

    PtrGetterHolder h3[1][1]{{{table + secret}}};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 g = *h3[0][0].p;

    OuterArrayHolder o{{{table}, {table + secret}}};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 h = *o.arr[0].p;

    return static_cast<u8>(a ^ b ^ c ^ d ^ e ^ f ^ g ^ h);
}

u8 good_rule_c_record_array_clean(const u8* table) {
    PtrGetterHolder h[2]{{table}, {table + 1}};
    return static_cast<u8>(*h[0].p ^ *h[1].p);
}

// Sol r34 follow-up: dot-member tail resolution in expr_has_tainted_pointer_offset().
struct PtrHolderWithClean {
    const u8* p;
    const u8* clean;
};

struct OuterNestedPtrHolder {
    PtrHolderWithClean h;
};

struct OuterArrayWithClean {
    PtrHolderWithClean arr[2];
};

u8 bad_rule_c_dot_member_tail_deref(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    OuterNestedPtrHolder o{{table + secret, table}};
    PtrHolderWithClean* p = &o.h;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 a = *(*p).p;
    OuterNestedPtrHolder* op = &o;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 b = *(*op).h.p;

    OuterArrayWithClean oa{{{table, table}, {table + secret, table}}};
    PtrHolderWithClean* ptr = oa.arr;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 c = *ptr[0].p;
    OuterArrayWithClean* oap = &oa;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 d = *(*oap).arr[0].p;

    return static_cast<u8>(a ^ b ^ c ^ d);
}

u8 good_rule_c_dot_member_tail_clean_sibling(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    OuterNestedPtrHolder o{{table + secret, table}};
    PtrHolderWithClean* p = &o.h;
    const u8 a = *(*p).clean;
    OuterNestedPtrHolder* op = &o;
    const u8 b = *(*op).h.clean;

    OuterArrayWithClean oa{{{table, table}, {table + secret, table}}};
    PtrHolderWithClean* ptr = oa.arr;
    const u8 c = *ptr[0].clean;

    return static_cast<u8>(a ^ b ^ c);
}

// Sol r34 follow-up: apply_record_ptr_field_targets() crossed_array & weaken parity.
static u32 default_member_ptr_out;
static u32 explicit_member_ptr_out;

struct DefaultMemberPtrHolder {
    u32* p = &default_member_ptr_out;
};

void bad_rule_c_default_member_pointer_alias(u32 secret SAFECPP_SENSITIVE) {
    default_member_ptr_out = 0;
    DefaultMemberPtrHolder h{};
    *h.p = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (default_member_ptr_out) {}
}

void bad_rule_c_default_member_pointer_alias_default_init(u32 secret SAFECPP_SENSITIVE) {
    default_member_ptr_out = 0;
    DefaultMemberPtrHolder h;
    *h.p = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (default_member_ptr_out) {}
}

void good_rule_c_default_member_pointer_alias_explicit_override(u32 secret SAFECPP_SENSITIVE) {
    default_member_ptr_out = 0;
    explicit_member_ptr_out = 0;
    DefaultMemberPtrHolder h{&explicit_member_ptr_out};
    *h.p = secret;
    if (default_member_ptr_out) {}
}

struct DefaultMemberCtorPtrHolder {
    u32* p = &default_member_ptr_out;
    DefaultMemberCtorPtrHolder() = default;
    explicit DefaultMemberCtorPtrHolder(u32* value) : p(value) {}
};

void bad_rule_c_default_member_pointer_alias_array_merge(u32 secret SAFECPP_SENSITIVE) {
    explicit_member_ptr_out = 0;
    DefaultMemberCtorPtrHolder holders[2] = {
        DefaultMemberCtorPtrHolder(&explicit_member_ptr_out), DefaultMemberCtorPtrHolder()};
    *holders[0].p = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (explicit_member_ptr_out) {}
}

void bad_rule_d_record_array_elem_copy() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[16]{};
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[16]{};
    MutPtrHolder h2[2]{{k1}, {k2}};
    MutPtrHolder copy = h2[0];
    fill_bytes(copy.p, sizeof(k1));
}

void bad_rule_d_record_array_copy_weakens() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[16]{};
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[16]{};
    MutPtrHolder a{k1};
    MutPtrHolder b{k2};
    MutPtrHolder h[2]{a, b};
    fill_bytes(h[0].p, sizeof(k1));
    // Weakened array-merged target must not prove erasure of k1 or k2.
    safecpp::secure_zero(h[0].p, sizeof(k1));
}

u8 bad_rule_c_record_array_elem_copy(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    PtrGetterHolder h2[2]{{table}, {table + secret}};
    PtrGetterHolder copy = h2[0];
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *copy.p;
}

// Sol r34 parity: ctor member-initializer array of records & C++20 paren-list array init.
struct CtorArrayHolder {
    PtrGetterHolder arr[2];
    u8 read_val;
    CtorArrayHolder(const u8* table, u8 secret SAFECPP_SENSITIVE)
        : arr{{table}, {table + secret}},
          // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
          read_val(*arr[0].p) {}
};

u8 bad_rule_c_paren_list_record_array(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    PtrGetterHolder paren_arr[2]({table}, {table + secret});
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *paren_arr[0].p;
}

// Codex round 35 (PRRT_kwDOWaTJHM7JdeSN): resolve array-element receivers for pointee writes.
struct OuterPtrWriterArray {
    PtrWriter writers[2];
};

struct MutPtrArrWriter {
    u8* p[1];
    void fill() { p[0][0] = 1; }
};

struct ConstPtrArrReader {
    const u8* p[1];
    void read() const { (void)*p[0]; }
};

void bad_rule_d_array_elem_receiver_fill() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    PtrWriter w[1]{{key}};
    w[0].fill();
}

void bad_rule_d_array_elem_receiver_multi() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[16]{};
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[16]{};
    PtrWriter w[2]{{k1}, {k2}};
    w[0].fill();
}

void bad_rule_d_array_elem_receiver_nested() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[16]{};
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[16]{};
    OuterPtrWriterArray o{{{k1}, {k2}}};
    o.writers[0].fill();
}

void bad_rule_d_array_elem_receiver_forms() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[16]{};
    PtrWriter w1[1]{{k1}};
    (*w1).fill();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[16]{};
    PtrWriter w2[1]{{k2}};
    w2->fill();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    SAFECPP_SENSITIVE u8 k3[16]{};
    PtrWriter w3[1]{{k3}};
    PtrWriter* p = w3;
    p[0].fill();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    SAFECPP_SENSITIVE u8 k4[16]{};
    OuterPtrWriterArray o{{{k4}, {nullptr}}};
    OuterPtrWriterArray* op = &o;
    op->writers[0].fill();
}

void bad_rule_d_ptr_array_member_receiver_fill() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    MutPtrArrWriter w{{key}};
    w.fill();
}

void good_rule_d_const_ptr_array_member_reader() {
    SAFECPP_SENSITIVE u8 key[16]{};
    ConstPtrArrReader r{{key}};
    r.read();
}

// Codex round 35 (PRRT_kwDOWaTJHM7JdeSS): preserve offset taint and aliases in pointer-array members.
struct PtrArrayHolder {
    const u8* p[1];
};

struct PtrArray2DHolder {
    const u8* p[1][2];
};

struct MutPtrArrayHolder {
    u8* p[1];
};

struct CtorPtrArrayHolder {
    const u8* p[1];
    u8 read_val;
    CtorPtrArrayHolder(const u8* table, u8 secret SAFECPP_SENSITIVE)
        : p{table + secret},
          // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
          read_val(*p[0]) {}
};

u8 bad_rule_c_ptr_array_member_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    PtrArrayHolder h{{table + secret}};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 a = *h.p[0];
    const u8* q = h.p[0];
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 b = *q;

    PtrArrayHolder hp({table + secret});
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 c = *hp.p[0];

    PtrArray2DHolder h2{{table, table + secret}};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 d = *h2.p[0][0];

    PtrArrayHolder h3{{table}};
    h3.p[0] = table + secret;
    // Weak overwrite of array element must not clear h3.p's offset taint.
    h3.p[0] = table;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 e = *h3.p[0];

    const u8* arr2d[1][1]{{table + secret}};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 f = *arr2d[0][0];

    return static_cast<u8>(a ^ b ^ c ^ d ^ e ^ f);
}

void bad_rule_d_mut_ptr_array_member_write() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    MutPtrArrayHolder h{{key}};
    fill_bytes(h.p[0], sizeof(key));
}

u8 good_rule_c_ptr_array_member_clean(const u8* table) {
    PtrArrayHolder h{{table}};
    const u8* q = h.p[0];
    return *q;
}

// Codex round 36 (PRRT_kwDOWaTJHM7JdpdR): include array fields in conservative offset propagation.
struct CtorPtrArrayOffsetHolder {
    const u8* p[1];
    CtorPtrArrayOffsetHolder(const u8* t, u8 x) : p{t + x} {}
    void set(const u8* t, u8 x) { p[0] = t + x; }
};

struct CtorRecArrayOffsetOuter {
    PtrGetterHolder arr[2];
    CtorRecArrayOffsetOuter(const u8* t, u8 x) : arr{{t}, {t + x}} {}
};

u8 bad_rule_c_ctor_ptr_array_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    CtorPtrArrayOffsetHolder h(table, secret);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 a = *h.p[0];

    CtorPtrArrayOffsetHolder h2(table, 0);
    h2.set(table, secret);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 b = *h2.p[0];

    CtorRecArrayOffsetOuter o(table, secret);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 c = *o.arr[0].p;

    return static_cast<u8>(a ^ b ^ c);
}

u8 good_rule_c_ctor_ptr_array_public(const u8* table, u8 pub) {
    CtorPtrArrayOffsetHolder h(table, pub);
    return *h.p[0];
}

// Codex round 36 (PRRT_kwDOWaTJHM7JdpdY): preserve constructor- and method-derived pointer aliases.
struct CtorPtrAliasHolder {
    u8* p;
    CtorPtrAliasHolder(u8* q) : p(q) {}
    void bind(u8* q) { p = q; }
};

struct CtorPtrAliasArrHolder {
    u8* p[1];
    CtorPtrAliasArrHolder(u8* q) : p{q} {}
};

struct CtorPtrAliasOuter {
    CtorPtrAliasHolder h;
    CtorPtrAliasOuter(u8* q) : h(q) {}
};

struct CtorConstSrcMutDst {
    const u8* src;
    u8* dst;
    CtorConstSrcMutDst(const u8* s, u8* d) : src(s), dst(d) {}
};

void bad_rule_d_ctor_ptr_alias_after_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    CtorPtrAliasHolder h(key);
    safecpp::secure_zero(key, sizeof(key));
    fill_bytes(h.p, sizeof(key));
}

void bad_rule_d_ctor_ptr_alias_temp_assign() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    CtorPtrAliasHolder h(nullptr);
    h = CtorPtrAliasHolder(key);
    safecpp::secure_zero(key, sizeof(key));
    fill_bytes(h.p, sizeof(key));
}

void bad_rule_d_ctor_ptr_alias_arr_and_outer() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[16]{};
    CtorPtrAliasArrHolder ha(k1);
    safecpp::secure_zero(k1, sizeof(k1));
    fill_bytes(ha.p[0], sizeof(k1));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[16]{};
    CtorPtrAliasOuter ho(k2);
    safecpp::secure_zero(k2, sizeof(k2));
    fill_bytes(ho.h.p, sizeof(k2));
}

void bad_rule_d_member_bind_after_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    CtorPtrAliasHolder h(nullptr);
    h.bind(key);
    safecpp::secure_zero(key, sizeof(key));
    fill_bytes(h.p, sizeof(key));
}

void good_rule_d_ctor_const_src_mut_dst_no_fp(u8* out) {
    SAFECPP_SENSITIVE u8 key[16]{};
    CtorConstSrcMutDst c(key, out);
    fill_bytes(c.dst, 16);
    safecpp::secure_zero(key, sizeof(key));
}

// Codex round 37 (PRRT_kwDOWaTJHM7Jdywa): propagate constructor-initializer taint into bases.
struct BaseScalarInit {
    u8 value;
    BaseScalarInit(u8 x) : value(x) {}
};

struct DerivedScalarInit : BaseScalarInit {
    DerivedScalarInit(u8 secret SAFECPP_SENSITIVE) : BaseScalarInit(secret) {
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (value) use_public(1);
    }
    DerivedScalarInit(u8 secret SAFECPP_SENSITIVE, int) : DerivedScalarInit(secret, 0, 0) {
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (value) use_public(1);
    }
    DerivedScalarInit(u8 x, int, int) : BaseScalarInit(x) {}
};

struct MidScalarInit : BaseScalarInit {
    MidScalarInit(u8 x) : BaseScalarInit(x) {}
};

struct GrandChildScalarInit : MidScalarInit {
    GrandChildScalarInit(u8 secret SAFECPP_SENSITIVE) : MidScalarInit(secret) {
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (value) use_public(1);
    }
};

struct DerivedScalarPublic : BaseScalarInit {
    DerivedScalarPublic(u8 pub) : BaseScalarInit(pub) {
        if (value) use_public(1);
    }
};

struct BasePtrInit {
    const u8* p;
    BasePtrInit(const u8* t, u8 x) : p(t + x) {}
};

struct DerivedPtrInit : BasePtrInit {
    DerivedPtrInit(const u8* table, u8 secret SAFECPP_SENSITIVE) : BasePtrInit(table, secret) {
        // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
        (void)*p;
    }
};

struct BaseAggPtrInit {
    const u8* p;
};

struct DerivedAggPtrInit : BaseAggPtrInit {
    DerivedAggPtrInit(const u8* table, u8 secret SAFECPP_SENSITIVE)
        : BaseAggPtrInit{table + secret} {
        // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
        (void)*p;
    }
};

struct BasePtrAliasInit {
    u8* p;
    BasePtrAliasInit(u8* q) : p(q) {}
};

struct DerivedPtrAliasInit : BasePtrAliasInit {
    DerivedPtrAliasInit(u8* q) : BasePtrAliasInit(q) {}
};

void bad_rule_d_derived_ptr_alias() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    DerivedPtrAliasInit d(key);
    safecpp::secure_zero(key, sizeof(key));
    fill_bytes(d.p, sizeof(key));
}

// Codex round 38 (PRRT_kwDOWaTJHM7Jd7bk): preserve output-argument taint for CT predicates.
SAFECPP_CONSTANT_TIME bool ct_copy_out(u8 x, u8& out) {
    out = x;
    return true;
}

SAFECPP_CONSTANT_TIME bool ct_copy_ptr(u8 x, u8* out) {
    *out = x;
    return true;
}

SAFECPP_CONSTANT_TIME bool ct_copy_offset(const u8* t, u8 x, const u8*& out) {
    out = t + x;
    return true;
}

u8 bad_rule_c_ct_predicate_out_param(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    u8 out1 = 0;
    if (ct_copy_out(secret, out1)) use_public(1);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out1) use_public(1);

    u8 out2 = 0;
    (void)ct_copy_ptr(secret, &out2);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out2) use_public(1);

    const u8* p = table;
    (void)ct_copy_offset(table, secret, p);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

// Codex round 38 (PRRT_kwDOWaTJHM7Jd7bp): resolve reference-member writes to bound storage.
struct ScalarRefField {
    u8& value;
};

struct ScalarRefCtor {
    u8& value;
    ScalarRefCtor(u8& v) : value(v) {}
};

struct ArrRefField {
    u8 (&buf)[16];
};

struct PtrRefField {
    const u8*& p;
};

u8 bad_rule_c_ref_member_writes(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    u8 out1 = 0;
    ScalarRefField h1{out1};
    h1.value = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out1) use_public(1);

    u8 out2 = 0;
    ScalarRefCtor h2(out2);
    h2.value = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out2) use_public(1);

    u8 out3 = 0;
    ScalarRefField h3[1]{{out3}};
    h3[0].value = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out3) use_public(1);

    const u8* p = table;
    PtrRefField hp{p};
    hp.p = table + secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 v = *p;

    u8 late = 0;
    ScalarRefField hl{late};
    late = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (hl.value) use_public(1);

    return v;
}

void bad_rule_d_ref_member_writes() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[16]{};
    ScalarRefField h1{k1[0]};
    h1.value = 1;

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[16]{};
    ArrRefField h2{k2};
    h2.buf[0] = 1;

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    SAFECPP_SENSITIVE u8 k3[16]{};
    ArrRefField h3{k3};
    fill_bytes(h3.buf, sizeof(k3));
}

void good_rule_c_and_d_ref_member_clean(u8 pub) {
    u8 out = 0;
    ScalarRefField h{out};
    h.value = pub;
    if (out) use_public(1);

    SAFECPP_SENSITIVE u8 key[16]{};
    ScalarRefField hw{key[0]};
    hw.value = 1;
    safecpp::secure_zero(key, sizeof(key));
}

// Sol r38 follow-up: separate ref-lvalue vs pointee targets in ctor/method args & intermediate ref fields.
struct PtrRefCtor {
    const u8*& p;
    PtrRefCtor(const u8*& q) : p(q) {}
};

struct MutPtrRefCtor {
    u8*& p;
    MutPtrRefCtor(u8*& q) : p(q) {}
};

u8 bad_rule_c_ptr_ref_ctor(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = table;
    PtrRefCtor hp(p);
    hp.p = table + secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

void bad_rule_d_mut_ptr_ref_ctor() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[16]{};
    u8 other[16]{};
    u8* p1 = k1;
    MutPtrRefCtor hp1(p1);
    hp1.p = other;
    safecpp::secure_zero(p1, sizeof(k1));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[16]{};
    u8* p2 = nullptr;
    MutPtrRefCtor hp2(p2);
    hp2.p = k2;
    fill_bytes(p2, sizeof(k2));
}

struct InnerRefTarget {
    u8 x;
    const u8* p;
};

struct RecRef {
    InnerRefTarget& r;
};

struct RecRefCtor {
    InnerRefTarget& r;
    RecRefCtor(InnerRefTarget& q) : r(q) {}
};

u8 bad_rule_c_rec_ref_member(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    InnerRefTarget in1{0, table};
    RecRef h1{in1};
    h1.r.x = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (in1.x) use_public(1);

    InnerRefTarget in2{0, table};
    RecRefCtor h2(in2);
    h2.r.x = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (in2.x) use_public(1);

    InnerRefTarget in3{0, table};
    RecRef h3{in3};
    h3.r.p = table + secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    const u8 v = *in3.p;

    InnerRefTarget in4{0, table};
    RecRef h4{in4};
    in4.x = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (h4.r.x) use_public(1);

    return v;
}

void bad_rule_d_rec_ref_member() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k_in')}}
    SAFECPP_SENSITIVE InnerRefTarget k_in{};
    RecRef h{k_in};
    h.r.x = 1;
}

void good_rule_c_rec_ref_member_clean(const u8* table, u8 pub) {
    InnerRefTarget in{0, table};
    RecRef h{in};
    h.r.x = pub;
    if (in.x) use_public(1);
}

// Codex round 39 (PRRT_kwDOWaTJHM7JeMXc): include ref-field bindings in receiver/arg effects.
struct OuterRefWriter {
    RefWriter w;
};

struct RefWriterExt {
    u8& dst;
    void fill() { dst = 1; }
    void fill_const() const { dst = 1; }
    void write(u8 x) { dst = x; }
};

struct OuterRefWriterExt {
    RefWriterExt w;
};

struct ConstRefHolder {
    const u8& v;
    void poke();
};

struct OuterConstRefHolder {
    ConstRefHolder h;
};

void fill_via_outer_ref(OuterRefWriter& o);
void write_via_outer_ref(OuterRefWriterExt& o, u8 x);

void bad_rule_d_nested_ref_writer_fill() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[16]{};
    OuterRefWriter o1{{k1[0]}};
    o1.w.fill();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[16]{};
    OuterRefWriterExt o2{{k2[0]}};
    o2.w.fill_const();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    SAFECPP_SENSITIVE u8 k3[16]{};
    OuterRefWriter o3{{k3[0]}};
    fill_via_outer_ref(o3);
}

void bad_rule_c_nested_ref_writer_out_taint(u8 secret SAFECPP_SENSITIVE) {
    u8 out1 = 0;
    OuterRefWriterExt o1{{out1}};
    o1.w.write(secret);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out1) use_public(1);

    u8 out2 = 0;
    OuterRefWriterExt o2{{out2}};
    write_via_outer_ref(o2, secret);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out2) use_public(1);
}

void bad_rule_d_ref_to_ptr_holder_fill() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    PtrWriter pw{key};
    struct RefToPtrWriter {
        PtrWriter& r;
        void run() { r.fill(); }
    };
    RefToPtrWriter holder{pw};
    safecpp::secure_zero(key, sizeof(key));
    holder.run();
}

void good_rule_c_and_d_const_ref_member_no_fp(u8 secret SAFECPP_SENSITIVE) {
    SAFECPP_SENSITIVE u8 key[16]{};
    OuterConstRefHolder o{{key[0]}};
    safecpp::secure_zero(key, sizeof(key));
    o.h.poke();

    ConstRefHolder c{secret};
    c.poke();
}

// Codex round 40 (PRRT_kwDOWaTJHM7JeVro): resolve ref fields after arrow/deref receivers.
u8 bad_rule_c_arrow_ref_member_writes(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    u8 out1 = 0;
    ScalarRefField h1{out1};
    ScalarRefField* p1 = &h1;
    p1->value = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out1) use_public(1);

    u8 out2 = 0;
    ScalarRefField h2{out2};
    ScalarRefField* p2 = &h2;
    (*p2).value = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out2) use_public(1);

    InnerRefTarget in{0, table};
    RecRef h3{in};
    RecRef* p3 = &h3;
    p3->r.x = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (in.x) use_public(1);

    u8 late = 0;
    ScalarRefField h4{late};
    ScalarRefField* p4 = &h4;
    late = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (p4->value) use_public(1);

    const u8* ptr = table;
    PtrRefField hp{ptr};
    PtrRefField* pp = &hp;
    pp->p = table + secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *ptr;
}

void bad_rule_d_arrow_ref_member_write() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    ScalarRefField h{key[0]};
    ScalarRefField* p = &h;
    p->value = 1;
}

// Codex round 40 (PRRT_kwDOWaTJHM7JeVru): preserve possible aliases through ptr/ref-returning calls.
u8* identity_mut_ptr(u8* p) { return p; }
u8& identity_mut_ref(u8& r) { return r; }
u8* return_dst_ptr(const u8* src, u8* dst);

struct MutPtrGetter {
    u8* p;
    u8* get() { return p; }
};

void bad_rule_d_identity_ptr_alias() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[16]{};
    u8* p1 = identity_mut_ptr(k1);
    safecpp::secure_zero(k1, sizeof(k1));
    fill_bytes(p1, sizeof(k1));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[16]{};
    u8* p2 = identity_mut_ptr(k2);
    fill_bytes(k2, sizeof(k2));
    // Uncertain call-returned alias must not prove full erasure.
    safecpp::secure_zero(p2, sizeof(k2));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    SAFECPP_SENSITIVE u8 k3[16]{};
    MutPtrGetter h{k3};
    u8* p3 = h.get();
    safecpp::secure_zero(k3, sizeof(k3));
    fill_bytes(p3, sizeof(k3));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    SAFECPP_SENSITIVE u8 k4[16]{};
    safecpp::secure_zero(k4, sizeof(k4));
    identity_mut_ref(k4[0]) = 1;
}

void bad_rule_c_identity_ptr_and_ref_write(u8 secret SAFECPP_SENSITIVE) {
    u8 out1 = 0;
    u8* p = identity_mut_ptr(&out1);
    *p = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out1) use_public(1);

    u8 out2 = 0;
    identity_mut_ref(out2) = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out2) use_public(1);
}

void good_rule_d_return_dst_const_src_no_fp() {
    SAFECPP_SENSITIVE u8 const_key[16]{};
    u8 out[16]{};
    u8* p = return_dst_ptr(const_key, out);
    safecpp::secure_zero(const_key, sizeof(const_key));
    *p = 1;
}

// Codex round 41 (PRRT_kwDOWaTJHM7JeiS1): include receiver/arg pointee sensitivity in scalar calls.
struct LateReader {
    const u8* p;
    u8 get() const { return *p; }
};

struct LateRefReader {
    const u8& r;
    u8 get() const { return r; }
};

struct OuterLateReader {
    LateReader r;
    u8 get() const { return r.get(); }
};

u8 read_from_late_reader(const LateReader& r);

void bad_rule_c_late_pointee_getter(u8 secret SAFECPP_SENSITIVE) {
    u8 out1 = 0;
    LateReader r1{&out1};
    out1 = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (r1.get()) use_public(1);

    u8 out2 = 0;
    LateRefReader r2{out2};
    out2 = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (r2.get()) use_public(1);

    LateReader* rp = &r1;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (rp->get()) use_public(1);

    u8 out3 = 0;
    OuterLateReader o{{&out3}};
    out3 = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (o.get()) use_public(1);

    u8 out4 = 0;
    LateReader r4{&out4};
    out4 = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (read_from_late_reader(r4)) use_public(1);

    u8 out5 = 0;
    auto get5 = [&] { return out5; };
    out5 = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (get5()) use_public(1);
}

void good_rule_c_late_pointee_clean(u8 pub) {
    LateReader r{&pub};
    if (r.get()) use_public(1);
}

// Codex round 41 (PRRT_kwDOWaTJHM7JeiS2): preserve captured aliases returned by lambdas.
void bad_rule_d_lambda_return_aliases() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[16]{};
    auto get1 = [&] { return k1; };
    u8* p1 = get1();
    safecpp::secure_zero(k1, sizeof(k1));
    fill_bytes(p1, sizeof(k1));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[16]{};
    auto get2 = [&] { return k2; };
    fill_bytes(k2, sizeof(k2));
    // Uncertain lambda-returned alias must not prove full erasure.
    safecpp::secure_zero(get2(), sizeof(k2));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    SAFECPP_SENSITIVE u8 k3[16]{};
    auto get3 = [p = k3] { return p; };
    u8* p3 = get3();
    safecpp::secure_zero(k3, sizeof(k3));
    fill_bytes(p3, sizeof(k3));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    SAFECPP_SENSITIVE u8 k4[16]{};
    u8* p4 = [&] { return k4; }();
    safecpp::secure_zero(k4, sizeof(k4));
    fill_bytes(p4, sizeof(k4));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k5')}}
    SAFECPP_SENSITIVE u8 k5[16]{};
    auto get5 = [&]() -> u8& { return k5[0]; };
    safecpp::secure_zero(k5, sizeof(k5));
    get5() = 1;

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k6')}}
    SAFECPP_SENSITIVE u8 k6[16]{};
    MutPtrGetter h{k6};
    auto get6 = [&] { return h.p; };
    safecpp::secure_zero(k6, sizeof(k6));
    fill_bytes(get6(), sizeof(k6));
}

void bad_rule_c_lambda_ref_return_write(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    auto get_out = [&]() -> u8& { return out; };
    get_out() = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void good_rule_d_lambda_const_capture_return_dst() {
    SAFECPP_SENSITIVE u8 const_key[16]{};
    u8 out[16]{};
    const u8* ck = const_key;
    auto get_dst = [ck, &out]() -> u8* { return out; };
    safecpp::secure_zero(const_key, sizeof(const_key));
    *get_dst() = 1;
}

// Codex round 42 (PRRT_kwDOWaTJHM7JesCn): preserve pointees through pointer inc/dec & assign exprs.
void bad_rule_d_ptr_inc_dec_and_assign_writes() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[16]{};
    u8* p1 = k1;
    fill_bytes(p1++, sizeof(k1));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[16]{};
    u8* p2 = k2;
    fill_bytes(++p2, sizeof(k2));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    SAFECPP_SENSITIVE u8 k3[16]{};
    u8* p3 = k3;
    fill_bytes(p3 += 1, sizeof(k3));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    SAFECPP_SENSITIVE u8 k4[16]{};
    u8* p4 = nullptr;
    fill_bytes(p4 = k4, sizeof(k4));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k5')}}
    SAFECPP_SENSITIVE u8 k5[16]{};
    u8* p5 = k5;
    fill_bytes(k5, sizeof(k5));
    // Uncertain incremented pointer must not prove full erasure.
    safecpp::secure_zero(++p5, sizeof(k5) - 1);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k6')}}
    SAFECPP_SENSITIVE u8 k6[16]{};
    u8* p6 = k6;
    fill_bytes(k6, sizeof(k6));
    safecpp::secure_zero(p6++, sizeof(k6));
}

void bad_rule_c_ptr_inc_and_compound_write(u8 secret SAFECPP_SENSITIVE) {
    u8 out1 = 0;
    u8* p1 = &out1;
    *p1++ = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out1) use_public(1);

    u8 out2 = 0;
    u8* p2 = &out2;
    *(p2 += 1) = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out2) use_public(1);

    u8 out3 = 0;
    u8* p3 = &out3;
    out3 = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (*p3++) use_public(1);
}

void good_rule_d_ptr_inc_write_wiped() {
    SAFECPP_SENSITIVE u8 key[16]{};
    u8* p = key;
    fill_bytes(p++, sizeof(key));
    safecpp::secure_zero(key, sizeof(key));
}

// Codex round 43 (PRRT_kwDOWaTJHM7Je3OB): merge pointees assigned through mutable out-params.
void bind_holder_ref(MutPtrHolder& h, u8* q) { h.p = q; }
void bind_holder_ptr(MutPtrHolder* h, u8* q) { h->p = q; }
void bind_out_ptr_ptr(u8** p, u8* q) { *p = q; }
void bind_out_ptr_ref(u8*& p, u8* q) { p = q; }
void bind_dst_with_const_src(const u8* src, MutPtrHolder& h, u8* dst);

void bad_rule_d_out_param_alias_merge() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[16]{};
    MutPtrHolder h1{};
    bind_holder_ref(h1, k1);
    safecpp::secure_zero(k1, sizeof(k1));
    fill_bytes(h1.p, sizeof(k1));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[16]{};
    MutPtrHolder h2{};
    bind_holder_ptr(&h2, k2);
    safecpp::secure_zero(k2, sizeof(k2));
    fill_bytes(h2.p, sizeof(k2));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    SAFECPP_SENSITIVE u8 k3[16]{};
    u8* p3 = nullptr;
    bind_out_ptr_ptr(&p3, k3);
    safecpp::secure_zero(k3, sizeof(k3));
    fill_bytes(p3, sizeof(k3));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    SAFECPP_SENSITIVE u8 k4[16]{};
    u8* p4 = nullptr;
    bind_out_ptr_ref(p4, k4);
    safecpp::secure_zero(k4, sizeof(k4));
    fill_bytes(p4, sizeof(k4));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k5')}}
    SAFECPP_SENSITIVE u8 k5[16]{};
    MutPtrHolder h5{};
    bind_holder_ref(h5, k5);
    // Uncertain out-param alias must not prove full erasure.
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    safecpp::secure_zero(h5.p, sizeof(k5));
}

void bad_rule_c_out_param_alias_merge(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    MutPtrHolder h{};
    bind_holder_ref(h, &out);
    *h.p = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void good_rule_d_bind_dst_const_src_no_fp() {
    SAFECPP_SENSITIVE u8 const_key[16]{};
    u8 out_buf[16]{};
    MutPtrHolder h{};
    bind_dst_with_const_src(const_key, h, out_buf);
    safecpp::secure_zero(const_key, sizeof(const_key));
    fill_bytes(h.p, sizeof(out_buf));
}

// Codex round 43 (PRRT_kwDOWaTJHM7Je3OL): invalidate dtor wipe proofs for ptr-bearing value args.
struct DtorWriter {
    u8* p;
    void restore() { p[0] = 1; }
};

struct DtorReadView {
    const u8* p;
};

void restore_by_val(DtorWriter w) { w.p[0] = 1; }
void restore_by_cref(const DtorWriter& w) { w.p[0] = 1; }
void restore_by_cptr(const DtorWriter* w) { w->p[0] = 1; }
void inspect_readonly(DtorReadView v);

struct SAFECPP_SENSITIVE KeyRestoreByVal {
    u8 bytes[16]{};
    ~KeyRestoreByVal() {
        DtorWriter w{bytes};
        safecpp::secure_zero(bytes, sizeof(bytes));
        restore_by_val(w);
    }
};

struct SAFECPP_SENSITIVE KeyRestoreByConstRef {
    u8 bytes[16]{};
    ~KeyRestoreByConstRef() {
        DtorWriter w{bytes};
        safecpp::secure_zero(bytes, sizeof(bytes));
        restore_by_cref(w);
    }
};

struct SAFECPP_SENSITIVE KeyRestoreByConstPtr {
    u8 bytes[16]{};
    ~KeyRestoreByConstPtr() {
        DtorWriter w{bytes};
        safecpp::secure_zero(bytes, sizeof(bytes));
        restore_by_cptr(&w);
    }
};

struct SAFECPP_SENSITIVE KeyRestoreByMethod {
    u8 bytes[16]{};
    ~KeyRestoreByMethod() {
        DtorWriter w{bytes};
        safecpp::secure_zero(bytes, sizeof(bytes));
        w.restore();
    }
};

struct SAFECPP_SENSITIVE KeyReadOnlyAfterWipe {
    u8 bytes[16]{};
    ~KeyReadOnlyAfterWipe() {
        DtorReadView v{bytes};
        safecpp::secure_zero(bytes, sizeof(bytes));
        inspect_readonly(v);
    }
};

void bad_rule_d_dtor_ptr_bearing_value_args() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    KeyRestoreByVal k1{};
    fill_bytes(k1.bytes, sizeof(k1.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    KeyRestoreByConstRef k2{};
    fill_bytes(k2.bytes, sizeof(k2.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    KeyRestoreByConstPtr k3{};
    fill_bytes(k3.bytes, sizeof(k3.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    KeyRestoreByMethod k4{};
    fill_bytes(k4.bytes, sizeof(k4.bytes));
}

void good_rule_d_dtor_readonly_view_after_wipe() {
    KeyReadOnlyAfterWipe k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
}

// Sol r43 follow-up: recurse through const-qualified inner pointers in type_has_mutable_indirection().
struct PtrToConstMutPtrWrap {
    u8* const* pp;
};

struct PtrToConstConstPtrWrap {
    const u8* const* pp;
};

void restore_via_ptr_to_const_mut_ptr(u8* const* pp) { (*pp)[0] = 1; }
void restore_via_wrapped_const_mut_ptr(PtrToConstMutPtrWrap w) { (*w.pp)[0] = 1; }
void inspect_via_ptr_to_const_const_ptr(const u8* const* pp);
void inspect_via_wrapped_const_const_ptr(PtrToConstConstPtrWrap w);

struct SAFECPP_SENSITIVE KeyRestoreViaConstMutPtrPtr {
    u8 bytes[16]{};
    ~KeyRestoreViaConstMutPtrPtr() {
        u8* p = bytes;
        safecpp::secure_zero(bytes, sizeof(bytes));
        restore_via_ptr_to_const_mut_ptr(&p);
    }
};

struct SAFECPP_SENSITIVE KeyRestoreViaWrappedConstMutPtrPtr {
    u8 bytes[16]{};
    ~KeyRestoreViaWrappedConstMutPtrPtr() {
        u8* p = bytes;
        PtrToConstMutPtrWrap w{&p};
        safecpp::secure_zero(bytes, sizeof(bytes));
        restore_via_wrapped_const_mut_ptr(w);
    }
};

struct SAFECPP_SENSITIVE KeyReadOnlyViaConstConstPtrPtr {
    u8 bytes[16]{};
    ~KeyReadOnlyViaConstConstPtrPtr() {
        const u8* p = bytes;
        PtrToConstConstPtrWrap w{&p};
        safecpp::secure_zero(bytes, sizeof(bytes));
        inspect_via_ptr_to_const_const_ptr(&p);
        inspect_via_wrapped_const_const_ptr(w);
    }
};

void bad_rule_d_dtor_const_mut_ptr_ptr() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    KeyRestoreViaConstMutPtrPtr k1{};
    fill_bytes(k1.bytes, sizeof(k1.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    KeyRestoreViaWrappedConstMutPtrPtr k2{};
    fill_bytes(k2.bytes, sizeof(k2.bytes));
}

void good_rule_d_dtor_const_const_ptr_ptr() {
    KeyReadOnlyViaConstConstPtrPtr k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
}

// Round 44 Finding 1: preserve possible pointee aliases & offset taint across raw copies.
void bad_rule_d_memcpy_ptr_alias_after_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    u8* p = nullptr;
    u8* q = key;
    memcpy(&p, &q, sizeof(p));
    safecpp::secure_zero(key, sizeof(key));
    fill_bytes(p, sizeof(key));
}

void bad_rule_d_memmove_holder_alias_after_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    MutPtrHolder dst{};
    MutPtrHolder src{key};
    memmove(&dst, &src, sizeof(dst));
    safecpp::secure_zero(key, sizeof(key));
    fill_bytes(dst.p, sizeof(key));
}

void bad_rule_d_memcpy_ptr_alias_uncertain_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    u8* p = nullptr;
    u8* q = key;
    memcpy(&p, &q, sizeof(p));
    fill_bytes(p, sizeof(key));
    safecpp::secure_zero(p, sizeof(key));
}

u8 bad_rule_c_memcpy_ptr_offset_taint(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = table;
    const u8* q = table + secret;
    memcpy(&p, &q, sizeof(p));
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

void good_rule_d_memcpy_ptr_alias_then_direct_wipe() {
    SAFECPP_SENSITIVE u8 key[16]{};
    u8* p = nullptr;
    u8* q = key;
    memcpy(&p, &q, sizeof(p));
    fill_bytes(p, sizeof(key));
    safecpp::secure_zero(key, sizeof(key));
}

// Round 44 Finding 2: propagate receiver and record-argument writes from comparison operators.
struct CmpWriterMember {
    u8* p;
    SAFECPP_CONSTANT_TIME bool operator==(int) const {
        p[0] = 1;
        return true;
    }
    SAFECPP_CONSTANT_TIME bool operator==(u8 x) const {
        p[0] = x;
        return true;
    }
};

struct CmpWriterFree {
    u8* p;
};

SAFECPP_CONSTANT_TIME inline bool operator==(const CmpWriterFree& w, int) {
    w.p[0] = 1;
    return true;
}

struct CmpReadOnly {
    const u8* p;
    SAFECPP_CONSTANT_TIME bool operator==(int) const;
};

SAFECPP_CONSTANT_TIME bool operator==(const CmpReadOnly& r, u8);

void bad_rule_d_cmp_op_member_writer() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    CmpWriterMember w{key};
    (void)(w == 1);
}

void bad_rule_d_cmp_op_free_writer() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    CmpWriterFree w{key};
    (void)(w == 1);
}

void bad_rule_c_cmp_op_out_taint(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    CmpWriterMember w{&out};
    if (w == secret) use_public(1);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(2);
}

void good_rule_d_cmp_op_readonly() {
    SAFECPP_SENSITIVE u8 key[16]{};
    CmpReadOnly r{key};
    safecpp::secure_zero(key, sizeof(key));
    (void)(r == 1);
}

// Round 45: resolve writes/reads through data-member pointers (BO_PtrMemD / BO_PtrMemI).
struct MemberPtrBox {
    u8 value = 0;
    u8 pub = 0;
    void set_via_this_pm(u8 MemberPtrBox::* pm, u8 s SAFECPP_SENSITIVE) {
        this->*pm = s;
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (value) use_public(1);
    }
};

struct SAFECPP_SENSITIVE SensitiveMemberPtrBox {
    u8 value = 0;
    u8 pub = 0;
};

void write_u8_ref(u8& out, u8 val);

void bad_rule_c_ptr_to_member_assign_local(u8 secret SAFECPP_SENSITIVE) {
    MemberPtrBox box{};
    auto member = &MemberPtrBox::value;
    box.*member = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (box.value) use_public(1);
}

void bad_rule_c_ptr_to_member_reassigned_local(u8 secret SAFECPP_SENSITIVE) {
    MemberPtrBox box{};
    auto member = &MemberPtrBox::pub;
    member = &MemberPtrBox::value;
    box.*member = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (box.value) use_public(1);
}

void bad_rule_c_ptr_to_member_arrow(u8 MemberPtrBox::* pm, u8 secret SAFECPP_SENSITIVE) {
    MemberPtrBox box{};
    MemberPtrBox* ptr = &box;
    ptr->*pm = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (box.value) use_public(1);
}

void bad_rule_c_ptr_to_member_param_no_strong_clear(u8 MemberPtrBox::* pm,
                                                    u8 secret SAFECPP_SENSITIVE) {
    MemberPtrBox box{};
    box.value = secret;
    box.*pm = 0;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (box.value) use_public(1);
}

void bad_rule_c_ptr_to_member_read(u8 MemberPtrBox::* pm, u8 secret SAFECPP_SENSITIVE) {
    MemberPtrBox box{};
    box.value = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (box.*(&MemberPtrBox::value)) use_public(1);
    if (box.*(&MemberPtrBox::pub)) use_public(2);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (box.*pm) use_public(3);
}

void bad_rule_c_ptr_to_member_compound_and_ref(u8 MemberPtrBox::* pm,
                                               u8 secret SAFECPP_SENSITIVE) {
    MemberPtrBox b1{};
    b1.*pm ^= secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (b1.value) use_public(1);

    MemberPtrBox b2{};
    write_u8_ref(b2.*pm, secret);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (b2.value) use_public(2);
}

void bad_rule_d_ptr_to_member_write_sensitive_record(u8 SensitiveMemberPtrBox::* pm, u8 pub) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SensitiveMemberPtrBox key{};
    key.*pm = pub;
}

void bad_rule_d_ptr_to_ptr_member(u8* MutPtrHolder::* mp) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    MutPtrHolder h{};
    h.*mp = key;
    safecpp::secure_zero(key, sizeof(key));
    fill_bytes(h.p, sizeof(key));
}

struct ConstPtrMemberHolder {
    const u8* p;
};

u8 bad_rule_c_ptr_to_ptr_member_offset(const u8* table, const u8* ConstPtrMemberHolder::* mp,
                                       u8 secret SAFECPP_SENSITIVE) {
    ConstPtrMemberHolder h{table};
    h.*mp = table + secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *h.p;
}

void good_rule_c_ptr_to_member_known_field_isolated_and_cleared(u8 secret SAFECPP_SENSITIVE) {
    MemberPtrBox box{};
    box.*(&MemberPtrBox::value) = secret;
    if (box.pub) use_public(1);
    box.*(&MemberPtrBox::value) = 0;
    if (box.value) use_public(2);
    u8 MemberPtrBox::* const cv = &MemberPtrBox::value;
    box.*cv = secret;
    if (box.pub) use_public(3);
}

void good_rule_c_ptr_to_member_public_write(u8 MemberPtrBox::* pm, u8 pub) {
    MemberPtrBox box{};
    auto member = &MemberPtrBox::value;
    box.*member = pub;
    if (box.value) use_public(1);
    box.*pm = pub;
    if (box.value) use_public(2);
}

// Sol r45 follow-up: unresolved `this->*pm` / `(*this).*pm` sentinel handling.
struct ThisMemberPtrCases {
    u8 value = 0;
    u8* p = nullptr;
    const u8* cp = nullptr;

    void bad_write_via_this_pm(u8* ThisMemberPtrCases::* mp) {
        // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
        SAFECPP_SENSITIVE u8 key[16]{};
        this->*mp = key;
        safecpp::secure_zero(key, sizeof(key));
        fill_bytes(p, sizeof(key));
    }

    void bad_read_via_this_pm(u8* ThisMemberPtrCases::* mp) {
        // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
        SAFECPP_SENSITIVE u8 key[16]{};
        p = key;
        safecpp::secure_zero(key, sizeof(key));
        fill_bytes(this->*mp, sizeof(key));
    }

    void bad_read_via_deref_this_pm(u8* ThisMemberPtrCases::* mp) {
        // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
        SAFECPP_SENSITIVE u8 key[16]{};
        p = key;
        safecpp::secure_zero(key, sizeof(key));
        fill_bytes((*this).*mp, sizeof(key));
    }

    u8 bad_offset_via_this_pm(const u8* table, const u8* ThisMemberPtrCases::* mp,
                              u8 secret SAFECPP_SENSITIVE) {
        this->*mp = table + secret;
        // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
        return *cp;
    }

    u8 bad_offset_read_via_this_pm(const u8* table, const u8* ThisMemberPtrCases::* mp,
                                   u8 secret SAFECPP_SENSITIVE) {
        cp = table + secret;
        // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
        return *(this->*mp);
    }

    void bad_branch_on_this_pm(u8 ThisMemberPtrCases::* pm, u8 secret SAFECPP_SENSITIVE) {
        value = secret;
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (this->*pm) use_public(1);
    }

    void good_branch_on_clean_this_pm(u8 ThisMemberPtrCases::* pm, u8 pub) {
        value = pub;
        if (this->*pm) use_public(1);
    }
};

struct SAFECPP_SENSITIVE SensitiveThisMemberPtrCases {
    u8 value = 0;

    void bad_branch_on_sensitive_this_pm(u8 SensitiveThisMemberPtrCases::* pm) {
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (this->*pm) use_public(1);
    }
};

// Round 46 Finding 1: invalidate lambda wipe proofs for pointer-bearing value/cref/receiver args.
struct LambdaWipeWriter {
    u8* p;
    void restore() const noexcept { p[0] = 1; }
    SAFECPP_CONSTANT_TIME bool operator==(int) const noexcept {
        p[0] = 1;
        return true;
    }
};

struct LambdaWipeReadOnlyView {
    const u8* p;
};

void restore_lambda_writer_val(LambdaWipeWriter w) noexcept { w.p[0] = 1; }
void restore_lambda_writer_cref(const LambdaWipeWriter& w) noexcept { w.p[0] = 1; }
void restore_lambda_writer_mut_ref(LambdaWipeWriter& w) noexcept { w.p[0] = 1; }
void restore_lambda_writer_cptr(const LambdaWipeWriter* w) noexcept { w->p[0] = 1; }
void inspect_lambda_readonly_view(LambdaWipeReadOnlyView v) noexcept;
void inspect_lambda_len(unsigned long n) noexcept;

void bad_rule_d_lambda_wipe_writer_value() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    auto wipe = [&] {
        LambdaWipeWriter w{key};
        safecpp::secure_zero(key, sizeof(key));
        restore_lambda_writer_val(w);
    };
    wipe();
}

void bad_rule_d_lambda_wipe_writer_cref() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    auto wipe = [&] {
        LambdaWipeWriter w{key};
        safecpp::secure_zero(key, sizeof(key));
        restore_lambda_writer_cref(w);
    };
    wipe();
}

void bad_rule_d_lambda_wipe_writer_mut_ref() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    auto wipe = [&] {
        LambdaWipeWriter w{key};
        safecpp::secure_zero(key, sizeof(key));
        restore_lambda_writer_mut_ref(w);
    };
    wipe();
}

void bad_rule_d_lambda_wipe_writer_cptr() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    auto wipe = [&] {
        LambdaWipeWriter w{key};
        safecpp::secure_zero(key, sizeof(key));
        restore_lambda_writer_cptr(&w);
    };
    wipe();
}

void bad_rule_d_lambda_wipe_writer_const_method() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    auto wipe = [&] {
        LambdaWipeWriter w{key};
        safecpp::secure_zero(key, sizeof(key));
        w.restore();
    };
    wipe();
}

void bad_rule_d_lambda_wipe_writer_cmp_op() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    auto wipe = [&] {
        LambdaWipeWriter w{key};
        safecpp::secure_zero(key, sizeof(key));
        (void)(w == 1);
    };
    wipe();
}

void good_rule_d_lambda_wipe_readonly_view() {
    SAFECPP_SENSITIVE u8 key[16]{};
    auto wipe = [&] {
        safecpp::secure_zero(key, sizeof(key));
        LambdaWipeReadOnlyView v{key};
        inspect_lambda_readonly_view(v);
        inspect_lambda_len(sizeof(key));
    };
    wipe();
}

// Round 46 Finding 2: check `BO_PtrMemI` (`->*`) receiver for secret-dependent pointer offsets.
struct PtrMemDerefBox {
    u8 value;
    void touch() const;
};

u8 bad_rule_c_ptr_mem_i_read(const PtrMemDerefBox* table, u8 secret SAFECPP_SENSITIVE) {
    const PtrMemDerefBox* p = table + secret;
    constexpr auto field = &PtrMemDerefBox::value;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return p->*field;
}

void bad_rule_c_ptr_mem_i_write(PtrMemDerefBox* table, u8 secret SAFECPP_SENSITIVE) {
    PtrMemDerefBox* p = table + secret;
    constexpr auto field = &PtrMemDerefBox::value;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    p->*field = 0;
}

void bad_rule_c_ptr_mem_i_mfp_call(const PtrMemDerefBox* table, u8 secret SAFECPP_SENSITIVE) {
    const PtrMemDerefBox* p = table + secret;
    constexpr auto mfp = &PtrMemDerefBox::touch;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    (p->*mfp)();
}

u8 bad_rule_c_ptr_mem_d_deref_read(const PtrMemDerefBox* table, u8 secret SAFECPP_SENSITIVE) {
    const PtrMemDerefBox* p = table + secret;
    constexpr auto field = &PtrMemDerefBox::value;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return (*p).*field;
}

u8 good_rule_c_ptr_mem_i_public_and_sensitive_base(
    const PtrMemDerefBox* table, unsigned pub_idx,
    const PtrMemDerefBox* secret_box_ptr SAFECPP_SENSITIVE) {
    constexpr auto field = &PtrMemDerefBox::value;
    const PtrMemDerefBox* p = table + pub_idx;
    return static_cast<u8>(p->*field + secret_box_ptr->*field);
}

// Round 47 Finding 1: invalidate destructor wipe proofs for const operator/method pointee writes.
struct DtorConstOpReadOnlyView {
    const u8* p;
    SAFECPP_CONSTANT_TIME bool operator==(int) const noexcept;
};

struct SAFECPP_SENSITIVE KeyDtorConstCmpOpRestore {
    u8 bytes[16]{};
    ~KeyDtorConstCmpOpRestore() {
        LambdaWipeWriter w{bytes};
        safecpp::secure_zero(bytes, sizeof(bytes));
        (void)(w == 1);
    }
};

struct SAFECPP_SENSITIVE KeyDtorConstMethodRestore {
    u8 bytes[16]{};
    ~KeyDtorConstMethodRestore() {
        LambdaWipeWriter w{bytes};
        safecpp::secure_zero(bytes, sizeof(bytes));
        w.restore();
    }
};

struct SAFECPP_SENSITIVE KeyDtorConstCmpOpReadOnly {
    u8 bytes[16]{};
    ~KeyDtorConstCmpOpReadOnly() {
        DtorConstOpReadOnlyView v{bytes};
        safecpp::secure_zero(bytes, sizeof(bytes));
        (void)(v == 1);
    }
};

struct DtorExplicitCallOpWriter {
    u8* p;
    void operator()() const noexcept { p[0] = 1; }
};

struct SAFECPP_SENSITIVE KeyDtorExplicitCallOpRestore {
    u8 bytes[16]{};
    ~KeyDtorExplicitCallOpRestore() {
        DtorExplicitCallOpWriter w{bytes};
        safecpp::secure_zero(bytes, sizeof(bytes));
        w.operator()();
    }
};

void bad_rule_d_dtor_const_cmp_op_and_method() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    KeyDtorConstCmpOpRestore k1{};
    fill_bytes(k1.bytes, sizeof(k1.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    KeyDtorConstMethodRestore k2{};
    fill_bytes(k2.bytes, sizeof(k2.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    KeyDtorExplicitCallOpRestore k3{};
    fill_bytes(k3.bytes, sizeof(k3.bytes));
}

void good_rule_d_dtor_const_cmp_op_readonly() {
    KeyDtorConstCmpOpReadOnly k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
}

// Round 47 Finding 2: preserve possible pointer-field aliases & offsets from record-returning calls.
struct OuterMutPtrHolder {
    MutPtrHolder inner;
};

struct PtrFactory {
    u8* p;
    MutPtrHolder make() const { return {p}; }
};

struct ConstPtrFactoryHolder {
    const u8* p;
};

MutPtrHolder make_ptr_holder(u8* p) { return {p}; }
OuterMutPtrHolder make_outer_ptr_holder(u8* p) { return {{p}}; }
ConstPtrFactoryHolder make_const_ptr_holder(const u8* p) { return {p}; }

void bad_rule_d_record_factory_alias_after_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    MutPtrHolder h = make_ptr_holder(key);
    safecpp::secure_zero(key, sizeof(key));
    fill_bytes(h.p, sizeof(key));
}

void bad_rule_d_record_factory_uncertain_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    MutPtrHolder h = make_ptr_holder(key);
    fill_bytes(h.p, sizeof(key));
    safecpp::secure_zero(h.p, sizeof(key));
}

void bad_rule_d_record_factory_nested_and_member() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[16]{};
    OuterMutPtrHolder o = make_outer_ptr_holder(k1);
    safecpp::secure_zero(k1, sizeof(k1));
    fill_bytes(o.inner.p, sizeof(k1));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[16]{};
    PtrFactory fac{k2};
    MutPtrHolder h = fac.make();
    safecpp::secure_zero(k2, sizeof(k2));
    fill_bytes(h.p, sizeof(k2));
}

u8 bad_rule_c_record_factory_offset_taint(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    ConstPtrFactoryHolder h = make_const_ptr_holder(table + secret);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *h.p;
}

void good_rule_d_record_factory_pub_and_overwrite(u8* pub_buf) {
    SAFECPP_SENSITIVE u8 key[16]{};
    MutPtrHolder h = make_ptr_holder(key);
    h = make_ptr_holder(pub_buf);
    safecpp::secure_zero(key, sizeof(key));
    fill_bytes(h.p, 16);
}

// Round 48: verify member wipe coverage before clearing Rule D obligations.
struct SAFECPP_SENSITIVE PartialMemberWipeKey {
    u8 bytes[32]{};
    SAFECPP_SECURE_ZERO void clear_len(size_t n) noexcept { safecpp::secure_zero(bytes, n); }
    SAFECPP_SECURE_ZERO void clear_decl_only_len(size_t n) noexcept;
    SAFECPP_SECURE_ZERO void clear_partial() noexcept { safecpp::secure_zero(bytes, 1); }
    SAFECPP_SECURE_ZERO void clear_cond(bool doit) noexcept {
        if (doit) safecpp::secure_zero(bytes, sizeof(bytes));
    }
    SAFECPP_SECURE_ZERO void clear_partial_loop() noexcept {
        volatile u8* p = bytes;
        for (size_t i = 0; i < 1; ++i) p[i] = 0;
    }
    SAFECPP_SECURE_ZERO void clear_full() noexcept { safecpp::secure_zero(bytes, sizeof(bytes)); }
    SAFECPP_SECURE_ZERO void clear_extern_full() noexcept;
};

struct SAFECPP_SENSITIVE DtorCallsPartialMemberWipeKey {
    PartialMemberWipeKey inner{};
    ~DtorCallsPartialMemberWipeKey() { inner.clear_len(1); }
};

void bad_rule_d_partial_member_wipe_calls() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    PartialMemberWipeKey k1{};
    fill_bytes(k1.bytes, sizeof(k1.bytes));
    k1.clear_len(1);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    PartialMemberWipeKey k2{};
    fill_bytes(k2.bytes, sizeof(k2.bytes));
    k2.clear_decl_only_len(1);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    PartialMemberWipeKey k3{};
    fill_bytes(k3.bytes, sizeof(k3.bytes));
    k3.clear_partial();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    PartialMemberWipeKey k4{};
    fill_bytes(k4.bytes, sizeof(k4.bytes));
    k4.clear_cond(true);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k5')}}
    PartialMemberWipeKey k5{};
    fill_bytes(k5.bytes, sizeof(k5.bytes));
    k5.clear_partial_loop();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k6')}}
    PartialMemberWipeKey k6{};
    fill_bytes(k6.bytes, sizeof(k6.bytes));
    auto wipe_partial = [&] { k6.clear_len(1); };
    wipe_partial();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k7')}}
    DtorCallsPartialMemberWipeKey k7{};
    fill_bytes(k7.inner.bytes, sizeof(k7.inner.bytes));
}

void good_rule_d_full_member_wipe_calls() {
    PartialMemberWipeKey k1{};
    fill_bytes(k1.bytes, sizeof(k1.bytes));
    k1.clear_full();

    PartialMemberWipeKey k2{};
    fill_bytes(k2.bytes, sizeof(k2.bytes));
    k2.clear_extern_full();
}

struct SAFECPP_SENSITIVE AsmRestoreAfterWipeKey {
    u8 bytes[8]{};
    SAFECPP_SECURE_ZERO void wipe_then_restore() noexcept {
        const u8 saved = bytes[0];
        safecpp::secure_zero_object(*this);
        asm volatile("movb %1, %0" : "=m"(bytes[0]) : "r"(saved));
    }
    SAFECPP_SECURE_ZERO void wipe() noexcept { safecpp::secure_zero_object(*this); }
};

void bad_rule_d_asm_output_invalidates_member_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k')}}
    AsmRestoreAfterWipeKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
    k.wipe_then_restore();
}

void good_rule_d_asm_free_member_wipe() {
    AsmRestoreAfterWipeKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
    k.wipe();
}

// Sol r48 follow-up: ref-retargeted volatile loop ptr, static decl-only clear(), virtual clear().
struct SAFECPP_SENSITIVE RefRetargetedLoopWipeKey {
    u8 bytes[32]{};
    SAFECPP_SECURE_ZERO void clear() noexcept {
        u8 other[32]{};
        volatile u8* p = bytes;
        volatile u8*& rp = p;
        rp = other;
        for (size_t i = 0; i < sizeof(bytes); ++i) p[i] = 0;
    }
};

struct SAFECPP_SENSITIVE StaticDeclOnlyWipeKey {
    u8 bytes[32]{};
    SAFECPP_SECURE_ZERO static void clear() noexcept;
};

struct SAFECPP_SENSITIVE VirtualWipeBase {
    u8 bytes[32]{};
    SAFECPP_SECURE_ZERO virtual void clear() noexcept {
        safecpp::secure_zero(bytes, sizeof(bytes));
    }
    virtual ~VirtualWipeBase() = default;
};

struct SAFECPP_SENSITIVE VirtualWipeNoopDerived : VirtualWipeBase {
    void clear() noexcept override {}
};

void bad_rule_d_sol_r48_member_wipes() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    RefRetargetedLoopWipeKey k1{};
    fill_bytes(k1.bytes, sizeof(k1.bytes));
    k1.clear();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    StaticDeclOnlyWipeKey k2{};
    fill_bytes(k2.bytes, sizeof(k2.bytes));
    k2.clear();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    VirtualWipeNoopDerived k3{};
    VirtualWipeBase& base_ref = k3;
    fill_bytes(k3.bytes, sizeof(k3.bytes));
    base_ref.clear();
}

void bad_rule_d_virtual_wipe_via_base_ref(VirtualWipeBase& base_ref) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k')}}
    SAFECPP_SENSITIVE VirtualWipeBase k{};
    (void)base_ref;
    fill_bytes(k.bytes, sizeof(k.bytes));
    VirtualWipeBase& r = k;
    r.clear();
}

void good_rule_d_devirtualized_virtual_wipe() {
    VirtualWipeBase k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
    k.clear();
}

// Round 49: preserve derived-object obligations when wiping only a base subobject.
struct SAFECPP_SENSITIVE WipeBase {
    u8 base_bytes[8]{};
    SAFECPP_SECURE_ZERO void wipe() noexcept { safecpp::secure_zero_object(*this); }
};

struct SAFECPP_SENSITIVE InheritedBaseWipeKey : WipeBase {
    u8 secret[32]{};
};

struct SAFECPP_SENSITIVE DtorInheritedBaseWipeKey : WipeBase {
    u8 secret[32]{};
    ~DtorInheritedBaseWipeKey() { this->wipe(); }
};

struct SAFECPP_SENSITIVE DerivedFullWipeKey : WipeBase {
    u8 secret[32]{};
    SAFECPP_SECURE_ZERO void wipe() noexcept { safecpp::secure_zero_object(*this); }
};

void bad_rule_d_inherited_base_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    InheritedBaseWipeKey k1{};
    k1.secret[0] = 42;
    k1.wipe();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    InheritedBaseWipeKey k2{};
    k2.secret[0] = 42;
    k2.WipeBase::wipe();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    InheritedBaseWipeKey k3{};
    k3.secret[0] = 42;
    WipeBase& ref = k3;
    ref.wipe();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    InheritedBaseWipeKey k4{};
    k4.secret[0] = 42;
    WipeBase* ptr = &k4;
    ptr->wipe();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k5')}}
    InheritedBaseWipeKey k5{};
    k5.secret[0] = 42;
    auto do_wipe = [&] { k5.wipe(); };
    do_wipe();

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k6')}}
    DtorInheritedBaseWipeKey k6{};
    k6.secret[0] = 42;
}

void good_rule_d_exact_base_and_derived_wipe() {
    WipeBase b{};
    b.base_bytes[0] = 1;
    b.wipe();

    DerivedFullWipeKey d{};
    d.secret[0] = 42;
    d.wipe();
}

// Round 50: preserve taint and alias state when capturing structured bindings.
#if __cplusplus >= 202002L
struct BindingSingle {
    u8 value;
};

struct BindingPair {
    u8 secret_val;
    u8 pub_val;
};

struct BindingPtrHolder {
    u8* p;
};

struct BindingConstPtrHolder {
    const u8* p;
};

void bad_rule_c_structured_binding_capture_copy(u8 secret SAFECPP_SENSITIVE) {
    auto [value] = BindingSingle{secret};
    auto check = [value] {
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (value) use_public(1);
    };
    check();
}

void bad_rule_c_structured_binding_capture_ref_refresh(u8 secret SAFECPP_SENSITIVE) {
    auto [value] = BindingSingle{0};
    auto check = [&value] {
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (value) use_public(1);
    };
    value = secret;
    check();
}

void bad_rule_c_structured_binding_capture_ref_writeback(u8 secret SAFECPP_SENSITIVE) {
    auto [s, p] = BindingPair{0, 0};
    auto mutate = [p, &s, secret]() mutable {
        p = secret;
        s = secret;
    };
    mutate();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (s) use_public(1);
}

void good_rule_c_structured_binding_capture_copy_no_writeback(u8 secret SAFECPP_SENSITIVE) {
    auto [s, p] = BindingPair{0, 0};
    (void)s;
    auto mutate = [p, secret]() mutable { p = secret; };
    mutate();
    if (p) use_public(2);
}

void bad_rule_c_structured_binding_ref_decomp(u8 secret SAFECPP_SENSITIVE) {
    BindingPair pair{0, 0};
    pair.secret_val = secret;
    auto& [s, p] = pair;
    auto check_s = [s] {
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (s) use_public(1);
    };
    auto check_p = [p] {
        if (p) use_public(2);
    };
    check_s();
    check_p();
}

void bad_rule_d_structured_binding_ptr_capture() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[16]{};
    auto [ptr_b] = BindingPtrHolder{key};
    safecpp::secure_zero(key, sizeof(key));
    auto use = [ptr_b] { fill_bytes(ptr_b, sizeof(key)); };
    use();
}

u8 bad_rule_c_structured_binding_offset_capture(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    auto [ptr_b] = BindingConstPtrHolder{table + secret};
    auto read = [ptr_b] {
        // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
        return *ptr_b;
    };
    return read();
}

void good_rule_c_structured_binding_sibling_isolated(u8 secret SAFECPP_SENSITIVE) {
    auto [s, p] = BindingPair{0, 0};
    s = secret;
    auto check_p = [p] {
        if (p) use_public(1);
    };
    check_p();
}

void good_rule_c_structured_binding_ref_decomp_copy_no_writeback(u8 secret SAFECPP_SENSITIVE) {
    BindingPair pair{0, 0};
    auto& [s, p] = pair;
    (void)p;
    auto mutate = [s, secret]() mutable { s = secret; };
    mutate();
    if (pair.secret_val) use_public(1);
}

void bad_rule_c_structured_binding_ref_decomp_writeback(u8 secret SAFECPP_SENSITIVE) {
    BindingPair pair{0, 0};
    auto& [s, p] = pair;
    (void)p;
    auto mutate = [&s, secret] { s = secret; };
    mutate();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (pair.secret_val) use_public(1);
}

void bad_rule_c_structured_binding_copy_plus_ref_underlying(u8 secret SAFECPP_SENSITIVE) {
    BindingPair pair{0, 0};
    auto& [s, p] = pair;
    (void)p;
    auto mutate = [s, &pair, secret]() mutable { pair.secret_val = secret; };
    mutate();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (pair.secret_val) use_public(1);
}
#endif

// Round 51: verify full coverage for SAFECPP_SECURE_ZERO destructors with visible bodies.
struct SAFECPP_SENSITIVE AnnotatedPartialDtorKey {
    u8 bytes[32]{};
    SAFECPP_SECURE_ZERO ~AnnotatedPartialDtorKey() { safecpp::secure_zero(bytes, 1); }
};

struct SAFECPP_SENSITIVE AnnotatedEmptyDtorKey {
    u8 bytes[32]{};
    SAFECPP_SECURE_ZERO ~AnnotatedEmptyDtorKey() {}
};

struct SAFECPP_SENSITIVE AnnotatedCondDtorKey {
    u8 bytes[32]{};
    bool should_wipe = false;
    SAFECPP_SECURE_ZERO ~AnnotatedCondDtorKey() {
        // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
        if (should_wipe) safecpp::secure_zero(bytes, sizeof(bytes));
    }
};

struct SAFECPP_SENSITIVE AnnotatedDefaultedDtorKey {
    u8 bytes[32]{};
    SAFECPP_SECURE_ZERO ~AnnotatedDefaultedDtorKey() = default;
};

struct SAFECPP_SENSITIVE AnnotatedFullDtorKey {
    u8 bytes[32]{};
    SAFECPP_SECURE_ZERO ~AnnotatedFullDtorKey() { safecpp::secure_zero(bytes, sizeof(bytes)); }
};

struct SAFECPP_SENSITIVE AnnotatedDeclOnlyDtorKey {
    u8 bytes[32]{};
    SAFECPP_SECURE_ZERO ~AnnotatedDeclOnlyDtorKey();
};

void bad_rule_d_annotated_incomplete_dtor() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    AnnotatedPartialDtorKey k1{};
    fill_bytes(k1.bytes, sizeof(k1.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    AnnotatedEmptyDtorKey k2{};
    fill_bytes(k2.bytes, sizeof(k2.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    AnnotatedCondDtorKey k3{};
    fill_bytes(k3.bytes, sizeof(k3.bytes));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    AnnotatedDefaultedDtorKey k4{};
    fill_bytes(k4.bytes, sizeof(k4.bytes));
}

void good_rule_d_annotated_full_and_decl_only_dtor() {
    AnnotatedFullDtorKey k1{};
    fill_bytes(k1.bytes, sizeof(k1.bytes));

    AnnotatedDeclOnlyDtorKey k2{};
    fill_bytes(k2.bytes, sizeof(k2.bytes));
}

// Round 52: verify coverage of annotated SAFECPP_SECURE_ZERO free functions.
SAFECPP_SECURE_ZERO void free_wipe_partial_1arg(u8 (&b)[32]) noexcept {
    safecpp::secure_zero(b, 1);
}
SAFECPP_SECURE_ZERO void free_wipe_empty_1arg(u8 (&b)[32]) noexcept { (void)b; }
SAFECPP_SECURE_ZERO void free_wipe_cond_1arg(u8 (&b)[32]) noexcept {
    if (b[0]) safecpp::secure_zero(b, sizeof(b));
}
SAFECPP_SECURE_ZERO void free_wipe_wrong_target_1arg(u8 (&b)[32]) noexcept {
    (void)b;
    u8 tmp[32]{};
    safecpp::secure_zero(tmp, sizeof(tmp));
}
SAFECPP_SECURE_ZERO void free_wipe_partial_2arg(u8* p, size_t n) noexcept {
    (void)n;
    safecpp::secure_zero(p, 1);
}
SAFECPP_SECURE_ZERO void free_wipe_empty_2arg(u8* p, size_t n) noexcept {
    (void)p;
    (void)n;
}
SAFECPP_SECURE_ZERO void free_wipe_cond_2arg(u8* p, size_t n) noexcept {
    if (n > 64) safecpp::secure_zero(p, n);
}
SAFECPP_SECURE_ZERO void free_wipe_reassigned_len_2arg(u8* p, size_t n) noexcept {
    n = 1;
    safecpp::secure_zero(p, n);
}
SAFECPP_SECURE_ZERO void free_wipe_base_ref(WipeBase& b) noexcept {
    safecpp::secure_zero_object(b);
}
SAFECPP_SECURE_ZERO void free_wipe_decl_only_ptr_1arg(u8* p) noexcept;
SAFECPP_SECURE_ZERO void free_wipe_full_1arg_sz(u8 (&b)[32]) noexcept {
    safecpp::secure_zero(b, sizeof(b));
}
SAFECPP_SECURE_ZERO void free_wipe_full_1arg_obj(RaiiKey& k) noexcept {
    safecpp::secure_zero_object(k);
}
SAFECPP_SECURE_ZERO void free_wipe_full_1arg_vloop(u8 (&b)[32]) noexcept {
    volatile u8* vp = b;
    for (size_t i = 0; i < sizeof(b); ++i) vp[i] = 0;
}
SAFECPP_SECURE_ZERO void free_wipe_full_2arg_fwd(u8* p, size_t n) noexcept {
    safecpp::secure_zero(p, n);
}
SAFECPP_SECURE_ZERO void free_wipe_full_2arg_vloop(u8* p, size_t n) noexcept {
    volatile u8* vp = p;
    for (size_t i = 0; i < n; ++i) vp[i] = 0;
}
SAFECPP_SECURE_ZERO void free_wipe_decl_only_arr_1arg(u8 (&b)[32]) noexcept;
SAFECPP_SECURE_ZERO void free_wipe_decl_only_2arg(void* p, size_t n) noexcept;

void bad_rule_d_annotated_free_fn_incomplete() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[32]{1, 2};
    free_wipe_partial_1arg(k1);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[32]{1, 2};
    free_wipe_empty_1arg(k2);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    SAFECPP_SENSITIVE u8 k3[32]{1, 2};
    free_wipe_cond_1arg(k3);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    SAFECPP_SENSITIVE u8 k4[32]{1, 2};
    free_wipe_wrong_target_1arg(k4);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k5')}}
    SAFECPP_SENSITIVE u8 k5[32]{1, 2};
    free_wipe_partial_2arg(k5, sizeof(k5));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k6')}}
    SAFECPP_SENSITIVE u8 k6[32]{1, 2};
    free_wipe_empty_2arg(k6, sizeof(k6));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k7')}}
    SAFECPP_SENSITIVE u8 k7[32]{1, 2};
    free_wipe_cond_2arg(k7, sizeof(k7));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k8')}}
    SAFECPP_SENSITIVE u8 k8[32]{1, 2};
    free_wipe_reassigned_len_2arg(k8, sizeof(k8));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k9')}}
    InheritedBaseWipeKey k9{};
    k9.secret[0] = 42;
    free_wipe_base_ref(k9);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k10')}}
    SAFECPP_SENSITIVE u8 k10[32]{1, 2};
    free_wipe_decl_only_ptr_1arg(k10);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k11')}}
    SAFECPP_SENSITIVE u8 k11[32]{1, 2};
    free_wipe_full_2arg_fwd(k11, 1);
}

void good_rule_d_annotated_free_fn_full() {
    SAFECPP_SENSITIVE u8 k1[32]{1, 2};
    free_wipe_full_1arg_sz(k1);

    RaiiKey k2{};
    fill_bytes(k2.bytes, sizeof(k2.bytes));
    free_wipe_full_1arg_obj(k2);

    SAFECPP_SENSITIVE u8 k3[32]{1, 2};
    free_wipe_full_1arg_vloop(k3);

    SAFECPP_SENSITIVE u8 k4[32]{1, 2};
    free_wipe_full_2arg_fwd(k4, sizeof(k4));

    SAFECPP_SENSITIVE u8 k5[32]{1, 2};
    free_wipe_full_2arg_vloop(k5, sizeof(k5));

    SAFECPP_SENSITIVE u8 k6[32]{1, 2};
    free_wipe_decl_only_arr_1arg(k6);

    SAFECPP_SENSITIVE u8 k7[32]{1, 2};
    free_wipe_decl_only_2arg(k7, sizeof(k7));
}

// Sol r52 follow-up: len_param escapes/mutations, pointer target_param mutation, MI base casts.
void shrink_len_ref(size_t& n) noexcept { n = 1; }

SAFECPP_SECURE_ZERO void free_wipe_mut_ref_len(u8* p, size_t n) noexcept {
    shrink_len_ref(n);
    safecpp::secure_zero(p, n);
}

SAFECPP_SECURE_ZERO void free_wipe_ptr_assign_len(u8* p, size_t n) noexcept {
    size_t* pn = nullptr;
    pn = &n;
    *pn = 1;
    safecpp::secure_zero(p, n);
}

SAFECPP_SECURE_ZERO void free_wipe_lambda_len(u8* p, size_t n) noexcept {
    auto f = [&]() { n = 1; };
    f();
    safecpp::secure_zero(p, n);
}

SAFECPP_SECURE_ZERO void free_wipe_reassign_param(u8* p, size_t n) noexcept {
    u8 other[32]{};
    p = other;
    safecpp::secure_zero(p, n);
}

SAFECPP_SECURE_ZERO void free_wipe_inc_param(u8* p, size_t n) noexcept {
    ++p;
    safecpp::secure_zero(p, n);
}

struct MiFirst {
    u8 pad[8]{};
};

struct MiBase {
    u8 base[8]{};
};

struct SAFECPP_SENSITIVE MiDerived : MiFirst, MiBase {
    u8 tail[16]{};
};

SAFECPP_SECURE_ZERO void free_wipe_mi_base_cast(MiDerived& d) noexcept {
    safecpp::secure_zero(&static_cast<MiBase&>(d), sizeof(MiDerived));
}

void bad_rule_d_sol_r52_free_wipe_soundness() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[32]{1, 2};
    free_wipe_mut_ref_len(k1, sizeof(k1));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[32]{1, 2};
    free_wipe_ptr_assign_len(k2, sizeof(k2));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k3')}}
    SAFECPP_SENSITIVE u8 k3[32]{1, 2};
    free_wipe_lambda_len(k3, sizeof(k3));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k4')}}
    SAFECPP_SENSITIVE u8 k4[32]{1, 2};
    free_wipe_reassign_param(k4, sizeof(k4));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k5')}}
    SAFECPP_SENSITIVE u8 k5[32]{1, 2};
    free_wipe_inc_param(k5, sizeof(k5));

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k6')}}
    MiDerived k6{};
    k6.tail[0] = 42;
    free_wipe_mi_base_cast(k6);
}

// Round 53: propagate sensitivity across overlapping union members without tainting siblings.
struct UnionA {
    u8 value;
};

struct UnionB {
    u8 value;
};

union OverlapU {
    UnionA a;
    UnionB b;
};

struct NestedUnionStruct {
    OverlapU u;
    u8 pub_tag;
};

struct AnonUnionStruct {
    union {
        UnionA a;
        UnionB b;
    };
    u8 pub_tag;
};

struct UnionBig {
    u8 x;
    u8 y;
};

union PartialClearU {
    UnionBig a;
    u8 b;
};

union PtrOverlapU {
    const u8* p;
    const u8* q;
};

union MixedPtrOverlapU {
    u8 dummy;
    const u8* q;
};

struct NestedPtrOverlapStruct {
    PtrOverlapU u;
    const u8* pub_ptr;
};

void bad_rule_c_union_overlap(u8 secret SAFECPP_SENSITIVE) {
    OverlapU u{};
    u.a.value = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (u.b.value) use_public(1);

    OverlapU u_init{.a = {secret}};
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (u_init.b.value) use_public(2);

    OverlapU u_ptr{};
    u8* p = &u_ptr.a.value;
    *p = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (u_ptr.b.value) use_public(3);

    PartialClearU u_partial{};
    u_partial.a.y = secret;
    u_partial.b = 0;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (u_partial.a.y) use_public(4);
}

void bad_and_good_rule_c_nested_and_anon_union(u8 secret SAFECPP_SENSITIVE) {
    NestedUnionStruct s{};
    s.u.a.value = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (s.u.b.value) use_public(1);
    if (s.pub_tag) use_public(2);

    AnonUnionStruct a{};
    a.a.value = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (a.b.value) use_public(3);
    if (a.pub_tag) use_public(4);
}

u8 bad_rule_c_union_ptr_offset_overlap(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    PtrOverlapU u{};
    u.p = table + secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    u8 r = *u.q;

    PtrOverlapU u_init{.p = table + secret};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    r += *u_init.q;

    MixedPtrOverlapU u_mixed{.q = table + secret};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    r += *u_mixed.q;

    NestedPtrOverlapStruct s{{.p = table + secret}, table};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    r += *s.u.q;
    r += *s.pub_ptr;
    return r;
}

void good_rule_c_union_full_overwrite(u8 secret SAFECPP_SENSITIVE) {
    OverlapU u{};
    u.a.value = secret;
    u = OverlapU{};
    if (u.b.value) use_public(1);

    NestedUnionStruct s{};
    s.u.a.value = secret;
    s.u = OverlapU{};
    if (s.u.b.value) use_public(2);
}

struct PtrBoxA {
    const u8* p;
};

struct PtrBoxB {
    const u8* p;
};

union WrapU {
    PtrBoxA a;
    PtrBoxB b;
};

struct NestedWrapU {
    WrapU u;
    const u8* pub_ptr;
};

u8 bad_rule_c_union_copy_ptr_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    PtrOverlapU u{};
    u.p = table + secret;

    PtrOverlapU u2{};
    u2 = u;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    u8 r = *u2.q;

    PtrOverlapU u3 = u;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    r += *u3.q;

    NestedPtrOverlapStruct s{};
    s.u = u;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    r += *s.u.q;
    r += *s.pub_ptr;

    PtrBoxA inner_with_tainted_ptr{table + secret};
    NestedWrapU nw{};
    nw.u.a = inner_with_tainted_ptr;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    r += *nw.u.b.p;
    r += *nw.pub_ptr;

    WrapU wu{};
    wu.a.p = table + secret;
    PtrBoxA copied_out = wu.a;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    r += *copied_out.p;
    return r;
}

u8 bad_rule_c_union_binding_lambda_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    WrapU u{};
    u.a.p = table + secret;
    auto& [p] = u.a;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    auto fn = [&]() -> u8 { return *p; };
    return fn();
}

// Round 54: fail closed when fixed-point worklist exhausts its iteration budget.
// expected-warning@+1 {{[crypto] incomplete crypto safety analysis: worklist iteration limit exceeded}}
u8 bad_incomplete_worklist_budget(u8 secret SAFECPP_SENSITIVE, volatile bool& loop) {
    u8 v0 = secret, v1 = 0, v2 = 0, v3 = 0, v4 = 0, v5 = 0, v6 = 0, v7 = 0, v8 = 0, v9 = 0;
    u8 v10 = 0, v11 = 0, v12 = 0, v13 = 0, v14 = 0, v15 = 0, v16 = 0, v17 = 0, v18 = 0, v19 = 0;
    u8 v20 = 0, v21 = 0, v22 = 0, v23 = 0, v24 = 0, v25 = 0, v26 = 0, v27 = 0, v28 = 0, v29 = 0;
    u8 v30 = 0, v31 = 0, v32 = 0, v33 = 0, v34 = 0, v35 = 0, v36 = 0, v37 = 0, v38 = 0, v39 = 0;
    u8 v40 = 0, v41 = 0, v42 = 0, v43 = 0, v44 = 0, v45 = 0, v46 = 0, v47 = 0, v48 = 0, v49 = 0;
    u8 v50 = 0, v51 = 0, v52 = 0, v53 = 0, v54 = 0, v55 = 0, v56 = 0, v57 = 0, v58 = 0, v59 = 0;
    u8 v60 = 0;
    while (loop) {
        v60 = v59; v59 = v58; v58 = v57; v57 = v56; v56 = v55;
        v55 = v54; v54 = v53; v53 = v52; v52 = v51; v51 = v50;
        v50 = v49; v49 = v48; v48 = v47; v47 = v46; v46 = v45;
        v45 = v44; v44 = v43; v43 = v42; v42 = v41; v41 = v40;
        v40 = v39; v39 = v38; v38 = v37; v37 = v36; v36 = v35;
        v35 = v34; v34 = v33; v33 = v32; v32 = v31; v31 = v30;
        v30 = v29; v29 = v28; v28 = v27; v27 = v26; v26 = v25;
        v25 = v24; v24 = v23; v23 = v22; v22 = v21; v21 = v20;
        v20 = v19; v19 = v18; v18 = v17; v17 = v16; v16 = v15;
        v15 = v14; v14 = v13; v13 = v12; v12 = v11; v11 = v10;
        v10 = v9; v9 = v8; v8 = v7; v7 = v6; v6 = v5;
        v5 = v4; v4 = v3; v3 = v2; v2 = v1; v1 = v0;
    }
    if (v60) use_public(1);
    return v60;
}

u8 bad_rule_c_short_loop_carried_taint(u8 secret SAFECPP_SENSITIVE, volatile bool& loop) {
    u8 v0 = secret, v1 = 0, v2 = 0, v3 = 0, v4 = 0;
    while (loop) {
        v4 = v3;
        v3 = v2;
        v2 = v1;
        v1 = v0;
    }
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (v4) use_public(1);
    return v4;
}

// Round 55: retain address/offset taint across integer-to-pointer, bit_cast, round-trip, and
// raw-copy conversions while keeping public integer-to-pointer casts clean.
u8 bad_rule_c_int_to_ptr_casts(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    u8 r = *reinterpret_cast<const u8*>(reinterpret_cast<uintptr_t>(table) + secret);

    uintptr_t addr = reinterpret_cast<uintptr_t>(table) + secret;
    const u8* p = reinterpret_cast<const u8*>(addr);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    r += *p;

    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    r += *(const u8*)((uintptr_t)table + secret);

    const u8* sp = table + secret;
    uintptr_t a = reinterpret_cast<uintptr_t>(sp);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    r += *reinterpret_cast<const u8*>(a);

    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    r += *__builtin_bit_cast(const u8*, reinterpret_cast<uintptr_t>(table) + secret);

    uintptr_t rt = __builtin_bit_cast(uintptr_t, sp);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    r += *__builtin_bit_cast(const u8*, rt);

    const u8* copied = nullptr;
    __builtin_memcpy(&copied, &addr, sizeof(copied));
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    r += *copied;
    return r;
}

u8 good_rule_c_public_int_to_ptr_cast(const u8* table, uintptr_t pub_idx) {
    return *reinterpret_cast<const u8*>(reinterpret_cast<uintptr_t>(table) + pub_idx);
}

u8 bad_rule_c_assignment_expression_lvalue(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    (out = 0) = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
    return out;
}

u8 bad_rule_c_compound_assignment_expression_lvalue(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    (out += 0) = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
    return out;
}

void good_rule_c_public_assignment_expression_lvalue(u8 input) {
    u8 out = 0;
    (out = 0) = input;
    if (out) use_public(1);
}

// Round 56: resolve storage-preserving lvalue/pointer bitcasts for writes without treating
// partial representation writes as strong clears.
struct BitcastPair {
    unsigned int a;
    unsigned int b;
};

u8 bad_rule_c_lvalue_bitcast_writes(const u8* table, u8 secret SAFECPP_SENSITIVE, u8 pub) {
    unsigned int out = 0;
    reinterpret_cast<unsigned char&>(out) = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);

    unsigned int s = secret;
    reinterpret_cast<unsigned char&>(s) = 0;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (s) use_public(2);

    unsigned int out_ref = 0;
    unsigned char& r = reinterpret_cast<unsigned char&>(out_ref);
    r = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out_ref) use_public(3);

    unsigned int out_ptr = 0;
    *reinterpret_cast<unsigned char*>(&out_ptr) = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out_ptr) use_public(4);

    unsigned int s_ptr = secret;
    *reinterpret_cast<unsigned char*>(&s_ptr) = 0;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (s_ptr) use_public(5);

    unsigned int out_idx = 0;
    reinterpret_cast<unsigned char*>(&out_idx)[1] = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out_idx) use_public(6);

    BitcastPair pair{};
    reinterpret_cast<unsigned char&>(pair.a) = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (pair.a) use_public(7);
    if (pair.b) use_public(8);

    unsigned int pub_out = 0;
    reinterpret_cast<unsigned char&>(pub_out) = pub;
    if (pub_out) use_public(9);

    unsigned int s_read = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (reinterpret_cast<unsigned char&>(s_read)) use_public(10);

    const u8* p = table;
    reinterpret_cast<u8&>(p) = secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    u8 v = *p;

    const u8* p2 = table;
    *reinterpret_cast<u8*>(&p2) = secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    v += *p2;

    const u8* p3 = table;
    u8& pr = reinterpret_cast<u8&>(p3);
    pr = secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    v += *p3;
    return v;
}

void good_rule_c_char_bitcast_param_write(u8* key, u8 secret SAFECPP_SENSITIVE) {
    char* c = reinterpret_cast<char*>(key);
    c[0] = static_cast<char>(secret);
    // `key` itself does not get a tainted offset from writing through `c[0]`.
    use_public(key[0]);
}

// Round 57: propagate taint, dirty-storage obligations, pointer aliases, and offset checks
// through atomic builtins (`AtomicExpr`).
void bad_rule_c_atomic_builtins(u8 secret SAFECPP_SENSITIVE, u8 pub) {
    u8 out1 = 0;
    __atomic_store_n(&out1, secret, __ATOMIC_RELAXED);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out1) use_public(1);

    u8 secret_var = secret;
    u8 out2 = 0;
    __atomic_store(&out2, &secret_var, __ATOMIC_RELAXED);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out2) use_public(2);

    u8 out3 = 0;
    __atomic_exchange_n(&out3, secret, __ATOMIC_RELAXED);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out3) use_public(3);

    u8 out4 = 0;
    __atomic_fetch_or(&out4, secret, __ATOMIC_RELAXED);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out4) use_public(4);

    u8 out5 = 0;
    u8 exp5 = 0;
    __atomic_compare_exchange_n(&out5, &exp5, secret, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out5) use_public(5);

    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (__atomic_load_n(&secret_var, __ATOMIC_RELAXED)) use_public(6);

    u8 out6 = 0;
    __atomic_load(&secret_var, &out6, __ATOMIC_RELAXED);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out6) use_public(7);

    u8 exp7 = 0;
    bool eq =
        __atomic_compare_exchange_n(&secret_var, &exp7, 0, false, __ATOMIC_RELAXED, __ATOMIC_RELAXED);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (exp7) use_public(8);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (eq) use_public(9);

    u8 pub_out = 0;
    __atomic_store_n(&pub_out, pub, __ATOMIC_RELAXED);
    if (__atomic_load_n(&pub_out, __ATOMIC_RELAXED)) use_public(10);
}

void rule_c_choose_expr_selected_operand(u8 secret SAFECPP_SENSITIVE, u8 pub) {
    u8 selected_secret = __builtin_choose_expr(true, secret, pub);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (selected_secret) use_public(1);

    u8 selected_secret_rhs = __builtin_choose_expr(false, pub, secret);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (selected_secret_rhs) use_public(2);

    u8 selected_public = __builtin_choose_expr(false, secret, pub);
    if (selected_public) use_public(3);
}

void bad_rule_d_atomic_redirty(u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[1]{};
    safecpp::secure_zero(key, sizeof(key));
    __atomic_store_n(&key[0], secret, __ATOMIC_RELAXED);

    // Atomic store of 0 is not a DSE-safe wipe.
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key2')}}
    SAFECPP_SENSITIVE u8 key2[1]{};
    fill_bytes(key2, sizeof(key2));
    __atomic_store_n(&key2[0], static_cast<u8>(0), __ATOMIC_RELAXED);
}

void bad_rule_d_atomic_pointer_load_redirty(u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[1]{};
    u8* p = key;
    u8* q = __atomic_load_n(&p, __ATOMIC_RELAXED);
    safecpp::secure_zero(key, sizeof(key));
    q[0] = secret;
}

void good_rule_d_atomic_pointer_load_wiped_alias() {
    SAFECPP_SENSITIVE u8 key[1]{};
    u8* p = key;
    u8* q = __atomic_load_n(&p, __ATOMIC_RELAXED);
    safecpp::secure_zero(q, sizeof(key));
}

u8 bad_rule_c_atomic_ptr_offset(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    const u8* p = table + secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    u8 v = __atomic_load_n(&p[0], __ATOMIC_RELAXED);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    v += __atomic_load_n(p, __ATOMIC_RELAXED);
    return v;
}

struct SAFECPP_SENSITIVE AtomicWipeKey {
    u8 bytes[1]{};
    ~AtomicWipeKey() {
        safecpp::secure_zero(bytes, sizeof(bytes));
        __atomic_store_n(&bytes[0], static_cast<u8>(1), __ATOMIC_RELAXED);
    }
};

void bad_rule_d_atomic_in_dtor() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k')}}
    AtomicWipeKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
}

// Round 58: check addresses passed to byte-copy/memory-access APIs for secret-dependent offsets,
// skipping zero-length operations and deduplicating `&table[secret]`.
u8 bad_rule_c_mem_access_tainted_offsets(const u8* table, u8* table_mut, const u8* pub_buf,
                                         u8 pub_byte, u8 pub_idx, u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    __builtin_memcpy(&out, table + secret, 1);

    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    __builtin_memcpy(table_mut + secret, &pub_byte, 1);

    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    __builtin_memmove(&out, table + secret, 1);

    // expected-warning@+2 {{[crypto] DSE-vulnerable erasure '__builtin_memset' on sensitive data (use safecpp::secure_zero or safecpp::explicit_zero)}}
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    __builtin_memset(table_mut + secret, 0, 1);

    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    (void)safecpp::constant_time_equal(table + secret, pub_buf, 1);

    // expected-warning@+2 {{[crypto] non-constant-time comparison '__builtin_memcmp' on sensitive data (use safecpp::constant_time_equal)}}
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    (void)__builtin_memcmp(table + secret, pub_buf, 1);

    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    safecpp::secure_zero(table_mut + secret, 1);

    // Zero-length operations do not access memory.
    __builtin_memcpy(&out, table + secret, 0);
    // expected-warning@+1 {{[crypto] DSE-vulnerable erasure '__builtin_memset' on sensitive data (use safecpp::secure_zero or safecpp::explicit_zero)}}
    __builtin_memset(table_mut + secret, 0, 0);

    // Public offset remains clean.
    __builtin_memcpy(&out, table + pub_idx, 1);

    // Deduplication: `&table[secret]` emits a single Rule C warning on the subscript.
    // expected-warning@+1 {{[crypto] secret-dependent array subscript (cache-timing side-channel)}}
    __builtin_memcpy(&out, &table[secret], 1);
    return out;
}

#if __cplusplus >= 202002L
// Round 59: unwrap C++20 CXXRewrittenBinaryOperator for branch checks and sensitivity propagation.
struct RewrittenEqOnly {
    u8 v;
    bool operator==(const RewrittenEqOnly& other) const { return v == other.v; }
};

struct RewrittenSpaceship {
    u8 v;
    int operator<=>(const RewrittenSpaceship& other) const {
        return static_cast<int>(v) - static_cast<int>(other.v);
    }
    bool operator==(const RewrittenSpaceship& other) const { return v == other.v; }
};

struct RewrittenReversed {
    u8 v;
    bool operator==(u8 rhs) const { return v == rhs; }
};

SAFECPP_CONSTANT_TIME void bad_rule_c_rewritten_cmp_in_ct(
    RewrittenEqOnly secret SAFECPP_SENSITIVE, RewrittenEqOnly other,
    RewrittenSpaceship s_secret SAFECPP_SENSITIVE, RewrittenSpaceship s_other,
    RewrittenReversed r_secret SAFECPP_SENSITIVE, u8 r_other, RewrittenEqOnly pub1,
    RewrittenEqOnly pub2) {
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (secret != other) use_public(1);

    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (s_secret < s_other) use_public(2);

    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (r_other == r_secret) use_public(3);

    if (pub1 != pub2) use_public(4);
}

void bad_rule_c_rewritten_cmp_taint_prop(RewrittenEqOnly secret SAFECPP_SENSITIVE,
                                         RewrittenEqOnly other) {
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data (use safecpp::constant_time_equal or SAFECPP_CONSTANT_TIME)}}
    bool ne = (secret != other);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (ne) use_public(1);
}
#endif

// Round 60: preserve non-erasure side effects of user-annotated SAFECPP_SECURE_ZERO helpers
// while keeping verified wipe erasure and pure built-in wipe APIs clean.
SAFECPP_SECURE_ZERO void consume_and_wipe(u8& src, u8& out) {
    out = src;
    safecpp::secure_zero_object(src);
}

SAFECPP_SECURE_ZERO u8 consume_and_return(u8& src) {
    u8 v = src;
    safecpp::secure_zero_object(src);
    return v;
}

struct SAFECPP_SENSITIVE WipeAndCopyKey {
    u8 bytes[4]{};
    SAFECPP_SECURE_ZERO void wipe_and_copy(u8& out) {
        out = bytes[0];
        safecpp::secure_zero(bytes, sizeof(bytes));
    }
};

struct SAFECPP_SENSITIVE WipeAndLeakPtrKey {
    u8 bytes[4]{};
    u8* leaked = nullptr;
    SAFECPP_SECURE_ZERO void wipe() {
        if (leaked) *leaked = bytes[0];
        safecpp::secure_zero(bytes, sizeof(bytes));
    }
};

void bad_rule_c_annotated_wipe_side_effects(u8 secret SAFECPP_SENSITIVE) {
    u8 s = secret;
    u8 out = 0;
    consume_and_wipe(s, out);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);

    u8 s2 = secret;
    u8 ret = consume_and_return(s2);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (ret) use_public(2);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k')}}
    WipeAndCopyKey k{};
    fill_bytes(k.bytes, sizeof(k.bytes));
    u8 out_k = 0;
    k.wipe_and_copy(out_k);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out_k) use_public(3);

    u8 leaked = 0;
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('kp')}}
    WipeAndLeakPtrKey kp{{}, &leaked};
    fill_bytes(kp.bytes, sizeof(kp.bytes));
    kp.wipe();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (leaked) use_public(4);
}

void bad_rule_c_choose_expr_unselected_assignment(u8 secret SAFECPP_SENSITIVE) {
    u8 out = secret;
    u8 ignored = __builtin_choose_expr(1, 0u, (out = 0u));
    (void)ignored;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void good_rule_c_choose_expr_selected_assignment(u8 secret SAFECPP_SENSITIVE) {
    u8 out = secret;
    u8 ignored = __builtin_choose_expr(1, (out = 0u), 0u);
    (void)ignored;
    if (out) use_public(2);
}

void bad_rule_c_unevaluated_builtin_assignment(u8 secret SAFECPP_SENSITIVE) {
    u8 out = secret;
    u8 ignored = __builtin_constant_p(out = 0u);
    (void)ignored;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(5);
}

void bad_rule_c_unevaluated_builtin_after_nested_lambda(u8 secret SAFECPP_SENSITIVE) {
    u8 out = secret;
    auto outer = [] { auto inner = [] {}; (void)inner; };
    (void)outer;
    u8 ignored = __builtin_constant_p(out = 0u);
    (void)ignored;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(7);
}

void good_rule_c_evaluated_builtin_assignment(u8 secret SAFECPP_SENSITIVE) {
    u8 out = secret;
    u8 ignored = __builtin_expect((out = 0u), 0);
    (void)ignored;
    if (out) use_public(6);
}

void good_rule_c_unevaluated_builtin_result(u8 secret SAFECPP_SENSITIVE) {
    unsigned out = __builtin_constant_p(secret);
    if (out) use_public(8);
}

void good_rule_c_unevaluated_builtin_pointer_offset(u8 secret SAFECPP_SENSITIVE) {
    static const u8 table[] = {1, 2, 3, 4};
    const u8* p = table + __builtin_constant_p(secret);
    use_public(*p);
}

void bad_rule_c_evaluated_builtin_result(u8 secret SAFECPP_SENSITIVE) {
    unsigned out = __builtin_expect(secret, 0);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(9);
}

void bad_rule_c_evaluated_builtin_pointer_offset(u8 secret SAFECPP_SENSITIVE) {
    static const u8 table[] = {1, 2, 3, 4};
    const u8* p = table + __builtin_expect(secret, 0);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    use_public(*p);
}

void bad_rule_c_generic_unselected_assignment(u8 secret SAFECPP_SENSITIVE) {
    u8 out = secret;
    u8 ignored = _Generic(0, int: 0u, default: (out = 0u));
    (void)ignored;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(3);
}

void good_rule_c_generic_selected_assignment(u8 secret SAFECPP_SENSITIVE) {
    u8 out = secret;
    u8 ignored = _Generic(0, int: (out = 0u), default: 0u);
    (void)ignored;
    if (out) use_public(4);
}

void bad_rule_d_annotated_wipe_dirty_and_alias() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[4]{};
    fill_bytes(key, sizeof(key));
    consume_and_wipe(key[0], key[0]);
}

SAFECPP_SECURE_ZERO void pure_user_wipe(u8 (&b)[4]) { safecpp::secure_zero(b, sizeof(b)); }

void good_pure_annotated_wipe_still_clears() {
    SAFECPP_SENSITIVE u8 key[4]{};
    fill_bytes(key, sizeof(key));
    safecpp::secure_zero(key, sizeof(key));

    SAFECPP_SENSITIVE u8 key2[4]{};
    fill_bytes(key2, sizeof(key2));
    pure_user_wipe(key2);
}

// Sol Round 60 fixup: remaining `is_secure_zero_callee()` exemptions in record return
// propagation and destructor wipe verification.
struct WipeRetPtrBox {
    const u8* p;
};

struct WipeRetOutPtr {
    u8* p;
};

SAFECPP_SECURE_ZERO WipeRetPtrBox wipe_and_index(u8& secret, const u8* table) {
    u8 idx = secret;
    safecpp::secure_zero_object(secret);
    return WipeRetPtrBox{table + idx};
}

SAFECPP_SECURE_ZERO WipeRetOutPtr wipe_and_capture(u8& src, u8& target) {
    safecpp::secure_zero_object(src);
    return WipeRetOutPtr{&target};
}

u8 bad_rule_c_annotated_wipe_returns_tainted_ptr(u8 secret SAFECPP_SENSITIVE, const u8* table) {
    u8 s = secret;
    WipeRetPtrBox box = wipe_and_index(s, table);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *box.p;
}

void bad_rule_d_annotated_wipe_returns_ptr_alias() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[4]{};
    u8 dummy = 0;
    WipeRetOutPtr out = wipe_and_capture(dummy, key[0]);
    fill_bytes(out.p, sizeof(key));
}

struct SAFECPP_SENSITIVE WipeBugKey {
    u8 a[4]{};
    u8 b[4]{};
    SAFECPP_SECURE_ZERO ~WipeBugKey() {
        safecpp::secure_zero(a, sizeof(a));
        safecpp::secure_zero(b, sizeof(b));
        consume_and_wipe(b[0], a[0]);
    }
};

struct SAFECPP_SENSITIVE WipeGoodUserKey {
    u8 a[4]{};
    u8 b[4]{};
    SAFECPP_SECURE_ZERO ~WipeGoodUserKey() {
        safecpp::secure_zero(a, sizeof(a));
        pure_user_wipe(b);
    }
};

void bad_rule_d_annotated_wipe_invalidates_dtor() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k')}}
    WipeBugKey k{};
    fill_bytes(k.a, sizeof(k.a));
    fill_bytes(k.b, sizeof(k.b));

    WipeGoodUserKey ok{};
    fill_bytes(ok.a, sizeof(ok.a));
    fill_bytes(ok.b, sizeof(ok.b));
}

// Round 61: qualify `secure_zero_object` / `memset_explicit` / `memset_s` fast paths by
// recognized primitive origin rather than unqualified name.
namespace app_wipe_shadow {
SAFECPP_SECURE_ZERO void secure_zero_object(u8 (&b)[32]) { safecpp::secure_zero(b, 1); }

SAFECPP_SECURE_ZERO void secure_zero_object(u8& src, u8& out) {
    out = src;
    safecpp::secure_zero_object(src);
}

SAFECPP_SECURE_ZERO void secure_zero_object_full(u8 (&b)[32]) {
    safecpp::secure_zero_object(b);
}

SAFECPP_SECURE_ZERO void explicit_bzero(u8* b, size_t n) {
    (void)n;
    safecpp::secure_zero(b, 1);
}
}  // namespace app_wipe_shadow

void bad_and_good_qualified_wipe_names(u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k1')}}
    SAFECPP_SENSITIVE u8 k1[32]{1, 2};
    app_wipe_shadow::secure_zero_object(k1);

    u8 s = secret;
    u8 out = 0;
    app_wipe_shadow::secure_zero_object(s, out);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('k2')}}
    SAFECPP_SENSITIVE u8 k2[32]{1, 2};
    app_wipe_shadow::explicit_bzero(k2, sizeof(k2));

    // Verified full body outside `safecpp` still passes.
    SAFECPP_SENSITIVE u8 k3[32]{1, 2};
    app_wipe_shadow::secure_zero_object_full(k3);

    // Recognized `safecpp::secure_zero_object` continues to pass.
    SAFECPP_SENSITIVE u8 k4[32]{1, 2};
    safecpp::secure_zero_object(k4);
}

// Round 62: propagate sensitivity, pointer aliases, offset taint, and dirty-storage obligations
// for placement-new initialization.
struct SAFECPP_SENSITIVE PlacementKey {
    u8 bytes[4];
};

struct SAFECPP_SENSITIVE PlacementDtorKey {
    u8 bytes[4]{};
    ~PlacementDtorKey() {
        safecpp::secure_zero(bytes, sizeof(bytes));
        ::new (&bytes[0]) u8(1);
    }
};

void bad_and_good_placement_new(u8 secret SAFECPP_SENSITIVE, u8 pub, const u8* table,
                                u8* table_mut, u8 pub_idx) {
    u8 out = 0;
    ::new (&out) u8(secret);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);

    u8 pub_out = 0;
    ::new (&pub_out) u8(pub);
    if (pub_out) use_public(2);

    u8 nested_out = 0;
    u8* nested_ptr = (::new (&nested_out) u8(secret), &nested_out);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (*nested_ptr) use_public(3);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    PlacementKey key{};
    ::new (&key) PlacementKey{{1}};

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('dk')}}
    PlacementDtorKey dk{};
    fill_bytes(dk.bytes, sizeof(dk.bytes));

    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    ::new (table_mut + secret) u8(1);

    // Deduplication: `&table_mut[secret]` emits a single Rule C warning on the subscript.
    // expected-warning@+1 {{[crypto] secret-dependent array subscript (cache-timing side-channel)}}
    ::new (&table_mut[secret]) u8(1);

    const u8* p = table;
    ::new (&p) const u8*(table + secret);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    use_public(*p);

    const u8* p_pub = table;
    ::new (&p_pub) const u8*(table + pub_idx);
    use_public(*p_pub);

    WipeRetPtrBox box{};
    ::new (&box) WipeRetPtrBox{table + secret};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    use_public(*box.p);

    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('alias_key')}}
    SAFECPP_SENSITIVE u8 alias_key[4]{};
    WipeRetOutPtr alias_box{};
    ::new (&alias_box) WipeRetOutPtr{&alias_key[0]};
    fill_bytes(alias_box.p, sizeof(alias_key));

    // Non-placement `new (std::nothrow)` stays clean.
    u8* heap_p = new (std::nothrow) u8(pub);
    delete heap_p;
}

// Sol Round 62 fixup: type-punned / mismatched placement-new target handling.
struct AltPtrBox {
    const u8* q;
};

void bad_rule_c_type_punned_placement_new(const u8* table, u8 secret SAFECPP_SENSITIVE) {
    WipeRetPtrBox box{table};
    ::new (&box) const u8*(table + secret);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    use_public(*box.p);

    const u8* arr[2]{table, table};
    ::new (arr) const u8*(table + secret);
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    use_public(*arr[0]);

    const u8* p = table;
    ::new (&p) WipeRetPtrBox{table + secret};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    use_public(*p);

    AltPtrBox alt{table};
    ::new (&alt) WipeRetPtrBox{table + secret};
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    use_public(*alt.q);
}

void ok_custom_allocator_placement_argument(const u8* table,
                                            u8 secret SAFECPP_SENSITIVE) {
    // This user-defined allocator ignores its pointer argument and returns separate storage.
    // The pointer offset is passed to the allocator, not dereferenced as a placement address.
    ::new (CustomPlacementArg{table + secret}) u8(1);
}

using ShuffleVec = unsigned int __attribute__((vector_size(16)));

void bad_rule_c_sensitive_vector_shuffle(ShuffleVec secret SAFECPP_SENSITIVE) {
    ShuffleVec out = __builtin_shufflevector(secret, secret, 0, 1, 2, 3);
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out[0]) use_public(1);
}

void good_rule_c_public_vector_shuffle(ShuffleVec input) {
    ShuffleVec out = __builtin_shufflevector(input, input, 0, 1, 2, 3);
    if (out[0]) use_public(1);
}

void bad_rule_c_statement_expression_result(u8 secret SAFECPP_SENSITIVE) {
    u8 out = ({ secret; });
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void good_rule_c_public_statement_expression_result(u8 input) {
    u8 out = ({ input; });
    if (out) use_public(1);
}

void bad_rule_c_inline_asm_output(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    asm("" : "=r"(out) : "0"(secret));
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void good_rule_c_inline_asm_output_public(u8 input) {
    u8 out = 0;
    asm("" : "=r"(out) : "0"(input));
    if (out) use_public(1);
}

u8 bad_rule_c_inline_asm_pointer_offset_output(u32 secret SAFECPP_SENSITIVE) {
    u8 table[4]{};
    u8* p = table;
    asm("" : "=r"(p) : "0"(table + secret));
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

u8 good_rule_c_inline_asm_pointer_output_public(u32 index) {
    u8 table[4]{};
    u8* p = table;
    asm("" : "=r"(p) : "0"(table + index));
    return *p;
}

void bad_rule_c_inline_asm_pointer_output_transfers_alias(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    u8* p = nullptr;
    asm("" : "=r"(p) : "0"(&out));
    *p = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void good_rule_c_inline_asm_pointer_output_transfers_public_alias(u8 input) {
    u8 out = 0;
    u8* p = nullptr;
    asm("" : "=r"(p) : "0"(&out));
    *p = input;
    if (out) use_public(1);
}

void bad_rule_c_inline_asm_pointer_output_transfers_unmatched_alias(
    u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    u8* p = nullptr;
    asm("" : "=r"(p) : "r"(&out));
    *p = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void bad_rule_c_inline_asm_read_write_output_transfers_alias(
    u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    u8* p = nullptr;
    u8* q = &out;
    asm("" : "=r"(p), "+r"(q));
    *p = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void bad_rule_d_inline_asm_weak_transfer_does_not_prove_erasure() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[8]{};
    u8* p = nullptr;
    asm("" : "=r"(p) : "r"(key));
    fill_bytes(key, sizeof(key));
    safecpp::secure_zero(p, sizeof(key));
}

void bad_rule_c_compound_literal_pointer_alias(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    u8* p = (u8*){&out};
    *p = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void good_rule_c_compound_literal_pointer_public(u8 input) {
    u8 out = 0;
    u8* p = (u8*){&out};
    *p = input;
    if (out) use_public(1);
}

u8 bad_rule_c_asm_public_input_preserves_prior_pointer_offset(
    u32 secret SAFECPP_SENSITIVE, bool choose_other) {
    u8 table[4]{};
    u8* p = table + secret;
    u8* q = table;
    asm("" : "=r"(choose_other ? p : q) : "0"(table));
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

void bad_rule_c_inline_asm_memory_clobber_pointer_input(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    asm volatile("movb %1, (%0)" : : "r"(&out), "r"(secret) : "memory");
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void good_rule_c_inline_asm_memory_clobber_public_pointer_input(u8 input) {
    u8 out = 0;
    asm volatile("movb %1, (%0)" : : "r"(&out), "r"(input) : "memory");
    if (out) use_public(1);
}

void bad_rule_d_asm_memory_clobber_pointer_input_invalidates_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    safecpp::secure_zero(key, sizeof(key));
    asm volatile("movb $1, (%0)" : : "r"(key) : "memory");
}

void bad_rule_c_compound_literal_initializer(u8 secret SAFECPP_SENSITIVE) {
    u8 out = (u8){secret};
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void good_rule_c_public_compound_literal_initializer(u8 input) {
    u8 out = (u8){input};
    if (out) use_public(1);
}

void bad_rule_c_inline_asm_does_not_clear_prior_taint(u8 secret SAFECPP_SENSITIVE,
                                                       u8 input) {
    u8 out = secret;
    asm("" : "=r"(out) : "r"(input));
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void bad_rule_d_asm_output_retargets_pointer_alias() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{1, 2};
    u8 other[32]{};
    u8* p = key;
    asm volatile("" : "=r"(p) : "0"(other));
    safecpp::secure_zero(p, sizeof(key));
}

void good_rule_d_asm_pointer_alias_without_output_write() {
    SAFECPP_SENSITIVE u8 key[32]{};
    u8* p = key;
    asm volatile("" : : "r"(p));
    safecpp::secure_zero(p, sizeof(key));
}

void bad_rule_c_sensitive_prefix_increment_write(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    (++out) = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(1);
}

void bad_rule_c_sensitive_prefix_decrement_write(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    (--out) = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(2);
}

void good_rule_c_public_prefix_increment_write(u8 input) {
    u8 out = 0;
    (++out) = input;
    if (out) use_public(3);
}

void bad_rule_d_asm_readwrite_pointer_alias_re_dirties_pointee() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{1, 2};
    u8* p = key;
    safecpp::secure_zero(key, sizeof(key));
    asm volatile("" : "+r"(p));
    fill_bytes(p, sizeof(key));
}

void bad_rule_d_lambda_asm_output_invalidates_wipe_summary() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    auto wipe_then_restore = [&] {
        const u8 saved = key[0];
        safecpp::secure_zero(key, sizeof(key));
        asm volatile("movb %1, %0" : "=m"(key[0]) : "r"(saved));
    };
    wipe_then_restore();
}

void bad_rule_d_lambda_asm_memory_input_invalidates_wipe_summary() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    auto wipe_then_asm_write = [&] {
        safecpp::secure_zero(key, sizeof(key));
        asm volatile("movb $1, (%0)" : : "r"(key) : "memory");
    };
    wipe_then_asm_write();
}

struct SAFECPP_SENSITIVE MemberAsmMemoryWipeKey {
    u8 key[32]{};
    SAFECPP_SECURE_ZERO void wipe_then_asm_write() {
        safecpp::secure_zero(key, sizeof(key));
        asm volatile("movb $1, (%0)" : : "r"(key) : "memory");
    }
};

void bad_rule_d_member_asm_memory_input_invalidates_wipe_summary() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    MemberAsmMemoryWipeKey key;
    key.wipe_then_asm_write();
}

SAFECPP_SECURE_ZERO void free_wipe_then_asm_write(u8 (&key)[32]) {
    const u8 saved = key[0];
    safecpp::secure_zero(key, sizeof(key));
    asm volatile("movb %1, %0" : "=m"(key[0]) : "r"(saved));
}

void bad_rule_d_free_fn_asm_output_invalidates_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    free_wipe_then_asm_write(key);
}

SAFECPP_SECURE_ZERO void free_wipe_then_memory_asm_write(u8* key) {
    safecpp::secure_zero(key, 32);
    asm volatile("movb $1, (%0)" : : "r"(key) : "memory");
}

void bad_rule_d_free_fn_memory_asm_input_invalidates_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    free_wipe_then_memory_asm_write(key);
}

SAFECPP_SECURE_ZERO void free_wipe_inside_typeid_operand(u8 (&key)[32]) {
    const auto& info = typeid((safecpp::secure_zero(key, sizeof(key)), 0));
    (void)info;
}

void bad_rule_d_free_fn_typeid_operand_does_not_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    free_wipe_inside_typeid_operand(key);
}

void good_rule_d_lambda_wipe_summary_without_asm_write() {
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    auto wipe = [&] { safecpp::secure_zero(key, sizeof(key)); };
    wipe();
}

void bad_rule_d_lambda_typeid_operand_does_not_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    auto inspect = [&key] {
        const auto& info = typeid((safecpp::secure_zero(key, sizeof(key)), 0));
        (void)info;
    };
    inspect();
}

void bad_rule_d_lambda_unselected_choose_operand_does_not_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    auto inspect = [&key] {
        (void)__builtin_choose_expr(1, 0u,
                                    (safecpp::secure_zero(key, sizeof(key)), 0u));
    };
    inspect();
}

void bad_rule_d_lambda_unselected_generic_operand_does_not_wipe() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE u8 key[32]{};
    fill_bytes(key, sizeof(key));
    auto inspect = [&key] {
        (void)_Generic(0, int: 0u,
                       default: (safecpp::secure_zero(key, sizeof(key)), 0u));
    };
    inspect();
}

void good_rule_d_lambda_scalar_memory_barrier_preserves_wipe_summary() {
    SAFECPP_SENSITIVE u8 key[32]{};
    auto wipe_then_barrier = [&] {
        safecpp::secure_zero(key, sizeof(key));
        u8 scalar = 0;
        asm volatile("" : : "r"(scalar) : "memory");
    };
    wipe_then_barrier();
}

void bad_rule_c_gnu_conditional_pointer_fallback_alias(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    u8* empty = nullptr;
    u8* p = empty ?: &out;
    *p = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(4);
}

void bad_rule_c_gnu_conditional_pointer_opaque_true_alias(u8 secret SAFECPP_SENSITIVE) {
    u8 out = 0;
    u8* empty = nullptr;
    u8* source = &out;
    u8* p = source ?: empty;
    *p = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(5);
}

void good_rule_c_gnu_conditional_pointer_public_input(u8 input) {
    u8 out = 0;
    u8* empty = nullptr;
    u8* p = empty ?: &out;
    *p = input;
    if (out) use_public(6);
}

void good_rule_c_gnu_conditional_pointer_opaque_true_public_input(u8 input) {
    u8 out = 0;
    u8* empty = nullptr;
    u8* source = &out;
    u8* p = source ?: empty;
    *p = input;
    if (out) use_public(7);
}

void bad_rule_c_typeid_nonpolymorphic_assignment_is_unevaluated(
    u8 secret SAFECPP_SENSITIVE) {
    u8 out = secret;
    // expected-warning@+1 {{expression with side effects has no effect in an unevaluated context}}
    const auto& info = typeid(out = 0);
    (void)info;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(7);
}

struct PolyTypeidControl {
    virtual ~PolyTypeidControl() = default;
};

void bad_rule_c_typeid_polymorphic_assignment_is_evaluated(
    u8 secret SAFECPP_SENSITIVE, PolyTypeidControl& poly) {
    u8 out = 0;
    // expected-warning@+1 {{expression with side effects will be evaluated despite being used as an operand to 'typeid'}}
    (void)typeid((out = secret, poly));
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) use_public(8);
}

void bad_rule_c_gnu_complex_real_write_is_sensitive(u8 secret SAFECPP_SENSITIVE) {
    __complex__ unsigned char out = {};
    __real__ out = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (__real__ out) use_public(9);
}

void bad_rule_c_gnu_complex_imag_write_is_sensitive(u8 secret SAFECPP_SENSITIVE) {
    __complex__ unsigned char out = {};
    __imag__ out = secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (__imag__ out) use_public(10);
}

void bad_rule_c_gnu_complex_partial_write_keeps_existing_taint(
    u8 secret SAFECPP_SENSITIVE) {
    __complex__ unsigned char out = {};
    __real__ out = secret;
    __imag__ out = 0;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (__real__ out) use_public(11);
}

void good_rule_c_unevaluated_typeid_comparison(u8 secret SAFECPP_SENSITIVE) {
    const auto& info = typeid(secret == 0u);
    (void)info;
}

void good_rule_c_unselected_choose_comparison(u8 secret SAFECPP_SENSITIVE) {
    const auto value = __builtin_choose_expr(true, 0u, secret == 0u);
    (void)value;
}

void bad_rule_c_selected_choose_comparison(u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    const auto value = __builtin_choose_expr(false, 0u, secret == 0u);
    (void)value;
}

void good_rule_c_unselected_generic_comparison(u8 secret SAFECPP_SENSITIVE) {
    const auto value = _Generic(0, int: 0u, default: secret == 0u);
    (void)value;
}

void bad_rule_c_selected_generic_comparison(u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    const auto value = _Generic(0, int: secret == 0u, default: 0u);
    (void)value;
}

void bad_rule_c_evaluated_sensitive_comparison_control(u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    const bool value = secret == 0u;
    (void)value;
}

u8 bad_rule_c_gnu_conditional_preserves_tainted_pointer_offset(
    u8 secret SAFECPP_SENSITIVE) {
    u8 values[4]{};
    u8* shifted = values + secret;
    u8* p = shifted ?: values;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

u8 default_argument_secret SAFECPP_SENSITIVE;

// expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
void default_argument_compare(unsigned value = (default_argument_secret == 0u)) {
    (void)value;
}

void bad_rule_c_evaluated_default_argument() {
    default_argument_compare();
}

void good_rule_c_overridden_default_argument() {
    default_argument_compare(1u);
}

void unused_default_argument_compare(unsigned value = (default_argument_secret == 0u)) {
    (void)value;
}

void unused_unevaluated_default_comparison(
    unsigned value = __builtin_constant_p(default_argument_secret == 0u)) {
    (void)value;
}

void good_rule_c_unevaluated_default_comparison() {
    unused_unevaluated_default_comparison();
}

struct DefaultMemberComparison {
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    unsigned value = (default_argument_secret == 0u);
    DefaultMemberComparison() {}
};

void bad_rule_c_evaluated_default_member_initializer() {
    DefaultMemberComparison value;
    (void)value;
}

bool good_rule_c_constant_unreachable_comparisons(const u8* secret SAFECPP_SENSITIVE,
                                                  const u8* other, bool runtime) {
    constexpr bool disabled = false;
    (void)(disabled ? memcmp(secret, other, 16) == 0 : false);
    (void)(false && memcmp(secret, other, 16) == 0);
    (void)(true || memcmp(secret, other, 16) == 0);
    return runtime;
}

bool good_rule_c_gnu_conditional_constant_unreachable_comparison(
    const u8* secret SAFECPP_SENSITIVE, const u8* other) {
    static constexpr u8 present = 1;
    constexpr const u8* nonempty = &present;
    return (nonempty ?: (memcmp(secret, other, 16) ? nonempty : nullptr)) != nullptr;
}

void bad_rule_c_dynamic_conditional_arms(bool runtime, u8 secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    const bool selected = runtime ? secret == 0 : false;
    (void)selected;
    // expected-warning@+1 {{[crypto] non-constant-time comparison operator on sensitive data}}
    const bool short_circuit = runtime && secret == 0;
    (void)short_circuit;
}

unsigned default_assignment_out;
unsigned default_assignment_secret SAFECPP_SENSITIVE;
void assign_from_evaluated_default(unsigned value =
                                       (default_assignment_out = default_assignment_secret)) {
    (void)value;
}

SAFECPP_CONSTANT_TIME void bad_rule_c_evaluated_default_argument_assignment() {
    default_assignment_out = 0;
    assign_from_evaluated_default();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (default_assignment_out) {}
}

SAFECPP_CONSTANT_TIME void good_rule_c_overridden_default_assignment() {
    default_assignment_out = 0;
    assign_from_evaluated_default(1u);
    if (default_assignment_out) {}
}

unsigned char* default_increment_ptr;
void increment_from_evaluated_default(unsigned value = (++*default_increment_ptr, 0u)) {
    (void)value;
}

void bad_rule_d_evaluated_default_increment_write() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE unsigned char key[4]{};
    default_increment_ptr = key;
    safecpp::secure_zero(key, sizeof(key));
    increment_from_evaluated_default();
}

void good_rule_d_overridden_default_increment() {
    SAFECPP_SENSITIVE unsigned char key[4]{};
    default_increment_ptr = key;
    safecpp::secure_zero(key, sizeof(key));
    increment_from_evaluated_default(0u);
}

void increment_pointer_from_evaluated_default(unsigned value = (++default_increment_ptr, 0u)) {
    (void)value;
}

void bad_rule_d_evaluated_default_pointer_increment_weakens_alias() {
    // expected-warning@+1 {{[crypto] sensitive local buffer exits scope without secure erasure ('key')}}
    SAFECPP_SENSITIVE unsigned char key[4]{};
    key[0] = 1;
    default_increment_ptr = key;
    increment_pointer_from_evaluated_default();
    safecpp::secure_zero(default_increment_ptr, sizeof(key));
}

unsigned default_call_out;
unsigned default_call_secret SAFECPP_SENSITIVE;
bool default_call_selector;
void copy_from_evaluated_default(unsigned value =
                                     (memcpy(&default_call_out, &default_call_secret,
                                             sizeof(default_call_out)), 0u)) {
    (void)value;
}
void copy_from_constant_skipped_default(unsigned value =
                                            (false &&
                                             (memcpy(&default_call_out,
                                                     &default_call_secret,
                                                     sizeof(default_call_out)), true))) {
    (void)value;
}
void copy_from_conditional_default(unsigned value =
                                       (default_call_selector
                                            ? (memcpy(&default_call_out,
                                                      &default_call_secret,
                                                      sizeof(default_call_out)), 0u)
                                            : 0u)) {
    (void)value;
}

SAFECPP_CONSTANT_TIME void bad_rule_c_evaluated_default_nested_call_effect() {
    default_call_out = 0;
    copy_from_evaluated_default();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (default_call_out) {}
}

SAFECPP_CONSTANT_TIME void good_rule_c_overridden_default_nested_call() {
    default_call_out = 0;
    copy_from_evaluated_default(1u);
    if (default_call_out) {}
}

SAFECPP_CONSTANT_TIME void good_rule_c_skipped_default_nested_call() {
    default_call_out = 0;
    copy_from_constant_skipped_default();
    if (default_call_out) {}
}

SAFECPP_CONSTANT_TIME void bad_rule_c_conditional_default_nested_call() {
    default_call_out = 0;
    copy_from_conditional_default();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (default_call_out) {}
}

unsigned default_conditional_out;
unsigned default_conditional_secret SAFECPP_SENSITIVE;
bool default_conditional_selector;
void assign_from_constant_true_default(unsigned value =
                                           (true ? (default_conditional_out =
                                                        default_conditional_secret) : 0u)) {
    (void)value;
}
void assign_from_constant_false_default(unsigned value =
                                            (false ? (default_conditional_out =
                                                          default_conditional_secret) : 0u)) {
    (void)value;
}
void assign_from_dynamic_default(unsigned value =
                                     (default_conditional_selector
                                          ? (default_conditional_out = default_conditional_secret)
                                          : 0u)) {
    (void)value;
}
void assign_from_short_circuit_default(unsigned value =
                                           (default_conditional_selector &&
                                            (default_conditional_out = default_conditional_secret))) {
    (void)value;
}
// expected-warning@+2 {{[crypto] secret-dependent branch condition on sensitive data}}
void assign_from_gnu_conditional_default(unsigned value =
                                             ((default_conditional_out =
                                                   default_conditional_secret) ?: 0u)) {
    (void)value;
}
void clear_from_both_default_arms(unsigned value =
                                      (default_conditional_selector
                                           ? (default_conditional_out = 0u)
                                           : (default_conditional_out = 0u))) {
    (void)value;
}

SAFECPP_CONSTANT_TIME void bad_rule_c_constant_true_default_conditional_assignment() {
    default_conditional_out = 0;
    assign_from_constant_true_default();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (default_conditional_out) {}
}

SAFECPP_CONSTANT_TIME void good_rule_c_constant_false_default_conditional_assignment() {
    default_conditional_out = 0;
    assign_from_constant_false_default();
    if (default_conditional_out) {}
}

SAFECPP_CONSTANT_TIME void bad_rule_c_dynamic_default_conditional_assignment() {
    default_conditional_out = 0;
    assign_from_dynamic_default();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (default_conditional_out) {}
}

SAFECPP_CONSTANT_TIME void bad_rule_c_default_short_circuit_assignment() {
    default_conditional_out = 0;
    assign_from_short_circuit_default();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (default_conditional_out) {}
}

SAFECPP_CONSTANT_TIME void bad_rule_c_gnu_conditional_default_assignment() {
    default_conditional_out = 0;
    assign_from_gnu_conditional_default();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (default_conditional_out) {}
}

SAFECPP_CONSTANT_TIME void good_rule_c_default_both_conditional_arms_clear() {
    default_conditional_out = default_conditional_secret;
    clear_from_both_default_arms();
    if (default_conditional_out) {}
}

SAFECPP_CONSTANT_TIME void good_rule_c_unreachable_short_circuit_terminators(
    bool secret SAFECPP_SENSITIVE) {
    if (false && secret) {}
    if (true || secret) {}
    if (false && (true || secret)) {}
    if (true || (false && secret)) {}
}

SAFECPP_CONSTANT_TIME void good_rule_c_unselected_conditional_sensitivity(
    bool secret SAFECPP_SENSITIVE) {
    u8 false_conditional = false ? static_cast<u8>(secret) : 0;
    u8 true_conditional = true ? 0 : static_cast<u8>(secret);
    u8 true_gnu_conditional = (true ?: static_cast<u8>(secret));
    u8 false_and = false && secret;
    u8 true_or = true || secret;
    if (false_conditional || true_conditional || true_gnu_conditional || false_and || true_or) {}
}

SAFECPP_CONSTANT_TIME void bad_rule_c_runtime_conditional_sensitivity(
    bool runtime, bool secret SAFECPP_SENSITIVE) {
    u8 out = runtime ? static_cast<u8>(secret) : 0;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (out) {}
    u8 gnu_out = (runtime ?: static_cast<u8>(secret));
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (gnu_out) {}
    u8 false_gnu_out = (false ?: static_cast<u8>(secret));
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (false_gnu_out) {}
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    u8 and_out = runtime && secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (and_out) {}
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    u8 or_out = runtime || secret;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (or_out) {}
}

SAFECPP_CONSTANT_TIME void bad_rule_c_reachable_nested_short_circuit_terminator(
    bool runtime, bool secret SAFECPP_SENSITIVE) {
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (runtime && (false || secret)) {}
}

u8 default_pointer_offset_table[256];
u8 default_pointer_offset_secret SAFECPP_SENSITIVE;
const u8* default_pointer_offset_identity(
    const u8* p = default_pointer_offset_table + default_pointer_offset_secret) {
    return p;
}

u8 bad_rule_c_evaluated_default_argument_pointer_offset() {
    const u8* p = default_pointer_offset_identity();
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

u8 good_rule_c_overridden_default_argument_pointer_offset() {
    const u8* p = default_pointer_offset_identity(default_pointer_offset_table + 1);
    return *p;
}

struct DefaultPointerOffsetMember {
    const u8* p = default_pointer_offset_table + default_pointer_offset_secret;
};

u8 bad_rule_c_evaluated_default_member_pointer_offset() {
    DefaultPointerOffsetMember value;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *value.p;
}

u8 good_rule_c_overridden_default_member_pointer_offset() {
    DefaultPointerOffsetMember value{default_pointer_offset_table + 1};
    return *value.p;
}

struct RedactedDefaultPointerOffsetMember {
    const u8* p = default_pointer_offset_table + default_pointer_offset_secret;
    SAFECPP_REDACTED RedactedDefaultPointerOffsetMember() = default;
};

u8 good_rule_c_redacted_default_member_pointer_offset() {
    RedactedDefaultPointerOffsetMember value;
    return *value.p;
}

u8 good_rule_c_constant_conditional_pointer_offset_false_arm() {
    const u8* p = false ? default_pointer_offset_table + default_pointer_offset_secret
                        : default_pointer_offset_table;
    return *p;
}

u8 good_rule_c_constant_conditional_pointer_offset_true_arm() {
    const u8* p = true ? default_pointer_offset_table
                       : default_pointer_offset_table + default_pointer_offset_secret;
    return *p;
}

u8 bad_rule_c_runtime_conditional_pointer_offset() {
    const u8* p = default_conditional_selector
                      ? default_pointer_offset_table + default_pointer_offset_secret
                      : default_pointer_offset_table;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

u8 good_rule_c_constant_gnu_conditional_pointer_offset() {
    const u8* p = static_cast<const u8*>(default_pointer_offset_table)
                      ?: default_pointer_offset_table + default_pointer_offset_secret;
    return *p;
}

u8 bad_rule_c_false_gnu_conditional_pointer_offset() {
    const u8* p = static_cast<const u8*>(nullptr)
                  ?: default_pointer_offset_table + default_pointer_offset_secret;
    // expected-warning@+1 {{[crypto] secret-dependent pointer offset dereference (cache-timing side-channel)}}
    return *p;
}

unsigned nested_constructor_out;
unsigned nested_constructor_secret SAFECPP_SENSITIVE;

struct NestedOutCopy {
    NestedOutCopy(unsigned value, unsigned* dst) { *dst = value; }
    operator bool() const { return true; }
};

void consume_nested_default(unsigned =
                                (nested_constructor_out = 0u,
                                 NestedOutCopy(nested_constructor_secret,
                                               &nested_constructor_out),
                                 0u)) {}
void consume_nested_default_after(unsigned =
                                      (NestedOutCopy(nested_constructor_secret,
                                                     &nested_constructor_out),
                                       nested_constructor_out = 0u, 0u)) {}

SAFECPP_CONSTANT_TIME void good_rule_c_unreachable_nested_constructor_effects() {
    nested_constructor_out = 0;
    NestedOutCopy ignored = false
                               ? NestedOutCopy(nested_constructor_secret,
                                               &nested_constructor_out)
                               : NestedOutCopy(0u, &nested_constructor_out);
    (void)ignored;
    nested_constructor_out = 0;
    (void)(false && NestedOutCopy(nested_constructor_secret, &nested_constructor_out));
    nested_constructor_out = 0;
    (void)(true || NestedOutCopy(nested_constructor_secret, &nested_constructor_out));
    if (nested_constructor_out) {}
}

SAFECPP_CONSTANT_TIME void bad_rule_c_reachable_nested_constructor_effects(bool runtime) {
    nested_constructor_out = 0;
    NestedOutCopy selected = runtime
                                 ? NestedOutCopy(nested_constructor_secret,
                                                 &nested_constructor_out)
                                 : NestedOutCopy(0u, &nested_constructor_out);
    (void)selected;
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (nested_constructor_out) {}
}

SAFECPP_CONSTANT_TIME void bad_rule_c_evaluated_default_nested_constructor_effect() {
    nested_constructor_out = 0;
    consume_nested_default();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (nested_constructor_out) {}
}

SAFECPP_CONSTANT_TIME void good_rule_c_overridden_default_nested_constructor_effect() {
    nested_constructor_out = 0;
    consume_nested_default(0u);
    if (nested_constructor_out) {}
}

SAFECPP_CONSTANT_TIME void bad_rule_c_default_assignment_before_constructor() {
    nested_constructor_out = 1;
    consume_nested_default();
    // expected-warning@+1 {{[crypto] secret-dependent branch condition on sensitive data}}
    if (nested_constructor_out) {}
}

SAFECPP_CONSTANT_TIME void good_rule_c_default_assignment_after_constructor() {
    nested_constructor_out = 1;
    consume_nested_default_after();
    if (nested_constructor_out) {}
}

}  // namespace crypto_cases
