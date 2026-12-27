#include "safecpp/crypto_safety.h"

#include <stdio.h>
#include <stdlib.h>

using namespace safecpp;

namespace {

void expect(bool cond, const char* expr, int line) {
    if (!cond) {
        ::fprintf(stderr, "FAIL line %d: %s\n", line, expr);
        ::exit(1);
    }
}

#define EXPECT(expr) expect((expr), #expr, __LINE__)

struct MacTag {};

void test_constant_time_equal_raw_and_arrays() {
    const u8 a[8] = {1, 2, 3, 4, 5, 6, 7, 8};
    const u8 b[8] = {1, 2, 3, 4, 5, 6, 7, 8};
    const u8 c[8] = {1, 2, 3, 4, 5, 6, 7, 9};
    const u8 d[8] = {0, 2, 3, 4, 5, 6, 7, 8};

    EXPECT(constant_time_equal(a, b));
    EXPECT(!constant_time_equal(a, c));
    EXPECT(!constant_time_equal(a, d));
    EXPECT(constant_time_equal(a, b, sizeof(a)));
    EXPECT(!constant_time_equal(a, c, sizeof(a)));
    EXPECT(constant_time_equal(static_cast<const u8*>(nullptr),
                               static_cast<const u8*>(nullptr), 0));
    EXPECT(!constant_time_equal(static_cast<const u8*>(nullptr), b, sizeof(b)));
    EXPECT(!constant_time_equal(a, static_cast<const u8*>(nullptr), sizeof(a)));
    EXPECT(constant_time_equal(a, static_cast<const u8*>(nullptr), 0));
}

void test_constant_time_equal_wrappers() {
    const u8 k1[6] = {'s', 'e', 'c', 'r', 'e', 't'};
    const u8 k2[6] = {'s', 'e', 'c', 'r', 'e', 't'};
    const u8 k3[6] = {'s', 'e', 'c', 'r', 'e', 'X'};
    const u8 k4[4] = {'s', 'e', 'c', 'r'};

    sensitive_value<MacTag> sv1(k1);
    sensitive_value<MacTag> sv2(k2);
    sensitive_value<MacTag> sv3(k3);
    sensitive_value<MacTag> sv4(k4);
    EXPECT(constant_time_equal(sv1, sv2));
    EXPECT(!constant_time_equal(sv1, sv3));
    EXPECT(!constant_time_equal(sv1, sv4));

    secret_buffer<16> sb1, sb2, sb3, sb4;
    EXPECT(sb1.try_assign(k1, sizeof(k1)));
    EXPECT(sb2.try_assign(k2, sizeof(k2)));
    EXPECT(sb3.try_assign(k3, sizeof(k3)));
    EXPECT(sb4.try_assign(k4, sizeof(k4)));
    EXPECT(constant_time_equal(sb1, sb2));
    EXPECT(!constant_time_equal(sb1, sb3));
    EXPECT(!constant_time_equal(sb1, sb4));

    // Leading zeros with different lengths must still differ.
    const u8 z1[1] = {0};
    const u8 z2[2] = {0, 0};
    secret_buffer<8> sz1, sz2;
    EXPECT(sz1.try_assign(z1, sizeof(z1)));
    EXPECT(sz2.try_assign(z2, sizeof(z2)));
    EXPECT(!constant_time_equal(sz1, sz2));
}

void test_constant_time_is_zero() {
    const u8 zeros[8]{};
    const u8 nonzero_first[8] = {1, 0, 0, 0, 0, 0, 0, 0};
    const u8 nonzero_last[8] = {0, 0, 0, 0, 0, 0, 0, 0x80};

    EXPECT(constant_time_is_zero(zeros));
    EXPECT(!constant_time_is_zero(nonzero_first));
    EXPECT(!constant_time_is_zero(nonzero_last));
    EXPECT(constant_time_is_zero(static_cast<const u8*>(nullptr), 0));
    EXPECT(!constant_time_is_zero(static_cast<const u8*>(nullptr), 4));

    secret_buffer<8> empty_buf;
    EXPECT(constant_time_is_zero(empty_buf));
    secret_buffer<8> zero_len_buf;
    EXPECT(zero_len_buf.try_assign(zeros, 0));
    EXPECT(constant_time_is_zero(zero_len_buf));
    secret_buffer<8> one_zero_buf;
    EXPECT(one_zero_buf.try_assign(zeros, 1));
    EXPECT(!constant_time_is_zero(one_zero_buf));
    secret_buffer<8> nz_buf;
    EXPECT(nz_buf.try_assign(nonzero_last, sizeof(nonzero_last)));
    EXPECT(!constant_time_is_zero(nz_buf));
}

void test_constant_time_select() {
    EXPECT(constant_time_select(true, u8{0xAA}, u8{0x55}) == u8{0xAA});
    EXPECT(constant_time_select(false, u8{0xAA}, u8{0x55}) == u8{0x55});
    EXPECT(constant_time_select(true, u16{0x1234u}, u16{0xABCDu}) == u16{0x1234u});
    EXPECT(constant_time_select(false, u16{0x1234u}, u16{0xABCDu}) == u16{0xABCDu});
    EXPECT(constant_time_select(true, u32{0xDEADBEEFu}, u32{0u}) == u32{0xDEADBEEFu});
    EXPECT(constant_time_select(false, u32{0xDEADBEEFu}, u32{0u}) == u32{0u});
    EXPECT(constant_time_select(true, u64{0xFFFFFFFFFFFFFFFFULL}, u64{42ULL}) ==
           u64{0xFFFFFFFFFFFFFFFFULL});
    EXPECT(constant_time_select(false, u64{0xFFFFFFFFFFFFFFFFULL}, u64{42ULL}) == u64{42ULL});
}

struct KeyPair {
    u64 a;
    u64 b;
};

struct OverloadedAddrOf {
    u32 x;
    OverloadedAddrOf* operator&() = delete;
};

void test_secure_zero() {
    u8 buf[16];
    for (size_t i = 0; i < sizeof(buf); ++i) buf[i] = static_cast<u8>(i + 1);
    secure_zero(buf, sizeof(buf));
    EXPECT(constant_time_is_zero(buf));

    secure_zero(nullptr, 0);
    secure_zero(nullptr, 16);

    KeyPair kp{0x1122334455667788ULL, 0x99AABBCCDDEEFF00ULL};
    secure_zero_object(kp);
    EXPECT(kp.a == 0 && kp.b == 0);

    OverloadedAddrOf obj{0xCAFEBABEu};
    secure_zero_object(obj);
    EXPECT(obj.x == 0);

    u8 arr[8] = {1, 2, 3, 4, 5, 6, 7, 8};
    secure_zero_object(arr);
    EXPECT(constant_time_is_zero(arr));
}

}  // namespace

int main() {
    test_constant_time_equal_raw_and_arrays();
    test_constant_time_equal_wrappers();
    test_constant_time_is_zero();
    test_constant_time_select();
    test_secure_zero();
    return 0;
}
