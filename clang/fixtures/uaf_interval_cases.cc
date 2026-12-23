#include "safecpp/initialized_memory.h"
#include <cstring>
#include <span>

namespace interval_tests {
using Byte = unsigned char;
void emit(const Byte* data SAFECPP_READS, size_t count);

void sparse(bool flag) {
    SAFECPP_TRACK_INIT Byte data[16];
    std::memset(data + 4, 0, 4);
    std::memset(data, 0, 3);
    // expected-warning@+1 {{read of byte range not initialized on every path}}
    emit(data, 8);
    data[3] = 0;
    emit(data, 8);
    if (flag) std::memset(data + 8, 0, 8);
    else std::memset(data + 6, 0, 6);
    emit(data, 12);
    // expected-warning@+1 {{read of byte range not initialized on every path}}
    emit(data + 12, 1);
    std::memset(data + 16, 0, 0);
    emit(data + 16, 0);
    // expected-warning@+1 {{cannot prove access}}
    emit(data + 17, 0);
}

void copy() {
    SAFECPP_TRACK_INIT Byte a[12], b[12];
    std::memcpy(a, "abcd", 4);
    __builtin_memcpy(b + 2, a + 1, 3);
    emit(b + 2, 3);
    // expected-warning@+1 {{read of byte range not initialized on every path}}
    std::memcpy(b, a, 5);
    // A rejected copy cannot provide a proof.
    // expected-warning@+1 {{read of byte range not initialized on every path}}
    emit(b, 1);
    // expected-warning@+1 {{cannot prove memcpy ranges are disjoint}}
    std::memcpy(a + 1, a, 4);
    // expected-warning@+1 {{read of byte range not initialized on every path}}
    std::memmove(a + 1, a, 5);
    std::memmove(a + 1, a, 4);
    emit(a, 5);
    __builtin_memmove(a, a + 1, 4);
    std::memcpy(a + 5, a, 5);
    emit(a, 10);
}

void guarded(size_t n, size_t m, bool choose) {
    SAFECPP_TRACK_INIT Byte src[64];
    SAFECPP_TRACK_INIT Byte dst[80];
    if (n > sizeof(src)) return;
    if (choose) std::memset(src, 0, n);
    else __builtin_memset(src, 1, sizeof(src));
    std::memcpy(dst + 8, src, n);
    emit(dst + 8, n);
    if (n >= 4) emit(dst + 8, 4);
    // expected-warning@+1 {{read of byte range not initialized on every path}}
    emit(dst + 8, 1);
    if (m > n) return;
    emit(dst + 8, m);
    std::memmove(dst, dst + 8, m);
    emit(dst, m);
    // expected-warning@+1 {{read of byte range not initialized on every path}}
    emit(dst, n);
}

void signed_size(int n) {
    SAFECPP_TRACK_INIT Byte data[32];
    if (n > 32) return;
    // expected-warning@+1 {{cannot prove access}}
    std::memset(data, 0, n);
    if (n < 0) return;
    std::memset(data, 0, n);
    emit(data, n);
}

void spans(size_t n) {
    SAFECPP_TRACK_INIT Byte payload[64];
    auto src = std::span{payload}.first<16>();
    auto dst = std::span{payload}.last(16);
    __builtin_memset(src.data(), 0, src.size_bytes());
    std::memcpy(dst.data(), src.data(), src.size());
    emit(dst.data(), dst.size());
    // expected-warning@+1 {{cannot prove copy destination bounds}}
    std::memcpy(dst.data(), src.data(), n);
    if (n > dst.size()) return;
    std::memcpy(dst.data(), src.data(), n);
}

void loops(size_t n) {
    SAFECPP_TRACK_INIT Byte a[32], b[32];
    if (n > sizeof(a)) return;
    for (size_t i = 0; i < n; ++i) a[i] = 7;
    std::memcpy(b, a, n);
    emit(b, n);
    // expected-warning@+1 {{read of byte range not initialized on every path}}
    emit(b, sizeof(b));
}

void uncertain(const Byte* external, size_t n, bool flag) {
    SAFECPP_TRACK_INIT Byte data[8];
    // expected-warning@+1 {{cannot prove initialized copy source}}
    std::memcpy(data, external, 4);
    if (flag && n > sizeof(data)) return;
    // expected-warning@+1 {{cannot prove access}}
    std::memset(data, 0, n);
    // expected-warning@+1 {{cannot prove access}}
    auto* alias = std::memset(data, 0, 4);
}

size_t length();
void send_short(const Byte* data SAFECPP_READS, unsigned char n);
void local() {
    const size_t count = length();
    SAFECPP_TRACK_INIT Byte bytes[512];
    if (sizeof(bytes) < count) return;
    std::memset(bytes, 0, count);
    // expected-warning@+1 {{cannot prove access}}
    send_short(bytes, count);
    if (count <= 255) send_short(bytes, count);
}

void mutation(size_t n) {
    SAFECPP_TRACK_INIT Byte bytes[16];
    if (n > 16) return;
    // expected-warning@+1 {{cannot prove access}}
    std::memset(bytes, 0, n);
    n = 16;
    // expected-warning@+1 {{cannot prove access}}
    emit(bytes, n);
}

void different_paths(size_t n, bool choose) {
    SAFECPP_TRACK_INIT Byte data[64];
    if (choose) {
        if (n > 16) return;
        std::memset(data, 0, 16);
    } else {
        if (n > 32) return;
        std::memset(data, 0, n);
    }
    emit(data, n);
    // expected-warning@+1 {{read of byte range not initialized on every path}}
    emit(data, 17);
    // expected-warning@+1 {{cannot prove access}}
    std::memset(data + 33, 1, n);
}
}  // namespace interval_tests
