#include "safecpp/linear_type.h"

#include <cstddef>

extern "C" {
struct FILE {
    int dummy;
};
struct DIR {
    int dummy;
};

int open(const char* path, int flags, ...);
int openat(int dirfd, const char* path, int flags, ...);
int creat(const char* path, unsigned mode);
int socket(int domain, int type, int protocol);
int accept(int sockfd, void* addr, unsigned* addrlen);
int accept4(int sockfd, void* addr, unsigned* addrlen, int flags);
int dup(int oldfd);
int dup2(int oldfd, int newfd);
int dup3(int oldfd, int newfd, int flags);
int epoll_create(int size);
int epoll_create1(int flags);
int eventfd(unsigned initval, int flags);
int timerfd_create(int clockid, int flags);
int signalfd(int fd, const void* mask, int flags);
int memfd_create(const char* name, unsigned flags);
int close(int fd);
long read(int fd, void* buf, size_t count);
long write(int fd, const void* buf, size_t count);

FILE* fopen(const char* path, const char* mode);
FILE* fdopen(int fd, const char* mode);
FILE* freopen(const char* path, const char* mode, FILE* stream);
FILE* tmpfile(void);
int fclose(FILE* stream);
int fgetc(FILE* stream);

FILE* popen(const char* cmd, const char* type);
int pclose(FILE* stream);

DIR* opendir(const char* name);
DIR* fdopendir(int fd);
int closedir(DIR* dirp);
void* readdir(DIR* dirp);

void* dlopen(const char* filename, int flags);
int dlclose(void* handle);
void* dlsym(void* handle, const char* symbol);

[[noreturn]] void fatal_trap(const char* msg);
}  // extern "C"

namespace std {
using ::FILE;
using ::fclose;
using ::fopen;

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
typename remove_reference<T>::type&& move(T&& x) noexcept {
    return static_cast<typename remove_reference<T>::type&&>(x);
}

template <typename T>
T&& forward(typename remove_reference<T>::type& x) noexcept {
    return static_cast<T&&>(x);
}

template <typename T>
T&& forward(typename remove_reference<T>::type&& x) noexcept {
    return static_cast<T&&>(x);
}

template <typename T>
T&& move_if_noexcept(T& x) noexcept {
    return static_cast<T&&>(x);
}

template <typename T>
const T& as_const(T& x) noexcept {
    return x;
}

template <typename T, typename U>
typename remove_reference<U>::type&& forward_like(U&& x) noexcept {
    return static_cast<typename remove_reference<U>::type&&>(x);
}

template <typename A, typename B>
struct pair {
    A first;
    B second;
    pair(A a, B b) : first(a), second(b) {}
};
}  // namespace std

// Custom user-annotated resources
struct GpuHandle {
    int id;
};
struct AudioHandle {
    int id;
};

SAFECPP_ACQUIRE_RESOURCE("gpu") GpuHandle* acquire_gpu();
void acquire_gpu_out(SAFECPP_ACQUIRE_RESOURCE("gpu") GpuHandle** out);
bool try_acquire_gpu_ref(SAFECPP_ACQUIRE_RESOURCE("gpu") GpuHandle*& out);
void release_gpu(SAFECPP_RELEASE_RESOURCE("gpu") GpuHandle* h);
void escape_gpu(SAFECPP_ESCAPE_RESOURCE("gpu") GpuHandle* h);
void use_gpu(GpuHandle* h);

SAFECPP_ACQUIRE_RESOURCE("audio") AudioHandle* acquire_audio();
void release_audio(SAFECPP_RELEASE_RESOURCE("audio") void* h);

SAFECPP_ACQUIRE_RESOURCE("custom_id") int acquire_custom_id();
void release_custom_id(SAFECPP_RELEASE_RESOURCE("custom_id") int id);

void escape_fd(SAFECPP_ESCAPE_RESOURCE("fd") int fd);
void escape_file(SAFECPP_ESCAPE_RESOURCE("FILE") FILE* f);

struct FileGuard {
    FILE* f;
    explicit FileGuard(FILE* p) : f(p) {}
    ~FileGuard() {
        if (f) fclose(f);
    }
};

struct GpuPool {
    SAFECPP_ACQUIRE_RESOURCE("gpu") GpuHandle* create();
    void destroy(SAFECPP_RELEASE_RESOURCE("gpu") GpuHandle* h);
};

// RAII wrapper (non-trivial destructor) -> escapes handle
struct FdGuard {
    int fd;
    explicit FdGuard(int f) : fd(f) {}
    ~FdGuard() {
        if (fd >= 0) close(fd);
    }
};

// RAII aggregate with a RAII member (also non-trivial destructor)
struct OuterGuard {
    FdGuard inner;
};

// Non-RAII reader (trivial destructor) -> does NOT escape handle
struct PlainFdReader {
    int fd;
    explicit PlainFdReader(int f) : fd(f) {}
    long peek(char* buf) const { return read(fd, buf, 1); }
};

struct FdHolder {
    int fd = -1;
};

struct FdFilePair {
    int fd;
    FILE* file;
};

struct OuterFdHolder {
    FdHolder inner;
    int tag;
};

struct RaiiHolderGuard {
    FdHolder h;
    explicit RaiiHolderGuard(FdHolder holder) : h(holder) {}
    ~RaiiHolderGuard() {
        if (h.fd >= 0) close(h.fd);
    }
};

struct CustomBoxHandle {
    int raw = -1;
    CustomBoxHandle() = default;
    CustomBoxHandle(const CustomBoxHandle&) = default;
    CustomBoxHandle& operator=(const CustomBoxHandle& other) {
        raw = other.raw;
        return *this;
    }
};

SAFECPP_ACQUIRE_RESOURCE("custom_box") CustomBoxHandle acquire_custom_box();
void release_custom_box(SAFECPP_RELEASE_RESOURCE("custom_box") CustomBoxHandle h);
void escape_holder(SAFECPP_ESCAPE_RESOURCE("holder") FdHolder h);
void inspect_holder(const FdHolder& h);
void do_log();

static FdHolder g_holder{-1};

struct CtorOwningFd {
    int fd;
    explicit CtorOwningFd(const char* p) : fd(open(p, 0)) {}
    ~CtorOwningFd() {
        if (fd >= 0) close(fd);
    }
};

template <typename F>
struct ScopeGuard {
    F fn;
    explicit ScopeGuard(F f) : fn(f) {}
    ~ScopeGuard() { fn(); }
};

template <typename F>
struct DeferAggregate {
    F fn;
    ~DeferAggregate() { fn(); }
};

template <typename F>
struct PlainCallableHolder {
    F fn;
};

template <typename F>
ScopeGuard<F> make_scope_guard(F f) {
    return ScopeGuard<F>(f);
}

template <typename F>
void invoke_callback(F&& f) {
    f();
}

template <typename F>
void enqueue_task(F&& f) {
    (void)f;
}

struct SimpleFunction {
    SimpleFunction() = default;
    template <typename F>
    SimpleFunction(F) {}
    template <typename F>
    SimpleFunction& operator=(F) {
        return *this;
    }
    ~SimpleFunction() {}
};

static int g_fd = -1;
static FILE* g_file = nullptr;

// ============================================================================
// 1. Clean (no warning) POSIX & C cases
// ============================================================================

void ok_open_guard_lt_zero() {
    int fd = open("a", 0);
    if (fd < 0) return;
    char buf[4];
    (void)read(fd, buf, sizeof(buf));
    close(fd);
}

void ok_open_guard_ge_zero() {
    int fd = open("a", 0);
    if (fd >= 0) {
        close(fd);
    }
}

void ok_open_guard_eq_neg1() {
    int fd = open("a", 0);
    if (fd == -1) return;
    close(fd);
}

void ok_open_guard_ne_neg1() {
    int fd = open("a", 0);
    if (fd != -1) {
        close(fd);
    }
}

void ok_open_assign_in_cond() {
    int fd = -1;
    if ((fd = open("a", 0)) < 0) return;
    close(fd);
}

void ok_open_if_init_stmt() {
    if (int fd = open("a", 0); fd >= 0) {
        close(fd);
    }
}

void ok_all_fd_acquirers(int base_fd) {
    int a = openat(base_fd, "x", 0);
    if (a >= 0) close(a);
    int b = creat("x", 0644);
    if (b >= 0) close(b);
    int c = socket(2, 1, 0);
    if (c >= 0) close(c);
    int d = accept(base_fd, nullptr, nullptr);
    if (d >= 0) close(d);
    int e = accept4(base_fd, nullptr, nullptr, 0);
    if (e >= 0) close(e);
    int f = dup(base_fd);
    if (f >= 0) close(f);
    int g = dup2(base_fd, 5);
    if (g >= 0) close(g);
    int h = dup3(base_fd, 6, 0);
    if (h >= 0) close(h);
    int i = epoll_create(1);
    if (i >= 0) close(i);
    int j = epoll_create1(0);
    if (j >= 0) close(j);
    int k = eventfd(0, 0);
    if (k >= 0) close(k);
    int l = timerfd_create(0, 0);
    if (l >= 0) close(l);
    int m = signalfd(-1, nullptr, 0);
    if (m >= 0) close(m);
    int n = memfd_create("m", 0);
    if (n >= 0) close(n);
}

void ok_fopen_guards() {
    FILE* f1 = fopen("a", "r");
    if (!f1) return;
    (void)fgetc(f1);
    fclose(f1);

    FILE* f2 = std::fopen("b", "r");
    if (f2 != nullptr) {
        std::fclose(f2);
    }

    if (FILE* f3 = fopen("c", "r")) {
        fclose(f3);
    }

    FILE* f4 = tmpfile();
    if (f4 == nullptr) return;
    fclose(f4);
}

void ok_fdopen_escapes_fd() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FILE* f = fdopen(fd, "r");
    if (!f) {
        close(fd);
        return;
    }
    fclose(f);
}

void ok_fdopen_if_else() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FILE* f = fdopen(fd, "r");
    if (f) {
        fclose(f);
    } else {
        close(fd);
    }
}

void ok_fdopen_bool_guard_and_cond_assign(bool cond) {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    FILE* f1 = fdopen(fd1, "r");
    bool ok = (f1 != nullptr);
    if (!ok) {
        close(fd1);
        return;
    }
    fclose(f1);

    int fd2 = open("b", 0);
    if (fd2 < 0) return;
    int fd2_alias = fd2;
    FILE* f2 = fdopen(fd2, "r");
    if (!f2) {
        close(fd2_alias);
        return;
    }
    fclose(f2);

    int fd3 = open("c", 0);
    if (fd3 < 0) return;
    FILE* f3 = nullptr;
    if (cond) {
        f3 = fdopen(fd3, "r");
    }
    if (f3) {
        fclose(f3);
    } else {
        close(fd3);
    }
}

void ok_fdopen_rebind_and_lifecycle(bool cond) {
    // Reassigning fd to a new descriptor after fdopen must not let fclose(f) close the new fd.
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    FILE* f1 = fdopen(fd1, "r");
    if (!f1) {
        close(fd1);
        return;
    }
    fd1 = open("b", 0);
    if (fd1 < 0) {
        fclose(f1);
        return;
    }
    fclose(f1);
    close(fd1);

    // Resetting fd to sentinel before fclose(f) is clean.
    int fd2 = open("a", 0);
    if (fd2 < 0) return;
    FILE* f2 = fdopen(fd2, "r");
    if (!f2) {
        close(fd2);
        return;
    }
    fd2 = -1;
    fclose(f2);

    // Reacquiring fd after fclose(f) is clean.
    int fd3 = open("a", 0);
    if (fd3 < 0) return;
    FILE* f3 = fdopen(fd3, "r");
    if (!f3) {
        close(fd3);
        return;
    }
    fclose(f3);
    fd3 = open("b", 0);
    if (fd3 >= 0) close(fd3);

    // Conditional fclose(f) + reset to nullptr followed by guarded fclose(f) has no false positive.
    int fd4 = open("a", 0);
    if (fd4 < 0) return;
    FILE* f4 = fdopen(fd4, "r");
    if (!f4) {
        close(fd4);
        return;
    }
    if (cond) {
        fclose(f4);
        f4 = nullptr;
    }
    if (f4) {
        fclose(f4);
    }

    // Reassigning fd after fdopendir must not let closedir(d) close the new fd.
    int fd5 = open(".", 0);
    if (fd5 < 0) return;
    DIR* d5 = fdopendir(fd5);
    if (!d5) {
        close(fd5);
        return;
    }
    fd5 = open("b", 0);
    if (fd5 < 0) {
        closedir(d5);
        return;
    }
    closedir(d5);
    close(fd5);

    // freopen after fdopen closes old fd and disassociates the reopened stream from it.
    int fd6 = open("a", 0);
    if (fd6 < 0) return;
    FILE* f6 = fdopen(fd6, "r");
    if (!f6) {
        close(fd6);
        return;
    }
    FILE* r6 = freopen("b", "r", f6);
    if (!r6) return;
    fclose(r6);

    // Adopted fd going out of scope before fclose(f) is clean.
    FILE* f7 = nullptr;
    {
        int fd7 = open("a", 0);
        if (fd7 < 0) return;
        f7 = fdopen(fd7, "r");
        if (!f7) {
            close(fd7);
            return;
        }
    }
    fclose(f7);
}

void ok_freopen_replaces_stream() {
    FILE* f = fopen("a", "r");
    if (!f) return;
    f = freopen("b", "r", f);
    if (!f) return;
    fclose(f);
}

void ok_freopen_alias_patterns(FILE* param_f) {
    // Closing original stream after successful freopen closes the reopened alias too.
    FILE* f1 = fopen("a", "r");
    if (!f1) return;
    FILE* r1 = freopen("b", "r", f1);
    if (!r1) return;
    fclose(f1);

    // Closing returned stream after successful freopen closes the original alias too.
    FILE* f2 = fopen("a", "r");
    if (!f2) return;
    FILE* r2 = freopen("b", "r", f2);
    if (!r2) return;
    fclose(r2);

    // Direct condition check: failure closes f3 (no leak), success keeps f3 open.
    FILE* f3 = fopen("a", "r");
    if (!f3) return;
    if (!freopen("b", "r", f3)) return;
    fclose(f3);

    // Discarded return value keeps f4 open and owned.
    FILE* f4 = fopen("a", "r");
    if (!f4) return;
    freopen("b", "r", f4);
    fclose(f4);

    // Chained freopen preserves alias identity back to f5.
    FILE* f5 = fopen("a", "r");
    if (!f5) return;
    FILE* r5a = freopen("b", "r", f5);
    if (!r5a) return;
    FILE* r5b = freopen("c", "r", r5a);
    if (!r5b) return;
    fclose(f5);

    // Borrowed parameter and global stream redirection do not create local leak obligations.
    freopen("b", "r", param_f);
    FILE* rp = freopen("c", "r", param_f);
    if (!rp) return;
    freopen("b", "r", g_file);

    // Temporary fopen consumed by freopen and stored into a local stream.
    FILE* ft = freopen("b", "r", fopen("a", "r"));
    if (ft) fclose(ft);
}

FILE* ok_return_freopen_direct() {
    FILE* f = fopen("a", "r");
    if (!f) return nullptr;
    return freopen("b", "r", f);
}

FILE* ok_return_freopen_null_path() {
    FILE* f = fopen("a", "r");
    if (!f) return nullptr;
    return freopen(nullptr, "rb", f);
}

FILE* ok_return_freopen_with_alias() {
    FILE* f = fopen("a", "r");
    if (!f) return nullptr;
    FILE* alias = f;
    (void)alias;
    return freopen("b", "r", f);
}

FILE* ok_return_freopen_field() {
    FdFilePair p{-1, fopen("a", "r")};
    if (!p.file) return nullptr;
    return freopen("b", "r", p.file);
}

FILE* ok_return_freopen_chained() {
    FILE* f = fopen("a", "r");
    if (!f) return nullptr;
    return freopen("c", "r", freopen("b", "r", f));
}

FdFilePair ok_return_freopen_in_init_list() {
    FILE* f = fopen("a", "r");
    if (!f) return FdFilePair{-1, nullptr};
    return FdFilePair{-1, freopen("b", "r", f)};
}

FILE* ok_return_freopen_comma_cast() {
    FILE* f = fopen("a", "r");
    if (!f) return nullptr;
    return (do_log(), static_cast<FILE*>(freopen("b", "r", f)));
}

FILE* ok_return_freopen_ternary_both_escape(bool cond) {
    FILE* f = fopen("a", "r");
    if (!f) return nullptr;
    return cond ? freopen("b", "r", f) : f;
}

FILE* ok_return_freopen_ternary_else_close(bool cond) {
    FILE* f = fopen("a", "r");
    if (!f) return nullptr;
    return cond ? freopen("b", "r", f) : (fclose(f), static_cast<FILE*>(nullptr));
}

FILE* ok_return_freopen_of_fdopen() {
    int fd = open("a", 0);
    if (fd < 0) return nullptr;
    FILE* f = fdopen(fd, "r");
    if (!f) {
        close(fd);
        return nullptr;
    }
    return freopen("b", "r", f);
}

FILE* ok_return_freopen_of_fopen() {
    return freopen("b", "r", fopen("a", "r"));
}

void ok_escape_freopen_global_raii_param() {
    FILE* f1 = fopen("a", "r");
    if (f1) {
        g_file = freopen("b", "r", f1);
    }

    FILE* f2 = fopen("c", "r");
    if (f2) {
        FileGuard guard(freopen("d", "r", f2));
        (void)guard;
    }

    FILE* f3 = fopen("e", "r");
    if (f3) {
        escape_file(freopen("f", "r", f3));
    }
}

void ok_fdopen_nested_acquire_noreturn_patterns(bool cond) {
    FILE* f1 = fdopen(open("a", 0), "r");
    if (!f1) fatal_trap("fdopen failed");
    fclose(f1);

    DIR* d1 = fdopendir(open(".", 0));
    if (!d1) fatal_trap("fdopendir failed");
    closedir(d1);

    for (int i = 0; i < 2; ++i) {
        FILE* fl = fdopen(open("a", 0), "r");
        if (!fl) fatal_trap("fdopen loop failed");
        fclose(fl);
    }

    FILE* fc = cond ? fdopen(open("a", 0), "r") : fopen("b", "r");
    if (!fc) fatal_trap("open failed");
    fclose(fc);

    FILE* fa = fdopen(open("a", 0), "r");
    FILE* fa2 = fa;
    fa = nullptr;
    if (!fa2) fatal_trap("fdopen alias failed");
    fclose(fa2);

    FILE* fr = fdopen(open("a", 0), "r");
    if (!fr) fatal_trap("fdopen before freopen failed");
    FILE* fr2 = freopen("b", "r", fr);
    if (fr2) fclose(fr2);

    FdFilePair p{-1, fdopen(open("a", 0), "r")};
    if (!p.file) fatal_trap("struct fdopen failed");
    fclose(p.file);

    if (FILE* fi = fdopen(open("a", 0), "r")) {
        fclose(fi);
    } else {
        fatal_trap("if-init fdopen failed");
    }

    int src = open("a", 0);
    if (src < 0) return;
    FILE* fd2 = fdopen(dup2(src, 110), "r");
    if (!fd2) {
        close(110);
        close(src);
        return;
    }
    fclose(fd2);
    close(src);
}

FILE* ok_fdopen_nested_open_return_after_noreturn() {
    FILE* f = fdopen(open("a", 0), "r");
    if (!f) fatal_trap("fdopen failed");
    return f;
}

void ok_signalfd_reconfig_patterns(int param_sfd, const void* mask1, const void* mask2) {
    // Discarded reconfiguration of an existing signalfd does not leak.
    int fd1 = signalfd(-1, mask1, 0);
    if (fd1 < 0) return;
    signalfd(fd1, mask2, 0);
    close(fd1);

    // Self-assigning reconfiguration result back to fd with a surviving alias closed on failure.
    int fd2 = signalfd(-1, mask1, 0);
    if (fd2 < 0) return;
    int fd2_saved = fd2;
    fd2 = signalfd(fd2, mask2, 0);
    if (fd2 < 0) {
        close(fd2_saved);
        return;
    }
    close(fd2);

    // Surviving alias where the self-assigned variable held Open ownership.
    int fd2_orig = signalfd(-1, mask1, 0);
    if (fd2_orig < 0) return;
    int fd2_copy = fd2_orig;
    fd2_copy = signalfd(fd2_copy, mask2, 0);
    if (fd2_copy < 0) {
        close(fd2_orig);
        return;
    }
    close(fd2_copy);

    // Separate return variable: close fd on failure, close return var on success.
    int fd3 = signalfd(-1, mask1, 0);
    if (fd3 < 0) return;
    int r3 = signalfd(fd3, mask2, 0);
    if (r3 < 0) {
        close(fd3);
        return;
    }
    close(r3);

    // Separate return variable: close original fd on success.
    int fd4 = signalfd(-1, mask1, 0);
    if (fd4 < 0) return;
    int r4 = signalfd(fd4, mask2, 0);
    if (r4 < 0) {
        close(fd4);
        return;
    }
    close(fd4);

    // Direct condition check on reconfiguration.
    int fd5 = signalfd(-1, mask1, 0);
    if (fd5 < 0) return;
    if (signalfd(fd5, mask2, 0) < 0) {
        close(fd5);
        return;
    }
    close(fd5);

    // Reconfiguring a borrowed parameter signalfd does not leak (even when self-assigned).
    signalfd(param_sfd, mask1, 0);
    int rp = signalfd(param_sfd, mask2, 0);
    if (rp < 0) return;
    param_sfd = signalfd(param_sfd, mask2, 0);
    if (param_sfd < 0) return;

    // Constant -1 variable still acquires a new signalfd.
    constexpr int kNewSignalFd = -1;
    int fd6 = signalfd(kNewSignalFd, mask1, 0);
    if (fd6 >= 0) close(fd6);
}

void ok_signalfd_reconfig_param_void(int fd, const void* m) {
    (void)signalfd(fd, m, 0);
    int alias = fd;
    (void)signalfd(alias, m, 0);
}

void ok_signalfd_nonconst_patterns(bool cond, const void* mask1, const void* mask2) {
    // Nonconstant local initialized to -1: acquires a new fd, closed cleanly.
    int fd1 = -1;
    fd1 = signalfd(fd1, mask1, 0);
    if (fd1 < 0) return;
    close(fd1);

    // Nonconstant local initialized to -1 stored into a separate return variable.
    int fd2 = -1;
    int r2 = signalfd(fd2, mask1, 0);
    if (r2 < 0) return;
    close(r2);

    // Discarded void-cast reconfiguration of an existing open signalfd stays clean.
    int fd3 = signalfd(-1, mask1, 0);
    if (fd3 < 0) return;
    (void)signalfd(fd3, mask2, 0);
    close(fd3);

    // Conditional existing-or--1 local stored into separate return var.
    int fd4 = -1;
    if (cond) {
        fd4 = signalfd(-1, mask1, 0);
        if (fd4 < 0) return;
    }
    int r4 = signalfd(fd4, mask2, 0);
    if (r4 < 0) {
        if (fd4 >= 0) close(fd4);
        return;
    }
    close(r4);

    // Conditional existing-or--1 local self-assigned with a surviving alias for failure.
    int fd5 = -1;
    if (cond) {
        fd5 = signalfd(-1, mask1, 0);
        if (fd5 < 0) return;
    }
    int saved5 = fd5;
    fd5 = signalfd(fd5, mask2, 0);
    if (fd5 < 0) {
        if (saved5 >= 0) close(saved5);
        return;
    }
    close(fd5);

    // Retry after failed signalfd(-1, ...) when fd is refined to < 0.
    int fd6 = signalfd(-1, mask1, 0);
    if (fd6 < 0) {
        fd6 = signalfd(fd6, mask2, 0);
        if (fd6 < 0) return;
    }
    close(fd6);
}

void ok_popen_pclose() {
    FILE* p = popen("ls", "r");
    if (!p) return;
    (void)fgetc(p);
    pclose(p);
}

void ok_dir_and_fdopendir() {
    DIR* d1 = opendir(".");
    if (!d1) return;
    (void)readdir(d1);
    closedir(d1);

    int fd = open(".", 0);
    if (fd < 0) return;
    DIR* d2 = fdopendir(fd);
    if (!d2) {
        close(fd);
        return;
    }
    closedir(d2);
}

void ok_dlopen_dlclose() {
    void* h = dlopen("libfoo.so", 1);
    if (!h) return;
    (void)dlsym(h, "sym");
    dlclose(h);
}

void ok_reset_after_close(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return;
    if (cond) {
        close(fd);
        fd = -1;
    }
    if (fd >= 0) {
        close(fd);
        fd = -1;
    }
    if (fd >= 0) {
        close(fd);
    }

    FILE* f = fopen("a", "r");
    if (!f) return;
    fclose(f);
    f = nullptr;
    if (f != nullptr) {
        fclose(f);
    }
}

void ok_reacquire_after_close() {
    int fd = open("a", 0);
    if (fd < 0) return;
    close(fd);
    fd = open("b", 0);
    if (fd < 0) return;
    close(fd);
}

void ok_loop_scoped_and_reacquire() {
    for (int i = 0; i < 3; ++i) {
        int fd = open("a", 0);
        if (fd < 0) continue;
        close(fd);
    }

    int fd = -1;
    for (int i = 0; i < 3; ++i) {
        if (fd >= 0) {
            close(fd);
            fd = -1;
        }
        fd = open("b", 0);
    }
    if (fd >= 0) close(fd);
}

void ok_goto_cleanup(bool cond) {
    int fd1 = -1;
    int fd2 = -1;
    fd1 = open("a", 0);
    if (fd1 < 0) goto cleanup;
    if (cond) goto cleanup;
    fd2 = open("b", 0);
    if (fd2 < 0) goto cleanup;
cleanup:
    if (fd2 >= 0) close(fd2);
    if (fd1 >= 0) close(fd1);
}

void ok_bool_guard_var() {
    int fd = open("a", 0);
    bool valid = (fd >= 0);
    if (!valid) return;
    close(fd);
}

void ok_local_alias_transfer() {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    int fd2 = fd1;
    close(fd2);
}

void ok_multi_alias_close_third() {
    int a = open("a", 0);
    if (a < 0) return;
    int b = a;
    int c = a;
    close(c);
}

void ok_multi_alias_after_src_reset() {
    int a = open("a", 0);
    if (a < 0) return;
    int b = a;
    int c = a;
    a = -1;
    close(c);
}

void ok_inner_scope_alias_close_outer() {
    int fd = open("a", 0);
    if (fd < 0) return;
    {
        int copy = fd;
        (void)copy;
    }
    close(fd);
}

void ok_nested_scope_alias_close_outer(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return;
    if (cond) {
        int b = fd;
        {
            int c = b;
            (void)c;
        }
    }
    close(fd);
}

void ok_alias_overwrite_close_outer() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int copy = fd;
    copy = -1;
    close(fd);
}

void ok_dup2_dup3_patterns() {
    int src = open("a", 0);
    if (src < 0) return;
    int dst = open("b", 0);
    if (dst < 0) {
        close(src);
        return;
    }
    // Discarded return value replaces open dst without overwrite leak or return-value leak.
    dup2(src, dst);
    dup3(src, dst, 0);
    // Self-assigning return value back to dst with a surviving alias closed on failure.
    int dst_saved = dst;
    dst = dup2(src, dst);
    if (dst < 0) {
        close(dst_saved);
        close(src);
        return;
    }
    close(dst);

    // Reopening a previously closed local dst via dup2 is valid.
    if (dup2(src, dst) >= 0) {
        close(dst);
    }

    // Duplicating onto stdio constants (0/1/2) does not leak.
    dup2(src, 1);
    dup3(src, 2, 0);
    if (dup2(src, 0) < 0) {
        close(src);
        return;
    }
    int r_std = dup2(src, 1);
    if (r_std < 0) {
        close(src);
        return;
    }

    // Assigning dup2(src, local_dst) aliases return value with dst.
    int dst2 = open("c", 0);
    if (dst2 < 0) {
        close(src);
        return;
    }
    int r_alias = dup2(src, dst2);
    if (r_alias < 0) {
        close(src);
        close(dst2);
        return;
    }
    close(r_alias);

    // Unowned local fd variable opened by dup2 and checked in condition.
    int dst3 = 7;
    if (dup2(src, dst3) < 0) {
        close(src);
        return;
    }
    close(dst3);
    close(src);
}

void ok_dup2_param_dst(int target_fd) {
    int src = open("a", 0);
    if (src < 0) return;
    dup2(src, target_fd);
    int r = dup3(src, target_fd, 0);
    if (r < 0) {
        close(src);
        return;
    }
    close(src);
}

void ok_dup2_dup3_failure_preservation(int src) {
    // Open dst closed on dup2 failure, closed via r or dst on success.
    int dst1 = open("a", 0);
    if (dst1 < 0) return;
    int r1 = dup2(src, dst1);
    if (r1 < 0) {
        close(dst1);
        return;
    }
    close(dst1);

    int dst2 = open("b", 0);
    if (dst2 < 0) return;
    int r2 = dup3(src, dst2, 0);
    if (r2 < 0) {
        close(dst2);
        return;
    }
    close(r2);

    // Direct condition check with open dst closed on failure.
    int dst3 = open("c", 0);
    if (dst3 < 0) return;
    if (dup2(src, dst3) < 0) {
        close(dst3);
        return;
    }
    close(dst3);

    // Unowned dst stays unowned on failure (no leak), becomes owned on success.
    int dst4 = 7;
    int r4 = dup2(src, dst4);
    if (r4 < 0) return;
    close(dst4);

    int dst5 = 8;
    int r5 = dup3(src, dst5, 0);
    if (r5 < 0) return;
    close(r5);

    // Previously closed dst stays closed on failure (no leak), reopened on success.
    int dst6 = open("d", 0);
    if (dst6 < 0) return;
    close(dst6);
    int r6 = dup2(src, dst6);
    if (r6 < 0) return;
    close(dst6);
}

void ok_dup2_dup3_self_assign_safe_patterns(int src, int param_dst) {
    // Surviving alias created after open: closed on failure, no overwrite diagnostic.
    int dst1 = open("a", 0);
    if (dst1 < 0) return;
    int saved1 = dst1;
    dst1 = dup2(src, dst1);
    if (dst1 < 0) {
        close(saved1);
        return;
    }
    close(dst1);

    // Surviving alias where self-assigned variable held Open ownership.
    int orig2 = open("b", 0);
    if (orig2 < 0) return;
    int dst2 = orig2;
    dst2 = dup3(src, dst2, 0);
    if (dst2 < 0) {
        close(orig2);
        return;
    }
    close(dst2);

    // Unowned destination before dup2: failure drops no open resource.
    int dst3 = 7;
    dst3 = dup2(src, dst3);
    if (dst3 < 0) return;
    close(dst3);

    // Previously closed destination before dup2: failure drops no open resource.
    int dst4 = open("c", 0);
    if (dst4 < 0) return;
    close(dst4);
    dst4 = dup2(src, dst4);
    if (dst4 < 0) return;
    close(dst4);

    // Borrowed parameter destination before dup2: failure drops no open resource.
    param_dst = dup2(src, param_dst);
    if (param_dst < 0) return;

    // Noreturn failure path does not leak.
    int dst5 = open("d", 0);
    if (dst5 < 0) return;
    dst5 = dup2(src, dst5);
    if (dst5 < 0) fatal_trap("dup2 failed");
    close(dst5);
}

void ok_dup2_dup3_const_nonstandard_patterns() {
    int src = open("a", 0);
    if (src < 0) return;

    // Discarded dup2/dup3 onto nonstandard constant fd released via close(const_fd).
    dup2(src, 100);
    close(100);
    dup3(src, 101, 0);
    close(101);

    // Direct condition check on constant nonstandard destination.
    if (dup2(src, 102) < 0) {
        close(src);
        return;
    }
    close(102);

    if (dup3(src, 103, 0) >= 0) {
        close(103);
    }

    // Assigned return value closed via return var or via constant fd number.
    int d1 = dup2(src, 104);
    if (d1 >= 0) close(d1);

    int d2 = dup2(src, 105);
    if (d2 >= 0) close(105);

    // Atomic replacement of already-open constant fd and reopening of closed constant fd.
    dup2(src, 106);
    dup2(src, 106);
    close(106);

    dup2(src, 107);
    close(107);
    dup2(src, 107);
    close(107);

    // Constexpr nonstandard destination matched across dup2 and close.
    constexpr int kTargetFd = 108;
    dup2(src, kTargetFd);
    close(kTargetFd);

    // Self-duplication dup2(109, 109) / dup3(109, 109, 0) is a no-op / EINVAL.
    dup2(109, 109);
    dup3(109, 109, 0);
    int r_noop = dup2(109, 109);
    (void)r_noop;

    // Standard stdio descriptors 0/1/2 remain exempt.
    dup2(src, 0);
    dup2(src, 1);
    dup2(src, 2);
    dup3(src, 1, 0);

    // Adopting a duplicated constant fd into FILE* via fdopen.
    dup2(src, 110);
    FILE* f = fdopen(110, "r");
    if (!f) {
        close(110);
        close(src);
        return;
    }
    fclose(f);
    close(src);
}

int ok_dup2_const_return_call(int src) {
    return dup2(src, 111);
}

int ok_dup2_const_return_num(int src) {
    dup2(src, 112);
    return 112;
}

int ok_dup2_local_return_call(int src) {
    int dst = 100;
    return dup2(src, dst);
}

int ok_dup3_local_return_call(int src) {
    int dst = 100;
    return dup3(src, dst, 0);
}

int ok_dup2_field_return_call(int src) {
    FdHolder h{100};
    return dup2(src, h.fd);
}

int ok_dup2_local_return_ternary(int src, bool cond) {
    int dst = 100;
    return cond ? dup2(src, dst) : -1;
}

FdFilePair ok_dup2_local_return_init_list(int src) {
    int dst = 100;
    return FdFilePair{dup2(src, dst), nullptr};
}

void ok_dup2_local_escape_contexts(int src, int* out) {
    int dst1 = 100;
    g_fd = dup2(src, dst1);

    int dst2 = 101;
    *out = dup2(src, dst2);

    int dst3 = 102;
    FdGuard g(dup2(src, dst3));
    (void)g;

    int dst4 = 103;
    escape_fd(dup2(src, dst4));
}

int ok_dup2_closed_local_return_call(int src) {
    int dst = open("a", 0);
    if (dst < 0) return -1;
    close(dst);
    return dup2(src, dst);
}

void ok_dup2_borrowed_param_self_alias(int fd) {
    int copy = fd;
    dup2(fd, copy);
}

void ok_dup3_borrowed_param_self_alias(int fd) {
    int copy = fd;
    dup3(fd, copy, 0);
}

void ok_dup2_borrowed_param_other_alias(int fd, int other) {
    int copy = other;
    dup2(fd, copy);
}

void ok_dup2_borrowed_param_field_alias(int src, FdHolder h) {
    int copy = h.fd;
    dup2(src, copy);
}

void ok_dup2_local_self_dup() {
    int dst = 100;
    dup2(dst, dst);
    dup3(dst, dst, 0);
}

void ok_dup2_owned_self_alias_closed() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int copy = fd;
    dup2(fd, copy);
    close(fd);
}

int ok_dup2_owned_self_alias_returned() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    int copy = fd;
    return dup2(fd, copy);
}

void ok_unevaluated() {
    (void)sizeof(open("a", 0));
    using T = decltype(fopen("a", "r"));
    (void)sizeof(T);
}

void ok_noreturn_trap_path(bool fatal) {
    int fd = open("a", 0);
    if (fd < 0) return;
    if (fatal) fatal_trap("fatal");
    close(fd);
}

void ok_noreturn_unconditional() {
    int fd = open("a", 0);
    if (fd < 0) return;
    fatal_trap("always fatal");
}

void ok_cond_assign_same_var(bool choose) {
    int fd = open("a", 0);
    if (fd < 0) return;
    int b = choose ? fd : fd;
    close(b);
}

void ok_cond_assign_alias(bool choose) {
    int a = open("a", 0);
    if (a < 0) return;
    int alias_of_a = a;
    int b = choose ? a : alias_of_a;
    close(b);
}

void ok_param_reassigned_and_closed(int fd) {
    fd = open("a", 0);
    if (fd < 0) return;
    close(fd);
}

void ok_param_borrow(int fd) {
    char buf[4];
    (void)read(fd, buf, sizeof(buf));
}

void ok_param_borrowed_close_and_release(int fd, GpuHandle* h) {
    close(fd);
    release_gpu(h);
}

void ok_chained_assign_close_outer() {
    int a;
    int b = (a = open("a", 0));
    if (b < 0) return;
    close(b);
}

void ok_chained_assign_close_inner() {
    int a;
    int b = (a = open("a", 0));
    if (b < 0) return;
    close(a);
}

void ok_chained_assign_from_var() {
    int c = open("a", 0);
    if (c < 0) return;
    int a = -1;
    int b = (a = c);
    close(b);
}

void ok_chained_assign_via_ref() {
    int a = -1;
    int& ref = a;
    int b = (ref = open("a", 0));
    if (b < 0) return;
    close(b);
}

void ok_chained_assign_escaping_global() {
    int b = (g_fd = open("a", 0));
    (void)b;
}

void ok_local_ref_close() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int& ref = fd;
    close(ref);
}

void ok_local_const_ref_close() {
    int fd = open("a", 0);
    if (fd < 0) return;
    const int& cref = fd;
    close(cref);
}

void ok_local_chained_ref_close() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int& ref = fd;
    int& ref2 = ref;
    close(ref2);
}

void ok_local_ref_guard_and_close() {
    int fd = open("a", 0);
    int& ref = fd;
    if (ref < 0) return;
    close(ref);
}

int ok_local_ref_return() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    int& ref = fd;
    return ref;
}

void ok_local_ref_cond_non_aliasing(bool cond) {
    int a = open("a", 0);
    if (a < 0) return;
    int b = open("b", 0);
    if (b < 0) {
        close(a);
        return;
    }
    int& r = cond ? a : b;
    (void)r;
    close(a);
    close(b);
}

void ok_local_ref_cond_same_var(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return;
    int& r = cond ? fd : fd;
    close(r);
}

void ok_local_ref_to_global() {
    int& r = g_fd;
    r = open("a", 0);
}

void ok_local_ref_to_out_param(int& p) {
    int& r = p;
    r = open("a", 0);
}

void out_ref_param_still_escapes(int& p) {
    p = open("a", 0);
}

void ok_local_ptr_ref_guard_and_close() {
    FILE* f = fopen("a", "r");
    FILE*& ref = f;
    if (!ref) return;
    fclose(ref);
}

void ok_rvalue_ref_to_temp_copy() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int&& r = int(fd);
    r = -1;
    close(fd);
}

void ok_local_ref_cond_assign_open(bool cond) {
    int a = -1;
    int b = -1;
    int& r = cond ? a : b;
    r = open("a", 0);
    if (r < 0) return;
    close(r);
}

// ============================================================================
// 2. Clean (no warning) Escape cases
// ============================================================================

int ok_escape_return() {
    int fd = open("a", 0);
    return fd;
}

FdHolder ok_escape_return_struct() {
    int fd = open("a", 0);
    return FdHolder{fd};
}

int ok_escape_return_ternary_same(bool choose) {
    int a = open("a", 0);
    if (a < 0) return -1;
    return choose ? a : a;
}

int ok_escape_return_ternary_alias(bool choose) {
    int a = open("a", 0);
    if (a < 0) return -1;
    int alias = a;
    return choose ? a : alias;
}

int ok_escape_return_ternary_guarded() {
    int a = open("a", 0);
    return (a >= 0) ? a : -1;
}

int ok_escape_return_ternary_close_other(bool choose) {
    int a = open("a", 0);
    if (a < 0) return -1;
    int b = open("b", 0);
    if (b < 0) {
        close(a);
        return -1;
    }
    return choose ? (close(b), a) : (close(a), b);
}

int ok_escape_return_if_else_close_other(bool choose) {
    int a = open("a", 0);
    if (a < 0) return -1;
    int b = open("b", 0);
    if (b < 0) {
        close(a);
        return -1;
    }
    if (choose) {
        close(b);
        return a;
    }
    close(a);
    return b;
}

void ok_escape_global_ternary_same(bool choose) {
    int a = open("a", 0);
    if (a < 0) return;
    g_fd = choose ? a : a;
}

void ok_escape_global_and_static() {
    int fd = open("a", 0);
    g_fd = fd;

    FILE* f = fopen("a", "r");
    g_file = f;

    static int s_fd = -1;
    int fd2 = open("b", 0);
    s_fd = fd2;
}

void ok_escape_field_out_array(FdHolder& holder, int* out_ptr, int& out_ref, int arr[2]) {
    int f1 = open("1", 0);
    holder.fd = f1;

    int f2 = open("2", 0);
    *out_ptr = f2;

    int f3 = open("3", 0);
    out_ref = f3;

    int f4 = open("4", 0);
    arr[0] = f4;
}

void ok_escape_out_ref_direct(int& fd) {
    fd = open("a", 0);
}

void ok_escape_annotation() {
    int fd = open("a", 0);
    if (fd < 0) return;
    escape_fd(fd);
}

void ok_escape_raii_class() {
    int fd1 = open("a", 0);
    FdGuard g1(fd1);

    int fd2 = open("b", 0);
    FdGuard g2{fd2};

    FdGuard g3(open("c", 0));

    int fd4 = open("d", 0);
    OuterGuard og{FdGuard(fd4)};
}

void ok_lambda_ref_observer_then_close() {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    auto observer = [&fd1] { return fd1; };
    (void)observer();
    close(fd1);

    int fd2 = open("b", 0);
    if (fd2 < 0) return;
    char buf[4];
    auto reader = [&] { return read(fd2, buf, sizeof(buf)); };
    (void)reader();
    close(fd2);

    int fd3 = open("c", 0);
    if (fd3 < 0) return;
    auto init_obs = [&r = fd3] { return r; };
    (void)init_obs();
    close(fd3);
}

void ok_lambda_ref_closer_invoked() {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    auto cleanup1 = [&fd1] { close(fd1); };
    cleanup1();

    int fd2 = open("b", 0);
    if (fd2 < 0) return;
    [&fd2] { close(fd2); }();

    int fd3 = open("c", 0);
    if (fd3 < 0) return;
    auto cleanup3 = [&r = fd3] { close(r); };
    cleanup3();

    int fd4 = open("d", 0);
    if (fd4 < 0) return;
    auto cleanup4 = [&fd4] { close(fd4); };
    auto copy4 = cleanup4;
    copy4();

    int fd5 = open("e", 0);
    if (fd5 < 0) return;
    auto cleanup5 = [&fd5] { close(fd5); };
    auto& ref5 = cleanup5;
    ref5();

    int fd6 = open("f", 0);
    if (fd6 < 0) return;
    auto cleanup6 = [&fd6] { close(fd6); };
    cleanup6.operator()();

    int fd7 = open("g", 0);
    if (fd7 < 0) return;
    auto cleanup7 = [&fd7] {
        int tmp = fd7;
        fd7 = -1;
        if (tmp >= 0) close(tmp);
    };
    cleanup7();

    int fd8 = open("h", 0);
    if (fd8 < 0) return;
    auto generic_closer = [&fd8](auto) { close(fd8); };
    generic_closer(1);

    int fd9 = open("i", 0);
    if (fd9 < 0) return;
    auto stash = [&fd9] { g_fd = fd9; };
    stash();

    int fd10 = open("j", 0);
    if (fd10 < 0) return;
    auto guard_adopt = [&fd10] { FdGuard g(fd10); };
    guard_adopt();

    GpuHandle* h = acquire_gpu();
    if (!h) return;
    auto gpu_closer = [&h] { release_gpu(h); };
    gpu_closer();
}

void ok_lambda_ref_scope_guard_and_defer(bool cond) {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    ScopeGuard g1([&fd1] { close(fd1); });

    int fd2 = open("b", 0);
    if (fd2 < 0) return;
    auto cleanup2 = [&fd2] {
        if (fd2 >= 0) close(fd2);
    };
    ScopeGuard g2(cleanup2);

    int fd3 = open("c", 0);
    if (fd3 < 0) return;
    DeferAggregate d3{[&fd3] { close(fd3); }};

    int fd4 = open("d", 0);
    if (fd4 < 0) return;
    auto g4 = make_scope_guard([&fd4] { close(fd4); });

    int fd5 = open("e", 0);
    if (fd5 < 0) return;
    invoke_callback([&fd5] { close(fd5); });

    int fd6 = open("f", 0);
    if (fd6 < 0) return;
    SimpleFunction fn6([&fd6] { close(fd6); });

    int fd7 = open("g", 0);
    if (fd7 < 0) return;
    SimpleFunction fn7;
    fn7 = [&fd7] { close(fd7); };

    // ScopeGuard declared before open() releases fd on scope exit.
    int fd8 = -1;
    ScopeGuard g8([&fd8] {
        if (fd8 >= 0) close(fd8);
    });
    fd8 = open("h", 0);
    if (fd8 < 0) return;

    // ScopeGuard paired with manual early close + sentinel reset.
    int fd9 = open("i", 0);
    if (fd9 < 0) return;
    ScopeGuard g9([&fd9] {
        if (fd9 >= 0) close(fd9);
    });
    if (cond) return;
    close(fd9);
    fd9 = -1;

    // Non-RAII holder invoked explicitly.
    int fd10 = open("j", 0);
    if (fd10 < 0) return;
    auto cleanup10 = [&fd10] { close(fd10); };
    PlainCallableHolder holder10{cleanup10};
    holder10.fn();
}

int ok_lambda_ref_return_observer_call(bool cond) {
    int fd1 = open("a", 0);
    if (fd1 < 0) return -1;
    auto observer1 = [&fd1] { return fd1; };
    if (cond) return observer1();
    close(fd1);

    int fd2 = open("b", 0);
    if (fd2 < 0) return -1;
    return [&fd2] { return fd2; }();
}

int ok_lambda_ref_return_cond(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    auto obs = [&fd] { return fd; };
    return cond ? obs() : fd;
}

void ok_lambda_ref_nested_and_local_ref_closer() {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    int& r1 = fd1;
    auto cleanup1 = [&r1] { close(r1); };
    cleanup1();

    int fd2 = open("b", 0);
    if (fd2 < 0) return;
    auto outer = [&fd2] {
        auto inner = [&fd2] { close(fd2); };
        inner();
    };
    outer();

    int fd3 = open("c", 0);
    if (fd3 < 0) return;
    auto cleanup3 = [&fd3] { close(fd3); };
    auto wrapper3 = [&cleanup3] { cleanup3(); };
    wrapper3();

    int fd4 = open("d", 0);
    if (fd4 < 0) return;
    auto cleanup4 = [&fd4] { close(fd4); };
    ScopeGuard g4([&cleanup4] { cleanup4(); });

    int fd5 = open("e", 0);
    if (fd5 < 0) return;
    auto cleanup5 = [&fd5] { close(fd5); };
    auto wrapper5 = [cleanup5] { cleanup5(); };
    wrapper5();
}

void ok_lambda_by_value_ownership_transfer() {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    auto worker1 = [fd1] { close(fd1); };
    enqueue_task(worker1);

    int fd2 = open("b", 0);
    if (fd2 < 0) return;
    enqueue_task([=] { close(fd2); });

    int fd3 = open("c", 0);
    if (fd3 < 0) return;
    enqueue_task([f = fd3] { close(f); });

    // By-value capture allows resetting/reusing local handle variable afterwards.
    int fd4 = open("d", 0);
    if (fd4 < 0) return;
    auto task4 = [fd4] { close(fd4); };
    fd4 = -1;
    enqueue_task(task4);

    int fd5 = open("e", 0);
    if (fd5 < 0) return;
    auto closer5 = [fd5] { close(fd5); };
    fd5 = open("f", 0);
    if (fd5 < 0) {
        closer5();
        return;
    }
    closer5();
    close(fd5);
}

// ============================================================================
// 3. Clean (no warning) Custom annotation cases
// ============================================================================

void ok_custom_annotations(GpuPool& pool) {
    GpuHandle* h1 = acquire_gpu();
    if (!h1) return;
    use_gpu(h1);
    release_gpu(h1);

    GpuHandle* h2 = nullptr;
    acquire_gpu_out(&h2);
    if (!h2) return;
    release_gpu(h2);

    GpuHandle* h3 = nullptr;
    if (!try_acquire_gpu_ref(h3)) return;
    release_gpu(h3);

    GpuHandle* h4 = acquire_gpu();
    if (!h4) return;
    escape_gpu(h4);

    GpuHandle* h5 = pool.create();
    if (!h5) return;
    pool.destroy(h5);

    int cid = acquire_custom_id();
    if (cid == 0) return;
    release_custom_id(cid);
}

template <typename T>
void ok_template_fn(T) {
    int fd = open("tmpl", 0);
    if (fd < 0) return;
    close(fd);
}

// ============================================================================
// 4. Leak diagnostics ("resource handle leaked without release")
// ============================================================================

void bad_leak_fd() {
    int fd = open("a", 0);
    if (fd < 0) return;
}  // expected-warning {{resource handle leaked without release}}

void bad_leak_file() {
    FILE* f = fopen("a", "r");
    if (!f) return;
}  // expected-warning {{resource handle leaked without release}}

void bad_leak_popen() {
    FILE* p = popen("ls", "r");
    if (!p) return;
}  // expected-warning {{resource handle leaked without release}}

void bad_leak_dir() {
    DIR* d = opendir(".");
    if (!d) return;
}  // expected-warning {{resource handle leaked without release}}

void bad_leak_dl() {
    void* h = dlopen("libfoo.so", 1);
    if (!h) return;
}  // expected-warning {{resource handle leaked without release}}

void bad_leak_custom_and_out_param() {
    GpuHandle* h1 = acquire_gpu();
    if (!h1) return;
    GpuHandle* h2 = nullptr;
    acquire_gpu_out(&h2);
    if (!h2) return;  // expected-warning {{resource handle leaked without release}}
    release_gpu(h1);
}  // expected-warning {{resource handle leaked without release}}

int bad_leak_early_return(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    if (cond) return -2;  // expected-warning {{resource handle leaked without release}}
    close(fd);
    return 0;
}

void bad_leak_one_branch(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return;
    if (cond) {
        close(fd);
    }
}  // expected-warning {{resource handle leaked without release}}

long bad_leak_return_read_not_escape() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    char buf[4];
    return read(fd, buf, sizeof(buf));  // expected-warning {{resource handle leaked without release}}
}

void bad_leak_in_loop() {
    for (int i = 0; i < 3; ++i) {
        int fd = open("a", 0);
        if (fd < 0) continue;
    }  // expected-warning {{resource handle leaked without release}}
}

void bad_leak_discarded_call() {
    open("a", 0);  // expected-warning {{resource handle leaked without release}}
}

void bad_leak_trivial_wrapper_not_raii() {
    int fd = open("a", 0);
    if (fd < 0) return;
    PlainFdReader r(fd);
    char c;
    (void)r.peek(&c);
}  // expected-warning {{resource handle leaked without release}}

template <typename T>
void bad_template_leak(T) {
    int fd = open("t", 0);
    if (fd < 0) return;
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_leak() {
    auto fn = []() {
        int fd = open("lam", 0);
        if (fd < 0) return;
    };  // expected-warning {{resource handle leaked without release}}
    fn();

    auto gen = [](auto) {
        int fd = open("gen_lam", 0);
        if (fd < 0) return;
    };  // expected-warning {{resource handle leaked without release}}
    gen(1);
    gen(2.0);
}

void bad_lambda_ref_observer_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto observer = [&fd] { return fd; };
    (void)observer;
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_observer_invoked_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto observer = [&fd] { return fd; };
    (void)observer();
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_default_reader_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    char buf[4];
    auto reader = [&] { return read(fd, buf, sizeof(buf)); };
    (void)reader();
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_init_capture_observer_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto observer = [&r = fd] { return r; };
    (void)observer();
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_local_ref_observer_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int& r = fd;
    auto observer = [&r] { return r; };
    (void)observer();
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_observer_in_scope_guard_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    ScopeGuard g([&fd] { return fd; });
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_observer_in_callback_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    invoke_callback([&fd] {
        char buf[4];
        return read(fd, buf, sizeof(buf));
    });
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_closer_uninvoked_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto cleanup = [&fd] { close(fd); };
    (void)cleanup;
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_closer_copy_uninvoked_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto cleanup = [&fd] { close(fd); };
    auto copy = cleanup;
    PlainCallableHolder holder{copy};
    (void)holder;
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_closer_conditional_invoke_leak(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto cleanup = [&fd] { close(fd); };
    if (cond) {
        cleanup();
    }
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_reopen_after_closer_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto cleanup = [&fd] { close(fd); };
    cleanup();
    fd = open("b", 0);
    if (fd < 0) return;
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_mixed_captures_one_observed_leak() {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    int fd2 = open("b", 0);
    if (fd2 < 0) {
        close(fd1);
        return;
    }
    auto fn = [&fd1, &fd2] {
        (void)fd1;
        close(fd2);
    };
    fn();
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_overwrite_before_closer_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto cleanup = [&fd] {
        if (fd >= 0) close(fd);
    };
    fd = -1;  // expected-warning {{overwriting open resource handle leaks previous resource}}
    cleanup();
}

void bad_lambda_ref_generic_observer_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto obs = [&fd](auto x) { return fd + x; };
    (void)obs(1);
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_generic_closer_uninvoked_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto cleanup = [&fd](auto) { close(fd); };
    (void)cleanup;
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_unevaluated_close_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto fake = [&fd] { return sizeof(close(fd)); };
    (void)fake();
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_file_observer_leak() {
    FILE* f = fopen("a", "r");
    if (!f) return;
    auto obs_f = [&f] { return fgetc(f); };
    (void)obs_f();
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_custom_observer_leak() {
    GpuHandle* h = acquire_gpu();
    if (!h) return;
    ScopeGuard g([&h] { use_gpu(h); });
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_reassign_only_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto reset_only = [&fd] { fd = -1; };
    reset_only();
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_nested_observer_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto outer = [&fd] {
        auto inner = [&fd] { return fd; };
        return inner();
    };
    (void)outer();
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_composed_closer_uninvoked_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto cleanup = [&fd] { close(fd); };
    auto wrapper = [&cleanup] { cleanup(); };
    (void)wrapper;
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_composed_observer_in_scope_guard_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto observer = [&fd] { return fd; };
    ScopeGuard g([&observer] { (void)observer(); });
}  // expected-warning {{resource handle leaked without release}}

int bad_lambda_ref_return_cond_leak(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    auto obs = [&fd] { return fd; };
    return cond ? obs() : -1;  // expected-warning {{resource handle leaked without release}}
}

void bad_lambda_ref_scope_guard_closes_one_leaks_other() {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    int fd2 = open("b", 0);
    if (fd2 < 0) {
        close(fd1);
        return;
    }
    ScopeGuard g([&fd1, &fd2] {
        (void)fd1;
        close(fd2);
    });
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_ref_scope_guard_ended_before_open_leak() {
    int fd = -1;
    {
        ScopeGuard g([&fd] {
            if (fd >= 0) close(fd);
        });
    }
    fd = open("a", 0);
    if (fd < 0) return;
}  // expected-warning {{resource handle leaked without release}}

void bad_lambda_by_value_capture_after_close_uac() {
    int fd = open("a", 0);
    if (fd < 0) return;
    close(fd);
    auto f = [fd] { return fd; };  // expected-warning {{use of resource handle after close/release}}
    (void)f;
}

void bad_wrong_fd_truthy_guard() {
    int fd = open("a", 0);
    if (!fd) return;  // expected-warning {{resource handle leaked without release}}
    close(fd);
}

void bad_fdopen_fail_leaks_fd() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FILE* f = fdopen(fd, "r");
    if (!f) return;  // expected-warning {{resource handle leaked without release}}
    fclose(f);
}

void bad_fdopendir_fail_leaks_fd() {
    int fd = open(".", 0);
    if (fd < 0) return;
    DIR* d = fdopendir(fd);
    if (!d) return;  // expected-warning {{resource handle leaked without release}}
    closedir(d);
}

void bad_fdopen_if_only_leaks_fd() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FILE* f = fdopen(fd, "r");
    if (f) {
        fclose(f);
    }
}  // expected-warning {{resource handle leaked without release}}

void bad_dup2_leak_dst() {
    int src = open("a", 0);
    if (src < 0) return;
    int dst = 7;
    if (dup2(src, dst) < 0) {
        close(src);
        return;
    }
    close(src);
}  // expected-warning {{resource handle leaked without release}}

void bad_dup2_leak_open_dst_discarded() {
    int src = open("a", 0);
    if (src < 0) return;
    int dst = open("b", 0);
    if (dst < 0) {
        close(src);
        return;
    }
    dup2(src, dst);
    close(src);
}  // expected-warning {{resource handle leaked without release}}

void bad_dup2_leak_non_stdio_const_ret() {
    int src = open("a", 0);
    if (src < 0) return;
    int g = dup2(src, 5);
    if (g < 0) {
        close(src);
        return;
    }
    close(src);
}  // expected-warning {{resource handle leaked without release}}

void bad_dup2_fail_leaks_open_dst(int src) {
    int dst = open("a", 0);
    if (dst < 0) return;
    int r = dup2(src, dst);
    if (r < 0) return;  // expected-warning {{resource handle leaked without release}}
    close(dst);
}

void bad_dup3_fail_leaks_open_dst(int src) {
    int dst = open("a", 0);
    if (dst < 0) return;
    int r = dup3(src, dst, 0);
    if (r < 0) return;  // expected-warning {{resource handle leaked without release}}
    close(dst);
}

void bad_dup2_fail_ge_zero_leaks_open_dst(int src) {
    int dst = open("a", 0);
    if (dst < 0) return;
    int r = dup2(src, dst);
    if (r >= 0) {
        close(r);
    }
}  // expected-warning {{resource handle leaked without release}}

void bad_dup2_direct_cond_fail_leaks_open_dst(int src) {
    int dst = open("a", 0);
    if (dst < 0) return;
    if (dup2(src, dst) < 0) return;  // expected-warning {{resource handle leaked without release}}
    close(dst);
}

void bad_dup2_assign_in_cond_fail_leaks_open_dst(int src) {
    int dst = open("a", 0);
    if (dst < 0) return;
    int r = -1;
    if ((r = dup2(src, dst)) < 0) return;  // expected-warning {{resource handle leaked without release}}
    close(r);
}

void bad_dup2_fail_close_ret_still_leaks_dst(int src) {
    int dst = open("a", 0);
    if (dst < 0) return;
    int r = dup2(src, dst);
    if (r < 0) {
        close(r);
        return;  // expected-warning {{resource handle leaked without release}}
    }
    close(r);
}

void bad_signalfd_neg1_leak(const void* mask) {
    int fd = signalfd(-1, mask, 0);
    if (fd < 0) return;
}  // expected-warning {{resource handle leaked without release}}

void bad_signalfd_neg1_discarded(const void* mask) {
    signalfd(-1, mask, 0);  // expected-warning {{resource handle leaked without release}}
}

void bad_signalfd_reconfig_discarded_still_leaks_fd(const void* mask1, const void* mask2) {
    int fd = signalfd(-1, mask1, 0);
    if (fd < 0) return;
    signalfd(fd, mask2, 0);
}  // expected-warning {{resource handle leaked without release}}

void bad_signalfd_reconfig_fail_leaks_fd(const void* mask1, const void* mask2) {
    int fd = signalfd(-1, mask1, 0);
    if (fd < 0) return;
    int r = signalfd(fd, mask2, 0);
    if (r < 0) return;  // expected-warning {{resource handle leaked without release}}
    close(fd);
}

void bad_signalfd_reconfig_direct_cond_fail_leaks_fd(const void* mask1, const void* mask2) {
    int fd = signalfd(-1, mask1, 0);
    if (fd < 0) return;
    if (signalfd(fd, mask2, 0) < 0) return;  // expected-warning {{resource handle leaked without release}}
    close(fd);
}

void bad_dup2_self_assign_fail_leaks_saved_alias(int src) {
    int dst = open("a", 0);
    if (dst < 0) return;
    int saved = dst;
    dst = dup2(src, dst);
    if (dst < 0) return;  // expected-warning {{resource handle leaked without release}}
    close(dst);
}

void bad_signalfd_self_assign_fail_leaks_saved_alias(const void* mask1, const void* mask2) {
    int fd = signalfd(-1, mask1, 0);
    if (fd < 0) return;
    int saved = fd;
    fd = signalfd(fd, mask2, 0);
    if (fd < 0) return;  // expected-warning {{resource handle leaked without release}}
    close(fd);
}

void bad_signalfd_nonconst_neg1_self_assign_leak(const void* mask) {
    int fd = -1;
    fd = signalfd(fd, mask, 0);
    if (fd < 0) return;
}  // expected-warning {{resource handle leaked without release}}

void bad_signalfd_nonconst_neg1_ret_leak(const void* mask) {
    int fd = -1;
    int r = signalfd(fd, mask, 0);
    if (r < 0) return;
}  // expected-warning {{resource handle leaked without release}}

void bad_signalfd_nonconst_neg1_ret_close_orig_still_leaks(const void* mask) {
    int fd = -1;
    int r = signalfd(fd, mask, 0);
    if (r < 0) return;
    close(fd);
}  // expected-warning {{resource handle leaked without release}}

void bad_signalfd_nonconst_neg1_discarded(const void* mask) {
    int fd = -1;
    signalfd(fd, mask, 0);  // expected-warning {{resource handle leaked without release}}
}

void bad_signalfd_cond_expr_discarded(bool cond, const void* mask1, const void* mask2) {
    int fd = signalfd(-1, mask1, 0);
    if (fd < 0) return;
    signalfd(cond ? fd : -1, mask2, 0);  // expected-warning {{resource handle leaked without release}}
    close(fd);
}

void bad_signalfd_cond_var_discarded(bool cond, const void* mask1, const void* mask2) {
    int fd = -1;
    if (cond) {
        fd = signalfd(-1, mask1, 0);
        if (fd < 0) return;
    }
    signalfd(fd, mask2, 0);  // expected-warning {{resource handle leaked without release}}
    if (fd >= 0) close(fd);
}

void bad_signalfd_cond_var_self_assign_no_saved(bool cond, const void* mask1, const void* mask2) {
    int fd = -1;
    if (cond) {
        fd = signalfd(-1, mask1, 0);
        if (fd < 0) return;
    }
    fd = signalfd(fd, mask2, 0);  // expected-warning {{overwriting open resource handle leaks previous resource}}
    if (fd < 0) return;
    close(fd);
}

void bad_signalfd_cond_var_ret_close_orig_leaks_new(bool cond, const void* mask1,
                                                    const void* mask2) {
    int fd = -1;
    if (cond) {
        fd = signalfd(-1, mask1, 0);
        if (fd < 0) return;
    }
    int r = signalfd(fd, mask2, 0);
    if (r < 0) {
        if (fd >= 0) close(fd);
        return;
    }
    close(fd);
}  // expected-warning {{resource handle leaked without release}}

void bad_dup2_const_discarded_leak() {
    int src = open("a", 0);
    if (src < 0) return;
    dup2(src, 100);
    close(src);
}  // expected-warning {{resource handle leaked without release}}

void bad_dup3_const_discarded_leak() {
    int src = open("a", 0);
    if (src < 0) return;
    dup3(src, 100, 0);
    close(src);
}  // expected-warning {{resource handle leaked without release}}

void bad_dup2_const_cond_leak() {
    int src = open("a", 0);
    if (src < 0) return;
    if (dup2(src, 100) < 0) {
        close(src);
        return;
    }
    close(src);
}  // expected-warning {{resource handle leaked without release}}

void bad_dup2_const_constexpr_discarded_leak() {
    int src = open("a", 0);
    if (src < 0) return;
    constexpr int kFd = 100;
    dup2(src, kFd);
    close(src);
}  // expected-warning {{resource handle leaked without release}}

void bad_dup2_local_discarded_leak(int src) {
    int dst = 100;
    dup2(src, dst);
}  // expected-warning {{resource handle leaked without release}}

void bad_dup2_field_discarded_leak(int src) {
    FdHolder h{100};
    dup2(src, h.fd);
}  // expected-warning {{resource handle leaked without release}}

int bad_dup2_open_local_return_leak_on_fail(int src) {
    int dst = open("a", 0);
    if (dst < 0) return -1;
    return dup2(src, dst);  // expected-warning {{resource handle leaked without release}}
}

int bad_dup2_overwritten_open_local_return(int src) {
    int dst = open("a", 0);
    if (dst < 0) return -1;
    dst = 100;  // expected-warning {{overwriting open resource handle leaks previous resource}}
    return dup2(src, dst);
}

void bad_dup2_owned_self_alias_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int copy = fd;
    dup2(fd, copy);
}  // expected-warning {{resource handle leaked without release}}

int bad_dup3_owned_self_alias_return_leak() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    int copy = fd;
    return dup3(fd, copy, 0);  // expected-warning {{resource handle leaked without release}}
}

void bad_dup3_owned_self_alias_cond_leak() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int copy = fd;
    if (dup3(fd, copy, 0) < 0) return;  // expected-warning {{resource handle leaked without release}}
    close(fd);
}

void bad_dup2_reassigned_borrowed_copy_leak(int src, int other) {
    int copy = other;
    copy = 100;
    dup2(src, copy);
}  // expected-warning {{resource handle leaked without release}}

void bad_freopen_leak() {
    FILE* f = fopen("a", "r");
    if (!f) return;
    FILE* reopened = freopen("b", "r", f);
    if (!reopened) return;
}  // expected-warning {{resource handle leaked without release}}

void bad_freopen_discarded_temp_leak() {
    freopen("b", "r", fopen("a", "r"));  // expected-warning {{resource handle leaked without release}}
}

FILE* bad_return_freopen_closed() {
    FILE* f = fopen("a", "r");
    if (!f) return nullptr;
    fclose(f);
    return freopen("b", "r", f);  // expected-warning {{use of resource handle after close/release}}
}

FILE* bad_return_freopen_popen_mismatch() {
    FILE* p = popen("ls", "r");
    if (!p) return nullptr;
    return freopen("b", "r", p);  // expected-warning {{resource handle released with mismatched releaser}}
}

FILE* bad_return_freopen_ternary_missing_else_close(bool cond) {
    FILE* f = fopen("a", "r");
    if (!f) return nullptr;
    return cond ? freopen("b", "r", f) : nullptr;  // expected-warning {{resource handle leaked without release}}
}

FILE* bad_return_freopen_unreturned_sibling() {
    FILE* f1 = fopen("a", "r");
    if (!f1) return nullptr;
    FILE* f2 = fopen("b", "r");
    if (!f2) {
        fclose(f1);
        return nullptr;
    }
    return freopen("c", "r", f1);  // expected-warning {{resource handle leaked without release}}
}

void bad_freopen_discarded_local_leak() {
    FILE* f = fopen("a", "r");
    if (!f) return;
    freopen("b", "r", f);
}  // expected-warning {{resource handle leaked without release}}

FILE* bad_return_freopen_unvalidated_fdopen() {
    int fd = open("a", 0);
    if (fd < 0) return nullptr;
    FILE* f = fdopen(fd, "r");
    return freopen("b", "r", f);  // expected-warning {{resource handle leaked without release}}
}

void bad_fdopen_nested_open_if_close() {
    FILE* f = fdopen(open("a", 0), "r");  // expected-warning {{resource handle leaked without release}}
    if (f) fclose(f);
}

void bad_fdopen_nested_open_early_return() {
    FILE* f = fdopen(open("a", 0), "r");  // expected-warning {{resource handle leaked without release}}
    if (!f) return;
    fclose(f);
}

void bad_fdopendir_nested_open_if_close() {
    DIR* d = fdopendir(open(".", 0));  // expected-warning {{resource handle leaked without release}}
    if (d) closedir(d);
}

void bad_fdopen_nested_socket_if_close() {
    FILE* f = fdopen(socket(2, 1, 0), "r");  // expected-warning {{resource handle leaked without release}}
    if (f) fclose(f);
}

void bad_fdopen_nested_signalfd_if_close(const void* mask) {
    FILE* f = fdopen(signalfd(-1, mask, 0), "r");  // expected-warning {{resource handle leaked without release}}
    if (f) fclose(f);
}

void bad_fdopen_nested_comma_cast_if_close() {
    FILE* f = fdopen((do_log(), static_cast<int>(open("a", 0))), "r");  // expected-warning {{resource handle leaked without release}}
    if (f) fclose(f);
}

void bad_fdopen_nested_cond_arg_if_close(bool cond) {
    FILE* f = fdopen(cond ? open("a", 0) : -1, "r");  // expected-warning {{resource handle leaked without release}}
    if (f) fclose(f);
}

void bad_fdopen_nested_temp_member_if_close() {
    FILE* f = fdopen(FdHolder{open("a", 0)}.fd, "r");  // expected-warning {{resource handle leaked without release}}
    if (f) fclose(f);
}

FILE* bad_fdopen_nested_return_direct() {
    return fdopen(open("a", 0), "r");  // expected-warning {{resource handle leaked without release}}
}

void bad_fdopen_nested_discarded() {
    fdopen(open("a", 0), "r");  // expected-warning {{resource handle leaked without release}}
}

void bad_fdopen_nested_in_if_init() {
    if (FILE* f = fdopen(open("a", 0), "r")) {  // expected-warning {{resource handle leaked without release}}
        fclose(f);
    }
}

void bad_fdopen_nested_in_struct_if_close() {
    FdFilePair p{-1, fdopen(open("a", 0), "r")};  // expected-warning {{resource handle leaked without release}}
    if (p.file) fclose(p.file);
}

void bad_fdopen_nested_dup2_const_missing_close() {
    int src = open("a", 0);
    if (src < 0) return;
    FILE* f = fdopen(dup2(src, 110), "r");
    if (f) fclose(f);
    close(src);
}  // expected-warning {{resource handle leaked without release}}

void bad_fdopen_nested_loop_retry() {
    while (true) {
        FILE* f = fdopen(open("a", 0), "r");  // expected-warning {{resource handle leaked without release}}
        if (f) {
            fclose(f);
            break;
        }
    }
}

void bad_fdopen_nested_unchecked_close() {
    FILE* f = fdopen(open("a", 0), "r");  // expected-warning {{resource handle leaked without release}}
    fclose(f);
}

FILE* bad_return_freopen_of_fdopen_nested_open() {
    return freopen("b", "r", fdopen(open("a", 0), "r"));  // expected-warning {{resource handle leaked without release}}
}

void bad_fdopen_nested_bool_guard() {
    FILE* f = fdopen(open("a", 0), "r");  // expected-warning {{resource handle leaked without release}}
    bool ok = (f != nullptr);
    if (ok) fclose(f);
}

void bad_fdopen_nested_open_checked_not_closed() {
    FILE* f = fdopen(open("a", 0), "r");
    if (!f) fatal_trap("fdopen failed");
    (void)f;
}  // expected-warning {{resource handle leaked without release}}

void bad_inner_scope_alias_leak_outer() {
    int fd = open("a", 0);
    if (fd < 0) return;
    {
        int copy = fd;
        (void)copy;
    }
}  // expected-warning {{resource handle leaked without release}}

void bad_alias_overwrite_leak_outer() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int copy = fd;
    copy = -1;
}  // expected-warning {{resource handle leaked without release}}

int bad_return_ternary_distinct_handles(bool choose) {
    int a = open("a", 0);
    if (a < 0) return -1;
    int b = open("b", 0);
    if (b < 0) {
        close(a);
        return -1;
    }
    return choose ? a : b;  // expected-warning 2 {{resource handle leaked without release}}
}

int bad_return_ternary_one_sentinel(bool choose) {
    int a = open("a", 0);
    if (a < 0) return -1;
    return choose ? a : -1;  // expected-warning {{resource handle leaked without release}}
}

void bad_escape_global_ternary_distinct(bool choose) {
    int a = open("a", 0);
    if (a < 0) return;
    int b = open("b", 0);
    if (b < 0) {
        close(a);
        return;
    }
    g_fd = choose ? a : b;
}  // expected-warning 2 {{resource handle leaked without release}}

void bad_cond_assign_one_sentinel(bool ok) {
    int fd = open("a", 0);
    if (fd < 0) return;
    int b = ok ? fd : -1;
    if (b >= 0) close(b);
}  // expected-warning {{resource handle leaked without release}}

void bad_param_reassigned_leak(int fd) {
    fd = open("a", 0);
    if (fd < 0) return;
}  // expected-warning {{resource handle leaked without release}}

void bad_param_transferred_local_leak(int fd) {
    int local = open("a", 0);
    if (local < 0) return;
    fd = local;
}  // expected-warning {{resource handle leaked without release}}

void bad_chained_assign_leak() {
    int a;
    int b = (a = open("a", 0));
    if (b < 0) return;
}  // expected-warning {{resource handle leaked without release}}

void bad_local_ref_inner_scope_does_not_close_outer() {
    int fd = open("a", 0);
    if (fd < 0) return;
    {
        int& ref = fd;
        (void)ref;
    }
}  // expected-warning {{resource handle leaked without release}}

// ============================================================================
// 5. Overwrite leak ("overwriting open resource handle leaks previous resource")
// ============================================================================

void bad_overwrite_fd() {
    int fd = open("a", 0);
    if (fd < 0) return;
    fd = open("b", 0);  // expected-warning {{overwriting open resource handle leaks previous resource}}
    if (fd >= 0) close(fd);
}

void bad_overwrite_file() {
    FILE* f = fopen("a", "r");
    if (!f) return;
    f = fopen("b", "r");  // expected-warning {{overwriting open resource handle leaks previous resource}}
    if (f) fclose(f);
}

void bad_overwrite_with_sentinel() {
    int fd = open("a", 0);
    if (fd < 0) return;
    fd = -1;  // expected-warning {{overwriting open resource handle leaks previous resource}}
}

void bad_overwrite_out_param() {
    GpuHandle* h = acquire_gpu();
    if (!h) return;
    acquire_gpu_out(&h);  // expected-warning {{overwriting open resource handle leaks previous resource}}
    if (h) release_gpu(h);
}

void bad_overwrite_in_loop() {
    int fd = -1;
    for (int i = 0; i < 3; ++i) {
        fd = open("a", 0);  // expected-warning {{overwriting open resource handle leaks previous resource}}
    }
    if (fd >= 0) close(fd);
}

void bad_overwrite_via_local_ref() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int& ref = fd;
    ref = open("b", 0);  // expected-warning {{overwriting open resource handle leaks previous resource}}
    if (ref >= 0) close(ref);
}

void bad_overwrite_sentinel_via_local_ref() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int& ref = fd;
    ref = -1;  // expected-warning {{overwriting open resource handle leaks previous resource}}
}

void bad_overwrite_signalfd_neg1(const void* mask) {
    int fd = signalfd(-1, mask, 0);
    if (fd < 0) return;
    fd = signalfd(-1, mask, 0);  // expected-warning {{overwriting open resource handle leaks previous resource}}
    if (fd >= 0) close(fd);
}

void bad_overwrite_dup2_self_assign_fail(int src) {
    int dst = open("a", 0);
    if (dst < 0) return;
    dst = dup2(src, dst);  // expected-warning {{overwriting open resource handle leaks previous resource}}
    if (dst < 0) return;
    close(dst);
}

void bad_overwrite_dup2_self_assign_ge_zero(int src) {
    int dst = open("a", 0);
    if (dst < 0) return;
    dst = dup2(src, dst);  // expected-warning {{overwriting open resource handle leaks previous resource}}
    if (dst >= 0) close(dst);
}

void bad_overwrite_dup3_self_assign_fail(int src) {
    int dst = open("a", 0);
    if (dst < 0) return;
    dst = dup3(src, dst, 0);  // expected-warning {{overwriting open resource handle leaks previous resource}}
    if (dst < 0) return;
    close(dst);
}

void bad_overwrite_dup2_self_assign_in_cond(int src) {
    int dst = open("a", 0);
    if (dst < 0) return;
    if ((dst = dup2(src, dst)) < 0) return;  // expected-warning {{overwriting open resource handle leaks previous resource}}
    close(dst);
}

void bad_overwrite_dup2_self_assign_chained(int src) {
    int dst = open("a", 0);
    if (dst < 0) return;
    int r = (dst = dup2(src, dst));  // expected-warning {{overwriting open resource handle leaks previous resource}}
    if (r < 0) return;
    close(r);
}

void bad_overwrite_signalfd_self_assign_fail(const void* mask1, const void* mask2) {
    int fd = signalfd(-1, mask1, 0);
    if (fd < 0) return;
    fd = signalfd(fd, mask2, 0);  // expected-warning {{overwriting open resource handle leaks previous resource}}
    if (fd < 0) return;
    close(fd);
}

void bad_overwrite_signalfd_self_assign_ge_zero(const void* mask1, const void* mask2) {
    int fd = signalfd(-1, mask1, 0);
    if (fd < 0) return;
    fd = signalfd(fd, mask2, 0);  // expected-warning {{overwriting open resource handle leaks previous resource}}
    if (fd >= 0) close(fd);
}

// ============================================================================
// 6. Double release/close ("double release/close of resource handle")
// ============================================================================

void bad_double_close_posix() {
    int fd = open("a", 0);
    if (fd >= 0) {
        close(fd);
        close(fd);  // expected-warning {{double release/close of resource handle}}
    }

    FILE* f = fopen("a", "r");
    if (f) {
        fclose(f);
        fclose(f);  // expected-warning {{double release/close of resource handle}}
    }

    FILE* p = popen("ls", "r");
    if (p) {
        pclose(p);
        pclose(p);  // expected-warning {{double release/close of resource handle}}
    }

    DIR* d = opendir(".");
    if (d) {
        closedir(d);
        closedir(d);  // expected-warning {{double release/close of resource handle}}
    }

    void* h = dlopen("libfoo.so", 1);
    if (h) {
        dlclose(h);
        dlclose(h);  // expected-warning {{double release/close of resource handle}}
    }
}

void bad_double_close_conditional(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return;
    if (cond) {
        close(fd);
    }
    if (fd >= 0) {
        close(fd);  // expected-warning {{double release/close of resource handle}}
    }
}

void bad_double_release_custom() {
    GpuHandle* h = acquire_gpu();
    if (!h) return;
    release_gpu(h);
    release_gpu(h);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_alias() {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    int fd2 = fd1;
    close(fd1);
    close(fd2);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_multi_alias() {
    int a = open("a", 0);
    if (a < 0) return;
    int b = a;
    int c = a;
    close(c);
    close(b);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_multi_alias_after_src_reset() {
    int a = open("a", 0);
    if (a < 0) return;
    int b = a;
    int c = a;
    a = -1;
    close(c);
    close(b);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_dup2_ret_and_dst() {
    int src = open("a", 0);
    if (src < 0) return;
    int dst = open("b", 0);
    if (dst < 0) {
        close(src);
        return;
    }
    int r = dup2(src, dst);
    if (r < 0) {
        close(src);
        close(dst);
        return;
    }
    close(src);
    close(r);
    close(dst);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_dup3_ret_and_dst() {
    int src = open("a", 0);
    if (src < 0) return;
    int dst = 8;
    int r = dup3(src, dst, 0);
    if (r < 0) {
        close(src);
        return;
    }
    close(src);
    close(dst);
    close(r);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_dup2_fail_closed_dst(int src) {
    int dst = open("a", 0);
    if (dst < 0) return;
    close(dst);
    int r = dup2(src, dst);
    if (r < 0) {
        close(dst);  // expected-warning {{double release/close of resource handle}}
        return;
    }
    close(r);
}

void bad_double_close_signalfd_reconfig(const void* mask1, const void* mask2) {
    int fd = signalfd(-1, mask1, 0);
    if (fd < 0) return;
    int r = signalfd(fd, mask2, 0);
    if (r < 0) {
        close(fd);
        return;
    }
    close(r);
    close(fd);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_dup2_const() {
    int src = open("a", 0);
    if (src < 0) return;
    dup2(src, 100);
    close(100);
    close(100);  // expected-warning {{double release/close of resource handle}}
    close(src);
}

void bad_double_close_dup2_const_ret_and_num() {
    int src = open("a", 0);
    if (src < 0) return;
    int d = dup2(src, 100);
    if (d < 0) {
        close(src);
        return;
    }
    close(d);
    close(100);  // expected-warning {{double release/close of resource handle}}
    close(src);
}

void bad_double_close_freopen_orig_and_ret() {
    FILE* f = fopen("a", "r");
    if (!f) return;
    FILE* reopened = freopen("b", "r", f);
    if (!reopened) return;
    fclose(f);
    fclose(reopened);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_freopen_ret_and_orig() {
    FILE* f = fopen("a", "r");
    if (!f) return;
    FILE* reopened = freopen("b", "r", f);
    if (!reopened) return;
    fclose(reopened);
    fclose(f);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_freopen_fail_orig() {
    FILE* f = fopen("a", "r");
    if (!f) return;
    FILE* reopened = freopen("b", "r", f);
    if (!reopened) {
        fclose(f);  // expected-warning {{double release/close of resource handle}}
        return;
    }
    fclose(reopened);
}

void bad_double_close_freopen_direct_cond_fail() {
    FILE* f = fopen("a", "r");
    if (!f) return;
    if (!freopen("b", "r", f)) {
        fclose(f);  // expected-warning {{double release/close of resource handle}}
        return;
    }
    fclose(f);
}

void bad_double_close_freopen_self_assign_alias_fail() {
    FILE* f = fopen("a", "r");
    if (!f) return;
    FILE* alias = f;
    f = freopen("b", "r", f);
    if (!f) {
        fclose(alias);  // expected-warning {{double release/close of resource handle}}
        return;
    }
    fclose(alias);
}

void bad_double_close_param(int fd) {
    close(fd);
    close(fd);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_cond_assign_same_var(bool choose) {
    int fd = open("a", 0);
    if (fd < 0) return;
    int b = choose ? fd : fd;
    close(b);
    close(fd);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_cond_assign_alias(bool choose) {
    int a = open("a", 0);
    if (a < 0) return;
    int alias_of_a = a;
    int b = choose ? a : alias_of_a;
    close(b);
    close(a);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_chained_assign() {
    int a;
    int b = (a = open("a", 0));
    if (b < 0) return;
    close(b);
    close(a);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_chained_assign_from_var() {
    int c = open("a", 0);
    if (c < 0) return;
    int a = -1;
    int b = (a = c);
    close(b);
    close(c);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_local_ref() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int& ref = fd;
    close(ref);
    close(fd);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_chained_local_ref() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int& ref = fd;
    int& ref2 = ref;
    close(ref2);
    close(ref);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_fdopen_fclose_then_close() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FILE* f = fdopen(fd, "r");
    if (!f) {
        close(fd);
        return;
    }
    fclose(f);
    close(fd);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_fdopendir_closedir_then_close() {
    int fd = open(".", 0);
    if (fd < 0) return;
    DIR* d = fdopendir(fd);
    if (!d) {
        close(fd);
        return;
    }
    closedir(d);
    close(fd);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_fdopen_wrapper_alias() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FILE* f = fdopen(fd, "r");
    if (!f) {
        close(fd);
        return;
    }
    FILE* f2 = f;
    fclose(f2);
    close(fd);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_fdopen_wrapper_alias_before_check() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FILE* f = fdopen(fd, "r");
    FILE* f2 = f;
    f = nullptr;
    if (!f2) {
        close(fd);
        return;
    }
    fclose(f2);
    close(fd);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_fdopen_fd_alias() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int fd2 = fd;
    FILE* f = fdopen(fd, "r");
    if (!f) {
        close(fd2);
        return;
    }
    fclose(f);
    close(fd2);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_fdopen_rebound_fd_still_closes_alias() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int fd2 = fd;
    FILE* f = fdopen(fd, "r");
    if (!f) {
        close(fd2);
        return;
    }
    fd = open("b", 0);
    if (fd < 0) {
        fclose(f);
        return;
    }
    fclose(f);
    close(fd);
    close(fd2);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_fdopen_close_fd_before_fclose() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FILE* f = fdopen(fd, "r");
    if (!f) {
        close(fd);
        return;
    }
    close(fd);
    fclose(f);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_fdopen_close_fd_reset_then_fclose() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FILE* f = fdopen(fd, "r");
    if (!f) {
        close(fd);
        return;
    }
    close(fd);
    fd = -1;
    fclose(f);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_fdopendir_close_fd_before_closedir() {
    int fd = open(".", 0);
    if (fd < 0) return;
    DIR* d = fdopendir(fd);
    if (!d) {
        close(fd);
        return;
    }
    close(fd);
    closedir(d);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_fdopen_param_fd(int fd) {
    FILE* f = fdopen(fd, "r");
    if (!f) return;
    fclose(f);
    close(fd);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_fdopen_freopen_then_close_fd() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FILE* f = fdopen(fd, "r");
    if (!f) {
        close(fd);
        return;
    }
    FILE* r = freopen("b", "r", f);
    if (!r) {
        close(fd);  // expected-warning {{double release/close of resource handle}}
        return;
    }
    fclose(r);
    close(fd);  // expected-warning {{double release/close of resource handle}}
}

// ============================================================================
// 7. Mismatched releaser ("resource handle released with mismatched releaser")
// ============================================================================

void bad_mismatch_popen_fclose() {
    FILE* p = popen("ls", "r");
    if (!p) return;
    fclose(p);  // expected-warning {{resource handle released with mismatched releaser}}
}

void bad_mismatch_fopen_pclose() {
    FILE* f = fopen("a", "r");
    if (!f) return;
    pclose(f);  // expected-warning {{resource handle released with mismatched releaser}}
}

void bad_mismatch_mixed_branch(bool cond) {
    FILE* f = cond ? fopen("a", "r") : popen("ls", "r");
    if (!f) return;
    fclose(f);  // expected-warning {{resource handle released with mismatched releaser}}
}

void bad_mismatch_custom() {
    GpuHandle* g = acquire_gpu();
    if (!g) return;
    release_audio(g);  // expected-warning {{resource handle released with mismatched releaser}}
}

void bad_mismatch_freopen_popen() {
    FILE* p = popen("ls", "r");
    if (!p) return;
    FILE* r = freopen("b", "r", p);  // expected-warning {{resource handle released with mismatched releaser}}
    if (!r) return;
    fclose(r);
}

// ============================================================================
// 8. Use after close/release ("use of resource handle after close/release")
// ============================================================================

void bad_uac_posix() {
    int fd = open("a", 0);
    if (fd >= 0) {
        close(fd);
        char buf[4];
        (void)read(fd, buf, sizeof(buf));  // expected-warning {{use of resource handle after close/release}}
    }

    FILE* f = fopen("a", "r");
    if (f) {
        fclose(f);
        (void)fgetc(f);  // expected-warning {{use of resource handle after close/release}}
    }

    DIR* d = opendir(".");
    if (d) {
        closedir(d);
        (void)readdir(d);  // expected-warning {{use of resource handle after close/release}}
    }

    void* h = dlopen("libfoo.so", 1);
    if (h) {
        dlclose(h);
        (void)dlsym(h, "x");  // expected-warning {{use of resource handle after close/release}}
    }
}

void bad_uac_conditional(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return;
    if (cond) {
        close(fd);
    }
    char buf[4];
    (void)read(fd, buf, sizeof(buf));  // expected-warning {{use of resource handle after close/release}}
    if (!cond) {
        // Intentional leak on !cond also checked unless closed:
    }
}  // expected-warning {{resource handle leaked without release}}

int bad_uac_deref_and_return() {
    FILE* f = fopen("a", "r");
    if (!f) return 0;
    fclose(f);
    int v = f->dummy;  // expected-warning {{use of resource handle after close/release}}

    int fd = open("a", 0);
    if (fd < 0) return v;
    close(fd);
    return fd;  // expected-warning {{use of resource handle after close/release}}
}

void bad_uac_fdopen_and_raii() {
    int fd1 = open("a", 0);
    if (fd1 >= 0) {
        close(fd1);
        FILE* f = fdopen(fd1, "r");  // expected-warning {{use of resource handle after close/release}}
        if (f) fclose(f);
    }

    int fd2 = open("b", 0);
    if (fd2 >= 0) {
        close(fd2);
        FdGuard g(fd2);  // expected-warning {{use of resource handle after close/release}}
    }
}

void bad_uac_custom() {
    GpuHandle* h = acquire_gpu();
    if (!h) return;
    release_gpu(h);
    use_gpu(h);  // expected-warning {{use of resource handle after close/release}}
}

void bad_uac_vardecl_copy_single_warning() {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    close(fd1);
    int fd2 = fd1;  // expected-warning {{use of resource handle after close/release}}
    (void)fd2;
}

void bad_uac_multi_alias() {
    int a = open("a", 0);
    if (a < 0) return;
    int b = a;
    int c = a;
    close(c);
    char buf[4];
    (void)read(b, buf, sizeof(buf));  // expected-warning {{use of resource handle after close/release}}
}

void bad_uac_dup2_src() {
    int src = open("a", 0);
    if (src < 0) return;
    close(src);
    dup2(src, 1);  // expected-warning {{use of resource handle after close/release}}
}

void bad_uac_dup2_self_alias_after_close() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int copy = fd;
    close(fd);
    dup2(fd, copy);  // expected-warning {{use of resource handle after close/release}}
}

void bad_uac_dup2_ret_after_close_dst() {
    int src = open("a", 0);
    if (src < 0) return;
    int dst = open("b", 0);
    if (dst < 0) {
        close(src);
        return;
    }
    int r = dup2(src, dst);
    if (r < 0) {
        close(src);
        close(dst);
        return;
    }
    close(src);
    close(dst);
    char buf[4];
    (void)read(r, buf, sizeof(buf));  // expected-warning {{use of resource handle after close/release}}
}

void bad_uac_dup2_fail_closed_dst(int src) {
    int dst = open("a", 0);
    if (dst < 0) return;
    close(dst);
    int r = dup2(src, dst);
    if (r < 0) {
        char buf[4];
        (void)read(dst, buf, sizeof(buf));  // expected-warning {{use of resource handle after close/release}}
        return;
    }
    close(r);
}

void bad_uac_signalfd_reconfig(const void* mask) {
    int fd1 = signalfd(-1, mask, 0);
    if (fd1 >= 0) {
        close(fd1);
        signalfd(fd1, mask, 0);  // expected-warning {{use of resource handle after close/release}}
    }

    int fd2 = signalfd(-1, mask, 0);
    if (fd2 >= 0) {
        close(fd2);
        int r = signalfd(fd2, mask, 0);  // expected-warning {{use of resource handle after close/release}}
        if (r >= 0) close(r);
    }
}

void bad_uac_freopen_patterns() {
    FILE* f1 = fopen("a", "r");
    if (!f1) return;
    FILE* r1 = freopen("b", "r", f1);
    if (!r1) {
        (void)fgetc(f1);  // expected-warning {{use of resource handle after close/release}}
        return;
    }
    fclose(f1);
    (void)fgetc(r1);  // expected-warning {{use of resource handle after close/release}}
}

void bad_uac_freopen_closed_stream() {
    FILE* f = fopen("a", "r");
    if (!f) return;
    fclose(f);
    FILE* r = freopen("b", "r", f);  // expected-warning {{use of resource handle after close/release}}
    if (r) fclose(r);
}

void bad_uac_close_ref_read_fd() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int& ref = fd;
    close(ref);
    char buf[4];
    (void)read(fd, buf, sizeof(buf));  // expected-warning {{use of resource handle after close/release}}
}

void bad_uac_close_fd_read_ref() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int& ref = fd;
    close(fd);
    char buf[4];
    (void)read(ref, buf, sizeof(buf));  // expected-warning {{use of resource handle after close/release}}
}

void bad_uac_chained_assign() {
    int a;
    int b = (a = open("a", 0));
    if (b < 0) return;
    close(b);
    char buf[4];
    (void)read(a, buf, sizeof(buf));  // expected-warning {{use of resource handle after close/release}}
}

void bad_uac_ref_bound_after_close_single_warning() {
    int fd = open("a", 0);
    if (fd < 0) return;
    close(fd);
    int& ref = fd;
    char buf[4];
    (void)read(ref, buf, sizeof(buf));  // expected-warning {{use of resource handle after close/release}}
}

void bad_uac_fdopen_read_fd_after_fclose() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FILE* f = fdopen(fd, "r");
    if (!f) {
        close(fd);
        return;
    }
    fclose(f);
    char buf[4];
    (void)read(fd, buf, sizeof(buf));  // expected-warning {{use of resource handle after close/release}}
}

void bad_uac_fdopendir_read_fd_after_closedir() {
    int fd = open(".", 0);
    if (fd < 0) return;
    DIR* d = fdopendir(fd);
    if (!d) {
        close(fd);
        return;
    }
    closedir(d);
    char buf[4];
    (void)read(fd, buf, sizeof(buf));  // expected-warning {{use of resource handle after close/release}}
}

void bad_uac_fdopen_read_fd_alias_after_fclose_wrapper_alias() {
    int fd = open("a", 0);
    if (fd < 0) return;
    int fd2 = fd;
    FILE* f = fdopen(fd, "r");
    if (!f) {
        close(fd2);
        return;
    }
    FILE* f2 = f;
    fclose(f2);
    char buf[4];
    (void)read(fd2, buf, sizeof(buf));  // expected-warning {{use of resource handle after close/release}}
}

void instantiate_templates() {
    ok_template_fn(1);
    ok_template_fn(2.0);
    bad_template_leak(1);
    bad_template_leak(2.0);
}

// ============================================================================
// 9. Round-8 regressions: assignment/comma release args & named aggregates
// ============================================================================

// --- 9a. Clean (no warning) assignment/comma/cast/cond/overload release args ---

void ok_release_assign_and_comma_exprs(bool cond) {
    int fd1 = -1;
    close(fd1 = open("a", 0));

    FILE* f1 = nullptr;
    fclose(f1 = fopen("a", "r"));

    DIR* d1 = nullptr;
    closedir(d1 = opendir("."));

    FILE* p1 = nullptr;
    pclose(p1 = popen("ls", "r"));

    void* dl1 = nullptr;
    dlclose(dl1 = dlopen("libfoo.so", 1));

    GpuHandle* g1 = nullptr;
    release_gpu(g1 = acquire_gpu());

    CustomBoxHandle bh1;
    release_custom_box(bh1 = acquire_custom_box());

    int fd2 = open("b", 0);
    if (fd2 < 0) return;
    close((do_log(), fd2));

    int fd3 = open("c", 0);
    if (fd3 < 0) return;
    int fd3_copy = -1;
    close(fd3_copy = fd3);

    int fd4 = -1;
    int& ref4 = fd4;
    close(ref4 = open("d", 0));

    int fd5 = open("e", 0);
    if (fd5 < 0) return;
    close(static_cast<int>(fd5));

    int fd6 = open("f", 0);
    if (fd6 < 0) return;
    close(cond ? fd6 : fd6);

    int fd7 = open("g", 0);
    if (fd7 < 0) return;
    int fd7_alias = fd7;
    close(cond ? fd7 : fd7_alias);

    int fd8 = -1;
    close((do_log(), fd8 = open("h", 0)));

    int fd9 = -1;
    char buf[4];
    (void)read(fd9 = open("i", 0), buf, sizeof(buf));
    if (fd9 >= 0) close(fd9);

    int fd10 = -1;
    FILE* f10 = fdopen(fd10 = open("j", 0), "r");
    if (!f10) {
        if (fd10 >= 0) close(fd10);
        return;
    }
    fclose(f10);

    int fd11 = open("k", 0);
    if (fd11 < 0) return;
    FILE* f11 = fdopen((do_log(), fd11), "r");
    if (!f11) {
        close(fd11);
        return;
    }
    fclose(f11);

    FILE* f12 = nullptr;
    FILE* r12 = freopen("b", "r", f12 = fopen("a", "r"));
    if (!r12) return;
    fclose(r12);

    FILE* f13 = nullptr;
    FILE* r13 = freopen("b", "r", f13 = fopen("a", "r"));
    if (!r13) return;
    fclose(f13);

    int fd14 = -1;
    escape_fd(fd14 = open("n", 0));

    int fd15 = -1;
    FdGuard guard15(fd15 = open("o", 0));

    int fd16 = -1;
    FdGuard guard16{fd16 = open("p", 0)};

    int fd17 = open("q", 0);
    if (fd17 < 0) return;
    close(std::move(fd17));
}

// --- 9b. Negative (-verify) assignment/comma/cast release arg diagnostics ---

void bad_double_close_after_assign_in_close() {
    int fd = -1;
    close(fd = open("a", 0));
    close(fd);  // expected-warning {{double release/close of resource handle}}

    FILE* f = nullptr;
    fclose(f = fopen("a", "r"));
    fclose(f);  // expected-warning {{double release/close of resource handle}}

    DIR* d = nullptr;
    closedir(d = opendir("."));
    closedir(d);  // expected-warning {{double release/close of resource handle}}

    GpuHandle* g = nullptr;
    release_gpu(g = acquire_gpu());
    release_gpu(g);  // expected-warning {{double release/close of resource handle}}

    CustomBoxHandle bh;
    release_custom_box(bh = acquire_custom_box());
    release_custom_box(bh);  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_comma_and_cast_no_spurious_uac() {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    close(fd1);
    close((do_log(), fd1));  // expected-warning {{double release/close of resource handle}}

    int fd2 = open("b", 0);
    if (fd2 < 0) return;
    close(fd2);
    close(static_cast<int>(fd2));  // expected-warning {{double release/close of resource handle}}
}

void bad_double_close_assign_existing_in_close() {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    int fd1_dst = -1;
    close(fd1_dst = fd1);
    close(fd1);  // expected-warning {{double release/close of resource handle}}

    int fd2 = open("b", 0);
    if (fd2 < 0) return;
    int fd2_dst = -1;
    close(fd2_dst = fd2);
    close(fd2_dst);  // expected-warning {{double release/close of resource handle}}
}

void bad_uac_after_assign_in_close() {
    int fd = -1;
    close(fd = open("a", 0));
    char buf[4];
    (void)read(fd, buf, sizeof(buf));  // expected-warning {{use of resource handle after close/release}}
}

void bad_overwrite_and_mismatch_in_close_assign() {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    close(fd1 = open("b", 0));  // expected-warning {{overwriting open resource handle leaks previous resource}}

    int fd2 = open("c", 0);
    if (fd2 < 0) return;
    close(fd2 = -1);  // expected-warning {{overwriting open resource handle leaks previous resource}}

    FILE* p = nullptr;
    fclose(p = popen("ls", "r"));  // expected-warning {{resource handle released with mismatched releaser}}
}

void bad_leak_comma_lhs_not_closed() {
    int fd1 = -1;
    int fd2 = open("b", 0);
    if (fd2 < 0) return;
    close((fd1 = open("a", 0), fd2));
}  // expected-warning {{resource handle leaked without release}}

void bad_leak_assign_in_read() {
    int fd = -1;
    char buf[4];
    (void)read(fd = open("a", 0), buf, sizeof(buf));
}  // expected-warning {{resource handle leaked without release}}

void bad_fdopen_assign_fail_leak_and_double_close() {
    int fd1 = -1;
    FILE* f1 = fdopen(fd1 = open("a", 0), "r");
    if (!f1) return;  // expected-warning {{resource handle leaked without release}}
    fclose(f1);

    int fd2 = -1;
    FILE* f2 = fdopen(fd2 = open("b", 0), "r");
    if (!f2) {
        if (fd2 >= 0) close(fd2);
        return;
    }
    fclose(f2);
    close(fd2);  // expected-warning {{double release/close of resource handle}}
}

void bad_freopen_assign_double_close() {
    FILE* f1 = nullptr;
    FILE* r1 = freopen("b", "r", f1 = fopen("a", "r"));
    if (!r1) {
        fclose(f1);  // expected-warning {{double release/close of resource handle}}
        return;
    }
    fclose(r1);

    FILE* f2 = nullptr;
    FILE* r2 = freopen("b", "r", f2 = fopen("a", "r"));
    if (!r2) return;
    fclose(r2);
    fclose(f2);  // expected-warning {{double release/close of resource handle}}
}

// --- 9c. Clean (no warning) named trivial aggregate ownership transfers ---

FdHolder ok_named_aggregate_return() {
    int fd = open("a", 0);
    if (fd < 0) return FdHolder{-1};
    FdHolder result{fd};
    return result;
}

FdHolder ok_named_aggregate_designated_init_return() {
    int fd = open("a", 0);
    if (fd < 0) return FdHolder{-1};
    FdHolder result = {.fd = fd};
    return result;
}

FdHolder ok_named_aggregate_move_and_ref_return(bool cond) {
    int fd1 = open("a", 0);
    if (fd1 < 0) return FdHolder{-1};
    FdHolder r1{fd1};
    if (cond) return std::move(r1);
    FdHolder& ref = r1;
    return ref;
}

FdFilePair ok_named_aggregate_multi_handle_return() {
    int fd = open("a", 0);
    if (fd < 0) return {-1, nullptr};
    FILE* f = fopen("b", "r");
    if (!f) {
        close(fd);
        return {-1, nullptr};
    }
    FdFilePair pair{fd, f};
    return pair;
}

std::pair<int, int> ok_named_std_pair_return() {
    int fd = open("a", 0);
    if (fd < 0) return std::pair<int, int>{-1, 0};
    std::pair<int, int> p{fd, 1};
    return p;
}

PlainFdReader ok_named_non_raii_ctor_return() {
    int fd = open("a", 0);
    if (fd < 0) return PlainFdReader(-1);
    PlainFdReader r(fd);
    return r;
}

OuterFdHolder ok_named_nested_aggregate_return(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return {{-1}, 0};
    if (cond) {
        OuterFdHolder o1{{fd}, 1};
        return o1;
    }
    FdHolder inner{fd};
    OuterFdHolder o2{inner, 2};
    return o2;
}

FdHolder ok_named_aggregate_copy_and_assign_return(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return FdHolder{-1};
    FdHolder r1{fd};
    if (cond) {
        FdHolder r2 = r1;
        return r2;
    }
    FdHolder r3{-1};
    r3 = r1;
    return r3;
}

FdHolder ok_named_aggregate_branch_join_return(bool cond) {
    int fd1 = open("a", 0);
    if (fd1 < 0) return FdHolder{-1};
    FdHolder r1{-1};
    if (cond) {
        r1 = FdHolder{fd1};
    } else {
        close(fd1);
    }
    return r1;
}

FdHolder ok_named_aggregate_ternary_return(bool cond) {
    int a = open("a", 0);
    if (a < 0) return FdHolder{-1};
    int b = open("b", 0);
    if (b < 0) {
        close(a);
        return FdHolder{-1};
    }
    FdHolder r1{a};
    FdHolder r2{b};
    return cond ? (close(b), r1) : (close(a), r2);
}

void ok_named_aggregate_escaping_sinks(FdHolder* out_ptr, FdHolder& out_ref) {
    int fd1 = open("1", 0);
    if (fd1 >= 0) {
        FdHolder r1{fd1};
        g_holder = r1;
    }

    int fd2 = open("2", 0);
    if (fd2 >= 0) {
        FdHolder r2{fd2};
        *out_ptr = r2;
    }

    int fd3 = open("3", 0);
    if (fd3 >= 0) {
        FdHolder r3{fd3};
        out_ref = r3;
    }

    int fd4 = open("4", 0);
    if (fd4 >= 0) {
        FdHolder r4{fd4};
        FdHolder arr[1] = {r4};
        (void)arr;
    }

    int fd5 = open("5", 0);
    if (fd5 >= 0) {
        FdHolder r5{fd5};
        RaiiHolderGuard g(r5);
    }

    int fd6 = open("6", 0);
    if (fd6 >= 0) {
        FdHolder r6{fd6};
        escape_holder(r6);
    }

    int fd7 = open("7", 0);
    if (fd7 >= 0) {
        FdHolder r7{fd7};
        enqueue_task([r7] { close(r7.fd); });
    }
}

int ok_named_aggregate_member_close_and_return(bool cond) {
    int fd1 = open("a", 0);
    if (fd1 < 0) return -1;
    FdHolder r1{fd1};
    close(r1.fd);

    int fd2 = open("b", 0);
    if (fd2 < 0) return -1;
    FdHolder r2{fd2};
    if (cond) return r2.fd;
    close(fd2);
    return -1;
}

FdHolder ok_named_aggregate_source_reset_and_inner_scope(bool cond) {
    if (cond) {
        int fd = open("a", 0);
        if (fd < 0) return FdHolder{-1};
        FdHolder result{fd};
        fd = open("b", 0);
        if (fd >= 0) close(fd);
        return result;
    }
    FdHolder result{-1};
    {
        int fd = open("c", 0);
        if (fd < 0) return FdHolder{-1};
        result = FdHolder{fd};
    }
    return result;
}

void ok_named_aggregate_source_reset_then_close_member() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FdHolder result{fd};
    fd = -1;
    close(result.fd);
}

FdHolder ok_named_aggregate_field_assign_return() {
    int fd = open("a", 0);
    if (fd < 0) return FdHolder{-1};
    FdHolder result{-1};
    result.fd = fd;
    return result;
}

// --- 9d. Negative (-verify) named aggregate leak / double-close / UAC cases ---

void bad_leak_named_aggregate_unused() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FdHolder result{fd};
    (void)result;
}  // expected-warning {{resource handle leaked without release}}

void bad_leak_named_aggregate_designated_unused() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FdHolder result = {.fd = fd};
    (void)result;
}  // expected-warning {{resource handle leaked without release}}

void bad_leak_named_aggregate_partial_close() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FILE* f = fopen("b", "r");
    if (!f) {
        close(fd);
        return;
    }
    FdFilePair pair{fd, f};
    close(pair.fd);
}  // expected-warning {{resource handle leaked without release}}

void bad_leak_named_std_pair_unused() {
    int fd = open("a", 0);
    if (fd < 0) return;
    std::pair<int, int> p{fd, 1};
    (void)p;
}  // expected-warning {{resource handle leaked without release}}

void bad_leak_named_nested_aggregate_unused() {
    int fd = open("a", 0);
    if (fd < 0) return;
    OuterFdHolder o{{fd}, 1};
    (void)o;
}  // expected-warning {{resource handle leaked without release}}

void bad_leak_named_aggregate_non_escaping_call() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FdHolder result{fd};
    inspect_holder(result);
}  // expected-warning {{resource handle leaked without release}}

FdHolder bad_leak_named_aggregate_overwritten_before_return() {
    int fd = open("a", 0);
    if (fd < 0) return FdHolder{-1};
    FdHolder result{fd};
    result = FdHolder{-1};
    return result;  // expected-warning {{resource handle leaked without release}}
}

FdHolder bad_leak_named_aggregate_field_reset_before_return() {
    int fd = open("a", 0);
    if (fd < 0) return FdHolder{-1};
    FdHolder result{fd};
    result.fd = -1;
    return result;  // expected-warning {{resource handle leaked without release}}
}

FdHolder bad_leak_named_aggregate_conditional_one_branch(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return FdHolder{-1};
    FdHolder result{-1};
    if (cond) {
        result = FdHolder{fd};
    }
    return result;  // expected-warning {{resource handle leaked without release}}
}

FdHolder bad_leak_named_aggregate_ternary_distinct(bool cond) {
    int a = open("a", 0);
    if (a < 0) return FdHolder{-1};
    int b = open("b", 0);
    if (b < 0) {
        close(a);
        return FdHolder{-1};
    }
    FdHolder r1{a};
    FdHolder r2{b};
    return cond ? r1 : r2;  // expected-warning 2 {{resource handle leaked without release}}
}

void bad_leak_named_aggregate_source_reset_unused() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FdHolder result{fd};
    fd = -1;
    (void)result;
}  // expected-warning {{resource handle leaked without release}}

void bad_leak_named_aggregate_reverse_decl_order() {
    FdHolder result{-1};
    int fd = open("a", 0);
    if (fd < 0) return;
    result = FdHolder{fd};
    (void)result;
}  // expected-warning {{resource handle leaked without release}}

void bad_double_close_and_uac_named_aggregate_member() {
    int fd1 = open("a", 0);
    if (fd1 >= 0) {
        FdHolder r1{fd1};
        close(r1.fd);
        close(fd1);  // expected-warning {{double release/close of resource handle}}
    }

    int fd2 = open("b", 0);
    if (fd2 >= 0) {
        FdHolder r2{fd2};
        close(fd2);
        close(r2.fd);  // expected-warning {{double release/close of resource handle}}
    }

    int fd3 = open("c", 0);
    if (fd3 >= 0) {
        FdHolder r3{fd3};
        close(r3.fd);
        close(r3.fd);  // expected-warning {{double release/close of resource handle}}
    }

    int fd4 = open("d", 0);
    if (fd4 >= 0) {
        FdHolder r4{fd4};
        close(r4.fd);
        char buf[4];
        (void)read(fd4, buf, sizeof(buf));  // expected-warning {{use of resource handle after close/release}}
    }
}

void bad_leak_close_member_assign_does_not_close_original_fd() {
    int fd = open("a", 0);
    if (fd < 0) return;
    FdHolder result{fd};
    close(result.fd = open("b", 0));
}  // expected-warning {{resource handle leaked without release}}

// --- 9e. Direct acquisitions inside trivial / non-RAII aggregate initializers ---

struct FdPair {
    int a;
    int b;
};

struct StreamPair {
    FILE* a;
    FILE* b;
};

struct NestedFdPair {
    FdHolder left;
    FdHolder right;
};

FdHolder ok_direct_acq_aggregate_check_close_and_return(bool cond) {
    FdHolder h1{open("a", 0)};
    if (h1.fd < 0) return FdHolder{-1};
    if (cond) return h1;
    close(h1.fd);

    FdHolder h2 = {.fd = open("b", 0)};
    if (h2.fd >= 0) close(h2.fd);

    FdHolder h3{-1};
    h3 = FdHolder{open("c", 0)};
    if (h3.fd >= 0) close(h3.fd);

    FdHolder h4{-1};
    h4 = {open("d", 0)};
    if (h4.fd >= 0) close(h4.fd);

    return FdHolder{-1};
}

void ok_direct_acq_pair_std_pair_nested_and_ctor() {
    FdPair p{open("a", 0), open("b", 0)};
    if (p.a >= 0) close(p.a);
    if (p.b >= 0) close(p.b);

    std::pair<int, int> sp{open("c", 0), 0};
    if (sp.first >= 0) close(sp.first);

    OuterFdHolder o{{open("d", 0)}, 1};
    if (o.inner.fd >= 0) close(o.inner.fd);

    PlainFdReader r(open("e", 0));
    if (r.fd >= 0) close(r.fd);

    FdHolder arr_holder{open("f", 0)};
    RaiiHolderGuard g(arr_holder);

    g_holder = FdHolder{open("g", 0)};
    escape_holder(FdHolder{open("h", 0)});
}

void bad_leak_direct_acq_aggregate_basic() {
    FdHolder h{open("a", 0)};
    (void)h;
}  // expected-warning {{resource handle leaked without release}}

void bad_leak_direct_acq_aggregate_designated() {
    FdHolder h = {.fd = open("a", 0)};
    (void)h;
}  // expected-warning {{resource handle leaked without release}}

void bad_leak_direct_acq_pair_unused_and_partial() {
    {
        FdPair p{open("a", 0), open("b", 0)};
        (void)p;
    }  // expected-warning 2 {{resource handle leaked without release}}
    {
        FdPair p{open("c", 0), open("d", 0)};
        if (p.a >= 0) close(p.a);
    }  // expected-warning {{resource handle leaked without release}}
}

void bad_leak_direct_acq_std_pair_and_nested() {
    {
        std::pair<int, int> p{open("a", 0), 0};
        (void)p;
    }  // expected-warning {{resource handle leaked without release}}
    {
        OuterFdHolder o{{open("b", 0)}, 1};
        (void)o;
    }  // expected-warning {{resource handle leaked without release}}
    {
        PlainFdReader r(open("c", 0));
        (void)r;
    }  // expected-warning {{resource handle leaked without release}}
}

void bad_leak_direct_acq_aggregate_reassign_and_discarded_temp() {
    FdHolder h{open("a", 0)};
    if (h.fd < 0) return;
    h = FdHolder{open("b", 0)};  // expected-warning {{overwriting open resource handle leaks previous resource}}
    if (h.fd >= 0) close(h.fd);

    FdHolder h2{open("c", 0)};
    if (h2.fd >= 0) {
        h2.fd = open("d", 0);  // expected-warning {{overwriting open resource handle leaks previous resource}}
        if (h2.fd >= 0) close(h2.fd);
    }

    FdHolder h3{open("e", 0)};
    if (h3.fd >= 0) {
        h3 = FdHolder{-1};  // expected-warning {{overwriting open resource handle leaks previous resource}}
    }

    (void)FdHolder{open("f", 0)};  // expected-warning {{resource handle leaked without release}}
    inspect_holder(FdHolder{open("g", 0)});  // expected-warning {{resource handle leaked without release}}
}

// --- 9f. Preserving resource identity when copying tracked aggregate fields ---

void ok_copy_tracked_aggregate_fields() {
    int fd1 = open("a", 0);
    if (fd1 >= 0) {
        FdHolder h{fd1};
        int copy = h.fd;
        close(copy);
    }

    FdHolder h2{open("b", 0)};
    if (h2.fd >= 0) {
        int copy = h2.fd;
        close(copy);
    }

    std::pair<int, int> p{open("c", 0), 0};
    if (p.first >= 0) {
        int copy = -1;
        copy = p.first;
        close(copy);
    }

    OuterFdHolder o{{open("d", 0)}, 1};
    if (o.inner.fd >= 0) {
        int copy = o.inner.fd;
        close(copy);
    }

    OuterFdHolder o2{{open("e", 0)}, 2};
    if (o2.inner.fd >= 0) {
        FdHolder inner_copy = o2.inner;
        close(inner_copy.fd);
    }

    FdHolder h3{open("f", 0)};
    if (h3.fd >= 0) {
        int& ref = h3.fd;
        int copy = ref;
        close(copy);
    }
}

void bad_copy_tracked_aggregate_field_double_close_uac_and_leak() {
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            FdHolder h{fd};
            int copy = h.fd;
            close(copy);
            close(fd);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        FdHolder h{open("b", 0)};
        if (h.fd >= 0) {
            int copy = h.fd;
            close(copy);
            close(h.fd);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        FdHolder h{open("c", 0)};
        if (h.fd >= 0) {
            int copy = h.fd;
            close(h.fd);
            close(copy);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        FdHolder h{open("d", 0)};
        if (h.fd >= 0) {
            int copy = h.fd;
            close(copy);
            char buf[4];
            (void)read(h.fd, buf, sizeof(buf));  // expected-warning {{use of resource handle after close/release}}
        }
    }
    {
        FdHolder h{open("e", 0)};
        if (h.fd >= 0) {
            close(h.fd);
            int copy = h.fd;  // expected-warning {{use of resource handle after close/release}}
            (void)copy;
        }
    }
    {
        OuterFdHolder o{{open("f", 0)}, 1};
        if (o.inner.fd >= 0) {
            int copy = o.inner.fd;
            (void)copy;
        }
    }  // expected-warning {{resource handle leaked without release}}
}

// --- 9g. Independent aggregate fields kept separate across ownership transfer ---

void ok_independent_pair_fields_across_inner_scope() {
    FdPair p{-1, -1};
    {
        int a = open("a", 0);
        if (a < 0) return;
        int b = open("b", 0);
        if (b < 0) {
            close(a);
            return;
        }
        p = FdPair{a, b};
    }
    close(p.a);
    close(p.b);

    StreamPair sp{nullptr, nullptr};
    {
        FILE* f = fopen("c", "r");
        if (!f) return;
        FILE* proc = popen("ls", "r");
        if (!proc) {
            fclose(f);
            return;
        }
        sp = StreamPair{f, proc};
    }
    fclose(sp.a);
    pclose(sp.b);

    std::pair<int, int> stdp{-1, -1};
    {
        int a = open("d", 0);
        if (a < 0) return;
        int b = open("e", 0);
        if (b < 0) {
            close(a);
            return;
        }
        stdp = std::pair<int, int>{a, b};
    }
    close(stdp.first);
    close(stdp.second);

    NestedFdPair np{{-1}, {-1}};
    {
        int a = open("f", 0);
        if (a < 0) return;
        int b = open("g", 0);
        if (b < 0) {
            close(a);
            return;
        }
        np = NestedFdPair{{a}, {b}};
    }
    close(np.left.fd);
    close(np.right.fd);

    FdPair swapped{open("h", 0), open("i", 0)};
    swapped = FdPair{swapped.b, swapped.a};
    if (swapped.a >= 0) close(swapped.a);
    if (swapped.b >= 0) close(swapped.b);
}

void bad_leak_independent_pair_fields_close_one_only() {
    FdPair p{-1, -1};
    {
        int a = open("a", 0);
        if (a < 0) return;
        int b = open("b", 0);
        if (b < 0) {
            close(a);
            return;
        }
        p = FdPair{a, b};
    }
    close(p.a);
}  // expected-warning {{resource handle leaked without release}}

void bad_leak_independent_pair_fields_close_neither() {
    FdPair p{-1, -1};
    {
        int a = open("a", 0);
        if (a < 0) return;
        int b = open("b", 0);
        if (b < 0) {
            close(a);
            return;
        }
        p = FdPair{a, b};
    }
}  // expected-warning 2 {{resource handle leaked without release}}

void bad_double_close_and_mismatch_independent_pair_fields() {
    {
        FdPair p{-1, -1};
        {
            int a = open("a", 0);
            if (a < 0) return;
            int b = open("b", 0);
            if (b < 0) {
                close(a);
                return;
            }
            p = FdPair{a, b};
        }
        close(p.a);
        close(p.a);  // expected-warning {{double release/close of resource handle}}
        close(p.b);
    }
    {
        StreamPair sp{nullptr, nullptr};
        {
            FILE* f = fopen("c", "r");
            if (!f) return;
            FILE* proc = popen("ls", "r");
            if (!proc) {
                fclose(f);
                return;
            }
            sp = StreamPair{f, proc};
        }
        fclose(sp.b);  // expected-warning {{resource handle released with mismatched releaser}}
        pclose(sp.a);  // expected-warning {{resource handle released with mismatched releaser}}
    }
    {
        NestedFdPair np{{-1}, {-1}};
        {
            int a = open("d", 0);
            if (a < 0) return;
            int b = open("e", 0);
            if (b < 0) {
                close(a);
                return;
            }
            np = NestedFdPair{{a}, {b}};
        }
        close(np.left.fd);
    }  // expected-warning {{resource handle leaked without release}}
}

// --- 9h. Boolean conversions preserve resource ownership ---

static bool g_bool_sink = false;
void take_bool(bool v);

struct BoolBox {
    bool ok;
};

struct ImplicitBoolBox {
    bool ok;
    ImplicitBoolBox(bool v) : ok(v) {}
};

struct RaiiBoolBox {
    bool ok;
    explicit RaiiBoolBox(bool v) : ok(v) {}
    ~RaiiBoolBox() {}
};

bool ok_bool_conversion_checks_and_guards() {
    {
        FILE* f = fopen("a", "r");
        if (!f) return false;
        fclose(f);
    }
    {
        FILE* f = fopen("b", "r");
        if (f) {
            fclose(f);
        }
    }
    {
        FILE* f = fopen("c", "r");
        bool ok = f;
        if (ok) {
            fclose(f);
        }
    }
    {
        FILE* f = fopen("d", "r");
        bool ok = static_cast<bool>(f);
        if (!ok) return false;
        fclose(f);
    }
    {
        FILE* f = fopen("e", "r");
        if (static_cast<bool>(f)) {
            fclose(f);
            if (static_cast<bool>(f)) {
            }
        }
    }
    {
        FILE* f = fopen("f", "r");
        bool ok = (f != nullptr);
        if (ok) {
            fclose(f);
        }
    }
    {
        FILE* f = nullptr;
        if (bool ok = (f = fopen("g", "r"))) {
            (void)ok;
            fclose(f);
        }
    }
    return true;
}

FILE* ok_return_file_pointer() {
    FILE* f = fopen("a", "r");
    return f;
}

void* ok_return_file_as_void_pointer() {
    FILE* f = fopen("a", "r");
    return f;
}

bool bad_return_file_implicit_bool() {
    FILE* f = fopen("a", "r");
    return f;  // expected-warning {{resource handle leaked without release}}
}

bool bad_return_file_static_cast_bool() {
    FILE* f = fopen("a", "r");
    if (!f) return false;
    return static_cast<bool>(f);  // expected-warning {{resource handle leaked without release}}
}

bool bad_return_file_c_cast_bool() {
    FILE* f = fopen("a", "r");
    if (!f) return false;
    return (bool)f;  // expected-warning {{resource handle leaked without release}}
}

bool bad_return_file_functional_cast_bool() {
    FILE* f = fopen("a", "r");
    if (!f) return false;
    return bool(f);  // expected-warning {{resource handle leaked without release}}
}

bool bad_return_fd_implicit_bool() {
    int fd = open("a", 0);
    if (fd < 0) return false;
    return fd;  // expected-warning {{resource handle leaked without release}}
}

bool bad_return_fd_static_cast_bool() {
    int fd = open("a", 0);
    if (fd < 0) return false;
    return static_cast<bool>(fd);  // expected-warning {{resource handle leaked without release}}
}

int bad_return_fd_cast_bool_to_int() {
    int fd = open("a", 0);
    if (fd < 0) return 0;
    return static_cast<int>(static_cast<bool>(fd));  // expected-warning {{resource handle leaked without release}}
}

bool bad_return_bool_copy_of_file() {
    FILE* f = fopen("a", "r");
    bool b = f;
    return b;  // expected-warning {{resource handle leaked without release}}
}

bool bad_return_bool_cast_copy_of_file() {
    FILE* f = fopen("a", "r");
    if (!f) return false;
    bool b = static_cast<bool>(f);
    return b;  // expected-warning {{resource handle leaked without release}}
}

bool bad_return_file_neq_nullptr() {
    FILE* f = fopen("a", "r");
    return f != nullptr;  // expected-warning {{resource handle leaked without release}}
}

bool bad_return_ternary_implicit_bool(bool cond) {
    FILE* f1 = fopen("a", "r");
    FILE* f2 = fopen("b", "r");
    return cond ? f1 : f2;  // expected-warning 2 {{resource handle leaked without release}}
}

bool bad_return_ternary_static_cast_bool(bool cond) {
    FILE* f = fopen("a", "r");
    if (!f) return false;
    return cond ? static_cast<bool>(f) : false;  // expected-warning {{resource handle leaked without release}}
}

BoolBox bad_return_bool_box_from_file() {
    FILE* f = fopen("a", "r");
    return BoolBox{static_cast<bool>(f)};  // expected-warning {{resource handle leaked without release}}
}

ImplicitBoolBox bad_return_implicit_bool_box_from_file() {
    FILE* f = fopen("a", "r");
    return ImplicitBoolBox(f);  // expected-warning {{resource handle leaked without release}}
}

void bad_bool_sinks_do_not_escape() {
    {
        FILE* f = fopen("a", "r");
        take_bool(f);
    }  // expected-warning {{resource handle leaked without release}}
    {
        FILE* f = fopen("b", "r");
        g_bool_sink = f;
    }  // expected-warning {{resource handle leaked without release}}
    {
        FILE* f = fopen("c", "r");
        g_bool_sink = static_cast<bool>(f);
    }  // expected-warning {{resource handle leaked without release}}
    {
        FILE* f = fopen("d", "r");
        bool arr[1] = {static_cast<bool>(f)};
        (void)arr;
    }  // expected-warning {{resource handle leaked without release}}
    {
        FILE* f = fopen("e", "r");
        RaiiBoolBox rb(f);
        (void)rb;
    }  // expected-warning {{resource handle leaked without release}}
    {
        FILE* f = fopen("f", "r");
        auto lam = [ok = static_cast<bool>(f)] { return ok; };
        (void)lam;
    }  // expected-warning {{resource handle leaked without release}}
}

bool bad_direct_acquirer_converted_to_bool() {
    bool b1 = fopen("a", "r");  // expected-warning {{resource handle leaked without release}}
    bool b2 = static_cast<bool>(fopen("b", "r"));  // expected-warning {{resource handle leaked without release}}
    (void)b1;
    (void)b2;
    return fopen("c", "r");  // expected-warning {{resource handle leaked without release}}
}

bool bad_direct_acquirer_static_cast_bool_return() {
    return static_cast<bool>(fopen("a", "r"));  // expected-warning {{resource handle leaked without release}}
}

// --- 9i. Reference-owned materialized temporaries ---

void ok_temp_owning_local_refs(bool cond) {
    {
        const int& fd = open("a", 0);
        if (fd < 0) return;
        close(fd);
    }
    {
        int&& fd = open("b", 0);
        if (fd >= 0) close(fd);
    }
    {
        FILE* const& f = fopen("c", "r");
        if (!f) return;
        fclose(f);
    }
    {
        const FdHolder& h = FdHolder{open("d", 0)};
        if (h.fd < 0) return;
        close(h.fd);
    }
    {
        const int& fd = cond ? open("e", 0) : open("f", 0);
        if (fd >= 0) close(fd);
    }
    {
        const int& fd = {open("g", 0)};
        if (fd >= 0) close(fd);
    }
    {
        const int& fd = FdHolder{open("h", 0)}.fd;
        if (fd >= 0) close(fd);
    }
    {
        const int& fd = open("i", 0);
        if (fd >= 0) {
            int copy = fd;
            close(copy);
        }
    }
    {
        const int& fd = open("j", 0);
        const int& alias = fd;
        if (alias >= 0) close(alias);
    }
    {
        const FdHolder& h = FdHolder{open("k", 0)};
        const int& rfd = h.fd;
        if (rfd >= 0) close(rfd);
    }
    {
        const FdPair& p = FdPair{open("l", 0), open("m", 0)};
        if (p.a >= 0) close(p.a);
        if (p.b >= 0) close(p.b);
    }
    {
        const CustomBoxHandle& box = acquire_custom_box();
        release_custom_box(box);
    }
    {
        // Ordinary local references to existing locals continue aliasing the referent.
        int fd = open("n", 0);
        if (fd >= 0) {
            int& r1 = fd;
            const int& r2 = r1;
            int&& r3 = std::move(fd);
            (void)r2;
            close(r3);
        }
    }
    {
        // Boolean ref guard over a local FILE* preserves guard refinement without escaping.
        FILE* f = fopen("o", "r");
        const bool& ok = f;
        if (!ok) return;
        fclose(f);
    }
}

int ok_return_temp_owning_ref_fd() {
    const int& fd = open("a", 0);
    return fd;
}

FdHolder ok_return_temp_owning_ref_holder() {
    const FdHolder& h = FdHolder{open("a", 0)};
    return h;
}

void bad_leak_temp_owning_local_refs(bool cond) {
    {
        const int& fd = open("a", 0);
        (void)fd;
    }  // expected-warning {{resource handle leaked without release}}
    {
        int&& fd = open("b", 0);
        (void)fd;
    }  // expected-warning {{resource handle leaked without release}}
    {
        FILE* const& f = fopen("c", "r");
        (void)f;
    }  // expected-warning {{resource handle leaked without release}}
    {
        const FdHolder& h = FdHolder{open("d", 0)};
        (void)h;
    }  // expected-warning {{resource handle leaked without release}}
    {
        const int& fd = cond ? open("e", 0) : open("f", 0);
        (void)fd;
    }  // expected-warning {{resource handle leaked without release}}
    {
        const int& fd = {open("g", 0)};
        (void)fd;
    }  // expected-warning {{resource handle leaked without release}}
    {
        const int& fd = FdHolder{open("h", 0)}.fd;
        (void)fd;
    }  // expected-warning {{resource handle leaked without release}}
    {
        const int& fd = FdPair{open("i", 0), open("j", 0)}.a;  // expected-warning {{resource handle leaked without release}}
        if (fd >= 0) close(fd);
    }
    {
        const CustomBoxHandle& box = acquire_custom_box();
        (void)box;
    }  // expected-warning {{resource handle leaked without release}}
}

void bad_temp_owning_ref_double_close_uac_mismatch_and_overwrite() {
    {
        const int& fd = open("a", 0);
        if (fd >= 0) {
            close(fd);
            close(fd);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        const int& fd = open("b", 0);
        if (fd >= 0) {
            int copy = fd;
            close(copy);
            close(fd);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        const int& fd = open("c", 0);
        if (fd >= 0) {
            close(fd);
            char buf[4];
            (void)read(fd, buf, sizeof(buf));  // expected-warning {{use of resource handle after close/release}}
        }
    }
    {
        FILE* const& f = fopen("d", "r");
        if (f) {
            pclose(f);  // expected-warning {{resource handle released with mismatched releaser}}
        }
    }
    {
        int&& fd = open("e", 0);
        if (fd >= 0) {
            fd = open("f", 0);  // expected-warning {{overwriting open resource handle leaks previous resource}}
            if (fd >= 0) close(fd);
        }
    }
    {
        const FdPair& p = FdPair{open("g", 0), open("h", 0)};
        if (p.a >= 0) close(p.a);
    }  // expected-warning {{resource handle leaked without release}}
}

bool bad_return_temp_owning_file_ref_as_bool() {
    FILE* const& f = fopen("a", "r");
    return f;  // expected-warning {{resource handle leaked without release}}
}

bool bad_return_bool_ref_to_local_file() {
    FILE* f = fopen("a", "r");
    const bool& ok = f;
    return ok;  // expected-warning {{resource handle leaked without release}}
}

// --- 9j. Conditional alias joins (round 11) ---

void ok_conditional_alias_reset_then_close_orig(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return;
    int copy = fd;
    if (cond) {
        copy = -1;
    }
    close(fd);
}

void ok_conditional_alias_assign_then_close_orig(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return;
    int copy = -1;
    if (cond) {
        copy = fd;
    }
    close(fd);
}

int ok_conditional_alias_reset_then_return_orig(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    int copy = fd;
    if (cond) {
        copy = -1;
    }
    return fd;
}

void ok_conditional_alias_if_copy_else_orig(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return;
    int copy = fd;
    if (cond) {
        copy = -1;
    }
    if (copy >= 0) {
        close(copy);
    } else {
        close(fd);
    }
}

void ok_conditional_alias_overwrite_and_inner_scope(bool c1, bool c2) {
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        int copy = fd;
        if (c1) copy = -1;
        if (c2) copy = -1;
        close(fd);
    }
    {
        int fd = open("b", 0);
        if (fd < 0) return;
        {
            int copy = fd;
            if (c1) copy = -1;
        }
        close(fd);
    }
    {
        int fd = open("c", 0);
        if (fd < 0) return;
        int b = fd;
        if (c1) b = -1;
        int c = b;
        if (c2) c = -1;
        close(fd);
    }
    {
        int fd = open("d", 0);
        if (fd < 0) return;
        int b = fd;
        if (c1) b = -1;
        int c = b;
        if (c2) {
            (void)c;
        }
        close(fd);
    }
    {
        int fd = open("e", 0);
        if (fd < 0) return;
        int b = fd;
        if (c1) {
            close(b);
            b = -1;
        } else {
            close(fd);
        }
    }
    {
        FILE* f = fopen("f", "r");
        if (!f) return;
        FILE* copy = f;
        if (c1) copy = nullptr;
        fclose(f);
    }
    {
        int fd = open("g", 0);
        if (fd < 0) return;
        FdHolder h{fd};
        if (c1) h.fd = -1;
        close(fd);
    }
}

void ok_conditional_alias_two_fds_and_ternary(bool cond) {
    {
        int fd1 = open("a", 0);
        int fd2 = open("b", 0);
        if (fd1 < 0) {
            if (fd2 >= 0) close(fd2);
            return;
        }
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        int copy = -1;
        if (cond) {
            copy = fd1;
        } else {
            copy = fd2;
        }
        close(fd1);
        close(fd2);
    }
    {
        int fd = open("c", 0);
        if (fd < 0) return;
        int copy = cond ? fd : -1;
        (void)copy;
        close(fd);
    }
    {
        int fd1 = open("d", 0);
        int fd2 = open("e", 0);
        if (fd1 < 0) {
            if (fd2 >= 0) close(fd2);
            return;
        }
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        int copy = cond ? fd1 : fd2;
        (void)copy;
        close(fd1);
        close(fd2);
    }
}

void bad_conditional_alias_diagnostics(bool cond) {
    {
        // Independent acquisition on branch 1 must still leak after close(fd).
        int fd = open("a", 0);
        if (fd < 0) return;
        int copy = fd;
        if (cond) {
            copy = open("b", 0);
        }
        close(fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Unconditional close(copy) does not release fd on the cond==true path.
        int fd = open("c", 0);
        if (fd < 0) return;
        int copy = fd;
        if (cond) {
            copy = -1;
        }
        close(copy);
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Guarded close(copy) without else close(fd) leaks fd on the cond==true path.
        int fd = open("d", 0);
        if (fd < 0) return;
        int copy = fd;
        if (cond) {
            copy = -1;
        }
        if (copy >= 0) {
            close(copy);
        }
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Closing fd then closing surviving copy is a double close.
        int fd = open("e", 0);
        if (fd < 0) return;
        int copy = fd;
        if (cond) {
            copy = -1;
        }
        close(fd);
        if (copy >= 0) {
            close(copy);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        // Using surviving copy after close(fd) is a use-after-close.
        int fd = open("f", 0);
        if (fd < 0) return;
        int copy = fd;
        if (cond) {
            copy = -1;
        }
        close(fd);
        if (copy >= 0) {
            char buf[4];
            (void)read(copy, buf, sizeof(buf));  // expected-warning {{use of resource handle after close/release}}
        }
    }
    {
        // Closing copy when valid then unconditionally closing fd is a double close on cond==false.
        int fd = open("g", 0);
        if (fd < 0) return;
        int copy = fd;
        if (cond) {
            copy = -1;
        }
        if (copy >= 0) {
            close(copy);
        }
        close(fd);  // expected-warning {{double release/close of resource handle}}
    }
    {
        // Overwriting fd when copy may be -1 leaks fd on cond==true.
        int fd = open("h", 0);
        if (fd < 0) return;
        int copy = fd;
        if (cond) {
            copy = -1;
        }
        fd = -1;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        if (copy >= 0) {
            close(copy);
        }
    }
    {
        // Ternary with independent acquisition still leaks.
        int fd = open("i", 0);
        if (fd < 0) return;
        int copy = cond ? fd : open("j", 0);
        (void)copy;
        close(fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Neither fd nor copy closed leaks once.
        int fd = open("k", 0);
        if (fd < 0) return;
        int copy = fd;
        if (cond) {
            copy = -1;
        }
        (void)copy;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Two-fd join closing only fd1 still leaks fd2.
        int fd1 = open("l", 0);
        int fd2 = open("m", 0);
        if (fd1 < 0) {
            if (fd2 >= 0) close(fd2);
            return;
        }
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        int copy = -1;
        if (cond) {
            copy = fd1;
        } else {
            copy = fd2;
        }
        (void)copy;
        close(fd1);
    }  // expected-warning {{resource handle leaked without release}}
}

// --- 9k. Default member initializers & implicit/defaulted constructors (round 11) ---

struct DmiHolder {
    int fd = open("a", 0);
};

struct DmiHolderWithExtra {
    int fd = open("a", 0);
    int x;
};

struct DmiOuterBrace {
    DmiHolder inner{};
};

struct DmiOuterImplicit {
    DmiHolder inner;
};

struct DmiPair {
    DmiHolder a;
    DmiHolder b;
};

struct DmiDerived : DmiHolder {
    int x = 1;
};

struct DmiUserCtor {
    int fd = open("a", 0);
    int x = 0;
    DmiUserCtor() = default;
    explicit DmiUserCtor(int v) : x(v) {}
    DmiUserCtor(int f, int v) : fd(f), x(v) {}
};

struct DmiCustomBox {
    CustomBoxHandle box = acquire_custom_box();
};

struct RaiiDmiHolder {
    int fd = open("a", 0);
    ~RaiiDmiHolder() {
        if (fd >= 0) close(fd);
    }
};

DmiHolder ok_dmi_make_brace() {
    DmiHolder h{};
    return h;
}

DmiHolder ok_dmi_make_default() {
    DmiHolder h;
    return h;
}

DmiHolder ok_dmi_return_temp() {
    return DmiHolder{};
}

void ok_dmi_closed_and_overridden() {
    {
        DmiHolder h{};
        if (h.fd >= 0) close(h.fd);
    }
    {
        DmiHolder h;
        if (h.fd >= 0) close(h.fd);
    }
    {
        DmiHolder h{-1};
        (void)h;
    }
    {
        DmiHolderWithExtra h{.x = 1};
        if (h.fd >= 0) close(h.fd);
    }
    {
        DmiHolderWithExtra h{-1, 1};
        (void)h;
    }
    {
        DmiOuterBrace o;
        if (o.inner.fd >= 0) close(o.inner.fd);
    }
    {
        DmiOuterImplicit o;
        if (o.inner.fd >= 0) close(o.inner.fd);
    }
    {
        DmiOuterImplicit o{};
        if (o.inner.fd >= 0) close(o.inner.fd);
    }
    {
        DmiPair p;
        if (p.a.fd >= 0) close(p.a.fd);
        if (p.b.fd >= 0) close(p.b.fd);
    }
    {
        DmiDerived d;
        if (d.fd >= 0) close(d.fd);
    }
    {
        DmiUserCtor a;
        if (a.fd >= 0) close(a.fd);
        DmiUserCtor b(1);
        if (b.fd >= 0) close(b.fd);
        DmiUserCtor c(-1, 1);
        (void)c;
    }
    {
        // Copying an overridden (unowned) holder must not re-run the default member initializer.
        DmiHolder a{-1};
        DmiHolder b = a;
        (void)b;
    }
    {
        // Copying an open DMI holder transfers ownership via alias.
        DmiHolder a{};
        DmiHolder b = a;
        if (b.fd >= 0) close(b.fd);
    }
    {
        // Reassigning after close with a fresh DMI temporary and closing again.
        DmiHolder h{};
        if (h.fd >= 0) close(h.fd);
        h = DmiHolder{};
        if (h.fd >= 0) close(h.fd);
    }
    {
        int fd1 = DmiHolder{}.fd;
        if (fd1 >= 0) close(fd1);
        int fd2 = DmiHolder().fd;
        if (fd2 >= 0) close(fd2);
    }
    {
        DmiCustomBox b;
        release_custom_box(b.box);
    }
    {
        RaiiDmiHolder r1;
        RaiiDmiHolder r2{};
        (void)RaiiDmiHolder{};
        (void)r1;
        (void)r2;
    }
}

void bad_dmi_leaks() {
    {
        DmiHolder h{};
        (void)h;
    }  // expected-warning {{resource handle leaked without release}}
    {
        DmiHolder h;
        (void)h;
    }  // expected-warning {{resource handle leaked without release}}
    {
        DmiHolderWithExtra h{.x = 1};
        (void)h;
    }  // expected-warning {{resource handle leaked without release}}
    {
        DmiOuterBrace o;
        (void)o;
    }  // expected-warning {{resource handle leaked without release}}
    {
        DmiOuterImplicit o;
        (void)o;
    }  // expected-warning {{resource handle leaked without release}}
    {
        DmiOuterImplicit o{};
        (void)o;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Sibling fields of the same struct type must both be tracked independently.
        DmiPair p;
        if (p.a.fd >= 0) close(p.a.fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        DmiDerived d;
        (void)d;
    }  // expected-warning {{resource handle leaked without release}}
    {
        DmiDerived d{};
        (void)d;
    }  // expected-warning {{resource handle leaked without release}}
    {
        DmiUserCtor a;
        (void)a;
    }  // expected-warning {{resource handle leaked without release}}
    {
        DmiUserCtor b(1);
        (void)b;
    }  // expected-warning {{resource handle leaked without release}}
    {
        DmiCustomBox b;
        (void)b;
    }  // expected-warning {{resource handle leaked without release}}
    {
        DmiHolder h{-1};
        h = DmiHolder{};
    }  // expected-warning {{resource handle leaked without release}}
    {
        DmiHolder h{};
        h = DmiHolder{};  // expected-warning {{overwriting open resource handle leaks previous resource}}
        if (h.fd >= 0) close(h.fd);
    }
    {
        (void)DmiHolder{};  // expected-warning {{resource handle leaked without release}}
        (void)DmiHolder();  // expected-warning {{resource handle leaked without release}}
        int x = DmiHolderWithExtra{.x = 1}.x;  // expected-warning {{resource handle leaked without release}}
        (void)x;
    }
    {
        int fd = DmiHolder{}.fd;
        (void)fd;
    }  // expected-warning {{resource handle leaked without release}}
}

// --- 9l. Aliased cross-field aggregate snapshots (round 12) ---

void ok_cross_field_aliased_snapshot_ownership(bool cond) {
    {
        // Both RHS fields read non-owning alias p.a while old p.b owns BitOpen.
        FdPair p{open("a", 0), -1};
        if (p.a < 0) return;
        p.b = p.a;
        p = FdPair{p.a, p.a};
        close(p.a);
    }
    {
        // Closing p.b after p = FdPair{p.a, p.a} also releases the shared handle.
        FdPair p{open("b", 0), -1};
        if (p.a < 0) return;
        p.b = p.a;
        p = FdPair{p.a, p.a};
        close(p.b);
    }
    {
        // Swap when p.b owns BitOpen and p.a is Escaped.
        FdPair p{open("c", 0), -1};
        if (p.a < 0) return;
        p.b = p.a;
        p = FdPair{p.b, p.a};
        close(p.a);
    }
    {
        // Swap when p.a owns BitOpen and p.b is Escaped.
        int t = open("d", 0);
        if (t < 0) return;
        FdPair p{-1, t};
        p.a = p.b;
        t = -1;
        p = FdPair{p.b, p.a};
        close(p.b);
    }
    {
        // External variable already holds BitOpen; replacement fields must alias it.
        FdPair p{open("e", 0), -1};
        if (p.a < 0) return;
        int external = p.a;
        p.b = p.a;
        p = FdPair{p.a, p.a};
        close(external);
    }
    {
        // External variable already holds BitOpen; closing replacement field closes external.
        FdPair p{open("f", 0), -1};
        if (p.a < 0) return;
        int external = p.a;
        p.b = p.a;
        p = FdPair{p.a, p.a};
        close(p.a);
    }
    {
        // Old p.b owns BitOpen while external holds BitEscaped; closing external releases all.
        FdPair p{open("g", 0), -1};
        if (p.a < 0) return;
        p.b = p.a;
        int external = p.a;
        p = FdPair{p.a, p.a};
        close(external);
    }
    {
        // Old p.b owns BitOpen while external holds BitEscaped; closing p.b releases all.
        FdPair p{open("h", 0), -1};
        if (p.a < 0) return;
        p.b = p.a;
        int external = p.a;
        (void)external;
        p = FdPair{p.a, p.a};
        close(p.b);
    }
    {
        // Conditional alias dep on moved field survives cross-field snapshot.
        int ext = open("i", 0);
        if (ext < 0) return;
        FdPair p{-1, -1};
        if (cond) p.b = ext;
        p = FdPair{p.b, -1};
        close(ext);
    }
    {
        // External slot conditionally depending on moved field gets remapped to new target.
        FdPair p{open("j", 0), -1};
        if (p.a < 0) return;
        int q = cond ? p.a : -1;
        (void)q;
        p = FdPair{-1, p.a};
        close(p.b);
    }
    {
        // Conditional alias created in the same cross-field assignment remaps to moved owner.
        FdPair p{-1, open("k", 0)};
        if (p.b < 0) return;
        p = FdPair{p.b, cond ? p.b : -1};
        close(p.a);
    }
}

void bad_cross_field_aliased_snapshot_ownership(bool cond) {
    {
        // Both RHS fields read non-owning alias p.a while old p.b owns BitOpen -> must leak!
        FdPair p{open("a", 0), -1};
        if (p.a < 0) return;
        p.b = p.a;
        p = FdPair{p.a, p.a};
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Replacement fields from same alias group remain must-aliased -> double close!
        FdPair p{open("b", 0), -1};
        if (p.a < 0) return;
        p.b = p.a;
        p = FdPair{p.a, p.a};
        close(p.a);
        close(p.b);  // expected-warning {{double release/close of resource handle}}
    }
    {
        // Swap when p.a owns BitOpen and p.b is Escaped -> must NOT silently drop BitOpen!
        int t = open("c", 0);
        if (t < 0) return;
        FdPair p{-1, t};
        p.a = p.b;
        t = -1;
        p = FdPair{p.b, p.a};
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Swap when p.b owns BitOpen and p.a is Escaped -> must leak if unclosed.
        FdPair p{open("d", 0), -1};
        if (p.a < 0) return;
        p.b = p.a;
        p = FdPair{p.b, p.a};
    }  // expected-warning {{resource handle leaked without release}}
    {
        // External surviving variable holds BitEscaped, old p.b holds BitOpen -> leak ONCE.
        FdPair p{open("e", 0), -1};
        if (p.a < 0) return;
        p.b = p.a;
        int external = p.a;
        (void)external;
        p = FdPair{p.a, p.a};
    }  // expected-warning {{resource handle leaked without release}}
    {
        // External surviving variable holds BitOpen -> leak ONCE (no double ownership).
        FdPair p{open("f", 0), -1};
        if (p.a < 0) return;
        int external = p.a;
        p.b = p.a;
        (void)external;
        p = FdPair{p.a, p.a};
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Overwriting both fields with -1 when no external alias exists -> overwrite leak.
        FdPair p{open("g", 0), -1};
        if (p.a < 0) return;
        p.b = p.a;
        p = FdPair{-1, -1};  // expected-warning {{overwriting open resource handle leaks previous resource}}
    }
    {
        // Conditional read of overwritten old p.a must not become dependent on the NEW p.a.
        FdPair p{open("h", 0), -1};
        if (p.a < 0) return;
        p = FdPair{open("i", 0), cond ? p.a : -1};  // expected-warning {{overwriting open resource handle leaks previous resource}}
        if (p.a >= 0) close(p.a);
    }  // expected-warning {{resource handle leaked without release}}
}

// --- 9m. Constructor-body effects on member/default initializers (round 12) ---

struct CtorClosesDmi {
    int fd = open("a", 0);
    CtorClosesDmi() {
        if (fd >= 0) close(fd);
    }
};

struct CtorClosesMemInit {
    int fd;
    CtorClosesMemInit() : fd(open("a", 0)) {
        if (fd >= 0) close(fd);
    }
};

struct CtorOverwritesDmi {
    int fd = open("a", 0);
    CtorOverwritesDmi() { fd = -1; }
};

struct CtorOutOfLineDmi {
    int fd = open("a", 0);
    CtorOutOfLineDmi();
};

struct CtorCallsHelperDmi {
    int fd = open("a", 0);
    CtorCallsHelperDmi() { do_log(); }
};

struct OuterWithCtorClosesDmi {
    CtorClosesDmi inner;
};

struct DerivedFromCtorClosesDmi : CtorClosesDmi {
    int x = 1;
};

struct DerivedClosesBaseDmi : DmiHolder {
    DerivedClosesBaseDmi() {
        if (fd >= 0) close(fd);
    }
};

struct DelegatingClosesDmi {
    int fd = open("a", 0);
    explicit DelegatingClosesDmi(int) {
        if (fd >= 0) close(fd);
    }
    DelegatingClosesDmi() : DelegatingClosesDmi(0) {}
};

struct CtorOverridesDmiToInvalid {
    int fd = open("a", 0);
    CtorOverridesDmiToInvalid() : fd(-1) {}
};

struct OuterOverridesDmi {
    CtorOverridesDmiToInvalid inner;
};

struct CtorEmptyBodyDmi {
    int fd = open("a", 0);
    CtorEmptyBodyDmi() {}
};

struct CtorOutOfLineDefaultDmi {
    int fd = open("a", 0);
    CtorOutOfLineDefaultDmi();
};
inline CtorOutOfLineDefaultDmi::CtorOutOfLineDefaultDmi() = default;

struct CtorEmptyBodyMemInit {
    int fd;
    CtorEmptyBodyMemInit() : fd(open("a", 0)) {}
};

struct OuterEmptyBodyDmi {
    CtorEmptyBodyDmi inner;
};

void ok_ctor_body_effects_and_trivial_empty_ctors() {
    {
        CtorClosesDmi h;
        CtorClosesDmi h2{};
        (void)CtorClosesDmi();
        int fd = CtorClosesDmi().fd;
        (void)h;
        (void)h2;
        (void)fd;
    }
    {
        CtorClosesMemInit h;
        (void)h;
    }
    {
        CtorOverwritesDmi h;
        (void)h;
    }
    {
        CtorOutOfLineDmi h;
        (void)h;
    }
    {
        CtorCallsHelperDmi h;
        (void)h;
    }
    {
        OuterWithCtorClosesDmi o;
        OuterWithCtorClosesDmi o2{};
        (void)o;
        (void)o2;
    }
    {
        DerivedFromCtorClosesDmi d;
        DerivedFromCtorClosesDmi d2{};
        DerivedClosesBaseDmi d3;
        (void)d;
        (void)d2;
        (void)d3;
    }
    {
        DelegatingClosesDmi d;
        (void)d;
    }
    {
        OuterOverridesDmi o;
        OuterOverridesDmi o2{};
        (void)o;
        (void)o2;
    }
    {
        CtorEmptyBodyDmi h;
        if (h.fd >= 0) close(h.fd);
    }
    {
        CtorOutOfLineDefaultDmi h;
        if (h.fd >= 0) close(h.fd);
    }
    {
        CtorEmptyBodyMemInit h;
        if (h.fd >= 0) close(h.fd);
    }
    {
        OuterEmptyBodyDmi o;
        if (o.inner.fd >= 0) close(o.inner.fd);
    }
}

void bad_trivial_empty_and_defaulted_ctor_dmi_leaks() {
    {
        CtorEmptyBodyDmi h;
        (void)h;
    }  // expected-warning {{resource handle leaked without release}}
    {
        CtorOutOfLineDefaultDmi h;
        (void)h;
    }  // expected-warning {{resource handle leaked without release}}
    {
        CtorEmptyBodyMemInit h;
        (void)h;
    }  // expected-warning {{resource handle leaked without release}}
    {
        OuterEmptyBodyDmi o;
        (void)o;
    }  // expected-warning {{resource handle leaked without release}}
}

// --- 9n. Lambda field-path summaries, structured bindings, and ctor body effects (round 17) ---

void ok_lambda_field_path_summaries() {
    {
        FdPair p{open("a", 0), open("b", 0)};
        auto cleanup = [&p] {
            if (p.a >= 0) close(p.a);
        };
        cleanup();
        if (p.b >= 0) close(p.b);
    }
    {
        FdPair p{open("a", 0), open("b", 0)};
        auto cleanup = [&] {
            if (p.a >= 0) close(p.a);
        };
        cleanup();
        if (p.b >= 0) close(p.b);
    }
    {
        FdPair p{open("a", 0), open("b", 0)};
        auto cleanup = [&a = p.a] {
            if (a >= 0) close(a);
        };
        cleanup();
        if (p.b >= 0) close(p.b);
    }
    {
        NestedFdPair n{{open("a", 0)}, {open("b", 0)}};
        auto cleanup = [&n] {
            if (n.left.fd >= 0) close(n.left.fd);
        };
        cleanup();
        if (n.right.fd >= 0) close(n.right.fd);
    }
    {
        FdPair p{open("a", 0), open("b", 0)};
        ScopeGuard g([&p] {
            if (p.a >= 0) close(p.a);
        });
        if (p.b >= 0) close(p.b);
    }
    {
        // Escaping the whole aggregate inside a lambda still escapes all of its fields.
        FdHolder h{open("a", 0)};
        auto esc = [&h] { g_holder = h; };
        esc();
    }
}

int ok_lambda_field_path_return() {
    FdPair p{open("a", 0), open("b", 0)};
    auto get_a = [&p] { return p.a; };
    if (p.b >= 0) close(p.b);
    return get_a();
}

void bad_lambda_field_path_sibling_leaks() {
    {
        // Exact Codex repro: closing p.a in lambda must not suppress leak of p.b.
        FdPair p{open("a", 0), open("b", 0)};
        auto cleanup = [&p] {
            if (p.a >= 0) close(p.a);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        FdPair p{open("a", 0), open("b", 0)};
        auto cleanup = [&] {
            if (p.a >= 0) close(p.a);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        FdPair p{open("a", 0), open("b", 0)};
        auto cleanup = [&a = p.a] {
            if (a >= 0) close(a);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        NestedFdPair n{{open("a", 0)}, {open("b", 0)}};
        auto cleanup = [&n] {
            if (n.left.fd >= 0) close(n.left.fd);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        FdPair p{open("a", 0), open("b", 0)};
        ScopeGuard g([&p] {
            if (p.a >= 0) close(p.a);
        });
    }  // expected-warning {{resource handle leaked without release}}
    {
        FdPair p{open("a", 0), open("b", 0)};
        auto cleanup = [&p] {
            int& r = p.a;
            if (r >= 0) close(r);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
}

int bad_lambda_field_path_return_sibling_leak() {
    FdPair p{open("a", 0), open("b", 0)};
    auto get_a = [&p] { return p.a; };
    return get_a();  // expected-warning {{resource handle leaked without release}}
}

void ok_structured_bindings(FdHolder& out_param) {
    {
        // Exact Codex repro: reference structured binding releases h.fd.
        FdHolder h{open("a", 0)};
        auto& [fd] = h;
        if (fd >= 0) close(fd);
    }
    {
        const FdHolder h{open("a", 0)};
        const auto& [fd] = h;
        if (fd >= 0) close(fd);
    }
    {
        FdHolder h{open("a", 0)};
        auto&& [fd] = h;
        if (fd >= 0) close(fd);
    }
    {
        const auto& [a, b] = FdPair{open("a", 0), open("b", 0)};
        if (a >= 0) close(a);
        if (b >= 0) close(b);
    }
    {
        auto&& [a, b] = FdPair{open("a", 0), open("b", 0)};
        if (a >= 0) close(a);
        if (b >= 0) close(b);
    }
    {
        auto [a, b] = FdPair{open("a", 0), open("b", 0)};
        if (a >= 0) close(a);
        if (b >= 0) close(b);
    }
    {
        FdHolder h{open("a", 0)};
        auto [fd] = h;
        if (fd >= 0) close(fd);
    }
    {
        FdHolder h{open("a", 0)};
        auto [fd] = h;
        (void)fd;
        if (h.fd >= 0) close(h.fd);
    }
    {
        FdHolder h{open("a", 0)};
        auto& [fd] = h;
        int alias = fd;
        if (alias >= 0) close(alias);
    }
    {
        OuterFdHolder o{{open("a", 0)}, 1};
        auto& [inner, tag] = o;
        (void)tag;
        auto& [fd] = inner;
        if (fd >= 0) close(fd);
    }
    {
        std::pair<int, int> sp{open("a", 0), 0};
        auto& [a, b] = sp;
        (void)b;
        if (a >= 0) close(a);
    }
    {
        // Assigning to a non-tracked structured binding (ref param) escapes the handle.
        int raw = open("a", 0);
        auto& [fd] = out_param;
        fd = raw;
    }
    {
        // Interop: structured binding (by-ref and by-value) inside a reference-capturing lambda.
        FdPair p{open("a", 0), open("b", 0)};
        auto cleanup = [&p] {
            auto& [a, b] = p;
            (void)b;
            if (a >= 0) close(a);
        };
        cleanup();
        if (p.b >= 0) close(p.b);
    }
    {
        FdPair p{open("a", 0), open("b", 0)};
        auto cleanup = [&p] {
            auto [a, b] = p;
            (void)b;
            if (a >= 0) close(a);
        };
        cleanup();
        if (p.b >= 0) close(p.b);
    }
    {
        // C++17 if-init with structured binding.
        if (auto [fd] = FdHolder{open("a", 0)}; fd >= 0) {
            close(fd);
        }
    }
}

int ok_structured_binding_return() {
    FdHolder h{open("a", 0)};
    auto& [fd] = h;
    return fd;
}

void bad_structured_bindings() {
    {
        FdHolder h{open("a", 0)};
        auto& [fd] = h;
        (void)fd;
    }  // expected-warning {{resource handle leaked without release}}
    {
        auto [a, b] = FdPair{open("a", 0), open("b", 0)};
        if (a >= 0) close(a);
    }  // expected-warning {{resource handle leaked without release}}
    {
        const auto& [a, b] = FdPair{open("a", 0), open("b", 0)};
        if (a >= 0) close(a);
    }  // expected-warning {{resource handle leaked without release}}
    {
        FdHolder h{open("a", 0)};
        auto& [fd] = h;
        if (fd >= 0) {
            close(fd);
            close(h.fd);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        FdHolder h{open("a", 0)};
        auto& [fd] = h;
        if (fd >= 0) {
            close(fd);
            char c = 0;
            (void)read(fd, &c, 1);  // expected-warning {{use of resource handle after close/release}}
        }
    }
    {
        FdHolder h{open("a", 0)};
        auto& [fd] = h;
        if (fd >= 0) {
            fd = open("b", 0);  // expected-warning {{overwriting open resource handle leaks previous resource}}
            if (fd >= 0) close(fd);
        }
    }
    {
        FdPair p{open("a", 0), open("b", 0)};
        auto cleanup = [&p] {
            auto& [a, b] = p;
            (void)b;
            if (a >= 0) close(a);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        FdPair p{open("a", 0), open("b", 0)};
        auto cleanup = [&p] {
            auto [a, b] = p;
            (void)b;
            if (a >= 0) close(a);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        if (auto [fd] = FdHolder{open("a", 0)}; fd >= 0) {
            (void)fd;
        }  // expected-warning {{resource handle leaked without release}}
    }
}

void opaque_fd_helper(int fd);

struct CtorCallsOpaqueHelperOnArg {
    int fd;
    explicit CtorCallsOpaqueHelperOnArg(int n) : fd(n) { opaque_fd_helper(fd); }
};

struct CtorReadsOnlyArg {
    int fd;
    explicit CtorReadsOnlyArg(int n) : fd(n) {
        char c = 0;
        if (fd >= 0) (void)read(fd, &c, 1);
    }
};

struct BasePlainArg {
    int fd;
    explicit BasePlainArg(int n) : fd(n) {}
};

struct DerivedClosesBaseArg : BasePlainArg {
    explicit DerivedClosesBaseArg(int n) : BasePlainArg(n) {
        if (fd >= 0) close(fd);
    }
};

struct CtorClosesArg {
    int fd;
    explicit CtorClosesArg(int n) : fd(n) {
        if (fd >= 0) close(fd);
    }
};

struct CtorClosesParamDirectly {
    int fd = -1;
    explicit CtorClosesParamDirectly(int n) {
        if (n >= 0) close(n);
    }
};

struct CtorEscapesArg {
    int fd;
    explicit CtorEscapesArg(int n) : fd(n) { escape_fd(fd); }
};

struct CtorGlobalsArg {
    int fd;
    explicit CtorGlobalsArg(int n) : fd(n) { g_holder.fd = fd; }
};

struct CtorCallsMethodArg {
    int fd;
    void reset();
    explicit CtorCallsMethodArg(int n) : fd(n) { reset(); }
};

struct CtorOverwritesArg {
    int fd;
    explicit CtorOverwritesArg(int n) : fd(n) { fd = -1; }
};

struct CtorOutOfLineArg {
    int fd;
    explicit CtorOutOfLineArg(int n);
};

struct DerivedCtorClosesArg : CtorClosesArg {
    explicit DerivedCtorClosesArg(int n) : CtorClosesArg(n) {}
};

struct OuterCtorClosesArg {
    CtorClosesArg inner;
    explicit OuterCtorClosesArg(int n) : inner(n) {}
};

struct DelegatingCtorClosesArg {
    int fd;
    DelegatingCtorClosesArg(int n, int) : fd(n) {
        if (fd >= 0) close(fd);
    }
    explicit DelegatingCtorClosesArg(int n) : DelegatingCtorClosesArg(n, 0) {}
};

struct TwoArgCtorClosesFirst {
    int a;
    int b;
    TwoArgCtorClosesFirst(int x, int y) : a(x), b(y) {
        if (a >= 0) close(a);
    }
};

struct BodyAssignArgCtor {
    int fd = -1;
    explicit BodyAssignArgCtor(int n) { fd = n; }
};

struct BodyAssignAndCloseArgCtor {
    int fd = -1;
    explicit BodyAssignAndCloseArgCtor(int n) {
        fd = n;
        if (fd >= 0) close(fd);
    }
};

struct LogOnlyArgCtor {
    int fd;
    int count;
    explicit LogOnlyArgCtor(int n) : fd(n), count(0) {
        count = 1;
        do_log();
    }
};

void ok_ctor_arg_body_effects() {
    {
        // Exact Codex repro: non-RAII constructor closes its fd argument in body.
        CtorClosesArg h(open("a", 0));
        (void)h;
    }
    {
        int fd = open("a", 0);
        CtorClosesArg h(fd);
        (void)h;
    }
    {
        (void)CtorClosesArg(open("a", 0));
        CtorClosesArg(open("b", 0));
    }
    {
        CtorClosesParamDirectly h1(open("a", 0));
        int fd = open("b", 0);
        CtorClosesParamDirectly h2(fd);
        (void)h1;
        (void)h2;
    }
    {
        CtorEscapesArg h1(open("a", 0));
        int fd = open("b", 0);
        CtorEscapesArg h2(fd);
        (void)h1;
        (void)h2;
    }
    {
        CtorGlobalsArg h1(open("a", 0));
        int fd = open("b", 0);
        CtorGlobalsArg h2(fd);
        (void)h1;
        (void)h2;
    }
    {
        CtorCallsMethodArg h1(open("a", 0));
        int fd = open("b", 0);
        CtorCallsMethodArg h2(fd);
        (void)h1;
        (void)h2;
    }
    {
        CtorOverwritesArg h(open("a", 0));
        (void)h;
    }
    {
        CtorOutOfLineArg h1(open("a", 0));
        (void)h1;
        CtorOutOfLineArg h2(open("b", 0));
        if (h2.fd >= 0) close(h2.fd);
    }
    {
        DerivedCtorClosesArg d(open("a", 0));
        OuterCtorClosesArg o(open("b", 0));
        DelegatingCtorClosesArg dg(open("c", 0));
        int fd = open("d", 0);
        DerivedCtorClosesArg d2(fd);
        (void)d;
        (void)o;
        (void)dg;
        (void)d2;
    }
    {
        TwoArgCtorClosesFirst t(open("a", 0), open("b", 0));
        if (t.b >= 0) close(t.b);
    }
    {
        BodyAssignArgCtor h(open("a", 0));
        if (h.fd >= 0) close(h.fd);
        BodyAssignAndCloseArgCtor h2(open("b", 0));
        (void)h2;
    }
    {
        LogOnlyArgCtor r(open("a", 0));
        if (r.fd >= 0) close(r.fd);
    }
    {
        CtorCallsOpaqueHelperOnArg h(open("a", 0));
        (void)h;
        CtorReadsOnlyArg r(open("b", 0));
        if (r.fd >= 0) close(r.fd);
        DerivedClosesBaseArg d(open("c", 0));
        (void)d;
    }
}

void bad_ctor_arg_body_effects() {
    {
        // Only the first argument is closed by the constructor; t.b still leaks.
        TwoArgCtorClosesFirst t(open("a", 0), open("b", 0));
        (void)t;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Non-empty body that only logs / updates unrelated fields still leaves r.fd Open.
        LogOnlyArgCtor r(open("a", 0));
        (void)r;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Non-empty body that only reads from fd still leaves r.fd Open.
        CtorReadsOnlyArg r(open("a", 0));
        (void)r;
    }  // expected-warning {{resource handle leaked without release}}
    {
        BodyAssignArgCtor h(open("a", 0));
        (void)h;
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            close(fd);
            CtorClosesArg h(fd);  // expected-warning {{use of resource handle after close/release}}
            (void)h;
        }
    }
}

// ============================================================================
// Round 18: Locally stored lambda results & sibling-field member initializers
// ============================================================================

void ok_lambda_local_result_alias(bool cond) {
    {
        // Exact Codex repro: reference-capturing lambda result stored in local variable.
        int fd = open("a", 0);
        if (fd >= 0) {
            auto get = [&fd] { return fd; };
            int copy = get();
            close(copy);
        }
    }
    {
        // Closing original fd after copying through lambda also satisfies copy.
        int fd = open("a", 0);
        if (fd >= 0) {
            auto get = [&fd] { return fd; };
            int copy = get();
            close(fd);
            (void)copy;
        }
    }
    {
        // Default by-reference capture `[&]` and init-capture by reference `[&r = fd]`.
        int fd1 = open("a", 0);
        if (fd1 >= 0) {
            auto get1 = [&] { return fd1; };
            int copy1 = get1();
            close(copy1);
        }
        int fd2 = open("b", 0);
        if (fd2 >= 0) {
            auto get2 = [&r = fd2] { return r; };
            int copy2 = get2();
            close(copy2);
        }
    }
    {
        // Field-path return `[&p] { return p.a; }` stored locally.
        FdPair p{open("a", 0), open("b", 0)};
        auto get_a = [&p] { return p.a; };
        int copy_a = get_a();
        if (copy_a >= 0) close(copy_a);
        if (p.b >= 0) close(p.b);
    }
    {
        // Reassignment to existing local variable and aggregate field initialization.
        int fd1 = open("a", 0);
        auto get1 = [&fd1] { return fd1; };
        int copy1 = -1;
        copy1 = get1();
        if (fd1 >= 0) close(copy1);

        int fd2 = open("b", 0);
        auto get2 = [&fd2] { return fd2; };
        FdHolder h{get2()};
        if (h.fd >= 0) close(h.fd);
    }
    {
        // Immediately invoked lambda, explicit operator()(), chained wrapper lambda, direct close.
        int fd1 = open("a", 0);
        if (fd1 >= 0) {
            int copy1 = [&fd1] { return fd1; }();
            close(copy1);
        }
        int fd2 = open("b", 0);
        if (fd2 >= 0) {
            auto get2 = [&fd2] { return fd2; };
            int copy2 = get2.operator()();
            close(copy2);
        }
        int fd3 = open("c", 0);
        if (fd3 >= 0) {
            auto inner = [&fd3] { return fd3; };
            auto outer = [&inner] { return inner(); };
            int copy3 = outer();
            close(copy3);
        }
        int fd4 = open("d", 0);
        auto get4 = [&fd4] { return fd4; };
        if (get4() >= 0) close(get4());
    }
    {
        // Multi-return and conditional-or-sentinel lambdas closed via original owners.
        int fd1 = open("a", 0);
        int fd2 = open("b", 0);
        auto pick = [&fd1, &fd2, cond] { return cond ? fd1 : fd2; };
        int chosen = pick();
        (void)chosen;
        if (fd1 >= 0) close(fd1);
        if (fd2 >= 0) close(fd2);

        int fd3 = open("c", 0);
        auto maybe = [&fd3, cond] { return cond ? fd3 : -1; };
        int m = maybe();
        (void)m;
        if (fd3 >= 0) close(fd3);
    }
    {
        // Lambda returning a tracked aggregate by reference capture.
        FdPair p{open("a", 0), open("b", 0)};
        auto get_pair = [&p] { return p; };
        FdPair p2 = get_pair();
        if (p2.a >= 0) close(p2.a);
        if (p2.b >= 0) close(p2.b);
    }
}

void bad_lambda_local_result_alias(bool cond) {
    {
        // Exact Codex repro: double close via copy then original fd.
        int fd = open("a", 0);
        if (fd >= 0) {
            auto get = [&fd] { return fd; };
            int copy = get();
            close(copy);
            close(fd);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        // Reverse double close via original fd then copy.
        int fd = open("a", 0);
        if (fd >= 0) {
            auto get = [&fd] { return fd; };
            int copy = get();
            close(fd);
            close(copy);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        // Leak when neither copy nor fd is closed.
        int fd = open("a", 0);
        if (fd >= 0) {
            auto get = [&fd] { return fd; };
            int copy = get();
            (void)copy;
        }
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Use-after-close and double-close when fd was closed before calling get().
        int fd = open("a", 0);
        if (fd >= 0) {
            close(fd);
            auto get = [&fd] { return fd; };
            int copy = get();  // expected-warning {{use of resource handle after close/release}}
            close(copy);       // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        // Field-path double close and sibling leak.
        FdPair p{open("a", 0), open("b", 0)};
        auto get_a = [&p] { return p.a; };
        int copy_a = get_a();
        if (copy_a >= 0) {
            close(copy_a);
            close(p.a);  // expected-warning {{double release/close of resource handle}}
        }
        if (p.b >= 0) close(p.b);
    }
    {
        FdPair p{open("a", 0), open("b", 0)};
        auto get_a = [&p] { return p.a; };
        int copy_a = get_a();
        if (copy_a >= 0) close(copy_a);
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Storing into aggregate field then double-closing original fd.
        int fd = open("a", 0);
        if (fd >= 0) {
            auto get = [&fd] { return fd; };
            FdHolder h{get()};
            close(h.fd);
            close(fd);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        // Multi-return lambda: closing only `chosen` still leaks the unselected handle.
        int fd1 = open("a", 0);
        int fd2 = open("b", 0);
        if (fd1 >= 0 && fd2 >= 0) {
            auto pick = [&fd1, &fd2, cond] { return cond ? fd1 : fd2; };
            int chosen = pick();
            close(chosen);
        }
    }  // expected-warning 2 {{resource handle leaked without release}}
    {
        // Conditional-or-sentinel lambda: when cond is false, copy is -1 and fd leaks.
        int fd = open("a", 0);
        if (fd >= 0) {
            auto maybe = [&fd, cond] { return cond ? fd : -1; };
            int copy = maybe();
            if (copy >= 0) close(copy);
        }
    }  // expected-warning {{resource handle leaked without release}}
}

struct SiblingDmi {
    int fd = open("a", 0);
    int copy = fd;
};

struct SiblingDmiChain {
    int fd = open("a", 0);
    int copy1 = this->fd;
    int copy2 = copy1;
};

struct SiblingCtor {
    int fd;
    int copy;
    SiblingCtor() : fd(open("a", 0)), copy(fd) {}
};

struct SiblingParamCtor {
    int fd;
    int copy;
    explicit SiblingParamCtor(int x) : fd(x), copy(fd) {}
};

struct SiblingParamDmi {
    int fd;
    int copy = fd;
    explicit SiblingParamDmi(int x) : fd(x) {}
};

struct OuterSibling {
    SiblingDmi in;
};

struct OuterSiblingRef {
    SiblingDmi in;
    int outer_copy = in.fd;
};

struct BaseSibling {
    int fd = open("a", 0);
};

struct DerivedSibling : BaseSibling {
    int copy = fd;
};

struct InnerFdDmi {
    int fd = open("a", 0);
};

struct OuterAggSibling {
    InnerFdDmi a;
    InnerFdDmi b = a;
};

struct SiblingMethodHost {
    int fd = open("a", 0);
    int copy = fd;
    void ok_explicit_this_member_init() {
        // Explicit `this->fd` in caller context must not alias `other.fd` to itself.
        SiblingMethodHost other{this->fd, -1};
        (void)other;
    }
};

void ok_sibling_field_init_aliases(bool cond) {
    {
        // Exact Codex repro: default member initializer copies sibling `fd`.
        SiblingDmi h{};
        if (h.fd >= 0) close(h.copy);
    }
    {
        // Conditional aggregate initialization preserves sibling alias in nested struct.
        OuterSibling o{cond ? SiblingDmi{} : SiblingDmi{}};
        if (o.in.fd >= 0) close(o.in.copy);
    }
    {
        // Default initialization without braces.
        SiblingDmi h;
        if (h.fd >= 0) close(h.copy);
    }
    {
        // Validating copy and closing fd.
        SiblingDmi h{};
        if (h.copy >= 0) close(h.fd);
    }
    {
        // Explicit first field + default member initializer for second field.
        SiblingDmi h{open("a", 0)};
        if (h.fd >= 0) close(h.copy);
    }
    {
        // Explicit first field from local variable + default sibling copy.
        int fd = open("a", 0);
        SiblingDmi h{fd};
        if (fd >= 0) close(h.copy);
    }
    {
        // Chained sibling alias with explicit `this->fd`.
        SiblingDmiChain h{};
        if (h.fd >= 0) close(h.copy2);
    }
    {
        // Constructor member-initializer sibling alias.
        SiblingCtor h;
        if (h.fd >= 0) close(h.copy);
    }
    {
        // Parameterized constructor sibling aliases (mem-init and DMI).
        SiblingParamCtor h1(open("a", 0));
        if (h1.fd >= 0) close(h1.copy);

        SiblingParamDmi h2(open("b", 0));
        if (h2.fd >= 0) close(h2.copy);
    }
    {
        // Nested structs and outer reference to inner field.
        OuterSibling o1{};
        if (o1.in.fd >= 0) close(o1.in.copy);

        OuterSiblingRef o2{};
        if (o2.in.fd >= 0) close(o2.outer_copy);
    }
    {
        // Inherited base field aliased in derived default member initializer.
        DerivedSibling d{};
        if (d.fd >= 0) close(d.copy);
    }
    {
        // Aggregate sibling copied into another sibling field.
        OuterAggSibling o{};
        if (o.a.fd >= 0) close(o.b.fd);
    }
    {
        // Re-assignment after closing prior handle.
        SiblingDmi h{};
        if (h.fd >= 0) close(h.copy);
        h = SiblingDmi{};
        if (h.fd >= 0) close(h.copy);
    }
}

void bad_sibling_field_init_aliases() {
    {
        // Exact Codex double-close case: closing both h.fd and h.copy.
        SiblingDmi h{};
        if (h.fd >= 0) {
            close(h.fd);
            close(h.copy);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        // Reverse double close: closing h.copy then h.fd.
        SiblingDmi h{};
        if (h.fd >= 0) {
            close(h.copy);
            close(h.fd);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        // Neither closed: still diagnoses leak.
        SiblingDmi h{};
        (void)h;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Constructor mem-init double close and leak.
        SiblingCtor h;
        if (h.fd >= 0) {
            close(h.fd);
            close(h.copy);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        SiblingCtor h;
        (void)h;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Parameterized constructor sibling double close and leak.
        SiblingParamCtor h1(open("a", 0));
        if (h1.fd >= 0) {
            close(h1.fd);
            close(h1.copy);  // expected-warning {{double release/close of resource handle}}
        }
        SiblingParamDmi h2(open("b", 0));
        (void)h2;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Nested struct double close and leak.
        OuterSibling o1{};
        if (o1.in.fd >= 0) {
            close(o1.in.fd);
            close(o1.in.copy);  // expected-warning {{double release/close of resource handle}}
        }
        OuterSiblingRef o2{};
        if (o2.in.fd >= 0) {
            close(o2.in.copy);
            close(o2.outer_copy);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        OuterSibling o{};
        (void)o;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Inherited sibling double close and leak.
        DerivedSibling d{};
        if (d.fd >= 0) {
            close(d.fd);
            close(d.copy);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        DerivedSibling d{};
        (void)d;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Aggregate sibling copy double close.
        OuterAggSibling o{};
        if (o.a.fd >= 0) {
            close(o.a.fd);
            close(o.b.fd);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        // Overwrite leak when reassigning unclosed SiblingDmi.
        SiblingDmi h{};
        h = SiblingDmi{};  // expected-warning {{overwriting open resource handle leaks previous resource}}
        if (h.fd >= 0) close(h.copy);
    }
    {
        // Use-after-close via sibling after closing original field.
        SiblingDmi h{};
        if (h.fd >= 0) {
            close(h.fd);
            char buf = 0;
            (void)read(h.copy, &buf, 1);  // expected-warning {{use of resource handle after close/release}}
        }
    }
}

// ============================================================================
// Round 19 regression tests:
// 1. Direct release of rebind-call results (PRRT_kwDOWaTJHM7KTuXg)
// 2. Non-trivial / user-provided copy & move constructors and assignment (PRRT_kwDOWaTJHM7KTuXk)
// ============================================================================

namespace std {
template <typename T, typename U = T>
T exchange(T& obj, U&& new_value) {
    T old_value = std::move(obj);
    obj = std::forward<U>(new_value);
    return old_value;
}
}  // namespace std

void release_fd_r19(SAFECPP_RELEASE_RESOURCE("fd") int fd);
void release_wrong_kind_r19(SAFECPP_RELEASE_RESOURCE("FILE") int fd);

void ok_r19_direct_release_rebind_calls(int src, int param_dst, FILE* param_f, int param_sfd,
                                        const void* mask) {
    // Exact Codex repro: dup2 to synthetic const destination immediately closed.
    close(dup2(src, 100));
    close(dup3(src, 101, 0));

    // Unowned local destination variable.
    int dst1 = 102;
    close(dup2(src, dst1));
    int dst2 = 103;
    close(dup3(src, dst2, 0));

    // Borrowed parameter destination.
    close(dup2(src, param_dst));

    // Reopening a previously closed local fd via dup2 and immediately closing it.
    int closed_dst = open("a", 0);
    if (closed_dst >= 0) {
        close(closed_dst);
        close(dup2(src, closed_dst));
    }

    // dup2(fd, fd) on an open fd is a valid no-op returning fd, which close releases.
    int self_fd = open("b", 0);
    if (self_fd >= 0) {
        close(dup2(self_fd, self_fd));
    }

    // Comma and explicit cast wrappers around direct rebind release.
    close((do_log(), static_cast<int>(dup2(src, 104))));

    // Custom annotated releaser on direct dup2.
    release_fd_r19(dup2(src, 105));

    // freopen: success closes reopened stream; failure already closed original stream.
    fclose(freopen("b", "r", param_f));
    FILE* f1 = fopen("a", "r");
    if (f1) {
        fclose(freopen("b", "r", f1));
    }
    FILE* f2 = fopen("a", "r");
    if (f2) {
        FILE* alias = f2;
        (void)alias;
        fclose(freopen("b", "r", f2));
    }
    FILE* f3 = fopen("a", "r");
    if (f3) {
        fclose(freopen("c", "r", freopen("b", "r", f3)));
    }

    // signalfd: acquire mode (-1) and borrowed parameter reconfig mode.
    close(signalfd(-1, mask, 0));
    close(signalfd(param_sfd, mask, 0));
}

void bad_r19_direct_release_rebind_open_dst_dup2(int src) {
    int dst = open("a", 0);
    if (dst >= 0) {
        close(dup2(src, dst));
    }
}  // expected-warning {{resource handle leaked without release}}

void bad_r19_direct_release_rebind_open_dst_dup3(int src) {
    int dst = open("a", 0);
    if (dst >= 0) {
        close(dup3(src, dst, 0));
    }
}  // expected-warning {{resource handle leaked without release}}

void bad_r19_direct_release_rebind_prior_open_const_fd(int src) {
    dup2(src, 106);
    // If the second dup2 fails, the prior open fd 106 still leaks because close(-1) is a no-op.
    close(dup2(src, 106));
}  // expected-warning {{resource handle leaked without release}}

void bad_r19_direct_release_dup3_self_einval() {
    int fd = open("a", 0);
    if (fd >= 0) {
        // dup3(fd, fd, 0) always fails with EINVAL (-1) and does NOT close fd.
        close(dup3(fd, fd, 0));
    }
}  // expected-warning {{resource handle leaked without release}}

void bad_r19_direct_release_signalfd_open_sfd(const void* mask) {
    int sfd = signalfd(-1, mask, 0);
    if (sfd >= 0) {
        // If signalfd fails, sfd remains open and close(-1) does not release it.
        close(signalfd(sfd, mask, 0));
    }
}  // expected-warning {{resource handle leaked without release}}

void bad_r19_direct_release_signalfd_maybe_open(bool cond, const void* mask) {
    int sfd = cond ? signalfd(-1, mask, 0) : -1;
    close(signalfd(sfd, mask, 0));
}  // expected-warning {{resource handle leaked without release}}

void bad_r19_direct_release_rebind_double_close_and_mismatch(int src) {
    {
        FILE* f = fopen("a", "r");
        if (f) {
            fclose(freopen("b", "r", f));
            fclose(f);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        close(dup2(src, 107));
        close(107);  // expected-warning {{double release/close of resource handle}}
    }
    {
        FILE* f = fopen("a", "r");
        if (f) {
            pclose(freopen("b", "r", f));  // expected-warning {{resource handle released with mismatched releaser}}
        }
    }
    {
        release_wrong_kind_r19(dup2(src, 108));  // expected-warning {{resource handle released with mismatched releaser}}
    }
}

struct DupCopyH {
    int fd;
    explicit DupCopyH(int fd) : fd(fd) {}
    DupCopyH(const DupCopyH& other) : fd(dup(other.fd)) {}
};

struct CondDupCopyH {
    int fd;
    explicit CondDupCopyH(int fd) : fd(fd) {}
    CondDupCopyH(const CondDupCopyH& other) : fd(other.fd >= 0 ? dup(other.fd) : -1) {}
};

struct DelegatingDupCopyH {
    int fd;
    explicit DelegatingDupCopyH(int fd) : fd(fd) {}
    DelegatingDupCopyH(const DelegatingDupCopyH& other) : DelegatingDupCopyH(dup(other.fd)) {}
};

struct UserAliasCopyH {
    int fd;
    explicit UserAliasCopyH(int fd) : fd(fd) {}
    UserAliasCopyH(const UserAliasCopyH& other) : fd(other.fd) {}
};

struct TwoFieldCopyH {
    int a;
    int b;
    TwoFieldCopyH(int a, int b) : a(a), b(b) {}
    TwoFieldCopyH(const TwoFieldCopyH& other) : a(other.a), b(other.b) {}
};

struct MixedCopyH {
    int aliased;
    int cloned;
    MixedCopyH(int a, int c) : aliased(a), cloned(c) {}
    MixedCopyH(const MixedCopyH& other) : aliased(other.aliased), cloned(dup(other.cloned)) {}
};

struct MoveNullH {
    int fd;
    explicit MoveNullH(int fd) : fd(fd) {}
    MoveNullH(MoveNullH&& other) : fd(other.fd) { other.fd = -1; }
};

struct MoveBodyH {
    int fd = -1;
    explicit MoveBodyH(int fd) : fd(fd) {}
    MoveBodyH(MoveBodyH&& other) {
        fd = other.fd;
        other.fd = -1;
    }
};

struct MoveExchangeH {
    int fd;
    explicit MoveExchangeH(int fd) : fd(fd) {}
    MoveExchangeH(MoveExchangeH&& other) : fd(std::exchange(other.fd, -1)) {}
};

struct OuterDefaultedDupH {
    DupCopyH inner;
    int shared;
    OuterDefaultedDupH(int a, int s) : inner(a), shared(s) {}
};

struct DerivedDefaultedDupH : DupCopyH {
    int extra;
    DerivedDefaultedDupH(int a, int e) : DupCopyH(a), extra(e) {}
};

struct OuterMoveNullH {
    MoveNullH inner;
    explicit OuterMoveNullH(int a) : inner(a) {}
};

struct UserDupAssignH {
    int fd;
    explicit UserDupAssignH(int fd) : fd(fd) {}
    UserDupAssignH& operator=(const UserDupAssignH& other) {
        if (fd >= 0) close(fd);
        fd = dup(other.fd);
        return *this;
    }
};

struct NonResourceTagRaii {
    int v = 0;
    NonResourceTagRaii() = default;
    NonResourceTagRaii(const NonResourceTagRaii& o) : v(o.v) {}
    ~NonResourceTagRaii() {}
};

struct DefaultedWithRaiiFieldH {
    int fd;
    NonResourceTagRaii tag;
};

DupCopyH ok_r19_return_dup_nrvo() {
    DupCopyH a(open("a", 0));
    return a;
}

void ok_r19_user_copy_and_move_ctors() {
    {
        // Exact Codex repro: closing both independent dup'd descriptors is clean.
        DupCopyH a(open("a", 0));
        if (a.fd < 0) return;
        DupCopyH b(a);
        close(a.fd);
        if (b.fd >= 0) close(b.fd);
    }
    {
        // Copy-initialization syntax with dup copy ctor.
        DupCopyH a(open("a", 0));
        if (a.fd < 0) return;
        DupCopyH b = a;
        close(a.fd);
        if (b.fd >= 0) close(b.fd);
    }
    {
        // Conditional dup copy ctor.
        CondDupCopyH a(open("a", 0));
        if (a.fd < 0) return;
        CondDupCopyH b(a);
        close(a.fd);
        if (b.fd >= 0) close(b.fd);
    }
    {
        // Delegating dup copy ctor.
        DelegatingDupCopyH a(open("a", 0));
        if (a.fd < 0) return;
        DelegatingDupCopyH b(a);
        close(a.fd);
        if (b.fd >= 0) close(b.fd);
    }
    {
        // Extracting field from temporary DupCopyH.
        DupCopyH a(open("a", 0));
        if (a.fd < 0) return;
        int x = DupCopyH(a).fd;
        close(a.fd);
        if (x >= 0) close(x);
    }
    {
        // User-provided identity copy ctor still aliases cleanly.
        UserAliasCopyH a(open("a", 0));
        if (a.fd < 0) return;
        UserAliasCopyH b(a);
        close(a.fd);
    }
    {
        UserAliasCopyH a(open("a", 0));
        if (a.fd < 0) return;
        UserAliasCopyH b(a);
        close(b.fd);
    }
    {
        // Two-field user copy ctor maps each field independently.
        TwoFieldCopyH a(open("a", 0), open("b", 0));
        TwoFieldCopyH b(a);
        if (a.a >= 0) close(a.a);
        if (b.b >= 0) close(b.b);
    }
    {
        // Mixed aliased + dup'd copy ctor.
        MixedCopyH a(open("a", 0), open("b", 0));
        MixedCopyH b(a);
        if (a.aliased >= 0) close(a.aliased);
        if (a.cloned >= 0) close(a.cloned);
        if (b.cloned >= 0) close(b.cloned);
    }
    {
        // Move constructor nulling out other.fd (only b.fd closed).
        MoveNullH a(open("a", 0));
        if (a.fd < 0) return;
        MoveNullH b(std::move(a));
        close(b.fd);
    }
    {
        // Move constructor nulling out other.fd (guarded close on a.fd + close on b.fd).
        MoveNullH a(open("a", 0));
        if (a.fd < 0) return;
        MoveNullH b(std::move(a));
        if (a.fd >= 0) close(a.fd);
        close(b.fd);
    }
    {
        // Move constructor assigning in body and nulling other.fd.
        MoveBodyH a(open("a", 0));
        if (a.fd < 0) return;
        MoveBodyH b(std::move(a));
        if (a.fd >= 0) close(a.fd);
        close(b.fd);
    }
    {
        // Move constructor using std::exchange(other.fd, -1).
        MoveExchangeH a(open("a", 0));
        if (a.fd < 0) return;
        MoveExchangeH b(std::move(a));
        if (a.fd >= 0) close(a.fd);
        close(b.fd);
    }
    {
        // Compiler-defaulted move ctor wrapping MoveNullH.
        OuterMoveNullH a(open("a", 0));
        if (a.inner.fd < 0) return;
        OuterMoveNullH b(std::move(a));
        if (a.inner.fd >= 0) close(a.inner.fd);
        close(b.inner.fd);
    }
    {
        // Compiler-defaulted copy ctor wrapping DupCopyH + shared fd field.
        OuterDefaultedDupH a(open("a", 0), open("b", 0));
        OuterDefaultedDupH b(a);
        if (a.inner.fd >= 0) close(a.inner.fd);
        if (b.inner.fd >= 0) close(b.inner.fd);
        if (a.shared >= 0) close(a.shared);
    }
    {
        // Compiler-defaulted copy ctor on derived class inheriting DupCopyH.
        DerivedDefaultedDupH a(open("a", 0), open("b", 0));
        DerivedDefaultedDupH b(a);
        if (a.fd >= 0) close(a.fd);
        if (b.fd >= 0) close(b.fd);
        if (b.extra >= 0) close(b.extra);
    }
    {
        // User-provided dup copy assignment does not falsely alias b.fd to a.fd.
        UserDupAssignH a(open("a", 0));
        if (a.fd < 0) return;
        UserDupAssignH b(-1);
        b = a;
        close(a.fd);
        if (b.fd >= 0) close(b.fd);
    }
    {
        // Defaulted copy ctor with non-trivial RAII sibling field still aliases fd cleanly.
        DefaultedWithRaiiFieldH a{open("a", 0), {}};
        if (a.fd < 0) return;
        DefaultedWithRaiiFieldH b(a);
        close(b.fd);
    }
}

void bad_r19_dup_copy_ctor_leak_copy() {
    // Exact Codex leak case: closing a.fd leaves b.fd (acquired by dup) leaked.
    DupCopyH a(open("a", 0));
    if (a.fd < 0) return;
    DupCopyH b(a);
    close(a.fd);
}  // expected-warning {{resource handle leaked without release}}

void bad_r19_dup_copy_ctor_leak_orig() {
    DupCopyH a(open("a", 0));
    if (a.fd < 0) return;
    DupCopyH b(a);
    if (b.fd >= 0) close(b.fd);
}  // expected-warning {{resource handle leaked without release}}

void bad_r19_cond_dup_copy_ctor_leak() {
    CondDupCopyH a(open("a", 0));
    if (a.fd < 0) return;
    CondDupCopyH b(a);
    close(a.fd);
}  // expected-warning {{resource handle leaked without release}}

void bad_r19_delegating_dup_copy_ctor_leak() {
    DelegatingDupCopyH a(open("a", 0));
    if (a.fd < 0) return;
    DelegatingDupCopyH b(a);
    close(a.fd);
}  // expected-warning {{resource handle leaked without release}}

void bad_r19_discarded_dup_copy_temp() {
    DupCopyH a(open("a", 0));
    if (a.fd < 0) return;
    (void)DupCopyH(a);  // expected-warning {{resource handle leaked without release}}
    close(a.fd);
}

DupCopyH bad_r19_explicit_copy_return_leaks_orig() {
    DupCopyH a(open("a", 0));
    if (a.fd < 0) return DupCopyH(-1);
    return DupCopyH(a);  // expected-warning {{resource handle leaked without release}}
}

void bad_r19_user_alias_copy_double_close() {
    UserAliasCopyH a(open("a", 0));
    if (a.fd < 0) return;
    UserAliasCopyH b(a);
    close(a.fd);
    close(b.fd);  // expected-warning {{double release/close of resource handle}}
}

void bad_r19_two_field_copy_double_close() {
    TwoFieldCopyH a(open("a", 0), open("b", 0));
    TwoFieldCopyH b(a);
    if (a.a >= 0) {
        close(a.a);
        close(b.a);  // expected-warning {{double release/close of resource handle}}
    }
    if (b.b >= 0) close(b.b);
}

void bad_r19_mixed_copy_leak_and_double_close() {
    {
        MixedCopyH a(open("a", 0), open("b", 0));
        MixedCopyH b(a);
        if (a.aliased >= 0) {
            close(a.aliased);
            close(b.aliased);  // expected-warning {{double release/close of resource handle}}
        }
        if (a.cloned >= 0) close(a.cloned);
        if (b.cloned >= 0) close(b.cloned);
    }
    {
        MixedCopyH a(open("a", 0), open("b", 0));
        MixedCopyH b(a);
        if (a.aliased >= 0) close(a.aliased);
        if (a.cloned >= 0) close(a.cloned);
    }  // expected-warning {{resource handle leaked without release}}
}

void bad_r19_move_null_leak_when_only_src_closed() {
    MoveNullH a(open("a", 0));
    if (a.fd < 0) return;
    MoveNullH b(std::move(a));
    // a.fd was nulled to -1; closing a.fd does not close b.fd.
    close(a.fd);
}  // expected-warning {{resource handle leaked without release}}

void bad_r19_move_exchange_leak() {
    MoveExchangeH a(open("a", 0));
    if (a.fd < 0) return;
    MoveExchangeH b(std::move(a));
    (void)b;
}  // expected-warning {{resource handle leaked without release}}

void bad_r19_outer_defaulted_dup_leak_and_double_close() {
    {
        OuterDefaultedDupH a(open("a", 0), open("b", 0));
        OuterDefaultedDupH b(a);
        if (a.inner.fd >= 0) close(a.inner.fd);
        if (a.shared >= 0) close(a.shared);
    }  // expected-warning {{resource handle leaked without release}}
    {
        OuterDefaultedDupH a(open("a", 0), open("b", 0));
        OuterDefaultedDupH b(a);
        if (a.inner.fd >= 0) close(a.inner.fd);
        if (b.inner.fd >= 0) close(b.inner.fd);
        if (a.shared >= 0) {
            close(a.shared);
            close(b.shared);  // expected-warning {{double release/close of resource handle}}
        }
    }
}

void bad_r19_derived_defaulted_dup_leak_and_double_close() {
    {
        DerivedDefaultedDupH a(open("a", 0), open("b", 0));
        DerivedDefaultedDupH b(a);
        if (a.fd >= 0) close(a.fd);
        if (a.extra >= 0) close(a.extra);
    }  // expected-warning {{resource handle leaked without release}}
    {
        DerivedDefaultedDupH a(open("a", 0), open("b", 0));
        DerivedDefaultedDupH b(a);
        if (a.fd >= 0) close(a.fd);
        if (b.fd >= 0) close(b.fd);
        if (a.extra >= 0) {
            close(a.extra);
            close(b.extra);  // expected-warning {{double release/close of resource handle}}
        }
    }
}

void bad_r19_user_dup_assign_leaks_src() {
    UserDupAssignH a(open("a", 0));
    if (a.fd < 0) return;
    UserDupAssignH b(-1);
    b = a;
    if (b.fd >= 0) close(b.fd);
}  // expected-warning {{resource handle leaked without release}}

// --- 9q. Saved boolean guards in equality comparisons & default argument acquisitions (round 20) ---

void ok_r20_bool_guard_equality_comparisons(bool cond) {
    {
        // Exact Codex repro: ok == false
        int fd = open("a", 0);
        bool ok = fd >= 0;
        if (ok == false) return;
        close(fd);
    }
    {
        int fd = open("b", 0);
        bool ok = fd >= 0;
        if (ok == true) {
            close(fd);
        }
    }
    {
        int fd = open("c", 0);
        bool ok = fd >= 0;
        if (ok != false) {
            close(fd);
        }
    }
    {
        int fd = open("d", 0);
        bool ok = fd >= 0;
        if (ok != true) return;
        close(fd);
    }
    {
        int fd = open("e", 0);
        bool ok = fd >= 0;
        if (false == ok) return;
        close(fd);
    }
    {
        int fd = open("f", 0);
        bool ok = fd >= 0;
        if (true == ok) {
            close(fd);
        }
    }
    {
        int fd = open("g", 0);
        bool ok = fd >= 0;
        if (false != ok) {
            close(fd);
        }
    }
    {
        int fd = open("h", 0);
        bool ok = fd >= 0;
        if (true != ok) return;
        close(fd);
    }
    {
        int fd = open("i", 0);
        bool ok = fd >= 0;
        if (ok == 0) return;
        close(fd);
    }
    {
        int fd = open("j", 0);
        bool ok = fd >= 0;
        if (ok != 0) {
            close(fd);
        }
    }
    {
        int fd = open("k", 0);
        bool ok = fd >= 0;
        if (ok == 1) {
            close(fd);
        }
    }
    {
        int fd = open("l", 0);
        bool ok = fd >= 0;
        if (ok != 1) return;
        close(fd);
    }
    {
        int fd = open("m", 0);
        bool ok = fd >= 0;
        if ((!ok) == true) return;
        close(fd);
    }
    {
        int fd = open("n", 0);
        bool ok = fd >= 0;
        if ((!ok) == false) {
            close(fd);
        }
    }
    {
        int fd = open("o", 0);
        bool ok = fd >= 0;
        if (!(ok == true)) return;
        close(fd);
    }
    {
        // Chained saved boolean guard via equality comparison.
        int fd = open("p", 0);
        bool ok = fd >= 0;
        bool bad = (ok == false);
        if (bad) return;
        close(fd);
    }
    {
        int fd = open("q", 0);
        bool ok = fd >= 0;
        bool bad = (ok == false);
        bool ok2 = (bad == false);
        if (!ok2) return;
        close(fd);
    }
    {
        // Compound && containing ok == true.
        int fd = open("r", 0);
        bool ok = fd >= 0;
        if (ok == true && cond) {
            close(fd);
            return;
        }
        if (ok == true) {
            close(fd);
        }
    }
    {
        // Pointer resource guard compared with boolean literal.
        FILE* f = fopen("s", "r");
        bool ok = (f != nullptr);
        if (ok == false) return;
        fclose(f);
    }
    {
        // Direct comparison wrapped in boolean equality.
        int fd = open("t", 0);
        if ((fd >= 0) == false) return;
        close(fd);
    }
    {
        // Non-boolean integer comparisons continue to work identically.
        int fd = open("u", 0);
        if (fd == -1) return;
        close(fd);
    }
}

void bad_r20_bool_guard_equality_comparisons(bool cond) {
    {
        int fd = open("a", 0);
        bool ok = fd >= 0;
        if (ok == true) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("b", 0);
        bool ok = fd >= 0;
        if (ok != false) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("c", 0);
        bool ok = fd >= 0;
        if (ok == false) {
            close(fd);
        }
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("d", 0);
        bool ok = fd >= 0;
        bool bad = (ok == false);
        if (!bad) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("e", 0);
        bool ok = fd >= 0;
        if (ok == false || cond) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        // Comparing a bool guard against a runtime integer must not refine fd to invalid.
        int fd = open("f", 0);
        bool ok = fd >= 0;
        int runtime_val = cond ? 1 : 0;
        if (ok == runtime_val) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        // Non-boolean fd == 0 (stdin is valid) must still warn on early return.
        int fd = open("g", 0);
        if (fd == 0) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
}

extern bool ext_cond_r20();

void ignore_r20(int = open("a", 0)) {}
void never_called_r20(int = open("a", 0)) {}
void ignore_file_r20(FILE* = fopen("a", "r")) {}
void ignore_second_r20(int, FILE* = fopen("a", "r")) {}
void ignore_cond_r20(int = ext_cond_r20() ? open("a", 0) : -1) {}
void ignore_dead_branch_r20(int = false ? open("a", 0) : -1) {}
void ignore_self_close_r20(int = (close(open("a", 0)), 0)) {}
void ignore_uneval_r20(int = (int)sizeof(open("a", 0))) {}
void ignore_fdopen_r20(FILE* = fdopen(open("a", 0), "r")) {}

int helper_default_r20(int = open("a", 0)) { return 0; }
void outer_default_r20(int = helper_default_r20()) {}

void escape_default_r20(int fd [[clang::annotate("safecpp.escape_resource:fd")]] = open("a", 0)) {
    (void)fd;
}

void release_default_r20(int fd [[clang::annotate("safecpp.release_resource:fd")]] = open("a", 0)) {
    if (fd >= 0) close(fd);
}

void escape_comma_default_r20(
    int fd [[clang::annotate("safecpp.escape_resource:fd")]] = (open("a", 0), open("b", 0))) {
    (void)fd;
}

void ignore_ref_r20(const int& = open("a", 0)) {}
void ignore_long_r20(long = open("a", 0)) {}

struct MethodDefaultR20 {
    void m(int = open("a", 0)) {}
};

struct RaiiDefaultGuardR20 {
    int fd;
    explicit RaiiDefaultGuardR20(int f = open("a", 0)) : fd(f) {}
    ~RaiiDefaultGuardR20() {
        if (fd >= 0) close(fd);
    }
};

struct RawBoxDefaultR20 {
    int fd;
    explicit RawBoxDefaultR20(int f = open("a", 0)) : fd(f) {}
};

void ok_r20_default_arg_safe_cases() {
    // Explicitly passing a non-acquiring arg overrides the default.
    ignore_r20(-1);
    ignore_file_r20(nullptr);
    ignore_second_r20(1, nullptr);

    // Escaping / releasing parameters consume the default acquisition.
    escape_default_r20();
    release_default_r20();

    // RAII constructor consumes the default acquisition.
    RaiiDefaultGuardR20 g;
    (void)g;
    (void)RaiiDefaultGuardR20();

    // Non-RAII struct constructor tracks default acquisition in field and closes cleanly.
    RawBoxDefaultR20 b;
    if (b.fd >= 0) close(b.fd);

    // Default arg that closes its own acquisition, has a dead constant branch, or is unevaluated.
    ignore_self_close_r20();
    ignore_dead_branch_r20();
    ignore_uneval_r20();
}

void bad_r20_default_arg_leaks(MethodDefaultR20& obj) {
    // Exact Codex repro + repeated call sites must each warn at their own call site.
    ignore_r20();  // expected-warning {{resource handle leaked without release}}
    ignore_r20();  // expected-warning {{resource handle leaked without release}}
    ignore_file_r20();  // expected-warning {{resource handle leaked without release}}
    ignore_second_r20(1);  // expected-warning {{resource handle leaked without release}}
    obj.m();  // expected-warning {{resource handle leaked without release}}
    outer_default_r20();  // expected-warning {{resource handle leaked without release}}
    ignore_cond_r20();  // expected-warning {{resource handle leaked without release}}
    escape_comma_default_r20();  // expected-warning {{resource handle leaked without release}}
    ignore_fdopen_r20();  // expected-warning {{resource handle leaked without release}}
    ignore_ref_r20();  // expected-warning {{resource handle leaked without release}}
    ignore_long_r20();  // expected-warning {{resource handle leaked without release}}

    auto lam = [](int = open("a", 0)) {};
    lam();  // expected-warning {{resource handle leaked without release}}

    // Consuming RawBoxDefaultR20 in one statement must not suppress a discarded temporary's leak.
    RawBoxDefaultR20 b;
    if (b.fd >= 0) close(b.fd);
    (void)RawBoxDefaultR20();  // expected-warning {{resource handle leaked without release}}
}

void bad_r20_default_arg_raw_box_unclosed() {
    RawBoxDefaultR20 b;
    (void)b;
}  // expected-warning {{resource handle leaked without release}}

// ============================================================================
// Round 21: Exclude uninvoked nested lambda bodies from outer lambda summaries
// ============================================================================

static SimpleFunction g_cb_r21;

void register_callback_r21(SimpleFunction cb) {
    (void)cb;
}

void register_callback_ref_r21(const SimpleFunction& cb) {
    (void)cb;
}

int ok_r21_nested_lambda_return_value_escape() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    auto outer = [&fd] {
        auto inner = [&fd] { return fd; };
        return inner();
    };
    return outer();
}

void ok_r21_nested_lambda_invoked_and_escaping(SimpleFunction& out_cb) {
    {
        // Nested lambda invoked inside outer.
        int fd = open("a", 0);
        if (fd < 0) return;
        auto outer = [&fd] {
            auto inner = [&fd] { close(fd); };
            inner();
        };
        outer();
    }
    {
        // Explicit operator()(), reference, and pointer invocation of nested lambda.
        int fd1 = open("a1", 0);
        if (fd1 < 0) return;
        auto o1 = [&fd1] {
            auto inner = [&fd1] { close(fd1); };
            inner.operator()();
        };
        o1();

        int fd2 = open("a2", 0);
        if (fd2 < 0) return;
        auto o2 = [&fd2] {
            auto inner = [&fd2] { close(fd2); };
            auto& ref = inner;
            ref();
        };
        o2();

        int fd3 = open("a3", 0);
        if (fd3 < 0) return;
        auto o3 = [&fd3] {
            auto inner = [&fd3] { close(fd3); };
            auto* ptr = &inner;
            (*ptr)();
        };
        o3();

        int fd4 = open("a4", 0);
        if (fd4 < 0) return;
        auto o4 = [&fd4] {
            auto inner = [&fd4] { close(fd4); };
            auto* ptr = &inner;
            ptr->operator()();
        };
        o4();
    }
    {
        // Implicit default capture, init-capture by ref, generic nested lambda invoked.
        int fd1 = open("b1", 0);
        if (fd1 < 0) return;
        auto o1 = [&] {
            auto inner = [&] { close(fd1); };
            inner();
        };
        o1();

        int fd2 = open("b2", 0);
        if (fd2 < 0) return;
        auto o2 = [&fd2] {
            auto inner = [&r = fd2] { close(r); };
            inner();
        };
        o2();

        int fd3 = open("b3", 0);
        if (fd3 < 0) return;
        auto o3 = [&fd3] {
            auto inner = [&fd3](auto x) {
                (void)x;
                close(fd3);
            };
            inner(1);
        };
        o3();
    }
    {
        // Immediately-invoked nested lambdas (regular, generic, explicit operator()).
        int fd1 = open("c1", 0);
        if (fd1 < 0) return;
        auto o1 = [&fd1] {
            [&fd1] { close(fd1); }();
        };
        o1();

        int fd2 = open("c2", 0);
        if (fd2 < 0) return;
        auto o2 = [&fd2] {
            [&fd2](auto x) {
                (void)x;
                close(fd2);
            }(42);
        };
        o2();

        int fd3 = open("c3", 0);
        if (fd3 < 0) return;
        auto o3 = [&fd3] {
            ([&fd3] { close(fd3); }).operator()();
        };
        o3();
    }
    {
        // Nested lambda returned from outer (named, inline, wrapped in PlainCallableHolder).
        int fd1 = open("d1", 0);
        if (fd1 < 0) return;
        auto o1 = [&fd1] {
            auto inner = [&fd1] { close(fd1); };
            return inner;
        };
        auto fn1 = o1();
        fn1();

        int fd2 = open("d2", 0);
        if (fd2 < 0) return;
        auto o2 = [&fd2] { return [&fd2] { close(fd2); }; };
        auto fn2 = o2();
        (void)fn2;

        int fd3 = open("d3", 0);
        if (fd3 < 0) return;
        auto o3 = [&fd3] {
            auto inner = [&fd3] { close(fd3); };
            return PlainCallableHolder<decltype(inner)>{inner};
        };
        auto h3 = o3();
        h3.fn();
    }
    {
        // Nested lambda passed to opaque callbacks and type-erased function params.
        int fd1 = open("e1", 0);
        if (fd1 < 0) return;
        auto o1 = [&fd1] {
            auto inner = [&fd1] { close(fd1); };
            enqueue_task(inner);
        };
        o1();

        int fd2 = open("e2", 0);
        if (fd2 < 0) return;
        auto o2 = [&fd2] { invoke_callback([&fd2] { close(fd2); }); };
        o2();

        int fd3 = open("e3", 0);
        if (fd3 < 0) return;
        auto o3 = [&fd3] {
            auto inner = [&fd3] { close(fd3); };
            register_callback_r21(inner);
        };
        o3();

        int fd4 = open("e4", 0);
        if (fd4 < 0) return;
        auto o4 = [&fd4] { register_callback_ref_r21([&fd4] { close(fd4); }); };
        o4();

        int fd5 = open("e5", 0);
        if (fd5 < 0) return;
        auto o5 = [&fd5] {
            auto inner = [&fd5] { close(fd5); };
            PlainCallableHolder<decltype(inner)> h{inner};
            enqueue_task(h);
        };
        o5();
    }
    {
        // Nested lambda stored in non-local / escaping storage or type-erased local callable.
        int fd1 = open("f1", 0);
        if (fd1 < 0) return;
        auto o1 = [&fd1] {
            auto inner = [&fd1] { close(fd1); };
            g_cb_r21 = inner;
        };
        o1();

        int fd2 = open("f2", 0);
        if (fd2 < 0) return;
        auto o2 = [&fd2, &out_cb] {
            auto inner = [&fd2] { close(fd2); };
            out_cb = inner;
        };
        o2();

        int fd3 = open("f3", 0);
        if (fd3 < 0) return;
        auto o3 = [&fd3](SimpleFunction& dest) {
            auto inner = [&fd3] { close(fd3); };
            dest = inner;
        };
        o3(out_cb);

        int fd4 = open("f4", 0);
        if (fd4 < 0) return;
        auto o4 = [&fd4] {
            static auto cached = [&fd4] { close(fd4); };
            (void)cached;
        };
        o4();

        int fd5 = open("f5", 0);
        if (fd5 < 0) return;
        auto o5 = [&fd5] {
            SimpleFunction cb;
            cb = [&fd5] { close(fd5); };
            register_callback_r21(cb);
        };
        o5();
    }
    {
        // Nested lambda stored in ScopeGuard / DeferAggregate / make_scope_guard.
        int fd1 = open("g1", 0);
        if (fd1 < 0) return;
        auto o1 = [&fd1] {
            auto inner = [&fd1] { close(fd1); };
            ScopeGuard g(inner);
        };
        o1();

        int fd2 = open("g2", 0);
        if (fd2 < 0) return;
        auto o2 = [&fd2] { ScopeGuard g([&fd2] { close(fd2); }); };
        o2();

        int fd3 = open("g3", 0);
        if (fd3 < 0) return;
        auto o3 = [&fd3] {
            auto inner = [&fd3] { close(fd3); };
            DeferAggregate g{inner};
        };
        o3();

        int fd4 = open("g4", 0);
        if (fd4 < 0) return;
        auto o4 = [&fd4] { DeferAggregate g{[&fd4] { close(fd4); }}; };
        o4();

        int fd5 = open("g5", 0);
        if (fd5 < 0) return;
        auto o5 = [&fd5] {
            auto g = make_scope_guard([&fd5] { close(fd5); });
            (void)g;
        };
        o5();

        int fd6 = open("g6", 0);
        if (fd6 < 0) return;
        auto o6 = [&fd6] {
            auto inner = [&fd6] { close(fd6); };
            ScopeGuard g([&inner] { inner(); });
        };
        o6();
    }
    {
        // Nested lambda stored in PlainCallableHolder and invoked, or closing returned fd.
        int fd1 = open("h1", 0);
        if (fd1 < 0) return;
        auto o1 = [&fd1] {
            auto inner = [&fd1] { close(fd1); };
            PlainCallableHolder<decltype(inner)> h{inner};
            h.fn();
        };
        o1();

        int fd2 = open("h2", 0);
        if (fd2 < 0) return;
        auto o2 = [&fd2] {
            auto inner = [&fd2] { return fd2; };
            close(inner());
        };
        o2();

        int fd3 = open("h3", 0);
        if (fd3 < 0) return;
        auto o3 = [&fd3] {
            auto inner = [&fd3] { return fd3; };
            return inner();
        };
        int copy3 = o3();
        close(copy3);
    }
    {
        // Deeper nesting (3+ levels) where innermost is invoked, guarded, or returned.
        int fd1 = open("i1", 0);
        if (fd1 < 0) return;
        auto l1 = [&fd1] {
            auto l2 = [&fd1] {
                auto l3 = [&fd1] { close(fd1); };
                l3();
            };
            l2();
        };
        l1();

        int fd2 = open("i2", 0);
        if (fd2 < 0) return;
        auto m1 = [&fd2] {
            auto m2 = [&fd2] {
                [&fd2] { close(fd2); }();
            };
            m2();
        };
        m1();

        int fd3 = open("i3", 0);
        if (fd3 < 0) return;
        auto n1 = [&fd3] {
            auto n2 = [&fd3] {
                auto n3 = [&fd3] { close(fd3); };
                ScopeGuard g(n3);
            };
            n2();
        };
        n1();

        int fd4 = open("i4", 0);
        if (fd4 < 0) return;
        auto p1 = [&fd4] {
            auto p2 = [&fd4] { return [&fd4] { close(fd4); }; };
            auto fn = p2();
            fn();
        };
        p1();
    }
}

void bad_r21_exact_repro_uninvoked_nested_lambda() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto outer = [&fd] {
        auto inner = [&fd] { close(fd); };
    };
    outer();
}  // expected-warning {{resource handle leaked without release}}

void bad_r21_uninvoked_nested_default_capture() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto outer = [&] {
        auto inner = [&] { close(fd); };
        (void)inner;
    };
    outer();
}  // expected-warning {{resource handle leaked without release}}

void bad_r21_uninvoked_nested_temporary_and_copies() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto outer = [&fd] {
        (void)[&fd] { close(fd); };
        auto inner = [&fd] { close(fd); };
        auto copy = inner;
        auto moved = std::move(copy);
        auto& ref = moved;
        auto* ptr = &ref;
        (void)ptr;
    };
    outer();
}  // expected-warning {{resource handle leaked without release}}

void bad_r21_uninvoked_nested_in_plain_holder() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto outer = [&fd] {
        auto inner = [&fd] { close(fd); };
        PlainCallableHolder<decltype(inner)> h{inner};
        auto h2 = h;
        PlainCallableHolder<decltype(inner)*> p{&inner};
        auto p2 = p;
        p2 = p;
        (void)h2;
        (void)p2;
    };
    outer();
}  // expected-warning {{resource handle leaked without release}}

void bad_r21_uninvoked_nested_init_capture_and_generic() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto outer = [&fd] {
        auto inner1 = [&r = fd] { close(r); };
        auto inner2 = [f = [&fd] { close(fd); }] { f(); };
        auto inner3 = [&fd](auto x) {
            (void)x;
            close(fd);
        };
        (void)inner1;
        (void)inner2;
        (void)inner3;
    };
    outer();
}  // expected-warning {{resource handle leaked without release}}

void bad_r21_unevaluated_nested_iife() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto outer = [&fd] {
        (void)sizeof(([&fd] { close(fd); }(), 0));
    };
    outer();
}  // expected-warning {{resource handle leaked without release}}

void bad_r21_scope_guard_does_not_invoke_nested() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto outer = [&fd] {
        auto inner = [&fd] { close(fd); };
        ScopeGuard g([&inner] { (void)inner; });
    };
    outer();
}  // expected-warning {{resource handle leaked without release}}

void bad_r21_outer_invokes_one_nested_leaves_other() {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    int fd2 = open("b", 0);
    if (fd2 < 0) {
        close(fd1);
        return;
    }
    auto outer = [&fd1, &fd2] {
        auto c1 = [&fd1] { close(fd1); };
        auto c2 = [&fd2] { close(fd2); };
        c1();
        (void)c2;
    };
    outer();
}  // expected-warning {{resource handle leaked without release}}

void bad_r21_aggregate_nested_invokes_one_field_leaks_sibling() {
    FdPair p{open("a", 0), open("b", 0)};
    if (p.a < 0) {
        if (p.b >= 0) close(p.b);
        return;
    }
    if (p.b < 0) {
        close(p.a);
        return;
    }
    auto outer = [&p] {
        auto c1 = [&p] { close(p.a); };
        auto c2 = [&p] { close(p.b); };
        c1();
        (void)c2;
    };
    outer();
}  // expected-warning {{resource handle leaked without release}}

void bad_r21_outer_returns_nested_but_outer_uninvoked() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto outer = [&fd] { return [&fd] { close(fd); }; };
    (void)outer;
}  // expected-warning {{resource handle leaked without release}}

void bad_r21_outer_wraps_existing_closer_in_uninvoked_nested() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto cleanup = [&fd] { close(fd); };
    auto outer = [&cleanup] {
        auto inner = [&cleanup] { cleanup(); };
        (void)inner;
    };
    outer();
}  // expected-warning {{resource handle leaked without release}}

void bad_r21_deep_nesting_innermost_uninvoked() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto l1 = [&fd] {
        auto l2 = [&fd] {
            auto l3 = [&fd] { close(fd); };
            (void)l3;
        };
        l2();
    };
    l1();
}  // expected-warning {{resource handle leaked without release}}

void bad_r21_deep_nesting_middle_uninvoked() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto l1 = [&fd] {
        auto l2 = [&fd] {
            auto l3 = [&fd] { close(fd); };
            l3();
        };
        (void)l2;
    };
    l1();
}  // expected-warning {{resource handle leaked without release}}

void bad_r21_deep_nesting_middle_guard_uninvoked() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto l1 = [&fd] {
        auto l2 = [&fd] {
            auto l3 = [&fd] { close(fd); };
            ScopeGuard g(l3);
        };
        (void)l2;
    };
    l1();
}  // expected-warning {{resource handle leaked without release}}

void bad_r21_deep_nesting_sibling_wrapper_uninvoked() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto l1 = [&fd] {
        auto l2 = [&fd] {
            auto l3 = [&fd] { close(fd); };
            auto l4 = [l3] { l3(); };
            (void)l4;
        };
        l2();
    };
    l1();
}  // expected-warning {{resource handle leaked without release}}

// ============================================================================
// Round 22: Invalidate overwritten aliases in lambda lifecycle summaries
// ============================================================================

namespace std {
template <typename T>
void swap(T& a, T& b) noexcept {
    T tmp = std::move(a);
    a = std::move(b);
    b = std::move(tmp);
}
}  // namespace std

static FdPair g_pair_r22{-1, -1};
void overwrite_ptr_r22(int* p);
void overwrite_ref_r22(int& r);
void inspect_const_ptr_r22(const int* p);
void inspect_const_ref_r22(const int& r);
void read_val_r22(int x);

struct MutHolderR22 {
    int fd = -1;
    void reset() { fd = -1; }
    int peek() const { return fd; }
};

void ok_r22_lambda_alias_valid_patterns(bool cond) {
    {
        // Release before overwrite still marks fd released.
        int fd = open("a", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int copy = fd;
            close(copy);
            copy = -1;
        };
        cleanup();
    }
    {
        // Untracked local later assigned tracked fd releases fd.
        int fd = open("b", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int copy = -1;
            copy = fd;
            close(copy);
        };
        cleanup();
    }
    {
        // Copy captured fd, reset captured fd, then close local copy.
        int fd = open("c", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int tmp = fd;
            fd = -1;
            close(tmp);
        };
        cleanup();
    }
    {
        // Close captured fd, then reset captured fd.
        int fd = open("d", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            close(fd);
            fd = -1;
        };
        cleanup();
    }
    {
        // std::exchange return value consumed directly, via local, or returned.
        int fd1 = open("e1", 0);
        if (fd1 < 0) return;
        auto c1 = [&fd1] { close(std::exchange(fd1, -1)); };
        c1();

        int fd2 = open("e2", 0);
        if (fd2 < 0) return;
        auto c2 = [&fd2] {
            int tmp = std::exchange(fd2, -1);
            close(tmp);
        };
        c2();

        int fd3 = open("e3", 0);
        if (fd3 < 0) return;
        auto c3 = [&fd3] {
            int copy = fd3;
            close(std::exchange(copy, -1));
        };
        c3();

        int fd4 = open("e4", 0);
        if (fd4 < 0) return;
        auto c4 = [&fd4] {
            int copy = -1;
            (void)std::exchange(copy, fd4);
            close(copy);
        };
        c4();

        int fd5 = open("e5", 0);
        if (fd5 < 0) return;
        auto get5 = [&fd5] { return std::exchange(fd5, -1); };
        int out5 = get5();
        close(out5);

        int fd6 = open("e6", 0);
        if (fd6 < 0) return;
        auto c6 = [&fd6] {
            int copy = fd6;
            (void)std::exchange(copy, copy);
            close(copy);
        };
        c6();
    }
    {
        // std::swap transfers tracked handle to swapped destination.
        int fd1 = open("f1", 0);
        if (fd1 < 0) return;
        auto c1 = [&fd1] {
            int copy = fd1;
            int other = -1;
            std::swap(copy, other);
            close(other);
        };
        c1();

        int fd2 = open("f2", 0);
        if (fd2 < 0) return;
        int fd3 = open("f3", 0);
        if (fd3 < 0) {
            close(fd2);
            return;
        }
        auto c2 = [&fd2, &fd3] {
            std::swap(fd2, fd3);
            close(fd2);
            close(fd3);
        };
        c2();
    }
    {
        // Self-assignment, chained assignment, inline assignment, and independent sibling alias.
        int fd1 = open("g1", 0);
        if (fd1 < 0) return;
        auto c1 = [&fd1] {
            int copy = fd1;
            copy = copy;
            close(copy);
        };
        c1();

        int fd2 = open("g2", 0);
        if (fd2 < 0) return;
        auto c2 = [&fd2] {
            int a = -1;
            int b = -1;
            a = b = fd2;
            close(a);
        };
        c2();

        int fd3 = open("g3", 0);
        if (fd3 < 0) return;
        auto c3 = [&fd3] {
            int copy = -1;
            close(copy = fd3);
        };
        c3();

        int fd4 = open("g4", 0);
        if (fd4 < 0) return;
        auto c4 = [&fd4] {
            int copy1 = fd4;
            int copy2 = copy1;
            copy1 = -1;
            close(copy2);
        };
        c4();
    }
    {
        // Aggregate local copy with one field overwritten still releases untouched sibling field,
        // aggregate init releases both fields, field re-assignment restores tracking, and
        // by-value structured binding overwrite leaves captured source intact.
        FdPair p1{open("h1", 0), open("h2", 0)};
        if (p1.a < 0) {
            if (p1.b >= 0) close(p1.b);
            return;
        }
        if (p1.b < 0) {
            close(p1.a);
            return;
        }
        auto c1 = [&p1] {
            FdPair local = p1;
            local.a = -1;
            close(local.b);
        };
        c1();
        close(p1.a);

        int fd1 = open("h3", 0);
        if (fd1 < 0) return;
        int fd2 = open("h4", 0);
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        auto c2 = [&fd1, &fd2] {
            FdPair local{fd1, fd2};
            close(local.a);
            close(local.b);
        };
        c2();

        FdPair p3{open("h5", 0), open("h6", 0)};
        if (p3.a < 0) {
            if (p3.b >= 0) close(p3.b);
            return;
        }
        if (p3.b < 0) {
            close(p3.a);
            return;
        }
        auto c3 = [&p3] {
            FdPair local = p3;
            local.a = -1;
            local.a = p3.a;
            close(local.a);
            close(local.b);
        };
        c3();

        FdPair p4{open("h7", 0), open("h8", 0)};
        if (p4.a < 0) {
            if (p4.b >= 0) close(p4.b);
            return;
        }
        if (p4.b < 0) {
            close(p4.a);
            return;
        }
        auto c4 = [&p4] {
            auto [a, b] = p4;
            a = -1;
            close(p4.a);
            close(b);
        };
        c4();
    }
    {
        // Non-mutating calls (const ptr, const ref, by-value, const member) preserve alias.
        int fd1 = open("i1", 0);
        if (fd1 < 0) return;
        auto c1 = [&fd1] {
            int copy = fd1;
            inspect_const_ptr_r22(&copy);
            inspect_const_ref_r22(copy);
            read_val_r22(copy);
            close(copy);
        };
        c1();

        int fd2 = open("i2", 0);
        if (fd2 < 0) return;
        auto c2 = [&fd2] {
            MutHolderR22 local{fd2};
            (void)local.peek();
            close(local.fd);
        };
        c2();
    }
    {
        // Branching control flow where both branches preserve or assign tracked fd.
        int fd1 = open("j1", 0);
        if (fd1 < 0) return;
        auto c1 = [&fd1, cond] {
            int copy = -1;
            if (cond) {
                copy = fd1;
            } else {
                copy = fd1;
            }
            close(copy);
        };
        c1();

        int fd2 = open("j2", 0);
        if (fd2 < 0) return;
        auto c2 = [&fd2, cond] {
            int copy = fd2;
            if (cond) {
                close(copy);
                copy = -1;
            } else {
                close(copy);
            }
        };
        c2();
    }
    {
        // Valid return of local copy, pointer handles, and non-mutating local pointer.
        int fd1 = open("k1", 0);
        if (fd1 < 0) return;
        auto get1 = [&fd1] {
            int copy = fd1;
            return copy;
        };
        int out1 = get1();
        close(out1);

        FILE* f1 = fopen("k2", "r");
        if (!f1) return;
        auto cf1 = [&f1] {
            FILE* copy = f1;
            fclose(copy);
            copy = nullptr;
        };
        cf1();

        FILE* f2 = fopen("k3", "r");
        if (!f2) return;
        auto cf2 = [&f2] {
            FILE* copy = nullptr;
            copy = f2;
            fclose(copy);
        };
        cf2();

        int fd3 = open("k4", 0);
        if (fd3 < 0) return;
        auto c3 = [&fd3] {
            int copy = fd3;
            int* ptr = &copy;
            (void)ptr;
            close(copy);
        };
        c3();

        int fd4 = open("k5", 0);
        if (fd4 < 0) return;
        auto c4 = [&fd4] {
            int copy = fd4;
            int* ptr = &copy;
            close(*ptr);
        };
        c4();
    }
}

void bad_r22_exact_repro_overwritten_local_copy() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto cleanup = [&fd] {
        int copy = fd;
        copy = -1;
        close(copy);
    };
    cleanup();
}  // expected-warning {{resource handle leaked without release}}

void bad_r22_overwritten_local_copy_returned() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto get = [&fd] {
        int copy = fd;
        copy = -1;
        return copy;
    };
    int r = get();
    close(r);
}  // expected-warning {{resource handle leaked without release}}

void bad_r22_overwritten_with_other_untracked() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto cleanup = [&fd] {
        int other = -1;
        int copy = fd;
        copy = other;
        close(copy);
    };
    cleanup();
}  // expected-warning {{resource handle leaked without release}}

void bad_r22_reassigned_to_other_tracked_leaks_first() {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    int fd2 = open("b", 0);
    if (fd2 < 0) {
        close(fd1);
        return;
    }
    auto cleanup = [&fd1, &fd2] {
        int copy = fd1;
        copy = fd2;
        close(copy);
    };
    cleanup();
}  // expected-warning {{resource handle leaked without release}}

void bad_r22_local_pair_field_overwritten() {
    FdPair p{open("a", 0), open("b", 0)};
    if (p.a < 0) {
        if (p.b >= 0) close(p.b);
        return;
    }
    if (p.b < 0) {
        close(p.a);
        return;
    }
    auto cleanup = [&p] {
        FdPair local_pair = p;
        local_pair.a = -1;
        close(local_pair.a);
        close(local_pair.b);
    };
    cleanup();
}  // expected-warning {{resource handle leaked without release}}

void bad_r22_local_pair_init_list_field_overwritten() {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    int fd2 = open("b", 0);
    if (fd2 < 0) {
        close(fd1);
        return;
    }
    auto cleanup = [&fd1, &fd2] {
        FdPair local_pair{fd1, fd2};
        local_pair.a = -1;
        close(local_pair.a);
        close(local_pair.b);
    };
    cleanup();
}  // expected-warning {{resource handle leaked without release}}

void bad_r22_modified_local_pair_copied_and_escaped() {
    {
        FdPair p{open("a", 0), open("b", 0)};
        if (p.a < 0) {
            if (p.b >= 0) close(p.b);
            return;
        }
        if (p.b < 0) {
            close(p.a);
            return;
        }
        auto cleanup = [&p] {
            FdPair local1 = p;
            local1.a = -1;
            FdPair local2 = local1;
            close(local2.a);
            close(local2.b);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        FdPair p{open("c", 0), open("d", 0)};
        if (p.a < 0) {
            if (p.b >= 0) close(p.b);
            return;
        }
        if (p.b < 0) {
            close(p.a);
            return;
        }
        auto cleanup = [&p] {
            FdPair local = p;
            local.a = -1;
            g_pair_r22 = local;
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        FdPair p{open("e", 0), open("f", 0)};
        if (p.a < 0) {
            if (p.b >= 0) close(p.b);
            return;
        }
        if (p.b < 0) {
            close(p.a);
            return;
        }
        auto cleanup = [&p] {
            FdPair local = p;
            local = FdPair{-1, p.b};
            close(local.a);
            close(local.b);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
}

void bad_r22_captured_var_and_field_overwritten_before_close() {
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            fd = -1;
            close(fd);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        FdPair p{open("b", 0), open("c", 0)};
        if (p.a < 0) {
            if (p.b >= 0) close(p.b);
            return;
        }
        if (p.b < 0) {
            close(p.a);
            return;
        }
        auto cleanup = [&p] {
            p.a = -1;
            close(p.a);
            close(p.b);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
}

void bad_r22_compound_assign_and_inc_dec() {
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int copy = fd;
            copy += 1;
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("b", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int copy = fd;
            copy |= 1;
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("c", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int copy = fd;
            ++copy;
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("d", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int copy = fd;
            copy--;
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
}

void bad_r22_std_exchange_and_swap_overwrites() {
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int copy = fd;
            (void)std::exchange(copy, -1);
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("b", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            (void)std::exchange(fd, -1);
            close(fd);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("c", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int copy = -1;
            close(std::exchange(copy, fd));
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("d", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int copy = fd;
            int other = -1;
            std::swap(copy, other);
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd1 = open("e1", 0);
        if (fd1 < 0) return;
        int fd2 = open("e2", 0);
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        auto cleanup = [&fd1, &fd2] {
            int c1 = fd1;
            int c2 = fd2;
            std::swap(c1, c2);
            close(c1);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
}

void bad_r22_mutating_calls_and_indirect_aliases() {
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int copy = fd;
            overwrite_ptr_r22(&copy);
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("b", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int copy = fd;
            overwrite_ref_r22(copy);
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("c", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            MutHolderR22 local{fd};
            local.reset();
            close(local.fd);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("d", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int copy = fd;
            int& r = copy;
            r = -1;
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("e", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int& r = fd;
            r = -1;
            close(fd);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("f", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int copy = fd;
            int* ptr = &copy;
            *ptr = -1;
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
}

void bad_r22_conditional_and_loop_overwrites(bool cond, int k) {
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        auto cleanup = [&fd, cond] {
            int copy = fd;
            if (cond) copy = -1;
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("b", 0);
        if (fd < 0) return;
        auto cleanup = [&fd, cond] {
            int copy = -1;
            if (cond) copy = fd;
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("c", 0);
        if (fd < 0) return;
        auto cleanup = [&fd, cond] {
            int copy = fd;
            (void)(cond ? (copy = -1) : 0);
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("d", 0);
        if (fd < 0) return;
        auto cleanup = [&fd, cond] {
            int copy = fd;
            bool b = cond && ((copy = -1), true);
            (void)b;
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("e", 0);
        if (fd < 0) return;
        auto cleanup = [&fd, cond] {
            int copy = fd;
            while (cond) {
                copy = -1;
            }
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("f", 0);
        if (fd < 0) return;
        auto cleanup = [&fd, k] {
            int copy = fd;
            switch (k) {
                case 0:
                    copy = -1;
                    break;
                default:
                    break;
            }
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
}

void bad_r22_pointer_structured_binding_nested_and_inline_assign() {
    {
        FILE* f = fopen("a", "r");
        if (!f) return;
        auto cleanup = [&f] {
            FILE* copy = f;
            copy = nullptr;
            fclose(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        FdPair p{open("b1", 0), open("b2", 0)};
        if (p.a < 0) {
            if (p.b >= 0) close(p.b);
            return;
        }
        if (p.b < 0) {
            close(p.a);
            return;
        }
        auto cleanup = [&p] {
            auto [a, b] = p;
            a = -1;
            close(a);
            close(b);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        FdPair p{open("c1", 0), open("c2", 0)};
        if (p.a < 0) {
            if (p.b >= 0) close(p.b);
            return;
        }
        if (p.b < 0) {
            close(p.a);
            return;
        }
        auto cleanup = [&p] {
            auto& [a, b] = p;
            a = -1;
            close(p.a);
            close(b);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("d", 0);
        if (fd < 0) return;
        auto outer = [&fd] {
            int copy = fd;
            copy = -1;
            auto inner = [&copy] { close(copy); };
            inner();
        };
        outer();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("e", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int copy = fd;
            close(copy = -1);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("f", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int a = fd;
            int b = fd;
            a = b = -1;
            close(a);
            close(b);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
}


// ============================================================================
// Round 23: Exclude unreachable / dead branches from lambda & ctor summaries
// ============================================================================

[[noreturn]] void abort_r23();

struct CtorDeadBranchHolderR23 {
    int fd;
    explicit CtorDeadBranchHolderR23(int x) : fd(x) {
        if constexpr (false) {
            close(x);
        }
        if (false) {
            close(x);
        }
    }
};

struct CtorLiveBranchConsumerR23 {
    int fd;
    explicit CtorLiveBranchConsumerR23(int x) : fd(-1) {
        if constexpr (true) {
            close(x);
        }
    }
};

void ok_r23_reachable_branches_and_side_effects(bool cond) {
    {
        // Taken if constexpr branches release fd.
        int fd1 = open("a1", 0);
        if (fd1 < 0) return;
        auto c1 = [&fd1] {
            if constexpr (true) close(fd1);
        };
        c1();

        int fd2 = open("a2", 0);
        if (fd2 < 0) return;
        auto c2 = [&fd2] {
            if constexpr (false) {
                (void)fd2;
            } else {
                close(fd2);
            }
        };
        c2();

        // Init-statement in if constexpr still executes when condition is false.
        int fd3 = open("a3", 0);
        if (fd3 < 0) return;
        auto c3 = [&fd3] {
            if constexpr (int r = close(fd3); false) {
                (void)r;
            }
        };
        c3();
    }
    {
        // C++23 if consteval / if !consteval runtime-taken branches release fd.
        int fd1 = open("b1", 0);
        if (fd1 < 0) return;
        auto c1 = [&fd1] {
            if !consteval {
                close(fd1);
            }
        };
        c1();

        int fd2 = open("b2", 0);
        if (fd2 < 0) return;
        auto c2 = [&fd2] {
            if consteval {
            } else {
                close(fd2);
            }
        };
        c2();
    }
    {
        // Taken regular constant if, init/condition side effects, and runtime conditional release.
        int fd1 = open("c1", 0);
        if (fd1 < 0) return;
        auto c1 = [&fd1] {
            if (true) close(fd1);
        };
        c1();

        int fd2 = open("c2", 0);
        if (fd2 < 0) return;
        auto c2 = [&fd2] {
            if (false) {
            } else {
                close(fd2);
            }
        };
        c2();

        int fd3 = open("c3", 0);
        if (fd3 < 0) return;
        auto c3 = [&fd3] {
            if (int r = close(fd3); false) {
                (void)r;
            }
        };
        c3();

        int fd4 = open("c4", 0);
        if (fd4 < 0) return;
        auto c4 = [&fd4] {
            if ((close(fd4), false)) {
            }
        };
        c4();

        int fd5 = open("c5", 0);
        if (fd5 < 0) return;
        auto c5 = [&fd5, cond] {
            if (cond) close(fd5);
        };
        c5();
    }
    {
        // Dead branch overwrites do not clobber live alias tracking.
        int fd1 = open("d1", 0);
        if (fd1 < 0) return;
        auto c1 = [&fd1] {
            int copy = fd1;
            if constexpr (false) copy = -1;
            if (false) copy = -1;
            (void)(false ? (copy = -1) : 0);
            bool b = false && ((copy = -1), true);
            (void)b;
            close(copy);
        };
        c1();

        int fd2 = open("d2", 0);
        if (fd2 < 0) return;
        auto c2 = [&fd2] {
            int copy = true ? fd2 : -1;
            close(copy);
        };
        c2();

        int fd3 = open("d3", 0);
        if (fd3 < 0) return;
        auto get3 = [&fd3] { return true ? fd3 : -1; };
        int out3 = get3();
        close(out3);
    }
    {
        // Live ternary, short-circuit, loops, switch fallthrough, and goto labels.
        int fd1 = open("e1", 0);
        if (fd1 < 0) return;
        auto c1 = [&fd1] { (void)(true ? close(fd1) : 0); };
        c1();

        int fd2 = open("e2", 0);
        if (fd2 < 0) return;
        auto c2 = [&fd2] {
            bool b = true && (close(fd2), true);
            (void)b;
        };
        c2();

        int fd3 = open("e3", 0);
        if (fd3 < 0) return;
        auto c3 = [&fd3] {
            bool b = false || (close(fd3), true);
            (void)b;
        };
        c3();

        int fd4 = open("e4", 0);
        if (fd4 < 0) return;
        auto c4 = [&fd4] {
            do {
                close(fd4);
            } while (false);
        };
        c4();

        int fd5 = open("e5", 0);
        if (fd5 < 0) return;
        auto c5 = [&fd5] {
            for (close(fd5); false;) {
            }
        };
        c5();

        int fd6 = open("e6", 0);
        if (fd6 < 0) return;
        auto c6 = [&fd6] {
            while ((close(fd6), false)) {
            }
        };
        c6();

        int fd7 = open("e7", 0);
        if (fd7 < 0) return;
        int fd8 = open("e8", 0);
        if (fd8 < 0) {
            close(fd7);
            return;
        }
        auto c78 = [&fd7, &fd8] {
            switch (0) {
                case 0:
                    close(fd7);
                    [[fallthrough]];
                case 1:
                    close(fd8);
                    break;
            }
        };
        c78();

        int fd9 = open("e9", 0);
        if (fd9 < 0) return;
        auto c9 = [&fd9, cond] {
            if (cond) goto done;
            return;
        done:
            close(fd9);
        };
        c9();

        int fd10 = open("e10", 0);
        if (fd10 < 0) return;
        auto c10 = [&fd10, cond] {
            if (cond) {
                return;
            } else {
                goto done;
            }
        done:
            close(fd10);
        };
        c10();
    }
    {
        // Generic lambda invoking both releasing specializations, and live ctor consumer.
        int fd1 = open("f1", 0);
        if (fd1 < 0) return;
        int fd2 = open("f2", 0);
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        auto cleanup = [&fd1, &fd2](auto tag) {
            if constexpr (sizeof(tag) == 1) {
                close(fd1);
            } else {
                close(fd2);
            }
        };
        cleanup(char{0});
        cleanup(int{0});

        int fd3 = open("f3", 0);
        if (fd3 < 0) return;
        CtorLiveBranchConsumerR23 consumer(fd3);
        (void)consumer;
    }
}

void bad_r23_exact_repro_if_constexpr_false() {
    int fd = open("a", 0);
    if (fd < 0) return;
    auto cleanup = [&fd] {
        if constexpr (false) close(fd);
    };
    cleanup();
}  // expected-warning {{resource handle leaked without release}}

void bad_r23_if_constexpr_and_consteval_dead_branches() {
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            if constexpr (true) {
                (void)fd;
            } else {
                close(fd);
            }
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("b", 0);
        if (fd < 0) return;
        ScopeGuard g([&fd] {
            if constexpr (false) close(fd);
        });
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("c", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            if consteval {
                close(fd);
            }
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("d", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            if !consteval {
                (void)fd;
            } else {
                close(fd);
            }
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
}

void bad_r23_const_if_ternary_and_short_circuit(bool cond) {
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        constexpr bool kDoClose = false;
        auto cleanup = [&fd] {
            if (kDoClose) close(fd);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("b", 0);
        if (fd < 0) return;
        auto cleanup = [&fd, cond] {
            if (cond && false) close(fd);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("c", 0);
        if (fd < 0) return;
        auto cleanup = [&fd, cond] {
            if (cond || true) {
                (void)fd;
            } else {
                close(fd);
            }
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("d", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] { (void)(false ? close(fd) : 0); };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("e", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] { (void)(true ? 0 : close(fd)); };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("f", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] { close(false ? fd : -1); };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("g", 0);
        if (fd < 0) return;
        auto get = [&fd] { return false ? fd : -1; };
        int r = get();
        close(r);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("h", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            bool b = false && (close(fd), true);
            (void)b;
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("i", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            bool b = true || (close(fd), true);
            (void)b;
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("j", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            int copy = false ? fd : -1;
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
}

void bad_r23_dead_loops_returns_and_switches(bool cond, int k) {
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            while (false) {
                close(fd);
            }
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("b", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            for (; false;) {
                close(fd);
            }
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("c", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            for (int i = 0; i < 1; close(fd)) {
                break;
            }
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("d", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            return;
            close(fd);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("e", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            throw 1;
            close(fd);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("f", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            abort_r23();
            close(fd);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("g", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            if constexpr (true) {
                return;
            }
            close(fd);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("h", 0);
        if (fd < 0) return;
        auto cleanup = [&fd, cond] {
            if (cond) {
                return;
            } else {
                return;
            }
            close(fd);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd1 = open("i1", 0);
        if (fd1 < 0) return;
        int fd2 = open("i2", 0);
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        auto cleanup = [&fd1, &fd2] {
            goto done;
            {
                close(fd1);
            done:
                close(fd2);
            }
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("j", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            switch (0) {
                case 0:
                    break;
                case 1:
                    close(fd);
                    break;
            }
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("k", 0);
        if (fd < 0) return;
        auto cleanup = [&fd, k] {
            switch (k) {
                case 0:
                    break;
                    close(fd);
                default:
                    break;
            }
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("l", 0);
        if (fd < 0) return;
        auto cleanup = [&fd] {
            do {
                return;
            } while ((close(fd), false));
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("m", 0);
        if (fd < 0) return;
        auto cleanup = [&fd, cond] {
            int copy = -1;
            switch (0) {
                case 0:
                    if (cond) break;
                    copy = fd;
                    break;
            }
            close(copy);
        };
        cleanup();
    }  // expected-warning {{resource handle leaked without release}}
}

void bad_r23_generic_lambda_and_ctor_dead_branches() {
    {
        // Generic lambda invoked only with non-releasing specialization.
        int fd = open("a", 0);
        if (fd < 0) return;
        auto cleanup = [&fd](auto tag) {
            if constexpr (sizeof(tag) == 1) close(fd);
        };
        cleanup(int{0});
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Generic lambda with releasing specialization instantiated elsewhere in dead branch.
        int fd1 = open("b1", 0);
        if (fd1 < 0) return;
        int fd2 = open("b2", 0);
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        auto cleanup = [&fd1, &fd2](auto tag) {
            if constexpr (sizeof(tag) == 1) {
                close(fd1);
            } else {
                close(fd2);
            }
        };
        if (false) cleanup(char{0});
        cleanup(int{0});
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Nested lambda inside dead branch must not release fd.
        int fd = open("c", 0);
        if (fd < 0) return;
        auto outer = [&fd] {
            if constexpr (false) {
                auto inner = [&fd] { close(fd); };
                inner();
            }
        };
        outer();
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Constructor with dead-branch close must not suppress leak of stored fd.
        int fd = open("d", 0);
        if (fd < 0) return;
        CtorDeadBranchHolderR23 holder(fd);
        (void)holder;
    }  // expected-warning {{resource handle leaked without release}}
}

// ============================================================================
// Round 24 regression tests:
// 1. Track std::exchange results in ordinary function bodies (PRRT_kwDOWaTJHM7KZQvE)
// ============================================================================

SAFECPP_ACQUIRE_RESOURCE("mem") void* alloc_mem_r24();
void free_mem_r24(SAFECPP_RELEASE_RESOURCE("mem") void* p);
void release_wrong_mem_r24(SAFECPP_RELEASE_RESOURCE("fd") void* p);
void use_fd_r24(int fd);

struct HolderR24 {
    int fd;
};

struct PairR24 {
    int a;
    int b;
};

struct IgnoreCtorR24 {
    int fd = -1;
    explicit IgnoreCtorR24(int) { use_fd_r24(0); }
};

struct TakeCtorR24 {
    int fd = -1;
    explicit TakeCtorR24(int f) : fd(f) {}
};

struct RaiiGuardR24 {
    int fd = -1;
    explicit RaiiGuardR24(int f) : fd(f) {}
    ~RaiiGuardR24() {
        if (fd >= 0) close(fd);
    }
};

struct MemberExchangeR24 {
    int fd_ = -1;

    int release_via_exchange() { return std::exchange(this->fd_, -1); }
    void close_via_exchange() { close(std::exchange(this->fd_, -1)); }
    void replace_from_local() {
        int fd = open("m", 0);
        if (fd < 0) return;
        close(std::exchange(this->fd_, fd));
    }
    void replace_from_direct_acquire() { close(std::exchange(this->fd_, open("m2", 0))); }
};

int ok_r24_return_exchange_direct() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    return std::exchange(fd, -1);
}

int ok_r24_return_exchange_cond(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    return cond ? std::exchange(fd, -1) : (close(fd), -1);
}

void ok_r24_swap_in_ref_param(int& out) {
    int fd = open("a", 0);
    if (fd < 0) return;
    close(std::exchange(out, fd));
}

void ok_r24_std_exchange_direct_release(bool cond, bool fail) {
    {
        // Exact Codex repro: early return closing via std::exchange(fd, -1).
        int fd = open("a", 0);
        if (fd < 0) return;
        if (fail) {
            close(std::exchange(fd, -1));
            return;
        }
        close(fd);
    }
    {
        FILE* fp = fopen("b", "r");
        if (!fp) return;
        fclose(std::exchange(fp, nullptr));
    }
    {
        void* p = alloc_mem_r24();
        if (!p) return;
        free_mem_r24(std::exchange(p, nullptr));
    }
    {
        // Guarded repeated cleanup with std::exchange.
        int fd = open("c", 0);
        if (fd < 0) return;
        if (cond) {
            close(std::exchange(fd, -1));
        }
        if (fd >= 0) {
            close(std::exchange(fd, -1));
        }
    }
    {
        // Wrapped std::exchange in std::move, explicit cast, and comma expression.
        int fd1 = open("d1", 0);
        if (fd1 < 0) return;
        close(std::move(std::exchange(fd1, -1)));

        int fd2 = open("d2", 0);
        if (fd2 < 0) return;
        close(static_cast<int>(std::exchange(fd2, -1)));

        int fd3 = open("d3", 0);
        if (fd3 < 0) return;
        close((use_fd_r24(0), std::exchange(fd3, -1)));
        // Reading fd3 after std::exchange(fd3, -1) is reading -1 (Unowned), not use-after-close.
        use_fd_r24(fd3);
    }
    {
        // Conditional release with std::exchange.
        int fd1 = open("e1", 0);
        if (fd1 < 0) return;
        close(cond ? std::exchange(fd1, -1) : -1);
        if (fd1 >= 0) close(fd1);
    }
    {
        int fd1 = open("e2", 0);
        if (fd1 < 0) return;
        int fd2 = open("e3", 0);
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        close(cond ? std::exchange(fd1, -1) : std::exchange(fd2, -1));
        if (fd1 >= 0) close(fd1);
        if (fd2 >= 0) close(fd2);
    }
}

void ok_r24_std_exchange_capture_and_escape(bool cond, int* out_fd) {
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        int old = std::exchange(fd, -1);
        close(old);
    }
    {
        // Unvalidated acquire exchanged into local, then validated and closed.
        int fd = open("b", 0);
        int old = std::exchange(fd, -1);
        if (old >= 0) close(old);
    }
    {
        // C++17 if-init capture.
        int fd = open("c", 0);
        if (int old = std::exchange(fd, -1); old >= 0) {
            close(old);
        }
    }
    {
        // Lifetime-extended const reference capture.
        int fd = open("d", 0);
        if (fd < 0) return;
        const int& old = std::exchange(fd, -1);
        close(old);
    }
    {
        // Escape via annotated escape function, out-pointer, RAII guard, and lambda init-capture.
        int fd1 = open("e1", 0);
        if (fd1 < 0) return;
        escape_fd(std::exchange(fd1, -1));

        int fd2 = open("e2", 0);
        if (fd2 < 0) return;
        *out_fd = std::exchange(fd2, -1);

        int fd3 = open("e3", 0);
        if (fd3 < 0) return;
        auto lam = [owned = std::exchange(fd3, -1)] { (void)owned; };
        (void)lam;

        int fd4 = open("e4", 0);
        if (fd4 < 0) return;
        RaiiGuardR24 g1(std::exchange(fd4, -1));
        (void)g1;

        int fd5 = open("e5", 0);
        if (fd5 < 0) return;
        RaiiGuardR24 g2{std::exchange(fd5, -1)};
        (void)g2;
    }
    {
        // Conditional capture of two exchanged fds.
        int fd1 = open("f1", 0);
        if (fd1 < 0) return;
        int fd2 = open("f2", 0);
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        int chosen = cond ? std::exchange(fd1, -1) : std::exchange(fd2, -1);
        if (fd1 >= 0) close(fd1);
        if (fd2 >= 0) close(fd2);
        close(chosen);
    }
}

void ok_r24_std_exchange_replace_aliases_and_loops(int n) {
    {
        // Exchanging fd1 with fd2 and closing both via old + fd1.
        int fd1 = open("a1", 0);
        if (fd1 < 0) return;
        int fd2 = open("a2", 0);
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        int old = std::exchange(fd1, fd2);
        close(old);
        close(fd1);
    }
    {
        // Releasing old fd1 directly while moving fd2 into fd1.
        int fd1 = open("b1", 0);
        if (fd1 < 0) return;
        int fd2 = open("b2", 0);
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        close(std::exchange(fd1, fd2));
        close(fd1);
    }
    {
        // Releasing old fd while acquiring a new fd directly in arg1.
        int fd = open("c1", 0);
        if (fd < 0) return;
        close(std::exchange(fd, open("c2", 0)));
        if (fd >= 0) close(fd);
    }
    {
        // Nested std::exchange.
        int fd1 = open("d1", 0);
        if (fd1 < 0) return;
        int fd2 = open("d2", 0);
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        int old = std::exchange(fd1, std::exchange(fd2, -1));
        close(old);
        close(fd1);
    }
    {
        // Manual 3-way swap via std::exchange.
        int fd1 = open("e1", 0);
        if (fd1 < 0) return;
        int fd2 = open("e2", 0);
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        fd1 = std::exchange(fd2, fd1);
        close(fd1);
        close(fd2);
    }
    {
        // Self-exchange: discarded keeps fd open; direct close closes fd.
        int fd1 = open("f1", 0);
        if (fd1 < 0) return;
        (void)std::exchange(fd1, fd1);
        close(fd1);

        int fd2 = open("f2", 0);
        if (fd2 < 0) return;
        close(std::exchange(fd2, fd2));
    }
    {
        // Alias survival on discarded exchange; alias closed via direct exchange release.
        int fd1 = open("g1", 0);
        if (fd1 < 0) return;
        int copy1 = fd1;
        (void)std::exchange(fd1, -1);
        close(copy1);

        int fd2 = open("g2", 0);
        if (fd2 < 0) return;
        int copy2 = fd2;
        close(std::exchange(fd2, -1));
        (void)copy2;
    }
    {
        // Loop handle replacement idiom.
        int fd = -1;
        for (int i = 0; i < n; ++i) {
            int next = open("h", 0);
            if (next < 0) break;
            int prev = std::exchange(fd, next);
            if (prev >= 0) close(prev);
        }
        if (fd >= 0) close(fd);
    }
    {
        // fdopen adoption released via std::exchange.
        int fd = open("i", 0);
        if (fd < 0) return;
        FILE* fp = fdopen(fd, "r");
        if (!fp) {
            close(fd);
            return;
        }
        fclose(std::exchange(fp, nullptr));
    }
    {
        // Resetting an already-invalid handle via discarded std::exchange is harmless.
        int fd = open("j", 0);
        if (fd >= 0) {
            close(fd);
            return;
        }
        (void)std::exchange(fd, -1);
    }
    {
        // freopen with std::exchange(fp, nullptr).
        FILE* fp = fopen("k", "r");
        if (!fp) return;
        FILE* fp2 = freopen("k2", "r", std::exchange(fp, nullptr));
        if (!fp2) return;
        fclose(fp2);
    }
    {
        // for-loop increment releasing via std::exchange.
        for (int fd = open("l", 0); fd >= 0; close(std::exchange(fd, -1))) {
            use_fd_r24(fd);
        }
    }
    {
        // Non-RAII constructor taking exchanged handle, then closing it.
        int fd = open("m", 0);
        if (fd < 0) return;
        TakeCtorR24 tc(std::exchange(fd, -1));
        close(tc.fd);
    }
    {
        // Static local escaping target.
        static int s_fd = -1;
        int fd = open("n", 0);
        if (fd < 0) return;
        close(std::exchange(s_fd, fd));
        close(std::exchange(s_fd, open("n2", 0)));
    }
}

void ok_r24_by_value_param_exchange(int param_fd) {
    close(std::exchange(param_fd, -1));
    param_fd = open("a", 0);
    if (param_fd < 0) return;
    close(std::exchange(param_fd, -1));
}

void ok_r24_std_exchange_members_and_aggregates() {
    {
        HolderR24 h{open("a", 0)};
        if (h.fd < 0) return;
        close(std::exchange(h.fd, -1));
    }
    {
        int fd = open("b", 0);
        if (fd < 0) return;
        int& r = fd;
        close(std::exchange(r, -1));
    }
    {
        PairR24 p{open("c1", 0), open("c2", 0)};
        if (p.a < 0) {
            if (p.b >= 0) close(p.b);
            return;
        }
        if (p.b < 0) {
            close(p.a);
            return;
        }
        PairR24 old = std::exchange(p, PairR24{-1, -1});
        close(old.a);
        close(old.b);
    }
    {
        HolderR24 h{open("d", 0)};
        if (h.fd < 0) return;
        close(std::exchange(h, HolderR24{-1}).fd);
    }
}

int bad_r24_return_cond_exchange_leak(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    return cond ? std::exchange(fd, -1) : -1;  // expected-warning {{resource handle leaked without release}}
}

void bad_r24_std_exchange_leaks_and_errors(int n) {
    {
        // Discarded return value (void cast).
        int fd = open("a", 0);
        if (fd < 0) return;
        (void)std::exchange(fd, -1);  // expected-warning {{resource handle leaked without release}}
    }
    {
        // Bare expression statement discarding return value.
        int fd = open("b", 0);
        if (fd < 0) return;
        std::exchange(fd, -1);  // expected-warning {{resource handle leaked without release}}
    }
    {
        // Discarded in comparison.
        int fd = open("c", 0);
        if (fd < 0) return;
        if (std::exchange(fd, -1) >= 0) {  // expected-warning {{resource handle leaked without release}}
        }
    }
    {
        // Captured in local variable without closing.
        int fd = open("d", 0);
        if (fd < 0) return;
        int old = std::exchange(fd, -1);
        (void)old;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Captured in lifetime-extended const reference without closing.
        int fd = open("e", 0);
        if (fd < 0) return;
        const int& old = std::exchange(fd, -1);
        (void)old;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Exchanging fd1 with fd2 and closing old fd1, but leaking moved-in fd2/fd1.
        int fd1 = open("f1", 0);
        if (fd1 < 0) return;
        int fd2 = open("f2", 0);
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        close(std::exchange(fd1, fd2));
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Closing old fd while acquiring new fd into fd, then leaking new fd.
        int fd = open("g1", 0);
        if (fd < 0) return;
        close(std::exchange(fd, open("g2", 0)));
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Discarding old fd while closing new fd -> old fd still leaks.
        int fd = open("h1", 0);
        if (fd < 0) return;
        (void)std::exchange(fd, open("h2", 0));  // expected-warning {{resource handle leaked without release}}
        if (fd >= 0) close(fd);
    }
    {
        // Overwriting an open local with std::exchange result.
        int fd1 = open("i1", 0);
        if (fd1 < 0) return;
        int fd2 = open("i2", 0);
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        fd1 = std::exchange(fd2, -1);  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(fd1);
    }
    {
        // Double release via std::exchange on an already-closed fd.
        int fd = open("j", 0);
        if (fd < 0) return;
        close(fd);
        close(std::exchange(fd, -1));  // expected-warning {{double release/close of resource handle}}
    }
    {
        // Alias double release after closing via std::exchange.
        int fd = open("k", 0);
        if (fd < 0) return;
        int copy = fd;
        close(std::exchange(fd, -1));
        close(copy);  // expected-warning {{double release/close of resource handle}}
    }
    {
        // Adopted fd double release after fclose(std::exchange(fp, nullptr)).
        int fd = open("l", 0);
        if (fd < 0) return;
        FILE* fp = fdopen(fd, "r");
        if (!fp) {
            close(fd);
            return;
        }
        fclose(std::exchange(fp, nullptr));
        close(fd);  // expected-warning {{double release/close of resource handle}}
    }
    {
        // fdopen(std::exchange(fd, -1), "r") failing leaks the exchanged old fd.
        int fd = open("m", 0);
        if (fd < 0) return;
        FILE* fp = fdopen(std::exchange(fd, -1), "r");  // expected-warning {{resource handle leaked without release}}
        if (!fp) return;
        fclose(fp);
    }
    {
        // Use-after-close via std::exchange capture and regular call argument.
        int fd1 = open("n1", 0);
        if (fd1 < 0) return;
        close(fd1);
        int old = std::exchange(fd1, -1);  // expected-warning {{use of resource handle after close/release}}
        (void)old;

        int fd2 = open("n2", 0);
        if (fd2 < 0) return;
        close(fd2);
        use_fd_r24(std::exchange(fd2, -1));  // expected-warning {{use of resource handle after close/release}}
    }
    {
        // Mismatched releaser via std::exchange.
        void* p = alloc_mem_r24();
        if (!p) return;
        release_wrong_mem_r24(std::exchange(p, nullptr));  // expected-warning {{resource handle released with mismatched releaser}}
    }
    {
        // Aggregate partial field extraction leaks unextracted open sibling field.
        PairR24 p{open("o1", 0), open("o2", 0)};
        if (p.a < 0) {
            if (p.b >= 0) close(p.b);
            return;
        }
        if (p.b < 0) {
            close(p.a);
            return;
        }
        close(std::exchange(p, PairR24{-1, -1}).a);  // expected-warning {{resource handle leaked without release}}
    }
    {
        // Loop replacement leaking prev when not closed.
        int fd = -1;
        for (int i = 0; i < n; ++i) {
            int next = open("p", 0);
            if (next < 0) break;
            int prev = std::exchange(fd, next);
            (void)prev;
        }  // expected-warning {{resource handle leaked without release}}
        if (fd >= 0) close(fd);
    }
    {
        // Alias use-after-close after close(std::exchange(fd, -1)).
        int fd = open("q", 0);
        if (fd < 0) return;
        int copy = fd;
        close(std::exchange(fd, -1));
        use_fd_r24(copy);  // expected-warning {{use of resource handle after close/release}}
    }
    {
        // Alias double-release after capturing via std::exchange and closing old.
        int fd = open("r", 0);
        if (fd < 0) return;
        int copy = fd;
        int old = std::exchange(fd, -1);
        close(old);
        close(copy);  // expected-warning {{double release/close of resource handle}}
    }
    {
        // Non-RAII constructor ignoring exchanged handle must still report leak.
        int fd = open("s", 0);
        if (fd < 0) return;
        IgnoreCtorR24 ic(std::exchange(fd, -1));  // expected-warning {{resource handle leaked without release}}
        (void)ic;
    }
    {
        // freopen with std::exchange(fp, nullptr) leaking returned fp2.
        FILE* fp = fopen("t", "r");
        if (!fp) return;
        FILE* fp2 = freopen("t2", "r", std::exchange(fp, nullptr));
        if (!fp2) return;
        (void)fp2;
    }  // expected-warning {{resource handle leaked without release}}
}

void bad_r24_by_value_param_exchange(int param_fd) {
    {
        close(param_fd);
        close(std::exchange(param_fd, -1));  // expected-warning {{double release/close of resource handle}}
    }
    {
        param_fd = open("a", 0);
        if (param_fd < 0) return;
        (void)std::exchange(param_fd, -1);  // expected-warning {{resource handle leaked without release}}
    }
}

// ============================================================================
// Round 25: C++20 parenthesized aggregate initialization (CXXParenListInitExpr)
//           & default member initializer (CXXDefaultInitExpr) side effects
// ============================================================================

void use_fd_r25(int fd);
void escape_fd_r25(int fd [[clang::annotate("safecpp.escape_resource:fd")]]);

struct ParenH {
    int fd;
};

struct ParenPair {
    int a;
    int b;
};

struct ParenBase {
    int bfd;
};

struct ParenDerived : ParenBase {
    int fd;
};

struct ParenNested {
    ParenH inner;
    int extra;
};

struct ParenTrailDmi {
    int fd;
    int extra = open("trail", 0);
};

union ParenUnion {
    int fd;
    int other;
};

struct ParenRaiiAgg {
    int fd;
    ~ParenRaiiAgg() {
        if (fd >= 0) close(fd);
    }
};

struct CtorParenAgg {
    ParenH h;
    explicit CtorParenAgg(int f) : h(f) {}
};

struct DmiSideLeak {
    int value = (open("a", 0), 0);
};

struct DmiSideSafe {
    int value = (close(open("a", 0)), 0);
};

struct DmiSideCallLeak {
    int value = (use_fd_r25(open("a", 0)), 0);
};

struct DmiSideDual {
    int value = (open("a", 0), open("b", 0));
};

struct DmiSideNested {
    DmiSideLeak inner;
};

struct DmiSideTrail {
    int x;
    int value = (open("a", 0), 0);
};

struct DmiSideUserCtor {
    int x;
    int value = (open("a", 0), 0);
    explicit DmiSideUserCtor(int v) : x(v) {}
};

struct DmiSideDiscardedTemp {
    int value = ((void)DmiHolder{}, 0);
};

struct DmiSideRaii {
    int fd = open("a", 0);
    int value = (open("b", 0), 0);
    ~DmiSideRaii() {
        if (fd >= 0) close(fd);
    }
};

struct DmiSelfClose {
    int a = open("a", 0);
    int b = (close(a), 0);
};

struct DmiSelfCondClose {
    int a = open("a", 0);
    int b = (a >= 0 ? (close(a), 0) : 0);
};

struct DmiSelfExplicitClose {
    int a;
    int b = (close(a), 0);
};

struct DmiSelfOverwrite {
    int a = open("a", 0);
    int b = (a = -1, 0);
};

struct DmiSelfReopen {
    int a = open("a", 0);
    int b = (close(a), a = open("b", 0), 0);
};

struct DmiSelfDoubleClose {
    int a = open("a", 0);
    int b = (close(a), close(a), 0);
};

struct DmiSelfUac {
    int a = open("a", 0);
    int b = (close(a), use_fd_r25(a), 0);
};

struct DmiSelfEscape {
    int a = open("a", 0);
    int b = (escape_fd_r25(a), 0);
};

struct DmiSelfDesignatedOrder {
    int a;
    int b = (close(a), 0);
    int c;
};

struct DmiSelfBase {
    int a = open("a", 0);
};

struct DmiSelfDerivedClose : DmiSelfBase {
    int b = (close(a), 0);
};

struct DmiOuterIsolation {
    int a = open("outer", 0);
    DmiSelfClose inner{};
};

struct DmiParamThenClose {
    int a;
    int b = (close(a), 0);
    explicit DmiParamThenClose(int x) : a(x) {}
};

struct DmiAliasChainClose {
    int a = open("a", 0);
    int b = a;
    int c = (close(b), 0);
};

struct CtorConsumesViaParenRaii {
    explicit CtorConsumesViaParenRaii(int fd) {
        ParenRaiiAgg r(fd);
        (void)r;
    }
};

struct ParenWithConstDmi {
    int fd;
    int tag = 0;
};

extern bool g_flag_r25;
struct DmiCondSideLeak {
    int value = g_flag_r25 ? (open("a", 0), 0) : 0;
};

ParenH ok_r25_paren_return_cond_expr(bool cond) {
    int a = open("a", 0);
    int b = open("b", 0);
    return ParenH(cond ? (close(b), a) : (close(a), b));
}

ParenH ok_r25_paren_return_direct() {
    return ParenH(open("a", 0));
}

ParenH ok_r25_paren_return_local() {
    int fd = open("a", 0);
    return ParenH(fd);
}

ParenH ok_r25_paren_return_via_lambda() {
    int fd = open("a", 0);
    auto make = [&]() { return ParenH(fd); };
    return make();
}

ParenH ok_r25_paren_return_cond(bool cond) {
    int a = open("a", 0);
    int b = open("b", 0);
    if (cond) {
        if (b >= 0) close(b);
        return ParenH(a);
    }
    if (a >= 0) close(a);
    return ParenH(b);
}

void ok_r25_paren_aggregate_init() {
    {
        // Exact Codex repro: C++20 parenthesized aggregate initialization.
        ParenH h(open("a", 0));
        if (h.fd >= 0) close(h.fd);
    }
    {
        // Multi-field parenthesized aggregate.
        ParenPair p(open("a", 0), open("b", 0));
        if (p.a >= 0) close(p.a);
        if (p.b >= 0) close(p.b);
    }
    {
        // Base subobjects with paren and brace base initializers.
        ParenDerived d1(ParenBase(open("b", 0)), open("a", 0));
        if (d1.bfd >= 0) close(d1.bfd);
        if (d1.fd >= 0) close(d1.fd);

        ParenDerived d2({open("b", 0)}, open("a", 0));
        if (d2.bfd >= 0) close(d2.bfd);
        if (d2.fd >= 0) close(d2.fd);
    }
    {
        // Nested aggregates.
        ParenNested o(ParenH(open("a", 0)), open("b", 0));
        if (o.inner.fd >= 0) close(o.inner.fd);
        if (o.extra >= 0) close(o.extra);
    }
    {
        // Default member initializer for omitted trailing field.
        ParenTrailDmi t(open("a", 0));
        if (t.fd >= 0) close(t.fd);
        if (t.extra >= 0) close(t.extra);
    }
    {
        // Temporary functional-cast / reference-extended / field extraction.
        ParenH h = ParenH(open("a", 0));
        if (h.fd >= 0) close(h.fd);

        const ParenH& r = ParenH(open("a", 0));
        if (r.fd >= 0) close(r.fd);

        int fd = ParenH(open("a", 0)).fd;
        if (fd >= 0) close(fd);
    }
    {
        // Union parenthesized initialization.
        ParenUnion u(open("u", 0));
        if (u.fd >= 0) close(u.fd);
    }
    {
        // RAII aggregate and array parenthesized initialization.
        ParenRaiiAgg r1(open("a", 0));
        (void)r1;
        int fd = open("a", 0);
        ParenRaiiAgg r2(fd);
        (void)r2;
        int arr[2](open("a", 0), open("b", 0));
        (void)arr;
    }
    {
        // Constructor member initializer using C++20 parenthesized aggregate init.
        CtorParenAgg c(open("a", 0));
        if (c.h.fd >= 0) close(c.h.fd);

        // Constructor body consuming param via C++20 parenthesized RAII aggregate.
        CtorConsumesViaParenRaii r(open("a", 0));
        (void)r;
    }
    {
        // std::exchange with paren-initialized aggregate.
        ParenH h(open("a", 0));
        ParenH old = std::exchange(h, ParenH(-1));
        if (old.fd >= 0) close(old.fd);
    }
}

void bad_r25_paren_aggregate_init() {
    {
        // Unclosed parenthesized aggregate leaks.
        ParenH h(open("a", 0));
        (void)h;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Multi-field partial release leaks unclosed field.
        ParenPair p(open("a", 0), open("b", 0));
        if (p.a >= 0) close(p.a);
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Base subobject leak.
        ParenDerived d(ParenBase(open("b", 0)), open("a", 0));
        if (d.fd >= 0) close(d.fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Nested aggregate leak.
        ParenNested o(ParenH(open("a", 0)), open("b", 0));
        if (o.extra >= 0) close(o.extra);
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Omitted trailing DMI field unclosed leaks.
        ParenTrailDmi t(open("a", 0));
        if (t.fd >= 0) close(t.fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Discarded paren temporaries leak.
        (void)ParenH(open("a", 0));  // expected-warning {{resource handle leaked without release}}
        (void)ParenTrailDmi(-1);  // expected-warning {{resource handle leaked without release}}
        (void)ParenWithConstDmi(open("a", 0));  // expected-warning {{resource handle leaked without release}}
    }
    {
        // Partial field extraction from paren temporary leaks sibling field.
        int a = ParenPair(open("a", 0), open("b", 0)).a;  // expected-warning {{resource handle leaked without release}}
        if (a >= 0) close(a);
    }
    {
        // Unclosed union paren init leaks.
        ParenUnion u(open("u", 0));
        (void)u;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Constructor paren member init unclosed leaks.
        CtorParenAgg c(open("a", 0));
        (void)c;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Overwrite and double close on paren-initialized aggregate.
        ParenH h(open("a", 0));
        h = ParenH(open("b", 0));  // expected-warning {{overwriting open resource handle leaks previous resource}}
        if (h.fd >= 0) {
            close(h.fd);
            close(h.fd);  // expected-warning {{double release/close of resource handle}}
        }
    }
    {
        // Discarded std::exchange on paren-initialized aggregate leaks.
        ParenH h(open("a", 0));
        (void)std::exchange(h, ParenH(-1));  // expected-warning {{resource handle leaked without release}}
    }
}

void ok_r25_dmi_side_effects_and_self_ref() {
    {
        // Safe side effect inside DMI (acquires and immediately closes).
        DmiSideSafe s1{};
        DmiSideSafe s2;
        (void)DmiSideSafe{};
        (void)DmiSideSafe();
        (void)s1;
        (void)s2;
    }
    {
        // Self-referential DMI closes earlier field (brace, default ctor, discarded temps).
        DmiSelfClose s1{};
        DmiSelfClose s2;
        (void)DmiSelfClose{};
        (void)DmiSelfClose();
        (void)s1;
        (void)s2;
    }
    {
        // Conditional self-referential close inside DMI.
        DmiSelfCondClose s1{};
        DmiSelfCondClose s2;
        (void)s1;
        (void)s2;
    }
    {
        // Explicit first field closed by trailing DMI (local alias, brace, C++20 paren, discarded).
        int fd1 = open("a", 0);
        DmiSelfExplicitClose s1{fd1};
        (void)s1;

        int fd2 = open("a", 0);
        DmiSelfExplicitClose s2(fd2);
        (void)s2;

        DmiSelfExplicitClose s3(open("a", 0));
        (void)s3;

        (void)DmiSelfExplicitClose{open("a", 0)};
        (void)DmiSelfExplicitClose(open("a", 0));
    }
    {
        // Self-referential DMI closes and reopens `a`; caller closes the reopened handle.
        DmiSelfReopen s{};
        if (s.a >= 0) close(s.a);
    }
    {
        // Self-referential DMI escapes `a`.
        DmiSelfEscape s{};
        (void)s;
    }
    {
        // Derived DMI closes inherited base field.
        DmiSelfDerivedClose d1{};
        DmiSelfDerivedClose d2;
        (void)d1;
        (void)d2;
    }
    {
        // Nested object-relative `this` isolation: inner DMI closes `inner.a`, not outer `a`.
        DmiOuterIsolation o{};
        if (o.a >= 0) close(o.a);
    }
    {
        // Parameterized constructor initializes `a` from arg, then DMI closes `a`.
        DmiParamThenClose p1(open("a", 0));
        (void)p1;
        int fd = open("a", 0);
        DmiParamThenClose p2(fd);
        (void)p2;
    }
    {
        // Self-referential alias chain closed through sibling alias inside DMI.
        DmiAliasChainClose c1{};
        DmiAliasChainClose c2;
        (void)c1;
        (void)c2;
    }
}

void bad_r25_dmi_side_effects_and_self_ref() {
    {
        // Exact Codex repro: discarded open() on LHS of comma inside DMI.
        DmiSideLeak h{};  // expected-warning {{resource handle leaked without release}}
        (void)h;
    }
    {
        // Same via default constructor, discarded temporaries, nested struct, paren init, user ctor.
        DmiSideLeak h;  // expected-warning {{resource handle leaked without release}}
        (void)h;
        (void)DmiSideLeak{};  // expected-warning {{resource handle leaked without release}}
        (void)DmiSideLeak();  // expected-warning {{resource handle leaked without release}}

        DmiSideNested n1{};  // expected-warning {{resource handle leaked without release}}
        DmiSideNested n2;  // expected-warning {{resource handle leaked without release}}
        (void)n1;
        (void)n2;

        DmiSideTrail t(1);  // expected-warning {{resource handle leaked without release}}
        (void)t;

        DmiSideUserCtor u(1);  // expected-warning {{resource handle leaked without release}}
        (void)u;
    }
    {
        // Discarded acquisition passed to non-releasing helper inside DMI.
        DmiSideCallLeak c{};  // expected-warning {{resource handle leaked without release}}
        (void)c;
    }
    {
        // Nested discarded aggregate temporary inside DMI.
        DmiSideDiscardedTemp d{};  // expected-warning {{resource handle leaked without release}}
        (void)d;
    }
    {
        // Comma DMI leaks LHS while RHS is tracked and closed cleanly.
        DmiSideDual d{};  // expected-warning {{resource handle leaked without release}}
        if (d.value >= 0) close(d.value);
    }
    {
        // RAII class still diagnoses discarded side-effect acquisition in DMI.
        DmiSideRaii r1{};  // expected-warning {{resource handle leaked without release}}
        DmiSideRaii r2;  // expected-warning {{resource handle leaked without release}}
        (void)r1;
        (void)r2;
    }
    {
        // Array element DMI side effects.
        DmiSideLeak arr1[2] = {};  // expected-warning {{resource handle leaked without release}}
        DmiSideLeak arr2[2];  // expected-warning {{resource handle leaked without release}}
        (void)arr1;
        (void)arr2;
    }
    {
        // Caller double-closing or using field already closed by sibling DMI.
        DmiSelfClose s1{};
        close(s1.a);  // expected-warning {{double release/close of resource handle}}

        DmiSelfClose s2{};
        use_fd_r25(s2.a);  // expected-warning {{use of resource handle after close/release}}

        int fd = open("a", 0);
        DmiSelfExplicitClose s3{fd};
        close(fd);  // expected-warning {{double release/close of resource handle}}
        (void)s3;
    }
    {
        // Self-referential overwrite, double-close, and use-after-close inside DMI.
        DmiSelfOverwrite ov1{};  // expected-warning {{overwriting open resource handle leaks previous resource}}
        DmiSelfOverwrite ov2;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        (void)ov1;
        (void)ov2;

        DmiSelfDoubleClose dc{};  // expected-warning {{double release/close of resource handle}}
        (void)dc;

        DmiSelfUac uac{};  // expected-warning {{use of resource handle after close/release}}
        (void)uac;
    }
    {
        // Reopened field inside DMI still leaks if caller does not close it.
        DmiSelfReopen s{};
        (void)s;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Designated init order: middle DMI closes `a` (aliasing `fd`) before `.c` reads `fd`.
        int fd = open("a", 0);
        DmiSelfDesignatedOrder s{.a = fd, .c = (use_fd_r25(fd), 0)};  // expected-warning {{use of resource handle after close/release}}
        (void)s;
    }
    {
        // Nested object-relative isolation: inner DMI does NOT close outer `a`, so `o.a` leaks.
        DmiOuterIsolation o{};
        (void)o;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Parameterized ctor with DMI closing param alias: subsequent close(fd) is double close.
        int fd = open("a", 0);
        DmiParamThenClose p(fd);
        close(fd);  // expected-warning {{double release/close of resource handle}}
        (void)p;
    }
    {
        // Alias chain closed inside DMI: closing original field is double close.
        DmiAliasChainClose c{};
        close(c.a);  // expected-warning {{double release/close of resource handle}}
    }
    {
        // Conditional branch side-effect leak inside DMI.
        DmiCondSideLeak c{};  // expected-warning {{resource handle leaked without release}}
        (void)c;
    }
}

// ============================================================================
// Round 26: Ordinary CFG std::swap / ranges::swap / iter_swap / ADL swap
//           & void-cast compound expression side effects
// ============================================================================

namespace std {
template <typename It1, typename It2>
void iter_swap(It1 a, It2 b) {
    std::swap(*a, *b);
}

namespace ranges {
inline constexpr struct _Swap {
    template <typename T>
    void operator()(T& a, T& b) const noexcept {
        std::swap(a, b);
    }
} swap{};

inline constexpr struct _IterSwap {
    template <typename It1, typename It2>
    void operator()(It1&& a, It2&& b) const noexcept {
        std::swap(*a, *b);
    }
} iter_swap{};
}  // namespace ranges
}  // namespace std

static int g_fd_r26 = -1;
extern bool g_flag_r26;
void use_fd_r26(int fd);
int noop_r26();

namespace adl_r26 {
struct Handle {
    int fd;
};
inline void swap(Handle& a, Handle& b) noexcept {
    std::swap(a.fd, b.fd);
}
}  // namespace adl_r26

struct FriendSwapR26 {
    int fd;
    friend void swap(FriendSwapR26& a, FriendSwapR26& b) noexcept {
        std::swap(a.fd, b.fd);
    }
};

struct PairR26 {
    int a;
    int b;
};

struct MemberSwapOwnerR26 {
    int fd_ = -1;

    void swap_in_from_local() {
        int fd = open("a", 0);
        if (fd < 0) return;
        std::swap(this->fd_, fd);
        if (fd >= 0) close(fd);
    }

    void swap_in_reversed_order() {
        int fd = open("a", 0);
        if (fd < 0) return;
        std::swap(fd, this->fd_);
    }

    void swap_in_closed_local_uac() {
        int fd = open("a", 0);
        if (fd < 0) return;
        close(fd);
        std::swap(this->fd_, fd);  // expected-warning {{use of resource handle after close/release}}
    }
};

template <typename F>
struct ScopeGuardR26 {
    F fn;
    explicit ScopeGuardR26(F f) : fn(f) {}
    ~ScopeGuardR26() { fn(); }
};

struct DmiSwapR26 {
    int a = open("a", 0);
    int b = -1;
    int c = (std::swap(a, b), 0);
};

struct DmiVoidCommaCloseR26 {
    int a = open("a", 0);
    int b = ((void)(close(a), 0), 0);
};

struct DmiVoidAssignR26 {
    int a = -1;
    int b = ((void)(a = open("a", 0)), 0);
};

struct DmiVoidClosedFieldR26 {
    int a = open("a", 0);
    int b = (close(a), (void)a, (void)(noop_r26(), a), 0);
};

struct DmiVoidCommaLeakR26 {
    int x = ((void)(open("a", 0), 0), 0);
};

struct DmiVoidStaticCastLeakR26 {
    int x = (static_cast<void>((open("a", 0), 0)), 0);
};

struct DmiVoidCondLeakR26 {
    int x = ((void)(g_flag_r26 ? open("a", 0) : -1), 0);
};

void ok_def_void_close_r26(int = ((void)(close(open("a", 0)), 0), 0));
void ok_def_void_dead_cond_r26(int = ((void)(false ? open("a", 0) : -1), 0));
void ok_def_void_escape_assign_r26(int = ((void)(g_fd_r26 = open("a", 0)), 0));

void bad_def_void_comma_r26(int = ((void)(open("a", 0), 0), 0));
void bad_def_void_static_cast_r26(int = (static_cast<void>((open("a", 0), 0)), 0));
void bad_def_void_cond_r26(int = ((void)(g_flag_r26 ? open("a", 0) : -1), 0));
void bad_def_void_direct_r26(int = ((void)open("a", 0), 0));
void bad_def_void_temp_r26(int = ((void)ParenH(open("a", 0)), 0));
void bad_def_void_nested_r26(int = ((void)((void)(open("a", 0), 0), 0), 0));

void ok_r26_swap_ordinary_and_variants(bool cond, int n, int* out_ptr, int& ref_param) {
    {
        // Exact Codex repro: std::swap transfers ownership to other.
        int fd = open("a", 0);
        if (fd < 0) return;
        int other = -1;
        std::swap(fd, other);
        close(other);
    }
    {
        // Swapping two open fds and closing both.
        int fd1 = open("a", 0);
        if (fd1 < 0) return;
        int fd2 = open("b", 0);
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        std::swap(fd1, fd2);
        close(fd1);
        close(fd2);
    }
    {
        // Self-swap (direct and via local reference) is a no-op.
        int fd = open("a", 0);
        if (fd < 0) return;
        int& r = fd;
        std::swap(fd, fd);
        std::swap(r, fd);
        close(fd);
    }
    {
        // Local reference swap.
        int fd = open("a", 0);
        if (fd < 0) return;
        int& r = fd;
        int other = -1;
        std::swap(r, other);
        close(other);
    }
    {
        // std::ranges::swap, std::iter_swap, std::ranges::iter_swap.
        int fd1 = open("a", 0);
        if (fd1 < 0) return;
        int o1 = -1;
        std::ranges::swap(fd1, o1);
        close(o1);

        int fd2 = open("b", 0);
        if (fd2 < 0) return;
        int o2 = -1;
        std::iter_swap(&fd2, &o2);
        close(o2);

        int fd3 = open("c", 0);
        if (fd3 < 0) return;
        int o3 = -1;
        std::ranges::iter_swap(&fd3, &o3);
        close(o3);
    }
    {
        // ADL swap (namespace-scope and friend).
        using std::swap;
        adl_r26::Handle h1{open("a", 0)};
        if (h1.fd < 0) return;
        adl_r26::Handle h2{-1};
        swap(h1, h2);
        close(h2.fd);

        FriendSwapR26 f1{open("b", 0)};
        if (f1.fd < 0) return;
        FriendSwapR26 f2{-1};
        swap(f1, f2);
        close(f2.fd);
    }
    {
        // Aggregate and field swaps.
        PairR26 p1{open("a", 0), open("b", 0)};
        if (p1.a < 0) {
            if (p1.b >= 0) close(p1.b);
            return;
        }
        if (p1.b < 0) {
            close(p1.a);
            return;
        }
        PairR26 p2{-1, -1};
        std::swap(p1, p2);
        close(p2.a);
        close(p2.b);

        PairR26 s{open("c", 0), -1};
        if (s.a < 0) return;
        std::swap(s.a, s.b);
        int dst = -1;
        std::swap(s.b, dst);
        close(dst);
    }
    {
        // Escaping LHS swaps (global, *ptr, ref param, iter_swap with external pointer).
        int fd1 = open("a", 0);
        if (fd1 < 0) return;
        std::swap(g_fd_r26, fd1);
        if (fd1 >= 0) close(fd1);

        int fd2 = open("b", 0);
        if (fd2 < 0) return;
        std::swap(*out_ptr, fd2);

        int fd3 = open("c", 0);
        if (fd3 < 0) return;
        std::swap(ref_param, fd3);

        int fd4 = open("d", 0);
        if (fd4 < 0) return;
        std::iter_swap(out_ptr, &fd4);

        int fd5 = open("e", 0);
        if (fd5 < 0) return;
        std::ranges::iter_swap(&fd5, out_ptr);
    }
    {
        // Swapping a closed handle with an open handle does NOT trigger false UAC at swap.
        int fd1 = open("a", 0);
        if (fd1 < 0) return;
        close(fd1);
        int fd2 = open("b", 0);
        if (fd2 < 0) return;
        std::swap(fd1, fd2);
        close(fd1);

        int fd3 = open("c", 0);
        if (fd3 < 0) return;
        close(fd3);
        int fd4 = open("d", 0);
        if (fd4 < 0) return;
        std::iter_swap(&fd3, &fd4);
        close(fd3);
    }
    {
        // Alias groups, open_alias_deps, bool_guards, adopted_from, and kinds survive swap.
        int fd = open("a", 0);
        if (fd < 0) return;
        int copy = fd;
        int other = -1;
        std::swap(fd, other);
        close(copy);
        // fd now holds -1 (Unowned), not the closed descriptor.
        use_fd_r26(fd);

        int a = open("b1", 0);
        if (a < 0) return;
        int b = open("b2", 0);
        if (b < 0) {
            close(a);
            return;
        }
        int chosen = cond ? a : b;
        int moved_a = -1;
        std::swap(a, moved_a);
        close(moved_a);
        close(b);
        (void)chosen;

        int gfd = open("c", 0);
        bool ok = (gfd >= 0);
        int dst = -1;
        std::swap(gfd, dst);
        if (ok) close(dst);

        int afd = open("d", 0);
        if (afd < 0) return;
        FILE* fp = fdopen(afd, "r");
        FILE* fp2 = nullptr;
        std::swap(fp, fp2);
        if (!fp2) {
            close(afd);
            return;
        }
        fclose(fp2);

        int afd2 = open("d2", 0);
        if (afd2 < 0) return;
        FILE* fp3 = fdopen(afd2, "r");
        int afd3 = -1;
        std::swap(afd2, afd3);
        if (!fp3) {
            close(afd3);
            return;
        }
        fclose(fp3);

        int dsrc = open("dsrc", 0);
        if (dsrc < 0) return;
        int ddst = open("ddst", 0);
        if (ddst < 0) {
            close(dsrc);
            return;
        }
        int dr = dup2(dsrc, ddst);
        int dr2 = -1;
        std::swap(dr, dr2);
        if (dr2 < 0) {
            close(dsrc);
            close(ddst);
            return;
        }
        close(dsrc);
        close(dr2);

        int k1 = open("e", 0);
        if (k1 < 0) return;
        int k2 = acquire_custom_id();
        if (k2 < 0) {
            close(k1);
            return;
        }
        std::swap(k1, k2);
        release_custom_id(k1);
        close(k2);
    }
    {
        // Loop swap, conditional operand swap, DMI swap, and lambda ranges::swap/iter_swap.
        int fd = open("a", 0);
        if (fd < 0) return;
        int other = -1;
        for (int i = 0; i < n; ++i) {
            std::swap(fd, other);
        }
        if (fd >= 0) close(fd);
        if (other >= 0) close(other);

        int c1 = open("b1", 0);
        if (c1 < 0) return;
        int c2 = open("b2", 0);
        if (c2 < 0) {
            close(c1);
            return;
        }
        int slot = -1;
        std::swap(cond ? c1 : c2, slot);
        if (c1 >= 0) close(c1);
        if (c2 >= 0) close(c2);
        close(slot);

        DmiSwapR26 ds{};
        if (ds.b >= 0) close(ds.b);

        int lfd = open("c", 0);
        if (lfd < 0) return;
        auto rel = [&lfd] {
            int tmp = -1;
            std::ranges::swap(lfd, tmp);
            close(tmp);
        };
        rel();

        int lfd2 = open("d", 0);
        if (lfd2 < 0) return;
        auto rel2 = [&lfd2] {
            int tmp = -1;
            std::iter_swap(&lfd2, &tmp);
            close(tmp);
        };
        rel2();
    }
}

void bad_r26_swap_leaks_and_errors(int n) {
    {
        // Unclosed swapped destination leaks.
        int fd = open("a", 0);
        if (fd < 0) return;
        int other = -1;
        std::swap(fd, other);
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Swapping two open fds and closing only one leaks the other.
        int fd1 = open("a", 0);
        if (fd1 < 0) return;
        int fd2 = open("b", 0);
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        std::swap(fd1, fd2);
        close(fd1);
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Self-swap still leaks if never closed.
        int fd = open("a", 0);
        if (fd < 0) return;
        std::swap(fd, fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        // std::ranges::swap, std::iter_swap, std::ranges::iter_swap leaks.
        int fd1 = open("a", 0);
        if (fd1 < 0) return;
        int o1 = -1;
        std::ranges::swap(fd1, o1);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd2 = open("b", 0);
        if (fd2 < 0) return;
        int o2 = -1;
        std::iter_swap(&fd2, &o2);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd3 = open("c", 0);
        if (fd3 < 0) return;
        int o3 = -1;
        std::ranges::iter_swap(&fd3, &o3);
    }  // expected-warning {{resource handle leaked without release}}
    {
        // ADL swap leaks when swapped target is unclosed.
        using std::swap;
        adl_r26::Handle h1{open("a", 0)};
        if (h1.fd < 0) return;
        adl_r26::Handle h2{-1};
        swap(h1, h2);
    }  // expected-warning {{resource handle leaked without release}}
    {
        using std::swap;
        FriendSwapR26 f1{open("b", 0)};
        if (f1.fd < 0) return;
        FriendSwapR26 f2{-1};
        swap(f1, f2);
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Aggregate / field swap leaks when new owner is not closed.
        PairR26 p1{open("a", 0), -1};
        if (p1.a < 0) return;
        PairR26 p2{-1, -1};
        std::swap(p1, p2);
        if (p1.a >= 0) close(p1.a);
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Swapping closed handle with open handle preserves closed state on receiving slot.
        int fd1 = open("a", 0);
        if (fd1 < 0) return;
        close(fd1);
        int fd2 = open("b", 0);
        if (fd2 < 0) return;
        std::swap(fd1, fd2);
        close(fd1);
        use_fd_r26(fd2);  // expected-warning {{use of resource handle after close/release}}
        close(fd2);       // expected-warning {{double release/close of resource handle}}
    }
    {
        // Alias group double release after swap.
        int fd = open("a", 0);
        if (fd < 0) return;
        int copy = fd;
        int other = -1;
        std::swap(fd, other);
        close(other);
        close(copy);  // expected-warning {{double release/close of resource handle}}
    }
    {
        // Adopted fd double release after swapping FILE* wrapper.
        int fd = open("a", 0);
        if (fd < 0) return;
        FILE* fp = fdopen(fd, "r");
        FILE* fp2 = nullptr;
        std::swap(fp, fp2);
        if (!fp2) {
            close(fd);
            return;
        }
        fclose(fp2);
        close(fd);  // expected-warning {{double release/close of resource handle}}
    }
    {
        // Pending rebind failure after swap restores dst, which leaks if not closed.
        int dsrc = open("dsrc", 0);
        if (dsrc < 0) return;
        int ddst = open("ddst", 0);
        if (ddst < 0) {
            close(dsrc);
            return;
        }
        int dr = dup2(dsrc, ddst);
        int dr2 = -1;
        std::swap(dr, dr2);
        if (dr2 < 0) {
            close(dsrc);
            return;  // expected-warning {{resource handle leaked without release}}
        }
        close(dsrc);
        close(dr2);
    }
    {
        // Mismatched releasers after swap.
        int k1 = open("a", 0);
        if (k1 < 0) return;
        int k2 = acquire_custom_id();
        if (k2 < 0) {
            close(k1);
            return;
        }
        std::swap(k1, k2);
        close(k1);              // expected-warning {{resource handle released with mismatched releaser}}
        release_custom_id(k2);  // expected-warning {{resource handle released with mismatched releaser}}
    }
    {
        // ScopeGuard capturing &fd closes fd (now -1), so swapped-out other still leaks.
        int fd = -1;
        ScopeGuardR26 guard([&fd] {
            if (fd >= 0) close(fd);
        });
        fd = open("a", 0);
        if (fd < 0) return;
        int other = -1;
        std::swap(fd, other);
        (void)guard;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Loop swap forgetting to close other leaks.
        int fd = open("a", 0);
        if (fd < 0) return;
        int other = -1;
        for (int i = 0; i < n; ++i) {
            std::swap(fd, other);
        }
        if (fd >= 0) close(fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        // DMI swap leaving s.b open leaks if caller only closes s.a.
        DmiSwapR26 ds{};
        if (ds.a >= 0) close(ds.a);
    }  // expected-warning {{resource handle leaked without release}}
}

void ok_r26_void_cast_compound_exprs(bool cond) {
    {
        // Bare void casts and void-cast commas/ternaries on closed handles do not emit UAC.
        int fd = open("a", 0);
        if (fd < 0) return;
        close(fd);
        (void)fd;
        static_cast<void>(fd);
        (void)(noop_r26(), fd);
        (void)(cond ? fd : -1);

        PairR26 p{open("b", 0), -1};
        if (p.a < 0) return;
        close(p.a);
        (void)p.a;
        static_cast<void>(p.a);
        (void)(noop_r26(), p.a);
    }
    {
        // Side effects beneath void casts execute properly (close and assignment).
        int fd1 = open("a", 0);
        if (fd1 < 0) return;
        (void)(close(fd1), 0);

        int fd2 = open("b", 0);
        if (fd2 < 0) return;
        (void)(close(fd2), fd2);

        int fd3 = -1;
        (void)(fd3 = open("c", 0));
        if (fd3 >= 0) close(fd3);
    }
    {
        // Safe default arguments and DMIs with void-cast compound expressions.
        ok_def_void_close_r26();
        ok_def_void_dead_cond_r26();
        ok_def_void_escape_assign_r26();

        DmiVoidCommaCloseR26 s1{};
        DmiVoidCommaCloseR26 s2;
        (void)s1;
        (void)s2;

        DmiVoidAssignR26 s3{};
        if (s3.a >= 0) close(s3.a);

        DmiVoidClosedFieldR26 s4{};
        (void)s4;
    }
}

void bad_r26_void_cast_compound_exprs(bool cond) {
    {
        // Exact Codex repro and default-argument variants under void casts.
        bad_def_void_comma_r26();        // expected-warning {{resource handle leaked without release}}
        bad_def_void_static_cast_r26();  // expected-warning {{resource handle leaked without release}}
        bad_def_void_cond_r26();         // expected-warning {{resource handle leaked without release}}
        bad_def_void_direct_r26();       // expected-warning {{resource handle leaked without release}}
        bad_def_void_temp_r26();         // expected-warning {{resource handle leaked without release}}
        bad_def_void_nested_r26();       // expected-warning {{resource handle leaked without release}}
    }
    {
        // DMI variants under void casts.
        DmiVoidCommaLeakR26 s1{};       // expected-warning {{resource handle leaked without release}}
        DmiVoidStaticCastLeakR26 s2{};  // expected-warning {{resource handle leaked without release}}
        DmiVoidCondLeakR26 s3{};        // expected-warning {{resource handle leaked without release}}
        (void)s1;
        (void)s2;
        (void)s3;

        DmiVoidCommaCloseR26 s4{};
        close(s4.a);  // expected-warning {{double release/close of resource handle}}
    }
    {
        DmiVoidAssignR26 s{};
        (void)s;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Ordinary function-body void-cast compound leaks and UAC.
        (void)(open("a", 0), 0);                    // expected-warning {{resource handle leaked without release}}
        static_cast<void>((open("b", 0), 0));       // expected-warning {{resource handle leaked without release}}
        (void)(cond ? open("c", 0) : -1);           // expected-warning {{resource handle leaked without release}}
        (void)ParenH(open("d", 0));                 // expected-warning {{resource handle leaked without release}}

        int fd = open("e", 0);
        if (fd < 0) return;
        close(fd);
        (void)(use_fd_r26(fd), 0);  // expected-warning {{use of resource handle after close/release}}
        (void)(fd + 1);             // expected-warning {{use of resource handle after close/release}}
    }
    {
        int a = -1;
        (void)(a = open("f", 0));
    }  // expected-warning {{resource handle leaked without release}}
}

// ---------------------------------------------------------------------------
// Round 27 regressions:
// 1. Evaluate std::move / std::forward / std::move_if_noexcept / std::as_const /
//    std::forward_like arguments during inline evaluation (default args & DMIs)
//    without false UAC or CFG double-evaluation.
// 2. Check releaser compatibility for unslotted direct acquisition results
//    (including casts, move/forward, commas, conditionals, freopen, default
//    args, DMIs, and lambdas).
// ---------------------------------------------------------------------------

int g_fd_r27 = -1;
FILE* g_file_r27 = nullptr;
bool g_flag_r27 = false;
void noop_r27();

struct StreamHolderR27 {
    FILE* f;
};

struct AudioReleaserR27 {
    explicit AudioReleaserR27(SAFECPP_RELEASE_RESOURCE("audio") void* p);
};

struct DmiMoveInitR27 {
    int fd = std::move(open("a", 0));
};

struct DmiMoveCloseR27 {
    int a = open("a", 0);
    int b = std::move((close(a), 0));
};

struct DmiMoveClosedFieldR27 {
    int a = open("a", 0);
    int b = (close(a), 0);
    bool c = (std::move(a) >= 0);
    bool d = (std::as_const(a) >= 0);
};

struct DmiMoveCommaLeakR27 {
    int x = std::move((open("a", 0), 0));
};

struct DmiForwardCommaLeakR27 {
    int x = std::forward<int>((open("a", 0), 0));
};

struct DmiMoveUacR27 {
    int a = open("a", 0);
    int b = (close(a), std::move((read(a, nullptr, 0), 0)));
};

struct DmiOkPclosePopenR27 {
    int r = pclose(popen("true", "r"));
};

struct DmiBadFclosePopenR27 {
    int r = fclose(popen("true", "r"));
};

void ignore_move_comma_r27(int = std::move((open("a", 0), 0))) {}
void ignore_forward_comma_r27(int = std::forward<int>((open("a", 0), 0))) {}
void ignore_move_direct_r27(int = std::move(open("a", 0))) {}
void ignore_move_if_noexcept_r27(int = std::move_if_noexcept((open("a", 0), g_fd_r27))) {}
void ignore_forward_like_r27(int = std::forward_like<int>((open("a", 0), 0))) {}
void ignore_as_const_r27(const int& = std::as_const((open("a", 0), g_fd_r27))) {}
void ignore_move_cond_r27(int = std::move(g_flag_r27 ? (open("a", 0), 0) : 0)) {}

void ok_def_move_close_r27(int = std::move((close(open("a", 0)), 0))) {}
void ok_def_move_dead_cond_r27(int = std::move(false ? (open("a", 0), 0) : 0)) {}
void ok_def_move_escape_r27(int = std::move((g_fd_r27 = open("a", 0), 0))) {}
void ok_def_move_escaped_param_r27(int fd SAFECPP_ESCAPE_RESOURCE("fd") = std::move(open("a", 0))) {
    (void)fd;
}

void ok_def_pclose_popen_r27(int = pclose(popen("true", "r"))) {}
void ok_release_file_def_r27(FILE* f SAFECPP_RELEASE_RESOURCE("FILE") = fopen("a", "r")) {
    (void)f;
}

void bad_def_fclose_popen_r27(int = fclose(popen("true", "r"))) {}
void bad_def_move_fclose_popen_r27(int = std::move((fclose(popen("true", "r")), 0))) {}
void bad_def_fclose_cond_r27(int = fclose(g_flag_r27 ? popen("true", "r") : fopen("a", "r"))) {}
void bad_release_file_def_r27(FILE* f SAFECPP_RELEASE_RESOURCE("FILE") = popen("true", "r")) {
    (void)f;
}

int ok_r27_cond_return_move(bool cond) {
    int fd1 = open("a", 0);
    if (fd1 < 0) return -1;
    return cond ? std::move(fd1) : (close(fd1), -1);
}

void ok_r27_move_forward_inline_and_cfg() {
    {
        // Bare reference-cast wrappers on closed handles do not emit spurious UAC.
        int fd = open("a", 0);
        if (fd < 0) return;
        close(fd);
        int&& r1 = std::move(fd);
        int& r2 = std::forward<int&>(fd);
        int&& r3 = std::move_if_noexcept(fd);
        const int& r4 = std::as_const(fd);
        int&& r5 = std::forward_like<int>(fd);
        bool b1 = (std::move(fd) >= 0);
        bool b2 = (std::as_const(fd) >= 0);
        (void)r1;
        (void)r2;
        (void)r3;
        (void)r4;
        (void)r5;
        (void)b1;
        (void)b2;
    }
    {
        // Side effects inside std::move / std::forward in CFG mode are not double-evaluated.
        int fd1 = open("a", 0);
        if (fd1 < 0) return;
        int x = std::move((close(fd1), 0));
        (void)x;

        int fd2 = open("b", 0);
        if (fd2 < 0) return;
        int y = std::forward<int>((close(fd2), 0));
        (void)y;

        int fd3 = open("c", 0);
        if (fd3 < 0) return;
        close(std::as_const(fd3));
    }
    {
        // Safe default arguments and DMIs using move/forward wrappers.
        ok_def_move_close_r27();
        ok_def_move_dead_cond_r27();
        ok_def_move_escape_r27();
        ok_def_move_escaped_param_r27();

        DmiMoveInitR27 s1{};
        if (s1.fd >= 0) close(s1.fd);

        DmiMoveCloseR27 s2{};
        (void)s2;

        DmiMoveClosedFieldR27 s3{};
        (void)s3;
    }
}

void bad_r27_move_forward_inline_and_cfg() {
    {
        // Exact Codex repro and wrapper variants in default arguments.
        ignore_move_comma_r27();        // expected-warning {{resource handle leaked without release}}
        ignore_forward_comma_r27();     // expected-warning {{resource handle leaked without release}}
        ignore_move_direct_r27();       // expected-warning {{resource handle leaked without release}}
        ignore_move_if_noexcept_r27();  // expected-warning {{resource handle leaked without release}}
        ignore_forward_like_r27();      // expected-warning {{resource handle leaked without release}}
        ignore_as_const_r27();          // expected-warning {{resource handle leaked without release}}
        ignore_move_cond_r27();         // expected-warning {{resource handle leaked without release}}
    }
    {
        // DMI variants with move/forward wrappers.
        DmiMoveCommaLeakR27 s1{};     // expected-warning {{resource handle leaked without release}}
        DmiForwardCommaLeakR27 s2{};  // expected-warning {{resource handle leaked without release}}
        (void)s1;
        (void)s2;

        DmiMoveCloseR27 s3{};
        close(s3.a);  // expected-warning {{double release/close of resource handle}}

        DmiMoveUacR27 s4{};  // expected-warning {{use of resource handle after close/release}}
        (void)s4;
    }
    {
        DmiMoveInitR27 s{};
        (void)s;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // CFG mode: double close through std::move emits only double-close (no spurious UAC),
        // and discarded acquisition inside std::move emits leak once.
        int fd = open("a", 0);
        if (fd < 0) return;
        close(fd);
        close(std::move(fd));  // expected-warning {{double release/close of resource handle}}

        (void)std::move((open("b", 0), 0));  // expected-warning {{resource handle leaked without release}}
    }
}

void ok_r27_unslotted_release_compat(bool cond) {
    pclose(popen("true", "r"));
    fclose(fopen("a", "r"));
    fclose(tmpfile());
    close(open("a", 0));
    close(socket(0, 0, 0));
    close(signalfd(-1, nullptr, 0));
    closedir(opendir("."));
    dlclose(dlopen("lib.so", 0));

    release_gpu(acquire_gpu());
    release_audio(acquire_audio());
    release_custom_id(acquire_custom_id());
    AudioReleaserR27 ok_ctor(acquire_audio());
    (void)ok_ctor;

    pclose(std::move(popen("true", "r")));
    pclose(std::forward<FILE*>(popen("true", "r")));
    fclose(static_cast<FILE*>(fopen("a", "r")));
    fclose((noop_r27(), fopen("a", "r")));
    fclose(cond ? fopen("a", "r") : fopen("b", "r"));
    fclose(false ? popen("true", "r") : fopen("a", "r"));
    pclose(cond ? popen("true", "r") : nullptr);
    fclose(freopen("b", "r", fopen("a", "r")));
    pclose(StreamHolderR27{popen("true", "r")}.f);

    ok_def_pclose_popen_r27();
    ok_release_file_def_r27();
    DmiOkPclosePopenR27 ok_dmi{};
    (void)ok_dmi;
    auto ok_lam = []() { pclose(popen("true", "r")); };
    ok_lam();

    FILE* f = fopen("a", "r");
    if (!f) return;
    fclose(cond ? std::exchange(f, nullptr) : fopen("b", "r"));
    if (f) fclose(f);
}

void bad_r27_unslotted_release_compat(bool cond) {
    // Exact Codex repro and direct mismatched releasers.
    fclose(popen("true", "r"));       // expected-warning {{resource handle released with mismatched releaser}}
    pclose(fopen("a", "r"));          // expected-warning {{resource handle released with mismatched releaser}}
    pclose(tmpfile());                // expected-warning {{resource handle released with mismatched releaser}}
    release_audio(fopen("a", "r"));   // expected-warning {{resource handle released with mismatched releaser}}
    release_audio(acquire_gpu());     // expected-warning {{resource handle released with mismatched releaser}}
    release_custom_id(open("a", 0));  // expected-warning {{resource handle released with mismatched releaser}}
    close(acquire_custom_id());       // expected-warning {{resource handle released with mismatched releaser}}
    release_audio(opendir("."));      // expected-warning {{resource handle released with mismatched releaser}}
    release_audio(dlopen("lib.so", 0));           // expected-warning {{resource handle released with mismatched releaser}}
    release_custom_id(signalfd(-1, nullptr, 0));  // expected-warning {{resource handle released with mismatched releaser}}

    // Constructor release annotation mismatch.
    AudioReleaserR27 bad_ctor(acquire_gpu());  // expected-warning {{resource handle released with mismatched releaser}}
    (void)bad_ctor;

    // Wrapped unslotted mismatches (move/forward, casts, comma, conditional, aggregate member, assign).
    fclose(std::move(popen("true", "r")));             // expected-warning {{resource handle released with mismatched releaser}}
    fclose(std::forward<FILE*>(popen("true", "r")));   // expected-warning {{resource handle released with mismatched releaser}}
    fclose(static_cast<FILE*>(popen("true", "r")));    // expected-warning {{resource handle released with mismatched releaser}}
    fclose((noop_r27(), popen("true", "r")));          // expected-warning {{resource handle released with mismatched releaser}}
    fclose(cond ? popen("true", "r") : fopen("a", "r"));  // expected-warning {{resource handle released with mismatched releaser}}
    fclose(true ? popen("true", "r") : fopen("a", "r"));  // expected-warning {{resource handle released with mismatched releaser}}
    fclose(cond ? popen("true", "r") : nullptr);          // expected-warning {{resource handle released with mismatched releaser}}
    fclose(StreamHolderR27{popen("true", "r")}.f);        // expected-warning {{resource handle released with mismatched releaser}}
    fclose(g_file_r27 = popen("true", "r"));              // expected-warning {{resource handle released with mismatched releaser}}

    // freopen unslotted mismatches.
    FILE* fr = freopen("b", "r", popen("true", "r"));  // expected-warning {{resource handle released with mismatched releaser}}
    if (fr) fclose(fr);
    pclose(freopen("b", "r", fopen("a", "r")));  // expected-warning {{resource handle released with mismatched releaser}}

    // fdopen passed directly to pclose.
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            pclose(fdopen(fd, "r"));  // expected-warning {{resource handle released with mismatched releaser}}
            close(fd);
        }
    }

    // Conditional std::exchange mixed with unslotted mismatch.
    {
        FILE* f = fopen("a", "r");
        if (f) {
            fclose(cond ? std::exchange(f, nullptr) : popen("true", "r"));  // expected-warning {{resource handle released with mismatched releaser}}
            if (f) fclose(f);
        }
    }
    {
        FILE* p = popen("true", "r");
        if (p) {
            fclose(cond ? std::exchange(p, nullptr) : popen("false", "r"));  // expected-warning {{resource handle released with mismatched releaser}}
            if (p) pclose(p);
        }
    }

    // Default arguments, DMIs, and lambdas.
    bad_def_fclose_popen_r27();       // expected-warning {{resource handle released with mismatched releaser}}
    bad_def_move_fclose_popen_r27();  // expected-warning {{resource handle released with mismatched releaser}}
    bad_def_fclose_cond_r27();        // expected-warning {{resource handle released with mismatched releaser}}
    bad_release_file_def_r27();       // expected-warning {{resource handle released with mismatched releaser}}

    DmiBadFclosePopenR27 bad_dmi{};   // expected-warning {{resource handle released with mismatched releaser}}
    (void)bad_dmi;

    auto bad_lam = []() {
        fclose(popen("true", "r"));  // expected-warning {{resource handle released with mismatched releaser}}
    };
    bad_lam();
}

// ============================================================================
// Round 28: Compile-time constant ConditionalOperator / BinaryConditionalOperator
// slot resolution, release, rebind, escape, swap, and mismatch checks.
// ============================================================================

struct HolderR28 {
    int fd;
};

void escape_holder_r28(SAFECPP_ESCAPE_RESOURCE("fd") HolderR28 h);

namespace {
int g_fd_r28 = -1;
void noop_r28() {}

struct RaiiHolderGuardR28 {
    HolderR28 h;
    explicit RaiiHolderGuardR28(HolderR28 v) : h(v) {}
    ~RaiiHolderGuardR28() {
        if (h.fd >= 0) close(h.fd);
    }
};

void ok_def_const_ternary_r28(SAFECPP_RELEASE_RESOURCE("fd") int fd,
                              int = (true ? close(open("a", 0)) : -1),
                              int = (false ? open("dead", 0) : -1)) {
    constexpr bool enabled = true;
    close(enabled ? fd : -1);
}

void ok_r28_const_ternary_release_exact() {
    // Exact Codex repro from PRRT_kwDOWaTJHM7Kb3S4.
    int fd = open("a", 0);
    if (fd < 0) return;
    constexpr bool enabled = true;
    close(enabled ? fd : -1);
}

void ok_r28_const_ternary_release_variants(bool runtime_flag) {
    // Flipped branch: enabled == false selects false branch `fd`.
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            constexpr bool enabled = false;
            close(enabled ? -1 : fd);
        }
    }
    // Two tracked slots: enabled == true closes ONLY fd1; fd2 closed afterward cleanly.
    {
        int fd1 = open("a", 0);
        if (fd1 >= 0) {
            int fd2 = open("b", 0);
            if (fd2 >= 0) {
                constexpr bool enabled = true;
                close(enabled ? fd1 : fd2);
                close(fd2);
            } else {
                close(fd1);
            }
        }
    }
    // Dead branch already closed: must NOT trigger false double-close or use-after-close.
    {
        int fd1 = open("a", 0);
        if (fd1 >= 0) {
            int fd2 = open("b", 0);
            if (fd2 >= 0) {
                close(fd1);
                constexpr bool enabled = true;
                close(enabled ? fd2 : fd1);
            } else {
                close(fd1);
            }
        }
    }
    // std::exchange inside selected branch of constant ternary.
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            constexpr bool enabled = true;
            close(enabled ? std::exchange(fd, -1) : -1);
        }
    }
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            constexpr bool enabled = false;
            close(enabled ? -1 : std::exchange(fd, -1));
        }
    }
    {
        int fd1 = open("a", 0);
        if (fd1 >= 0) {
            int fd2 = open("b", 0);
            if (fd2 >= 0) {
                constexpr bool enabled = true;
                close(enabled ? std::exchange(fd1, -1) : std::exchange(fd2, -1));
                close(fd2);
            } else {
                close(fd1);
            }
        }
    }
    // Dead branch mismatched acquirer/slot must NOT false-positive mismatch.
    {
        constexpr bool enabled = false;
        fclose(enabled ? popen("true", "r") : fopen("a", "r"));
    }
    {
        FILE* f = fopen("a", "r");
        if (f) {
            FILE* p = popen("true", "r");
            if (p) {
                constexpr bool enabled = false;
                fclose(enabled ? p : f);
                pclose(p);
            } else {
                fclose(f);
            }
        }
    }
    // Rebind calls inside constant ternary.
    {
        int src = open("a", 0);
        if (src >= 0) {
            int dst = open("b", 0);
            if (dst >= 0) {
                constexpr bool enabled = true;
                int r = dup2(src, enabled ? dst : -1);
                if (r >= 0) {
                    close(dst);
                } else {
                    close(dst);
                }
            }
            close(src);
        }
    }
    {
        int src = open("a", 0);
        if (src >= 0) {
            int dst = open("b", 0);
            if (dst >= 0) {
                constexpr bool enabled = true;
                int r = dup2(src, dst);
                if (r >= 0) {
                    close(enabled ? r : -1);
                } else {
                    close(dst);
                }
            }
            close(src);
        }
    }
    {
        FILE* f = fopen("a", "r");
        if (f) {
            constexpr bool enabled = true;
            fclose(enabled ? freopen("b", "r", f) : nullptr);
        }
    }
    // Nested constant ternary, dead-branch acquirer, and alias init from constant ternary.
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            constexpr bool a = true;
            constexpr bool b = false;
            close(a ? (b ? -1 : fd) : -1);
        }
    }
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            constexpr bool enabled = false;
            close(enabled ? open("dead", 0) : fd);
        }
    }
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            constexpr bool enabled = true;
            int alias_fd = enabled ? fd : -1;
            close(alias_fd);
        }
    }
    // Local reference bound via constant ternary.
    {
        int fd1 = open("a", 0);
        if (fd1 >= 0) {
            int fd2 = open("b", 0);
            if (fd2 >= 0) {
                constexpr bool enabled = true;
                int& ref = enabled ? fd1 : fd2;
                close(ref);
                close(fd2);
            } else {
                close(fd1);
            }
        }
    }
    // Constant ternary in swap and escaping contexts.
    {
        int fd1 = open("a", 0);
        if (fd1 >= 0) {
            int fd2 = open("b", 0);
            if (fd2 >= 0) {
                constexpr bool enabled = true;
                std::swap(enabled ? fd1 : g_fd_r28, fd2);
                close(fd1);
                close(fd2);
            } else {
                close(fd1);
            }
        }
    }
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            constexpr bool enabled = true;
            g_fd_r28 = enabled ? fd : -1;
        }
    }
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            int other = -1;
            constexpr bool enabled = true;
            (enabled ? g_fd_r28 : other) = fd;
        }
    }
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            constexpr bool enabled = true;
            escape_holder_r28(enabled ? HolderR28{fd} : HolderR28{-1});
        }
    }
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            constexpr bool enabled = true;
            RaiiHolderGuardR28 g(enabled ? HolderR28{fd} : HolderR28{-1});
            (void)g;
        }
    }
    // Side-effecting / short-circuit constant conditions.
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            close((noop_r28(), true) ? fd : -1);
        }
    }
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            close((runtime_flag && false) ? -1 : fd);
        }
    }
    // GNU BinaryConditionalOperator (`?:`) with constant falsy common.
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            constexpr int kZero = 0;
            close(kZero ?: fd);
        }
    }
    // Runtime non-constant ternary: same slot on both branches & conditional std::exchange.
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            close(runtime_flag ? fd : fd);
        }
    }
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            close(runtime_flag ? std::exchange(fd, -1) : -1);
            if (fd >= 0) close(fd);
        }
    }
    // Lambda capturing by-ref and releasing via constant ternary.
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            constexpr bool enabled = true;
            auto lam = [&fd]() { close(enabled ? fd : -1); };
            lam();
        }
    }
    // Default arg helper.
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            ok_def_const_ternary_r28(fd);
        }
    }
}

int ok_r28_const_ternary_return_true() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    constexpr bool enabled = true;
    return enabled ? fd : -1;
}

int ok_r28_const_ternary_return_false_flipped() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    constexpr bool enabled = false;
    return enabled ? -1 : fd;
}

int ok_r28_const_ternary_return_exchange_true() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    constexpr bool enabled = true;
    return enabled ? std::exchange(fd, -1) : -1;
}

int ok_r28_const_bcond_return_zero() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    constexpr int kZero = 0;
    return kZero ?: fd;
}

void bad_r28_const_ternary_false_does_not_close() {
    int fd = open("a", 0);
    if (fd < 0) return;
    constexpr bool enabled = false;
    close(enabled ? fd : -1);
}  // expected-warning {{resource handle leaked without release}}

void bad_r28_const_ternary_true_only_closes_selected() {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    int fd2 = open("b", 0);
    if (fd2 < 0) {
        close(fd1);
        return;
    }
    constexpr bool enabled = true;
    close(enabled ? fd1 : fd2);
}  // expected-warning {{resource handle leaked without release}}

void bad_r28_const_ternary_double_close_no_dup_uac() {
    int fd = open("a", 0);
    if (fd < 0) return;
    close(fd);
    constexpr bool enabled = true;
    close(enabled ? fd : -1);  // expected-warning {{double release/close of resource handle}}
}

void bad_r28_const_ternary_exchange_false_leaks() {
    int fd = open("a", 0);
    if (fd < 0) return;
    constexpr bool enabled = false;
    close(enabled ? std::exchange(fd, -1) : -1);
}  // expected-warning {{resource handle leaked without release}}

void bad_r28_const_ternary_exchange_two_slots_leaks_unselected() {
    int fd1 = open("a", 0);
    if (fd1 < 0) return;
    int fd2 = open("b", 0);
    if (fd2 < 0) {
        close(fd1);
        return;
    }
    constexpr bool enabled = true;
    close(enabled ? std::exchange(fd1, -1) : std::exchange(fd2, -1));
}  // expected-warning {{resource handle leaked without release}}

void bad_r28_const_ternary_mismatch_selected_branch() {
    constexpr bool enabled = true;
    fclose(enabled ? popen("true", "r") : fopen("a", "r"));  // expected-warning {{resource handle released with mismatched releaser}}

    FILE* f = fopen("a", "r");
    if (!f) return;
    FILE* p = popen("true", "r");
    if (!p) {
        fclose(f);
        return;
    }
    fclose(enabled ? p : f);  // expected-warning {{resource handle released with mismatched releaser}}
    fclose(f);
}

int bad_r28_const_ternary_return_false_leaks() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    constexpr bool enabled = false;
    return enabled ? fd : -1;  // expected-warning {{resource handle leaked without release}}
}

int bad_r28_const_ternary_return_exchange_false_leaks() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    constexpr bool enabled = false;
    return enabled ? std::exchange(fd, -1) : -1;  // expected-warning {{resource handle leaked without release}}
}

int bad_r28_const_bcond_return_one_leaks() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    constexpr int kOne = 1;
    return kOne ?: fd;  // expected-warning {{resource handle leaked without release}}
}

void bad_r28_const_ternary_misc_leaks(bool runtime_flag) {
    // Escaping to global via false branch does NOT escape fd.
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            constexpr bool enabled = false;
            g_fd_r28 = enabled ? fd : -1;
        }
    }  // expected-warning {{resource handle leaked without release}}
    // Escaping aggregate helper via false branch does NOT escape fd.
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            constexpr bool enabled = false;
            escape_holder_r28(enabled ? HolderR28{fd} : HolderR28{-1});
        }
    }  // expected-warning {{resource handle leaked without release}}
    // Rebind release via false branch does NOT close f.
    {
        FILE* f = fopen("a", "r");
        if (f) {
            constexpr bool enabled = false;
            fclose(enabled ? freopen("b", "r", f) : nullptr);
        }
    }  // expected-warning {{resource handle leaked without release}}
    // Local reference bound via constant ternary only closes selected slot.
    {
        int fd1 = open("a", 0);
        if (fd1 >= 0) {
            int fd2 = open("b", 0);
            if (fd2 >= 0) {
                constexpr bool enabled = true;
                int& ref = enabled ? fd1 : fd2;
                close(ref);
            } else {
                close(fd1);
            }
        }  // expected-warning {{resource handle leaked without release}}
    }
    // Side-effecting false constant condition does NOT close fd.
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            close((noop_r28(), false) ? fd : -1);
        }
    }  // expected-warning {{resource handle leaked without release}}
    // GNU BinaryConditionalOperator (`?:`) with truthy constant common does NOT close fd.
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            constexpr int kOne = 1;
            close(kOne ?: fd);
        }
    }  // expected-warning {{resource handle leaked without release}}
    // Runtime non-constant condition MUST preserve existing sound leak diagnostics.
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            close(runtime_flag ? fd : -1);
        }
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd1 = open("a", 0);
        if (fd1 >= 0) {
            int fd2 = open("b", 0);
            if (fd2 >= 0) {
                close(runtime_flag ? fd1 : fd2);
            } else {
                close(fd1);
            }
        }  // expected-warning {{resource handle leaked without release}}
    }  // expected-warning {{resource handle leaked without release}}
    // Lambda with constant-false ternary must NOT falsely treat captured fd as released.
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            constexpr bool enabled = false;
            auto lam = [&fd]() { close(enabled ? fd : -1); };
            lam();
        }
    }  // expected-warning {{resource handle leaked without release}}
    // Alias init from false constant ternary does NOT alias fd.
    {
        int fd = open("a", 0);
        if (fd >= 0) {
            constexpr bool enabled = false;
            int alias_fd = enabled ? fd : -1;
            close(alias_fd);
        }
    }  // expected-warning {{resource handle leaked without release}}
}

// =========================================================================
// Round 29: GNU BinaryConditionalOperator (`a ?: b`) CFG edge refinement,
// fallback ownership transfer, escaping, and OpaqueValueExpr unwrapping.
// =========================================================================
struct HolderR29 {
    FILE* f;
};

struct FileGuardR29 {
    FILE* f;
    explicit FileGuardR29(FILE* p) : f(p) {}
    ~FileGuardR29() {
        if (f) fclose(f);
    }
};

static FILE* g_file_r29 = nullptr;

void ok_r29_bco_fallback_cases() {
    // Exact Codex P2 case: false edge proves `p` is null, so fallback assignment is safe.
    {
        FILE* p = fopen("a", "r");
        p ?: (p = fopen("b", "r"));
        if (p) fclose(p);
    }
    // Already non-null guarded pointer before BCO.
    {
        FILE* p = fopen("a", "r");
        if (!p) return;
        p ?: (p = fopen("b", "r"));
        fclose(p);
    }
    // Fallback initialization transfers `p`'s conditional open ownership to `q`.
    {
        FILE* p = fopen("a", "r");
        FILE* q = p ?: fopen("b", "r");
        if (q) fclose(q);
    }
    // Same-slot fallback initialization must-aliases `q` and `p`.
    {
        FILE* p = fopen("a", "r");
        FILE* q = p ?: (p = fopen("b", "r"));
        if (q) fclose(q);
    }
    {
        FILE* p = fopen("a", "r");
        FILE* q = p ?: (p = fopen("b", "r"));
        if (p) fclose(p);
        (void)q;
    }
    // Self-reassignment via BCO preserves open ownership on true path.
    {
        FILE* p = fopen("a", "r");
        p = p ?: fopen("b", "r");
        if (p) fclose(p);
    }
    // Direct acquirers on both sides of BCO.
    {
        FILE* q = fopen("a", "r") ?: fopen("b", "r");
        if (q) fclose(q);
    }
    // Assignment inside BCO common expression.
    {
        FILE* p = nullptr;
        (p = fopen("a", "r")) ?: (p = fopen("b", "r"));
        if (p) fclose(p);
    }
    // `freopen` in BCO common closes `p` on failure, so fallback assignment does not leak.
    {
        FILE* p = fopen("a", "r");
        if (p) {
            freopen("b", "r", p) ?: (p = fopen("c", "r"));
            if (p) fclose(p);
        }
    }
    // `std::exchange` in BCO common transfers extracted handle cleanly.
    {
        FILE* p = fopen("a", "r");
        FILE* q = std::exchange(p, nullptr) ?: fopen("b", "r");
        if (q) fclose(q);
    }
    // Boolean guard variable in BCO common refines guarded fd on false edge.
    {
        int fd = open("a", 0);
        bool ok = (fd >= 0);
        (void)(ok ?: (fd = open("b", 0), true));
        if (fd >= 0) close(fd);
    }
    // Tracked aggregate field BCO fallback.
    {
        HolderR29 h{fopen("a", "r")};
        h.f ?: (h.f = fopen("b", "r"));
        if (h.f) fclose(h.f);
    }
    // Escaping assignment with BCO fallback.
    {
        FILE* p = fopen("a", "r");
        g_file_r29 = p ?: fopen("b", "r");
    }
    // RAII wrapper constructor taking BCO fallback.
    {
        FILE* p = fopen("a", "r");
        FileGuardR29 g(p ?: fopen("b", "r"));
        (void)g;
    }
    // Constant-condition BCO prunes dead false branch.
    {
        int fd = 1 ?: open("b", 0);
        (void)fd;
    }
    {
        int fd = open("a", 0);
        (void)(1 ?: (fd = open("b", 0)));
        if (fd >= 0) close(fd);
    }
    {
        FILE* q = static_cast<FILE*>(nullptr) ?: fopen("b", "r");
        if (q) fclose(q);
    }
    // Ternary equivalents with guarded slot transfer.
    {
        FILE* p = fopen("a", "r");
        FILE* q = p ? p : fopen("b", "r");
        if (q) fclose(q);
    }
    {
        FILE* p = fopen("a", "r");
        FILE* q = !p ? fopen("b", "r") : p;
        if (q) fclose(q);
    }
}

FILE* ok_r29_bco_return_fallback() {
    FILE* p = fopen("a", "r");
    return p ?: fopen("b", "r");
}

FILE* ok_r29_bco_return_exchange_fallback() {
    FILE* p = fopen("a", "r");
    return std::exchange(p, nullptr) ?: fopen("b", "r");
}

void bad_r29_bco_fallback_missing_close() {
    FILE* p = fopen("a", "r");
    p ?: (p = fopen("b", "r"));
}  // expected-warning {{resource handle leaked without release}}

void bad_r29_bco_overwrite_other_var() {
    FILE* p = fopen("a", "r");
    FILE* q = fopen("b", "r");
    p ?: (q = fopen("c", "r"));  // expected-warning {{overwriting open resource handle leaks previous resource}}
    if (p) fclose(p);
    if (q) fclose(q);
}

void bad_r29_bco_fd_zero_overwrite() {
    int fd = open("a", 0);
    if (fd < 0) return;
    // `fd == 0` (stdin) is valid and falsy, so the false edge overwrites an open fd.
    fd ?: (fd = open("b", 0));  // expected-warning {{overwriting open resource handle leaks previous resource}}
    if (fd >= 0) close(fd);
}

void bad_r29_bco_fd_zero_fallback_init() {
    int fd = open("a", 0);
    int q = fd ?: open("b", 0);
    if (q >= 0) close(q);
}  // expected-warning {{resource handle leaked without release}}

int bad_r29_bco_fd_zero_return() {
    int fd = open("a", 0);
    return fd ?: open("b", 0);  // expected-warning {{resource handle leaked without release}}
}

int bad_r29_bco_fd_zero_nested_return(bool cond) {
    int fd = open("a", 0);
    return (cond ? fd : 0) ?: open("b", 0);  // expected-warning {{resource handle leaked without release}}
}

void bad_r29_bco_fallback_init_leak() {
    FILE* p = fopen("a", "r");
    FILE* q = p ?: fopen("b", "r");
    (void)q;
}  // expected-warning {{resource handle leaked without release}}

void bad_r29_bco_fallback_init_close_only_p() {
    FILE* p = fopen("a", "r");
    FILE* q = p ?: fopen("b", "r");
    if (p) fclose(p);
    (void)q;
}  // expected-warning {{resource handle leaked without release}}

void bad_r29_bco_two_open_vars() {
    FILE* p = fopen("a", "r");
    FILE* r = fopen("b", "r");
    FILE* q = p ?: r;
    if (q) fclose(q);
}  // expected-warning {{resource handle leaked without release}}

FILE* bad_r29_bco_return_two_open() {
    FILE* p = fopen("a", "r");
    FILE* r = fopen("b", "r");
    return p ?: r;  // expected-warning {{resource handle leaked without release}}
}

void bad_r29_bco_reopen_in_false_branch() {
    FILE* p = fopen("a", "r");
    FILE* q = p ?: (p = fopen("b", "r"), fopen("c", "r"));
    if (q) fclose(q);
}  // expected-warning {{resource handle leaked without release}}

void bad_r29_bco_nested_cond_init(bool cond) {
    FILE* p = fopen("a", "r");
    FILE* q = (cond ? p : nullptr) ?: fopen("b", "r");
    if (q) fclose(q);
}  // expected-warning {{resource handle leaked without release}}

FILE* bad_r29_bco_nested_cond_return(bool cond) {
    FILE* p = fopen("a", "r");
    return (cond ? p : nullptr) ?: fopen("b", "r");  // expected-warning {{resource handle leaked without release}}
}

void bad_r29_bco_direct_acquirers_unclosed() {
    FILE* q = fopen("a", "r") ?: fopen("b", "r");
    (void)q;
}  // expected-warning {{resource handle leaked without release}}

void bad_r29_bco_direct_acquirers_discarded() {
    fopen("a", "r") ?: fopen("b", "r");  // expected-warning 2 {{resource handle leaked without release}}
}

void bad_r29_bco_const_false_overwrite() {
    int fd = open("a", 0);
    (void)(0 ?: (fd = open("b", 0)));  // expected-warning {{overwriting open resource handle leaks previous resource}}
    if (fd >= 0) close(fd);
}

void bad_r29_bco_const_null_ptr_leak() {
    FILE* q = static_cast<FILE*>(nullptr) ?: fopen("b", "r");
    (void)q;
}  // expected-warning {{resource handle leaked without release}}

void bad_r29_bco_same_slot_double_close() {
    FILE* p = fopen("a", "r");
    FILE* q = p ?: (p = fopen("b", "r"));
    if (q) {
        fclose(q);
        fclose(p);  // expected-warning {{double release/close of resource handle}}
    }
}

// ============================================================================
// Round 30: Prune constant short-circuit & conditional outcomes after side effects
// ============================================================================

extern "C" void tick_r30();

// Default argument helpers (side-effecting constant short-circuit & conditionals).
void sink_land_false_r30(bool = ((tick_r30(), false) && (open("a", 0) >= 0))) {}
void sink_lor_true_r30(bool = ((tick_r30(), true) || (open("a", 0) >= 0))) {}
void sink_land_int_zero_r30(bool = ((tick_r30(), 0) && (open("a", 0) >= 0))) {}
void sink_lor_int_one_r30(bool = ((tick_r30(), 1) || (open("a", 0) >= 0))) {}
void sink_nested_land_r30(bool = (((tick_r30(), true) && (tick_r30(), false)) &&
                                  (open("a", 0) >= 0))) {}
void sink_nested_lor_r30(bool = (((tick_r30(), true) && (tick_r30(), true)) ||
                                 (open("a", 0) >= 0))) {}
void sink_nested_lor_false_r30(bool = (((tick_r30(), false) || (tick_r30(), false)) &&
                                       (open("a", 0) >= 0))) {}
void sink_cond_false_r30(int = ((tick_r30(), false) ? open("a", 0) : -1)) {}
void sink_cond_true_r30(int = ((tick_r30(), true) ? -1 : open("a", 0))) {}
void sink_cond_int_zero_r30(int = ((tick_r30(), 0) ? open("a", 0) : -1)) {}
void sink_bco_one_r30(int = ((tick_r30(), 1) ?: open("a", 0))) {}
void sink_lnot_comma_r30(bool = (!(tick_r30(), true) && (open("a", 0) >= 0))) {}
void sink_bool_cast_comma_r30(bool = (static_cast<bool>((tick_r30(), 0)) && (open("a", 0) >= 0))) {}
void sink_nested_cond_land_r30(
    bool = ((tick_r30(), true) ? ((tick_r30(), false) && (open("a", 0) >= 0))
                               : (open("b", 0) >= 0))) {}

void sink_land_true_leak_r30(bool = ((tick_r30(), true) && (open("a", 0) >= 0))) {}
void sink_lor_false_leak_r30(bool = ((tick_r30(), false) || (open("a", 0) >= 0))) {}
void sink_lhs_open_land_false_r30(bool = ((open("a", 0), false) && (open("b", 0) >= 0))) {}
void sink_lhs_open_lor_true_r30(bool = ((open("a", 0), true) || (open("b", 0) >= 0))) {}
void sink_cond_true_leak_r30(int = ((tick_r30(), true) ? open("a", 0) : -1)) {}
void sink_cond_false_leak_r30(int = ((tick_r30(), false) ? -1 : open("a", 0))) {}
void sink_bco_zero_leak_r30(int = ((tick_r30(), 0) ?: open("a", 0))) {}
void sink_lnot_false_leak_r30(bool = (!(tick_r30(), false) && (open("a", 0) >= 0))) {}

// Default member initializer structs.
struct DmiSafeShortCircuitR30 {
    bool b1 = ((tick_r30(), false) && (open("a", 0) >= 0));
    bool b2 = ((tick_r30(), true) || (open("a", 0) >= 0));
    int fd1 = ((tick_r30(), false) ? open("a", 0) : -1);
    int fd2 = ((tick_r30(), true) ? -1 : open("a", 0));
    int fd3 = ((tick_r30(), 1) ?: open("a", 0));
};

struct DmiCloseInLhsLandR30 {
    int fd = open("a", 0);
    bool done = ((close(fd), false) && (open("b", 0) >= 0));
};

struct DmiCloseInLhsLorR30 {
    int fd = open("a", 0);
    bool done = ((close(fd), true) || (open("b", 0) >= 0));
};

struct DmiCloseInRhsLandTrueR30 {
    int fd = open("a", 0);
    bool done = ((tick_r30(), true) && (close(fd), true));
};

struct DmiCloseInRhsLorFalseR30 {
    int fd = open("a", 0);
    bool done = ((tick_r30(), false) || (close(fd), false));
};

struct DmiLeakLandTrueR30 {
    bool b = ((tick_r30(), true) && (open("a", 0) >= 0));
};

struct DmiLeakLorFalseR30 {
    bool b = ((tick_r30(), false) || (open("a", 0) >= 0));
};

struct DmiLeakLhsOnlyR30 {
    bool b = ((open("a", 0), false) && (open("b", 0) >= 0));
};

struct DmiLeakBcoZeroR30 {
    int fd = ((tick_r30(), 0) ?: open("a", 0));
};

void ok_r30_side_effect_const_pruning_default_args_and_dmis() {
    // Exact Codex repro and all safe default argument variants.
    sink_land_false_r30();
    sink_lor_true_r30();
    sink_land_int_zero_r30();
    sink_lor_int_one_r30();
    sink_nested_land_r30();
    sink_nested_lor_r30();
    sink_nested_lor_false_r30();
    sink_cond_false_r30();
    sink_cond_true_r30();
    sink_cond_int_zero_r30();
    sink_bco_one_r30();
    sink_lnot_comma_r30();
    sink_bool_cast_comma_r30();
    sink_nested_cond_land_r30();

    // Default member initializers: dead branches skipped, live side effects evaluated.
    DmiSafeShortCircuitR30 d1;
    DmiCloseInLhsLandR30 d2;
    DmiCloseInLhsLorR30 d3;
    DmiCloseInRhsLandTrueR30 d4;
    DmiCloseInRhsLorFalseR30 d5;
    (void)d1;
    (void)d2;
    (void)d3;
    (void)d4;
    (void)d5;

    // Local struct DMI with GNU statement expression containing IfStmt.
    struct LocalDmiStmtExprSafeR30 {
        bool b1 = ({
            if ((tick_r30(), false)) (void)open("b", 0);
            true;
        });
        bool b2 = ({
            if ((tick_r30(), true)) {
                tick_r30();
            } else {
                (void)open("c", 0);
            }
            true;
        });
    };
    LocalDmiStmtExprSafeR30 ld;
    (void)ld;
}

void ok_r30_side_effect_const_pruning_ordinary_and_lambda() {
    // Ordinary bodies: dead RHS / branches skipped after evaluating side effects.
    {
        bool b1 = (tick_r30(), false) && (open("a", 0) >= 0);
        bool b2 = (tick_r30(), true) || (open("a", 0) >= 0);
        bool b3 = (tick_r30(), 0) && (open("a", 0) >= 0);
        bool b4 = (tick_r30(), 1) || (open("a", 0) >= 0);
        int fd1 = (tick_r30(), false) ? open("a", 0) : -1;
        int fd2 = (tick_r30(), true) ? -1 : open("a", 0);
        int fd3 = (tick_r30(), 1) ?: open("a", 0);
        if ((tick_r30(), false)) (void)open("a", 0);
        if ((tick_r30(), 0)) (void)open("a", 0);
        while ((tick_r30(), false)) (void)open("a", 0);
        for (; (tick_r30(), false);) (void)open("a", 0);
        (void)b1;
        (void)b2;
        (void)b3;
        (void)b4;
        (void)fd1;
        (void)fd2;
        (void)fd3;
    }
    // Ordinary bodies: close in LHS or guaranteed RHS closes handle without false leak.
    {
        int fd = open("a", 0);
        bool b = (close(fd), false) && (open("b", 0) >= 0);
        (void)b;
    }
    {
        int fd = open("a", 0);
        bool b = (close(fd), true) || (open("b", 0) >= 0);
        (void)b;
    }
    {
        int fd = open("a", 0);
        bool b = (tick_r30(), true) && (close(fd), true);
        (void)b;
    }
    {
        int fd = open("a", 0);
        bool b = (tick_r30(), false) || (close(fd), false);
        (void)b;
    }
    {
        int fd = open("a", 0);
        if ((tick_r30(), true)) {
            close(fd);
        }
    }
    {
        int fd = (tick_r30(), 0) ?: open("a", 0);
        if (fd >= 0) close(fd);
    }
    {
        do {
            int fd = open("a", 0);
            if (fd >= 0) close(fd);
        } while ((tick_r30(), false));
    }
    // Lambdas: close in LHS/live RHS releases captured fd, dead open skipped.
    {
        int fd = open("a", 0);
        auto lam = [&fd] {
            (void)((close(fd), false) && (open("b", 0) >= 0));
        };
        lam();
    }
    {
        int fd = open("a", 0);
        auto lam = [&fd] {
            (void)((tick_r30(), true) && (close(fd), true));
        };
        lam();
    }
    {
        auto lam = [] {
            (void)((tick_r30(), false) && (open("b", 0) >= 0));
            (void)((tick_r30(), true) || (open("b", 0) >= 0));
        };
        lam();
    }
}

void bad_r30_default_arg_leaks() {
    sink_land_true_leak_r30();  // expected-warning {{resource handle leaked without release}}
    sink_lor_false_leak_r30();  // expected-warning {{resource handle leaked without release}}
    // LHS open("a", 0) leaks (1 warning), unreachable RHS open("b", 0) is skipped.
    sink_lhs_open_land_false_r30();  // expected-warning {{resource handle leaked without release}}
    sink_lhs_open_lor_true_r30();  // expected-warning {{resource handle leaked without release}}
    sink_cond_true_leak_r30();  // expected-warning {{resource handle leaked without release}}
    sink_cond_false_leak_r30();  // expected-warning {{resource handle leaked without release}}
    sink_bco_zero_leak_r30();  // expected-warning {{resource handle leaked without release}}
    sink_lnot_false_leak_r30();  // expected-warning {{resource handle leaked without release}}
}

void bad_r30_dmi_leaks() {
    DmiLeakLandTrueR30 d1;  // expected-warning {{resource handle leaked without release}}
    DmiLeakLorFalseR30 d2;  // expected-warning {{resource handle leaked without release}}
    // LHS open("a", 0) leaks (1 warning), unreachable RHS open("b", 0) is skipped.
    DmiLeakLhsOnlyR30 d3;  // expected-warning {{resource handle leaked without release}}
    (void)d1;
    (void)d2;
    (void)d3;

    struct LocalDmiStmtExprLeakR30 {
        bool b = ({
            if ((tick_r30(), true)) (void)open("a", 0);
            true;
        });
    };
    LocalDmiStmtExprLeakR30 ld;  // expected-warning {{resource handle leaked without release}}
    (void)ld;
}

void bad_r30_dmi_bco_zero_leak() {
    DmiLeakBcoZeroR30 d;
    (void)d;
}  // expected-warning {{resource handle leaked without release}}

void bad_r30_ordinary_body_leaks() {
    bool b1 = (tick_r30(), true) && (open("a", 0) >= 0);  // expected-warning {{resource handle leaked without release}}
    bool b2 = (tick_r30(), false) || (open("a", 0) >= 0);  // expected-warning {{resource handle leaked without release}}
    // Only LHS open("a", 0) leaks; unreachable RHS open("b", 0) must not emit a second warning.
    bool b3 =
        (open("a", 0), false) &&  // expected-warning {{resource handle leaked without release}}
        (open("b", 0) >= 0);
    int fd1 = (tick_r30(), 0) ?: open("a", 0);
    (void)b1;
    (void)b2;
    (void)b3;
    (void)fd1;
}  // expected-warning {{resource handle leaked without release}}

void bad_r30_dead_close_in_short_circuit_and_if() {
    int fd1 = open("a", 0);
    (void)((tick_r30(), false) && (close(fd1), true));
    int fd2 = open("b", 0);
    if ((tick_r30(), false)) {
        close(fd2);
    }
    int fd3 = open("c", 0);
    (void)((tick_r30(), false) ? (close(fd3), -1) : -1);
    int fd4 = open("d", 0);
    (void)((tick_r30(), 1) ?: (close(fd4), 0));
}  // expected-warning 4 {{resource handle leaked without release}}

int ok_r30_return_close_in_cond_ternary() {
    int fd = open("a", 0);
    return (close(fd), false) ? -1 : open("b", 0);
}

void bad_r30_lambda_dead_close_and_live_open() {
    int fd1 = open("a", 0);
    auto lam1 = [&fd1] {
        (void)((tick_r30(), false) && (close(fd1), true));
    };
    lam1();

    int fd2 = open("b", 0);
    auto lam2 = [&fd2] {
        (void)((tick_r30(), true) || (close(fd2), true));
    };
    lam2();

    auto lam3 = [] {
        (void)((tick_r30(), true) && (open("c", 0) >= 0));  // expected-warning {{resource handle leaked without release}}
    };
    lam3();
}  // expected-warning 2 {{resource handle leaked without release}}

// ============================================================================
// Round 31: SwitchStmt successor-edge refinement (fd, custom handles, bool guards)
// ============================================================================

struct FdHolderR31 {
    int fd;
};

extern "C" {
[[clang::annotate("safecpp.acquire_resource:custom_r31")]] int acquire_custom_r31();
void release_custom_r31(int h [[clang::annotate("safecpp.release_resource:custom_r31")]]);
bool try_acquire_custom_r31(int* out [[clang::annotate("safecpp.acquire_resource:custom_r31")]]);
}  // extern "C"

void ok_r31_switch_fd_basic() {
    int fd = open("a", 0);
    switch (fd) {
    case -1:
        return;
    default:
        close(fd);
        return;
    }
}

void ok_r31_switch_fd_no_default() {
    int fd = open("a", 0);
    switch (fd) {
    case -1:
        return;
    }
    close(fd);
}

void ok_r31_switch_fd_break_join() {
    int fd = open("a", 0);
    switch (fd) {
    case -1:
        break;
    default:
        close(fd);
        break;
    }
}

void ok_r31_switch_fd_init_and_cond_var() {
    switch (int fd = open("a", 0); fd) {
    case -1:
        return;
    default:
        close(fd);
        return;
    }
}

void ok_r31_switch_fd_cond_var() {
    switch (int fd = open("a", 0)) {
    case -1:
        return;
    default:
        close(fd);
        return;
    }
}

void ok_r31_switch_struct_field_fd() {
    FdHolderR31 h{open("a", 0)};
    switch (h.fd) {
    case -1:
        return;
    default:
        close(h.fd);
        return;
    }
}

void ok_r31_switch_fd_grouped_neg_and_gnu_range() {
    int fd1 = open("a", 0);
    switch (fd1) {
    case -2:
    case -1:
        return;
    default:
        close(fd1);
        break;
    }

    int fd2 = open("b", 0);
    switch (fd2) {
    case -10 ... -1:
        return;
    default:
        close(fd2);
        return;
    }
}

void ok_r31_switch_dup2_direct_and_ret() {
    int src = open("a", 0);
    if (src < 0) return;
    switch (dup2(src, 10)) {
    case -1:
        close(src);
        return;
    default:
        close(src);
        close(10);
        break;
    }

    int src2 = open("b", 0);
    if (src2 < 0) return;
    int dst2 = open("c", 0);
    if (dst2 < 0) {
        close(src2);
        return;
    }
    int r = dup2(src2, dst2);
    switch (r) {
    case -1:
        close(src2);
        close(dst2);
        return;
    default:
        close(src2);
        close(r);
        return;
    }
}

void ok_r31_switch_custom_int_handle() {
    int h1 = acquire_custom_r31();
    switch (h1) {
    case 0:
        return;
    default:
        release_custom_r31(h1);
        break;
    }

    int h2 = acquire_custom_r31();
    switch (h2) {
    case -1 ... 0:
        return;
    default:
        release_custom_r31(h2);
        return;
    }
}

void bad_r31_switch_fd_default_leak() {
    int fd = open("a", 0);
    switch (fd) {
    case -1:
        return;
    default:
        return;  // expected-warning {{resource handle leaked without release}}
    }
}

void bad_r31_switch_fd_case_zero_leak() {
    int fd = open("a", 0);
    switch (fd) {
    case -1:
        return;
    case 0:
        return;  // expected-warning {{resource handle leaked without release}}
    default:
        close(fd);
        return;
    }
}

void bad_r31_switch_fd_grouped_mixed_leak() {
    int fd = open("a", 0);
    switch (fd) {
    case -1:
    case 0:
        return;  // expected-warning {{resource handle leaked without release}}
    default:
        close(fd);
        return;
    }
}

void bad_r31_switch_fd_gnu_range_includes_zero_leak() {
    int fd = open("a", 0);
    switch (fd) {
    case -1 ... 0:
        return;  // expected-warning {{resource handle leaked without release}}
    default:
        close(fd);
        return;
    }
}

void bad_r31_switch_fd_narrowing_cast_leak() {
    int fd = open("a", 0);
    switch (static_cast<signed char>(fd)) {
    case -1:
        return;  // expected-warning {{resource handle leaked without release}}
    default:
        close(fd);
        return;
    }
}

void bad_r31_switch_nested_outer_neg_case_fallthrough_leak(int outer) {
    int fd = open("a", 0);
    switch (outer) {
    case 0:
        switch (fd) {
        case -1:
            return;
        }
    case -2:
        return;  // expected-warning {{resource handle leaked without release}}
    default:
        close(fd);
        return;
    }
}

void bad_r31_switch_custom_int_handle_pos_leak() {
    int h = acquire_custom_r31();
    switch (h) {
    case 0:
        return;
    case 1:
        return;  // expected-warning {{resource handle leaked without release}}
    default:
        release_custom_r31(h);
        return;
    }
}

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wswitch-bool"

void ok_r31_switch_bool_guards() {
    int fd1 = open("a", 0);
    switch (fd1 >= 0) {
    case false:
        return;
    default:
        close(fd1);
        break;
    }

    int fd2 = open("b", 0);
    switch (fd2 >= 0) {
    case false:
        return;
    case true:
        close(fd2);
        break;
    }

    int fd3 = open("c", 0);
    switch (fd3 < 0) {
    case true:
        return;
    default:
        close(fd3);
        break;
    }

    int fd4 = open("d", 0);
    bool ok = (fd4 >= 0);
    switch (ok) {
    case false:
        return;
    case true:
        close(fd4);
        break;
    }

    int fd5 = open("e", 0);
    bool bad = (fd5 < 0);
    switch (bad) {
    case true:
        return;
    default:
        close(fd5);
        break;
    }

    int fd6 = open("f", 0);
    switch (static_cast<int>(fd6 >= 0)) {
    case 0:
        return;
    case 1:
        close(fd6);
        break;
    }

    FILE* f1 = fopen("a", "r");
    switch (bool(f1)) {
    case false:
        return;
    default:
        fclose(f1);
        break;
    }

    FILE* f2 = fopen("b", "r");
    switch (f2 != nullptr) {
    case true:
        fclose(f2);
        break;
    }

    FILE* f3 = fopen("c", "r");
    switch (!f3) {
    case true:
        return;
    case false:
        fclose(f3);
        break;
    }

    FILE* f4 = fopen("d", "r");
    bool f_ok = (f4 != nullptr);
    switch (f_ok) {
    case false:
        return;
    default:
        fclose(f4);
        break;
    }

    int fd7 = open("g", 0);
    if (fd7 < 0) return;
    FILE* wf = fdopen(fd7, "r");
    switch (wf != nullptr) {
    case false:
        close(fd7);
        return;
    default:
        fclose(wf);
        return;
    }
}

void ok_r31_switch_out_param_acquirer() {
    int h = 0;
    switch (try_acquire_custom_r31(&h)) {
    case false:
        return;
    default:
        release_custom_r31(h);
        return;
    }
}

void bad_r31_switch_out_param_acquirer_leak() {
    int h = 0;
    switch (try_acquire_custom_r31(&h)) {
    case false:
        return;
    case true:
        return;  // expected-warning {{resource handle leaked without release}}
    }
}

void bad_r31_switch_bool_guard_leaks() {
    int fd1 = open("a", 0);
    bool ok = (fd1 >= 0);
    switch (ok) {
    case false:
        return;
    case true:
        return;  // expected-warning {{resource handle leaked without release}}
    }
}

void bad_r31_switch_bool_guard_default_leak() {
    FILE* f = fopen("a", "r");
    switch (f != nullptr) {
    case false:
        return;
    default:
        return;  // expected-warning {{resource handle leaked without release}}
    }
}

void bad_r31_switch_bool_fd_truthiness_leak() {
    int fd = open("a", 0);
    switch (static_cast<bool>(fd)) {
    case false:
        return;  // expected-warning {{resource handle leaked without release}}
    default:
        close(fd);
        return;
    }
}

void bad_r31_switch_bool_range_both_leak() {
    int fd = open("a", 0);
    switch (static_cast<int>(fd >= 0)) {
    case 0 ... 1:
        return;  // expected-warning {{resource handle leaked without release}}
    default:
        close(fd);
        return;
    }
}

#pragma clang diagnostic pop

void ok_r31_switch_const_cond() {
    int fd = open("a", 0);
    constexpr int x = -1;
    switch (x) {
    case -1:
        close(fd);
        break;
    default:
        return;
    }
}

void bad_r31_switch_const_cond_leak() {
    int fd = open("a", 0);
    constexpr int x = -1;
    switch (x) {
    case -1:
        return;  // expected-warning {{resource handle leaked without release}}
    default:
        close(fd);
        return;
    }
}

void bad_r31_switch_const_ternary_not_fd_leak() {
    int fd = open("a", 0);
    switch (false ? fd : -1) {
    case -1:
        return;  // expected-warning {{resource handle leaked without release}}
    default:
        close(fd);
        return;
    }
}

void ok_r31_switch_fd_assign_expr() {
    int fd = -1;
    switch (fd = open("a", 0)) {
    case -1:
        return;
    default:
        close(fd);
        return;
    }
}

void bad_r31_switch_dup2_self_overwrite() {
    int src = open("a", 0);
    if (src < 0) return;
    int dst = open("b", 0);
    if (dst < 0) {
        close(src);
        return;
    }
    dst = dup2(src, dst);  // expected-warning {{overwriting open resource handle leaks previous resource}}
    switch (dst) {
    case -1:
        close(src);
        return;
    default:
        close(src);
        close(dst);
        return;
    }
}

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wswitch-bool"

void ok_r31_switch_bool_cond_var_and_fallthrough() {
    int fd1 = open("a", 0);
    switch (bool ok = (fd1 >= 0)) {
    case false:
        return;
    default:
        close(fd1);
        break;
    }

    int fd2 = open("b", 0);
    switch (fd2 >= 0) {
    case false:
    default:
        return;
    case true:
        close(fd2);
        return;
    }
}

void bad_r31_switch_bool_true_fallthrough_into_default_leak() {
    int fd = open("a", 0);
    switch (fd >= 0) {
    case true:
    default:
        return;  // expected-warning {{resource handle leaked without release}}
    case false:
        return;
    }
}

#pragma clang diagnostic pop
}  // namespace

// ============================================================================
// Round 32: Saved validity guard (bool_guards) invalidation on mutation/escape
// ============================================================================

namespace std {
template <typename T>
constexpr T* addressof(T& x) noexcept {
    return __builtin_addressof(x);
}

template <typename T>
class reference_wrapper {
    T* ptr_;

public:
    constexpr reference_wrapper(T& x) noexcept : ptr_(std::addressof(x)) {}
    constexpr T& get() const noexcept { return *ptr_; }
    constexpr operator T&() const noexcept { return *ptr_; }
};

template <typename T>
constexpr reference_wrapper<T> ref(T& x) noexcept {
    return reference_wrapper<T>(x);
}

template <typename T>
constexpr reference_wrapper<const T> cref(const T& x) noexcept {
    return reference_wrapper<const T>(x);
}
}  // namespace std

namespace {

bool g_ok_r32 = false;

}  // namespace

void mutate_bool_ref_r32(bool& b);
void mutate_bool_ptr_r32(bool* b);
void read_bool_val_r32(bool b);
void read_bool_cref_r32(const bool& b);
void read_bool_cptr_r32(const bool* b);

struct GuardPairR32 {
    int fd;
    bool ok;
    void reset();
    bool is_ok() const;
    GuardPairR32& operator++();
};

namespace {

struct RefAggR32 {
    bool& r;
};

struct ConstRefAggR32 {
    const bool& r;
};

struct RefCtorR32 {
    bool& r;
    explicit RefCtorR32(bool& b) : r(b) {}
};

struct ConstRefCtorR32 {
    const bool& r;
    explicit ConstRefCtorR32(const bool& b) : r(b) {}
};

struct VolatileGuardPairR32 {
    int fd;
    volatile bool ok;
};

struct MutableGuardPairR32 {
    int fd;
    mutable bool ok;
};

union UnionGuardR32 {
    bool ok;
    int raw;
};

struct RefFieldGuardR32 {
    int fd;
    bool& ok;
};

// --- Negative tests: mutated or externally-mutable saved validity guards MUST NOT stay stale ---

void bad_r32_compound_assign_and(bool enabled) {
    int fd = open("a", 0);
    bool ok = fd >= 0;
    ok &= enabled;
    if (!ok) return;  // expected-warning {{resource handle leaked without release}}
    close(fd);
}

void bad_r32_compound_assign_ops(bool flag) {
    {
        int fd = open("a", 0);
        bool ok = (fd >= 0);
        ok |= flag;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("b", 0);
        bool ok = (fd >= 0);
        ok ^= flag;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("c", 0);
        bool ok = (fd >= 0);
        ok += 1;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("d", 0);
        bool ok = (fd >= 0);
        ok -= 1;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("e", 0);
        bool ok = (fd >= 0);
        ok *= flag;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
}

void bad_r32_compound_assign_in_cond_and_switch(bool enabled) {
    {
        int fd = open("a", 0);
        bool ok = (fd >= 0);
        if (!(ok &= enabled)) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wswitch-bool"
    {
        int fd = open("b", 0);
        bool ok = (fd >= 0);
        switch (ok &= enabled) {
        case false:
            return;  // expected-warning {{resource handle leaked without release}}
        default:
            close(fd);
            break;
        }
    }
#pragma clang diagnostic pop
}

void bad_r32_member_compound_assign_and_overwrite(bool enabled) {
    {
        GuardPairR32 s{open("a", 0), false};
        s.ok = (s.fd >= 0);
        s.ok &= enabled;
        if (!s.ok) return;  // expected-warning {{resource handle leaked without release}}
        close(s.fd);
    }
    {
        GuardPairR32 s{open("b", 0), false};
        s.ok = (s.fd >= 0);
        s = GuardPairR32{s.fd, false};
        if (!s.ok) return;  // expected-warning {{resource handle leaked without release}}
        close(s.fd);
    }
    {
        GuardPairR32 s{open("c", 0), false};
        s.ok = (s.fd >= 0);
        s.reset();
        if (!s.ok) return;  // expected-warning {{resource handle leaked without release}}
        close(s.fd);
    }
    {
        GuardPairR32 s{open("d", 0), false};
        s.ok = (s.fd >= 0);
        ++s;
        if (!s.ok) return;  // expected-warning {{resource handle leaked without release}}
        close(s.fd);
    }
}

void bad_r32_conditional_lvalue_mutation(bool cond, bool enabled) {
    {
        int fd1 = open("a", 0);
        int fd2 = open("b", 0);
        bool ok1 = (fd1 >= 0);
        bool ok2 = (fd2 >= 0);
        (cond ? ok1 : ok2) &= enabled;
        if (!ok1) {
            if (fd2 >= 0) close(fd2);
            return;  // expected-warning {{resource handle leaked without release}}
        }
        close(fd1);
        if (fd2 >= 0) close(fd2);
    }
    {
        int fd = open("c", 0);
        bool ok = (fd >= 0);
        bool other = true;
        (cond ? ok : other) = false;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
}

void bad_r32_inc_dec_target_invalidates_guard() {
    {
        int fd = open("a", 0);
        bool ok = (fd >= 0);
        ++fd;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        if (!ok) return;
        close(fd);
    }
    {
        int fd = open("b", 0);
        int orig = fd;
        bool ok = (fd >= 0);
        ++fd;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(orig);
    }
}

void bad_r32_non_const_ref_binding(bool cond) {
    {
        int fd = open("a", 0);
        bool ok = (fd >= 0);
        bool& r = ok;
        r = false;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("b", 0);
        bool ok = (fd >= 0);
        bool& r = ok;
        (void)r;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("c", 0);
        bool ok = false;
        bool other = true;
        bool& r = cond ? ok : other;
        ok = (fd >= 0);
        r = false;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("d", 0);
        bool ok = (fd >= 0);
        RefAggR32 agg{ok};
        agg.r = false;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("e", 0);
        bool ok = (fd >= 0);
        RefCtorR32 box(ok);
        box.r = false;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("f", 0);
        bool ok = (fd >= 0);
        auto rw = std::ref(ok);
        rw.get() = false;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
}

void bad_r32_address_of_and_addressof() {
    {
        int fd = open("a", 0);
        bool ok = (fd >= 0);
        bool* p = &ok;
        *p = false;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("b", 0);
        bool ok = false;
        bool* p = &ok;
        ok = (fd >= 0);
        *p = false;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("c", 0);
        bool ok = (fd >= 0);
        bool* p = std::addressof(ok);
        *p = false;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("d", 0);
        bool ok = (fd >= 0);
        bool* p = __builtin_addressof(ok);
        *p = false;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
}

void bad_r32_call_args_non_const_ref_and_ptr(void (*fp_ref)(bool&), void (*fp_ptr)(bool*)) {
    {
        int fd = open("a", 0);
        bool ok = (fd >= 0);
        mutate_bool_ref_r32(ok);
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("b", 0);
        bool ok = (fd >= 0);
        mutate_bool_ptr_r32(&ok);
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("c", 0);
        bool ok = (fd >= 0);
        fp_ref(ok);
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("d", 0);
        bool ok = (fd >= 0);
        fp_ptr(&ok);
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
}

void bad_r32_swap_and_exchange() {
    {
        int fd = open("a", 0);
        bool ok = (fd >= 0);
        bool other = false;
        std::swap(ok, other);
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("b", 0);
        bool ok = (fd >= 0);
        bool other = false;
        bool* p = &other;
        std::swap(ok, other);
        *p = false;
        if (!other) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("c", 0);
        bool ok = (fd >= 0);
        (void)std::exchange(ok, false);
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("d", 0);
        bool ok = (fd >= 0);
        bool prev = std::exchange(ok, false);
        (void)prev;
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
}

void bad_r32_lambda_by_ref_capture() {
    {
        int fd = open("a", 0);
        bool ok = (fd >= 0);
        auto clear = [&ok] { ok = false; };
        clear();
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("b", 0);
        bool ok = false;
        auto clear = [&ok] { ok = false; };
        ok = (fd >= 0);
        clear();
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("c", 0);
        bool ok = (fd >= 0);
        auto clear = [&r = ok] { r = false; };
        clear();
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("d", 0);
        bool ok = (fd >= 0);
        auto clear = [p = &ok] { *p = false; };
        clear();
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
}

void bad_r32_nonlocal_volatile_union_ref_field_and_init_capture(bool enabled) {
    {
        int fd = open("a", 0);
        g_ok_r32 = (fd >= 0);
        if (!g_ok_r32) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("b", 0);
        static bool ok = false;
        ok = (fd >= 0);
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("c", 0);
        thread_local bool ok = false;
        ok = (fd >= 0);
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("d", 0);
        volatile bool ok = (fd >= 0);
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        VolatileGuardPairR32 s{open("e", 0), false};
        s.ok = (s.fd >= 0);
        if (!s.ok) return;  // expected-warning {{resource handle leaked without release}}
        close(s.fd);
    }
    {
        MutableGuardPairR32 s{open("f", 0), false};
        s.ok = (s.fd >= 0);
        if (!s.ok) return;  // expected-warning {{resource handle leaked without release}}
        close(s.fd);
    }
    {
        int fd = open("g", 0);
        UnionGuardR32 u{};
        u.ok = (fd >= 0);
        u.raw = 0;
        if (!u.ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("h", 0);
        bool ext = false;
        RefFieldGuardR32 s{fd, ext};
        s.ok = (s.fd >= 0);
        ext = false;
        if (!s.ok) return;  // expected-warning {{resource handle leaked without release}}
        close(s.fd);
    }
    {
        auto lam = [ok = false]() mutable {
            int fd = open("i", 0);
            ok = (fd >= 0);
            if (!ok) return;  // expected-warning {{resource handle leaked without release}}
            close(fd);
        };
        lam();
    }
    {
        int fd = open("j", 0);
        bool ok = (fd >= 0);
        const bool& cr = ok;
        ok &= enabled;
        if (!cr) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
}

// --- Positive tests: normal unmutated saved validity guards MUST produce ZERO false positives ---

void ok_r32_unmutated_saved_validity_guards(bool enabled, void (*fp_cref)(const bool&)) {
    {
        int fd = open("a", 0);
        bool ok = (fd >= 0);
        if (!ok) return;
        close(fd);
    }
    {
        int fd = open("b", 0);
        bool ok = (fd >= 0);
        ok = (fd >= 0);
        if (!ok) return;
        close(fd);
    }
    {
        int fd = open("c", 0);
        bool ok = (fd >= 0);
        const bool& cr = ok;
        if (!cr) return;
        close(fd);
    }
    {
        int fd = open("d", 0);
        bool ok = (fd >= 0);
        read_bool_val_r32(ok);
        read_bool_cref_r32(ok);
        read_bool_cptr_r32(&ok);
        fp_cref(ok);
        auto cw = std::cref(ok);
        ConstRefAggR32 agg{ok};
        ConstRefCtorR32 box(ok);
        (void)cw;
        (void)agg;
        (void)box;
        if (!ok) return;
        close(fd);
    }
    {
        int fd = open("e", 0);
        bool ok = (fd >= 0);
        bool other = false;
        std::swap(ok, other);
        if (!other) return;
        close(fd);
    }
    {
        int fd = open("f", 0);
        bool ok = (fd >= 0);
        bool prev = std::exchange(ok, false);
        if (!prev) return;
        close(fd);
    }
    {
        int fd = open("g", 0);
        bool ok = false;
        mutate_bool_ref_r32(ok);
        mutate_bool_ptr_r32(&ok);
        ok &= enabled;
        ok = (fd >= 0);
        if (!ok) return;
        close(fd);
    }
    {
        int fd = open("h", 0);
        bool ok = (fd >= 0);
        auto reader = [ok] { return ok; };
        (void)reader();
        if (!ok) return;
        close(fd);
    }
    {
        int fd = open("i", 0);
        const bool ok = (fd >= 0);
        auto reader = [&ok] { return ok; };
        (void)reader();
        if (!ok) return;
        close(fd);
    }
    {
        GuardPairR32 s{open("j", 0), false};
        s.ok = (s.fd >= 0);
        (void)s.is_ok();
        if (!s.ok) return;
        close(s.fd);
    }
}

}  // namespace

// ============================================================================
// Round 33: Reject value-changing casts when extracting validity guards
// ============================================================================

struct BaseR33 {
    virtual ~BaseR33() = default;
};

struct DerivedR33 : BaseR33 {};

[[clang::annotate("safecpp.acquire_resource:base_r33")]] BaseR33* acquire_base_r33();
void release_base_r33(BaseR33* p [[clang::annotate("safecpp.release_resource:base_r33")]]);

[[clang::annotate("safecpp.acquire_resource:derived_r33")]] DerivedR33* acquire_derived_r33();
void release_derived_r33(DerivedR33* p [[clang::annotate("safecpp.release_resource:derived_r33")]]);

extern "C" {
[[clang::annotate("safecpp.acquire_resource:custom_r33")]] int acquire_custom_r33();
void release_custom_r33(int h [[clang::annotate("safecpp.release_resource:custom_r33")]]);

[[clang::annotate("safecpp.acquire_resource:u32_r33")]] unsigned int acquire_u32_r33();
void release_u32_r33(unsigned int h [[clang::annotate("safecpp.release_resource:u32_r33")]]);
}  // extern "C"

namespace {

using uintptr_t_r33 = __UINTPTR_TYPE__;
using intptr_t_r33 = __INTPTR_TYPE__;

// --- Positive tests (must warn on leak): value/sign/null-changing casts ---

void bad_r33_fd_narrowing_casts() {
    {
        int fd = open("a", 0);
        if (static_cast<signed char>(fd) < 0) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("b", 0);
        if (static_cast<signed char>(fd) == -1) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("c", 0);
        if (static_cast<signed char>(fd) <= -1) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("e", 0);
        if (0 > static_cast<signed char>(fd)) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("f", 0);
        if (static_cast<short>(fd) < 0) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("g", 0);
        if (static_cast<short>(fd) == -1) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("h", 0);
        if (static_cast<char>(fd) < 0) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("i", 0);
        if ((signed char)fd < 0) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("j", 0);
        if (static_cast<long>(static_cast<signed char>(fd)) < 0) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("k", 0);
        if (int{static_cast<signed char>(fd)} < 0) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
}

void bad_r33_fd_narrowing_ge_else() {
    int fd = open("d", 0);
    if (static_cast<signed char>(fd) >= 0) {
        close(fd);
        return;
    }
    return;  // expected-warning {{resource handle leaked without release}}
}

void bad_r33_fd_sign_changing_casts() {
    {
        int fd = open("a", 0);
        if (static_cast<unsigned int>(fd) == static_cast<unsigned int>(-1)) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("b", 0);
        if ((unsigned)fd == (unsigned)-1) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("c", 0);
        if ((unsigned)fd == -1) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("d", 0);
        if ((unsigned)fd <= -1) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("e", 0);
        if (static_cast<size_t>(fd) == static_cast<size_t>(-1)) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("f", 0);
        if (static_cast<unsigned long>(fd) == static_cast<unsigned long>(-1)) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("g", 0);
        if (fd <= -1u) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("h", 0);
        if (static_cast<long long>(static_cast<unsigned int>(fd)) < 0) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
}

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wtautological-constant-compare"
#pragma clang diagnostic ignored "-Wtautological-constant-out-of-range-compare"

void bad_r33_fd_bool_float_ptr_casts() {
    {
        int fd = open("a", 0);
        if (!static_cast<bool>(fd)) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("b", 0);
        if (static_cast<bool>(fd) == false) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("c", 0);
        if (static_cast<bool>(fd) < 0) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("d", 0);
        if (static_cast<int>(static_cast<bool>(fd)) < 0) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("e", 0);
        if (static_cast<int>(static_cast<bool>(fd)) == -1) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("f", 0);
        if (static_cast<double>(fd) < 0.0) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("g", 0);
        if (static_cast<float>(fd) < 0.0f) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("h", 0);
        if (fd < 0.0) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("i", 0);
        if (reinterpret_cast<void*>(static_cast<intptr_t_r33>(fd)) == nullptr) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
}

void bad_r33_fd_bool_ne_neg1() {
    int fd = open("e2", 0);
    if (static_cast<bool>(fd) != -1) return;  // expected-warning {{resource handle leaked without release}}
    close(fd);
}

#pragma clang diagnostic pop

void bad_r33_fd_narrowing_in_compound_forms() {
    {
        int fd = open("a", 0);
        bool ok = (static_cast<signed char>(fd) >= 0);
        if (!ok) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("b", 0);
        if (!(static_cast<signed char>(fd) >= 0)) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("d", 0);
        int r = (static_cast<signed char>(fd) < 0) ? -1 : (close(fd), 0);
        (void)r;
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("f", 0);
        auto narrow = [&fd]() -> int { return static_cast<signed char>(fd); };
        if (narrow() < 0) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    {
        int fd = open("g", 0);
        if ((true ? fd : 0u) <= -1u) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
}

void bad_r33_fd_narrowing_logical_and(bool flag) {
    int fd = open("c", 0);
    if (static_cast<signed char>(fd) >= 0 && flag) {
        close(fd);
        return;
    }
    return;  // expected-warning {{resource handle leaked without release}}
}

void bad_r33_fd_narrowing_switch_initlist() {
    int fd = open("e", 0);
    switch (int{static_cast<signed char>(fd)}) {
    case -1:
        return;  // expected-warning {{resource handle leaked without release}}
    default:
        close(fd);
        return;
    }
}

void bad_r33_pointer_and_custom_handle_bad_casts() {
    {
        FILE* fp = fopen("a", "r");
        if (static_cast<unsigned char>(reinterpret_cast<uintptr_t_r33>(fp)) == 0) return;  // expected-warning {{resource handle leaked without release}}
        fclose(fp);
    }
    {
        FILE* fp = fopen("b", "r");
        if (!static_cast<int>(reinterpret_cast<intptr_t_r33>(fp))) return;  // expected-warning {{resource handle leaked without release}}
        fclose(fp);
    }
    {
        FILE* fp = fopen("c", "r");
        if ((int)(intptr_t_r33)fp == 0) return;  // expected-warning {{resource handle leaked without release}}
        fclose(fp);
    }
    {
        FILE* fp = fopen("d", "r");
        if (reinterpret_cast<uintptr_t_r33>(fp) == 0) return;  // expected-warning {{resource handle leaked without release}}
        fclose(fp);
    }
    {
        BaseR33* bp = acquire_base_r33();
        if (dynamic_cast<DerivedR33*>(bp) == nullptr) return;  // expected-warning {{resource handle leaked without release}}
        release_base_r33(bp);
    }
    {
        BaseR33* bp = acquire_base_r33();
        if (!dynamic_cast<DerivedR33*>(bp)) return;  // expected-warning {{resource handle leaked without release}}
        release_base_r33(bp);
    }
    {
        int h = acquire_custom_r33();
        if (!static_cast<signed char>(h)) return;  // expected-warning {{resource handle leaked without release}}
        release_custom_r33(h);
    }
    {
        unsigned int uh = acquire_u32_r33();
        if (uh <= -1) return;  // expected-warning {{resource handle leaked without release}}
        release_u32_r33(uh);
    }
    {
        unsigned int uh = acquire_u32_r33();
        if (static_cast<unsigned char>(uh) == 0) return;  // expected-warning {{resource handle leaked without release}}
        release_u32_r33(uh);
    }
}

// --- Negative tests (must stay warning-free): value/sign/null-preserving casts ---

void ok_r33_fd_value_preserving_guards() {
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        close(fd);
    }
    {
        int fd = open("b", 0);
        if (fd == -1) return;
        close(fd);
    }
    {
        int fd = open("c", 0);
        if (fd <= -1) return;
        close(fd);
    }
    {
        int fd = open("d", 0);
        if (!(fd >= 0)) return;
        close(fd);
    }
    {
        int fd = open("e", 0);
        if (!(fd > -1)) return;
        close(fd);
    }
    {
        int fd = open("f", 0);
        if (static_cast<long>(fd) < 0) return;
        close(fd);
    }
    {
        int fd = open("g", 0);
        if (static_cast<long long>(fd) >= 0) {
            close(fd);
            return;
        }
    }
    {
        int fd = open("h", 0);
        if (static_cast<long>(fd) == -1) return;
        close(fd);
    }
    {
        int fd = open("i", 0);
        if (0 > static_cast<long>(fd)) return;
        close(fd);
    }
    {
        int fd = open("j", 0);
        if (fd < 0L) return;
        close(fd);
    }
    {
        int fd = open("k", 0);
        if (fd == -1LL) return;
        close(fd);
    }
    {
        const int cfd = open("l", 0);
        if (cfd < 0) return;
        close(cfd);
    }
    {
        int fd = open("m", 0);
        const int& rfd = fd;
        if (rfd < 0) return;
        close(fd);
    }
    {
        int fd = open("n", 0);
        if (bool ok = (fd >= 0); !ok) return;
        close(fd);
    }
    {
        int fd = open("o", 0);
        if (bool ok = (static_cast<long>(fd) >= 0); !ok) return;
        close(fd);
    }
    {
        int fd = open("p", 0);
        if (static_cast<int>(fd >= 0)) {
            close(fd);
            return;
        }
    }
    {
        int fd = open("q", 0);
        auto wide = [&fd]() -> long { return fd; };
        if (wide() < 0) return;
        close(fd);
    }
    {
        int fd = open("r", 0);
        switch (static_cast<long>(fd)) {
        case -1:
            return;
        default:
            close(fd);
            return;
        }
    }
}

void ok_r33_pointer_and_custom_handle_preserving_guards() {
    {
        FILE* fp = fopen("a", "r");
        if (!fp) return;
        fclose(fp);
    }
    {
        FILE* fp = fopen("b", "r");
        if (fp == nullptr) return;
        fclose(fp);
    }
    {
        FILE* fp = fopen("c", "r");
        if (fp != nullptr) {
            fclose(fp);
            return;
        }
    }
    {
        FILE* fp = fopen("d", "r");
        if (static_cast<void*>(fp) == nullptr) return;
        fclose(fp);
    }
    {
        FILE* fp = fopen("e", "r");
        if (static_cast<const void*>(fp) == nullptr) return;
        fclose(fp);
    }
    {
        FILE* fp = fopen("f", "r");
        if (!static_cast<const void*>(fp)) return;
        fclose(fp);
    }
    {
        FILE* fp = fopen("g", "r");
        if (static_cast<bool>(fp) == false) return;
        fclose(fp);
    }
    {
        FILE* const cfp = fopen("h", "r");
        if (!cfp) return;
        fclose(cfp);
    }
    {
        DerivedR33* dp = acquire_derived_r33();
        if (static_cast<BaseR33*>(dp) == nullptr) return;
        release_derived_r33(dp);
    }
    {
        unsigned int uh = acquire_u32_r33();
        if (uh == 0) return;
        release_u32_r33(uh);
    }
    {
        unsigned int uh = acquire_u32_r33();
        if (static_cast<unsigned long>(uh) == 0) return;
        release_u32_r33(uh);
    }
    {
        unsigned int uh = acquire_u32_r33();
        if (static_cast<long long>(uh) == 0) return;
        release_u32_r33(uh);
    }
}

}  // namespace

// ---------------------------------------------------------------------------
// Round 34 regressions:
// 1. Preserve resource identity only through value-preserving conversions
//    (initialization/assignment, release args, return/escape, lambdas,
//    aggregates, constructors, std::exchange, fdopen/dup2).
// 2. Refine every annotated output of a boolean acquisition call (direct
//    conditions, saved boolean guards, 3+ mixed outputs, struct fields,
//    partial invalidation, member methods, short-circuit conditions).
// ---------------------------------------------------------------------------

SAFECPP_ACQUIRE_RESOURCE("h64_r34") long acquire_h64_r34();
void release_h64_r34(SAFECPP_RELEASE_RESOURCE("h64_r34") long h);
void escape_u8_r34(SAFECPP_ESCAPE_RESOURCE("fd") unsigned char h);

bool acquire_pair_r34(SAFECPP_ACQUIRE_RESOURCE("fd") int* a,
                      SAFECPP_ACQUIRE_RESOURCE("fd") int* b);
bool acquire_triple_mixed_r34(int* meta,
                              SAFECPP_ACQUIRE_RESOURCE("fd") int* a,
                              int* flags,
                              SAFECPP_ACQUIRE_RESOURCE("FILE") FILE** f,
                              SAFECPP_ACQUIRE_RESOURCE("gpu") GpuHandle*& g);

struct PairFactoryR34 {
    bool acquire_pair(SAFECPP_ACQUIRE_RESOURCE("fd") int* a,
                      SAFECPP_ACQUIRE_RESOURCE("fd") int* b);
};

namespace {

unsigned char g_u8_r34 = 0;

struct NarrowBoxR34 {
    unsigned char fd;
};

struct NarrowCtorBoxR34 {
    unsigned char fd;
    NarrowCtorBoxR34(int f) : fd(f) {}
};

struct NarrowDmiBoxR34 {
    int fd = open("a", 0);
    unsigned char copy = fd;
};

struct NarrowRaiiR34 {
    unsigned char fd;
    NarrowRaiiR34(unsigned char f) : fd(f) {}
    ~NarrowRaiiR34() { close(fd); }
};

void bad_r34_narrowing_copy_and_release() {
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        unsigned char copy = fd;
        close(copy);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("b", 0);
        if (fd < 0) return;
        signed char copy = fd;
        close(copy);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("c", 0);
        if (fd < 0) return;
        short copy = fd;
        close(copy);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("d", 0);
        if (fd < 0) return;
        int copy = static_cast<unsigned char>(fd);
        close(copy);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("e", 0);
        if (fd < 0) return;
        int copy = static_cast<short>(fd);
        close(copy);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("f", 0);
        if (fd < 0) return;
        close(static_cast<unsigned char>(fd));
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("g", 0);
        if (fd < 0) return;
        close(static_cast<signed char>(fd));
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("h", 0);
        if (fd < 0) return;
        close(static_cast<short>(fd));
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("i", 0);
        if (fd < 0) return;
        float f = fd;
        close(f);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("j", 0);
        if (fd < 0) return;
        double d = fd;
        close(d);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("k", 0);
        if (fd < 0) return;
        bool b = fd;
        close(b);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("l", 0);
        if (fd < 0) return;
        unsigned int u = fd;
        close(u);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("m", 0);
        if (fd < 0) return;
        long wide = fd;
        short bad = wide;
        close(bad);
    }  // expected-warning {{resource handle leaked without release}}
    {
        long h = acquire_h64_r34();
        if (h < 0) return;
        int trunc = h;
        release_h64_r34(trunc);
    }  // expected-warning {{resource handle leaked without release}}
    {
        long h = acquire_h64_r34();
        if (h < 0) return;
        release_h64_r34(static_cast<int>(h));
    }  // expected-warning {{resource handle leaked without release}}
    {
        unsigned int uh = acquire_u32_r33();
        if (uh == 0) return;
        unsigned char trunc = uh;
        release_u32_r33(trunc);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("n", 0);
        if (fd < 0) return;
        close(static_cast<unsigned char>(std::exchange(fd, -1)));  // expected-warning {{resource handle leaked without release}}
    }
    {
        long h = acquire_h64_r34();
        if (h < 0) return;
        close(std::exchange(h, -1));  // expected-warning {{resource handle leaked without release}}
    }
}

void bad_r34_narrowing_direct_acquire_and_escape() {
    {
        unsigned char bad_fd = open("a", 0);  // expected-warning {{resource handle leaked without release}}
        close(bad_fd);
    }
    {
        int bad_fd = static_cast<unsigned char>(open("b", 0));  // expected-warning {{resource handle leaked without release}}
        close(bad_fd);
    }
    {
        close(static_cast<unsigned char>(open("c", 0)));  // expected-warning {{resource handle leaked without release}}
    }
    {
        float f = open("d", 0);  // expected-warning {{resource handle leaked without release}}
        (void)f;
    }
    {
        int fd = open("e", 0);
        if (fd < 0) return;
        g_u8_r34 = fd;
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("f", 0);
        if (fd < 0) return;
        escape_u8_r34(fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("g", 0);
        if (fd < 0) return;
        NarrowBoxR34 b{static_cast<unsigned char>(fd)};
        close(b.fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("h", 0);
        if (fd < 0) return;
        NarrowCtorBoxR34 b(fd);
        close(b.fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        NarrowDmiBoxR34 d;
        if (d.fd < 0) return;
        close(d.copy);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("i", 0);
        if (fd < 0) return;
        NarrowRaiiR34 r(fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("j", 0);
        if (fd < 0) return;
        unsigned char copy = 0;
        (void)std::exchange(copy, fd);
        close(copy);
    }  // expected-warning {{resource handle leaked without release}}
    {
        unsigned char copy = 0;
        (void)std::exchange(copy, open("k", 0));  // expected-warning {{resource handle leaked without release}}
        close(copy);
    }
    {
        int fd = open("l", 0);
        if (fd < 0) return;
        auto closer = [&fd] {
            unsigned char copy = fd;
            close(copy);
        };
        closer();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("m", 0);
        if (fd < 0) return;
        auto closer = [copy = static_cast<unsigned char>(fd)] {
            close(copy);
        };
        closer();
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("n", 0);
        if (fd < 0) return;
        FILE* fp = fdopen(static_cast<unsigned char>(fd), "r");
        if (!fp) return;  // expected-warning {{resource handle leaked without release}}
        fclose(fp);
    }  // expected-warning {{resource handle leaked without release}}
    {
        BaseR33* bp = acquire_base_r33();
        if (!bp) return;
        DerivedR33* dp = dynamic_cast<DerivedR33*>(bp);
        release_derived_r33(dp);
    }  // expected-warning {{resource handle leaked without release}}
    {
        FILE* fp = fopen("o", "r");
        if (!fp) return;
        uintptr_t_r33 u = reinterpret_cast<uintptr_t_r33>(fp);
        fclose(reinterpret_cast<FILE*>(u));
    }  // expected-warning {{resource handle leaked without release}}
}

unsigned char bad_r34_narrowing_return_implicit() {
    int fd = open("a", 0);
    if (fd < 0) return 0;
    return fd;  // expected-warning {{resource handle leaked without release}}
}

int bad_r34_narrowing_return_explicit() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    return static_cast<unsigned char>(fd);  // expected-warning {{resource handle leaked without release}}
}

unsigned char bad_r34_narrowing_return_cond(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return 0;
    return cond ? fd : 0;  // expected-warning {{resource handle leaked without release}}
}

void ok_r34_value_preserving_conversions() {
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        int fd2 = fd;
        close(fd2);
    }
    {
        int fd = open("b", 0);
        if (fd < 0) return;
        long wide = fd;
        close(wide);
    }
    {
        int fd = open("c", 0);
        if (fd < 0) return;
        long wide = fd;
        int fd2 = static_cast<int>(wide);
        close(fd2);
    }
    {
        long wide = open("d", 0);
        if (wide < 0) return;
        close(wide);
    }
    {
        int fd = open("e", 0);
        if (fd < 0) return;
        close(static_cast<long>(fd));
    }
    {
        close(static_cast<long>(open("f", 0)));
    }
    {
        long wide = open("g", 0);
        if (wide < 0) return;
        close(std::exchange(wide, -1));
    }
    {
        long wide = open("h", 0);
        if (wide < 0) return;
        FILE* fp = fdopen(wide, "r");
        if (!fp) {
            close(wide);
            return;
        }
        fclose(fp);
    }
    {
        FILE* fp = fopen("i", "r");
        if (!fp) return;
        void* vp = fp;
        fclose(static_cast<FILE*>(vp));
    }
    {
        void* p = alloc_mem_r24();
        if (!p) return;
        const void* cp = p;
        free_mem_r24(const_cast<void*>(cp));
    }
    {
        DerivedR33* dp = acquire_derived_r33();
        if (!dp) return;
        BaseR33* bp = dp;
        release_derived_r33(static_cast<DerivedR33*>(bp));
    }
    {
        unsigned int uh = acquire_u32_r33();
        if (uh == 0) return;
        unsigned long wide_u = uh;
        release_u32_r33(wide_u);
    }
    {
        unsigned int uh = acquire_u32_r33();
        if (uh == 0) return;
        long long wide_s = uh;
        release_u32_r33(static_cast<unsigned int>(wide_s));
    }
}

long ok_r34_widening_return() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    return fd;
}

int ok_r34_roundtrip_return() {
    long wide = open("a", 0);
    if (wide < 0) return -1;
    return wide;
}

// Multi-output boolean acquisition call regressions.
struct FdPairR34 {
    int a = -1;
    int b = -1;
};

int g_fd_r34 = -1;

void ok_r34_multi_output_bool_acquire(bool flag) {
    {
        int a = -1, b = -1;
        if (!acquire_pair_r34(&a, &b)) return;
        close(a);
        close(b);
    }
    {
        int a = -1, b = -1;
        if (acquire_pair_r34(&a, &b)) {
            close(a);
            close(b);
        }
    }
    {
        int a = -1, b = -1;
        if (acquire_pair_r34(&a, &b) == false) return;
        close(a);
        close(b);
    }
    {
        int a = -1, b = -1;
        bool ok = acquire_pair_r34(&a, &b);
        if (!ok) return;
        close(a);
        close(b);
    }
    {
        int a = -1, b = -1;
        bool fail = !acquire_pair_r34(&a, &b);
        if (fail) return;
        close(a);
        close(b);
    }
    {
        int a = -1, b = -1;
        bool ok = acquire_pair_r34(&a, &b);
        bool ok2 = ok;
        if (!ok2) return;
        close(a);
        close(b);
    }
    {
        int a = -1, b = -1;
        if (bool ok = acquire_pair_r34(&a, &b); !ok) return;
        close(a);
        close(b);
    }
    {
        int a = -1, b = -1;
        switch (static_cast<int>(acquire_pair_r34(&a, &b))) {
        case 0:
            return;
        case 1:
            close(a);
            close(b);
            break;
        }
    }
    {
        int meta = 0, a = -1, flags = 0;
        FILE* f = nullptr;
        GpuHandle* g = nullptr;
        if (!acquire_triple_mixed_r34(&meta, &a, &flags, &f, g)) return;
        close(a);
        fclose(f);
        release_gpu(g);
    }
    {
        FdPairR34 p;
        if (!acquire_pair_r34(&p.a, &p.b)) return;
        close(p.a);
        close(p.b);
    }
    {
        PairFactoryR34 fac;
        int a = -1, b = -1;
        if (!fac.acquire_pair(&a, &b)) return;
        close(a);
        close(b);
    }
    {
        int b = -1;
        if (!acquire_pair_r34(&g_fd_r34, &b)) return;
        close(b);
    }
    {
        int a = -1, b = -1;
        if (flag && !acquire_pair_r34(&a, &b)) return;
        if (flag) {
            close(a);
            close(b);
        } else {
            if (a >= 0) close(a);
            if (b >= 0) close(b);
        }
    }
    {
        int a = -1, b = -1;
        if (!acquire_pair_r34(&a, &b) || !flag) {
            if (a >= 0) close(a);
            if (b >= 0) close(b);
            return;
        }
        close(a);
        close(b);
    }
    {
        // Partial invalidation of saved bool guard: after `a` is closed and re-opened,
        // `ok` still guards `b` (no false leak on `b`) without clearing the new `a`.
        int a = -1, b = -1;
        bool ok = acquire_pair_r34(&a, &b);
        if (a >= 0) close(a);
        a = open("fresh", 0);
        if (a < 0) {
            if (ok) close(b);
            return;
        }
        if (!ok) {
            close(a);
            return;
        }
        close(a);
        close(b);
    }
}

void bad_r34_multi_output_bool_acquire_leaks() {
    {
        int a = -1;
        int b = -1;
        if (!acquire_pair_r34(&a, &b)) return;
        close(a);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int a = -1;
        int b = -1;
        if (!acquire_pair_r34(&a, &b)) return;
        close(b);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int a = -1;
        int b = -1;
        bool ok = acquire_pair_r34(&a, &b);
        if (!ok) return;
        close(a);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int a = -1;
        int b = -1;
        bool ok = acquire_pair_r34(&a, &b);
        if (!ok) return;
        close(b);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int meta = 0, a = -1, flags = 0;
        FILE* f = nullptr;
        GpuHandle* g = nullptr;
        if (!acquire_triple_mixed_r34(&meta, &a, &flags, &f, g)) return;
        close(a);
        fclose(f);
    }  // expected-warning {{resource handle leaked without release}}
    {
        FdPairR34 p;
        if (!acquire_pair_r34(&p.a, &p.b)) return;
        close(p.a);
    }  // expected-warning {{resource handle leaked without release}}
    {
        PairFactoryR34 fac;
        int a = -1;
        int b = -1;
        if (!fac.acquire_pair(&a, &b)) return;
        close(a);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int b = -1;
        if (!acquire_pair_r34(&g_fd_r34, &b)) return;
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Partial invalidation must NOT let `!ok` clear a freshly reassigned `a`.
        int a = -1;
        int b = -1;
        bool ok = acquire_pair_r34(&a, &b);
        if (a >= 0) close(a);
        a = open("fresh", 0);
        if (a < 0) {
            if (ok) close(b);
            return;
        }
        if (!ok) {
            return;  // expected-warning {{resource handle leaked without release}}
        }
        close(a);
        close(b);
    }
}

}  // namespace

// ---------------------------------------------------------------------------
// Round 35: Invalidate resource identity on value-changing compound assignments
// and increment/decrement operations (while preserving surviving aliases and
// consumed postfix inc/dec semantics)
// ---------------------------------------------------------------------------

[[clang::annotate("safecpp.acquire_resource:mem_r35")]] char* alloc_buf_r35(size_t n);
void free_buf_r35(void* p [[clang::annotate("safecpp.release_resource:mem_r35")]]);

struct FdHolderR35 {
    int fd;
};

struct OuterFdHolderR35 {
    FdHolderR35 inner;
};

struct CustomHandleR35 {
    int raw;
    CustomHandleR35& operator+=(int d);
    CustomHandleR35& operator^=(int m);
    CustomHandleR35& operator++();
    CustomHandleR35 operator++(int);
};

[[clang::annotate("safecpp.acquire_resource:custom_r35")]] CustomHandleR35 acquire_custom_r35();
void release_custom_r35(
    CustomHandleR35 h [[clang::annotate("safecpp.release_resource:custom_r35")]]);

enum EnumHandleR35 : int { kInvalidEnumR35 = -1 };
EnumHandleR35& operator^=(EnumHandleR35& h, int m);
EnumHandleR35& operator++(EnumHandleR35& h);

[[clang::annotate("safecpp.acquire_resource:enum_r35")]] EnumHandleR35 acquire_enum_r35();
void release_enum_r35(EnumHandleR35 h [[clang::annotate("safecpp.release_resource:enum_r35")]]);

namespace {

void bad_r35_scalar_compound_assign_leaks() {
    {
        // Exact Codex reproducer.
        int fd = open("a", 0);
        if (fd < 0) return;
        fd ^= 1;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        fd += 1;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        fd -= 1;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        fd *= 2;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        fd /= 2;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        fd %= 2;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        fd |= 1;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        fd &= ~1;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        fd <<= 1;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        fd >>= 1;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(fd);
    }
}

void bad_r35_scalar_inc_dec_and_nested_leaks() {
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        ++fd;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        fd++;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        --fd;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        fd--;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        close(++fd);  // expected-warning {{overwriting open resource handle leaks previous resource}}
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        close(fd += 1);  // expected-warning {{overwriting open resource handle leaks previous resource}}
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        int x = (fd ^= 1);  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(x);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        int orig = fd++;
        close(fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Surviving alias keeps ownership when `fd` mutates, so closing mutated `fd` leaks `orig`.
        int orig = open("a", 0);
        if (orig < 0) return;
        int fd = orig;
        fd ^= 1;
        close(fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        // Local reference mutation detaches the underlying handle.
        int fd = open("a", 0);
        if (fd < 0) return;
        int& r = fd;
        r ^= 1;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(fd);
    }
    {
        // Postfix ++ on a closed handle passed to close() catches double close.
        int fd = open("a", 0);
        if (fd < 0) return;
        close(fd);
        close(fd++);  // expected-warning {{double release/close of resource handle}}
    }
    {
        // Compound assignment on a closed handle reads the closed handle (use-after-close).
        int fd = open("a", 0);
        if (fd < 0) return;
        close(fd);
        fd ^= 1;  // expected-warning {{use of resource handle after close/release}}
    }
    {
        // Chained assignment through pre-increment still tracks the newly assigned handle.
        int fd = -1;
        (++fd) = open("b", 0);
    }  // expected-warning {{resource handle leaked without release}}
}

int bad_r35_return_preinc_leak() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    return ++fd;  // expected-warning {{overwriting open resource handle leaks previous resource}}
}

void bad_r35_pointer_member_cond_and_overloaded_leaks(bool cond) {
    {
        char* p = alloc_buf_r35(16);
        if (!p) return;
        p += 4;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        free_buf_r35(p);
    }
    {
        char* p = alloc_buf_r35(16);
        if (!p) return;
        ++p;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        free_buf_r35(p);
    }
    {
        char* p = alloc_buf_r35(16);
        if (!p) return;
        p++;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        free_buf_r35(p);
    }
    {
        FILE* f = fopen("a", "r");
        if (!f) return;
        f += 1;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        fclose(f);
    }
    {
        FdHolderR35 h{open("a", 0)};
        if (h.fd < 0) return;
        h.fd ^= 1;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(h.fd);
    }
    {
        OuterFdHolderR35 o{{open("a", 0)}};
        if (o.inner.fd < 0) return;
        ++o.inner.fd;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(o.inner.fd);
    }
    {
        int fd1 = open("a", 0);
        if (fd1 < 0) return;
        int fd2 = open("b", 0);
        if (fd2 < 0) {
            close(fd1);
            return;
        }
        (cond ? fd1 : fd2) ^= 1;  // expected-warning 2 {{overwriting open resource handle leaks previous resource}}
        close(fd1);
        close(fd2);
    }
    {
        int fd1 = open("a", 0);
        if (fd1 < 0) return;
        int fd2 = -1;
        (cond ? fd1 : fd2) ^= 1;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(fd1);
    }
    {
        // Conditional lvalue over two aliased variables: mutating fd2 on !cond leaks fd1.
        int fd1 = open("a", 0);
        if (fd1 < 0) return;
        int fd2 = fd1;
        (cond ? fd1 : fd2) ^= 1;
        close(fd2);
    }  // expected-warning {{resource handle leaked without release}}
    {
        FdHolderR35 h1{open("a", 0)};
        if (h1.fd < 0) return;
        FdHolderR35 h2{open("b", 0)};
        if (h2.fd < 0) {
            close(h1.fd);
            return;
        }
        (cond ? h1 : h2).fd ^= 1;  // expected-warning 2 {{overwriting open resource handle leaks previous resource}}
        close(h1.fd);
        close(h2.fd);
    }
    {
        CustomHandleR35 h = acquire_custom_r35();
        h += 1;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        release_custom_r35(h);
    }
    {
        CustomHandleR35 h = acquire_custom_r35();
        ++h;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        release_custom_r35(h);
    }
    {
        CustomHandleR35 h = acquire_custom_r35();
        h++;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        release_custom_r35(h);
    }
    {
        CustomHandleR35 h = acquire_custom_r35();
        release_custom_r35(h);
        CustomHandleR35 x = h++;  // expected-warning {{use of resource handle after close/release}}
        (void)x;
    }
    {
        CustomHandleR35 h = acquire_custom_r35();
        release_custom_r35(h);
        release_custom_r35(h++);  // expected-warning {{double release/close of resource handle}}
    }
    {
        EnumHandleR35 eh = acquire_enum_r35();
        eh ^= 1;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        release_enum_r35(eh);
    }
    {
        EnumHandleR35 eh = acquire_enum_r35();
        ++eh;  // expected-warning {{overwriting open resource handle leaks previous resource}}
        release_enum_r35(eh);
    }
}

void good_r35_surviving_aliases_and_safe_mutations(bool cond) {
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        int orig = fd;
        fd ^= 1;
        close(orig);
    }
    {
        int orig = open("a", 0);
        if (orig < 0) return;
        int fd = orig;
        ++fd;
        close(orig);
    }
    {
        char* p = alloc_buf_r35(16);
        if (!p) return;
        void* orig = p;
        p += 4;
        free_buf_r35(orig);
    }
    {
        char* orig = alloc_buf_r35(16);
        if (!orig) return;
        char* p = orig;
        ++p;
        free_buf_r35(orig);
    }
    {
        FILE* f = fopen("a", "r");
        if (!f) return;
        FILE* orig = f;
        ++f;
        fclose(orig);
    }
    {
        FdHolderR35 h{open("a", 0)};
        if (h.fd < 0) return;
        int orig = h.fd;
        h.fd ^= 1;
        close(orig);
    }
    {
        CustomHandleR35 h = acquire_custom_r35();
        CustomHandleR35 orig = h;
        h += 1;
        release_custom_r35(orig);
    }
    {
        EnumHandleR35 eh = acquire_enum_r35();
        EnumHandleR35 orig = eh;
        eh ^= 1;
        release_enum_r35(orig);
    }
    {
        // Mutating an invalid (`fd < 0`) handle is warning-free.
        int fd = open("a", 0);
        if (fd < 0) {
            fd ^= 1;
            ++fd;
            return;
        }
        close(fd);
    }
    {
        // Reusing a reset handle slot after close() is warning-free.
        int fd = open("a", 0);
        if (fd >= 0) {
            close(fd);
            fd = -1;
        }
        fd ^= 1;
    }
    {
        // Conditional lvalue guarded so only the invalid/unowned slot is mutated.
        int fd1 = open("a", 0);
        int fd2 = -1;
        (fd1 < 0 ? fd1 : fd2) ^= 1;
        if (fd1 >= 0) close(fd1);
    }
    {
        // Conditional lvalue over aliases with a third surviving alias closed.
        int orig = open("a", 0);
        if (orig < 0) return;
        int fd1 = orig;
        int fd2 = orig;
        (cond ? fd1 : fd2) ^= 1;
        close(orig);
    }
    {
        // Consumed postfix inc/dec passes the original handle before mutation.
        int fd = open("a", 0);
        if (fd < 0) return;
        close(fd++);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        int orig = fd++;
        close(orig);
    }
    {
        char* p = alloc_buf_r35(16);
        if (!p) return;
        free_buf_r35(p++);
    }
    {
        CustomHandleR35 h = acquire_custom_r35();
        release_custom_r35(h++);
    }
    {
        CustomHandleR35 h = acquire_custom_r35();
        CustomHandleR35 orig = h++;
        release_custom_r35(orig);
    }
    {
        // No-op identity compound assignments preserve handle identity.
        int fd = open("a", 0);
        if (fd < 0) return;
        fd += 0;
        fd -= 0;
        fd |= 0;
        fd ^= 0;
        fd <<= 0;
        fd >>= 0;
        fd *= 1;
        fd /= 1;
        close(fd);
    }
    {
        char* p = alloc_buf_r35(16);
        if (!p) return;
        p += 0;
        p -= 0;
        free_buf_r35(p);
    }
    {
        // Normal non-resource arithmetic stays warning-free.
        int n = 0;
        n ^= 1;
        n += 2;
        ++n;
        n--;
        (void)n;
    }
}

int good_r35_return_postinc() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    return fd++;
}

int good_r35_return_cond_postinc(bool cond) {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    if (cond) return fd++;
    close(fd);
    return -1;
}

void good_r35_borrowed_param_mutation(int fd, char* p) {
    fd ^= 1;
    ++fd;
    p += 4;
    ++p;
    (void)fd;
    (void)p;
}

// ---------------------------------------------------------------------------
// Round 36 regression tests:
// Bit-field representable width and signedness checks across assignments,
// aggregate/designated/parenthesized/constructor/DMI initializers, escapes,
// returns, std::exchange, lambdas, and validity guards.
// ---------------------------------------------------------------------------

struct NarrowBfR36 {
    int fd : 8;
};

struct NarrowBf31R36 {
    int fd : 31;
};

struct NarrowBfU8R36 {
    unsigned fd : 8;
};

struct NarrowBfU32R36 {
    unsigned fd : 32;
};

struct NarrowBf64R36 {
    long h : 32;
};

struct OverwideBfR36 {
    int h : 64;  // expected-warning {{width of bit-field 'h' (64 bits) exceeds the width of its type}}
};

struct NarrowBfCtorR36 {
    int fd : 8;
    NarrowBfCtorR36(int f) : fd(f) {}
};

struct NarrowBfBodyCtorR36 {
    int fd : 8;
    NarrowBfBodyCtorR36(int f) { fd = f; }
};

volatile int g_side_effect_r36 = 0;
void side_effect_r36() { g_side_effect_r36 = 1; }

struct NarrowBfNonEmptyInitCtorR36 {
    int fd : 8;
    NarrowBfNonEmptyInitCtorR36(int f) : fd(f) { side_effect_r36(); }
};

struct NarrowBfDelegatingNonEmptyCtorR36 : NarrowBfNonEmptyInitCtorR36 {
    NarrowBfDelegatingNonEmptyCtorR36(int f) : NarrowBfNonEmptyInitCtorR36(f) {
        side_effect_r36();
    }
};

struct FullBfNonEmptyInitCtorR36 {
    int fd : 32;
    FullBfNonEmptyInitCtorR36(int f) : fd(f) { side_effect_r36(); }
};

struct NarrowBfDmiR36 {
    int fd : 8 = open("a", 0);
};

struct NarrowBfDmiCopyR36 {
    int fd = open("a", 0);
    int copy : 8 = fd;
};

struct NarrowBfRaiiR36 {
    int fd : 8;
    ~NarrowBfRaiiR36() { close(fd); }
};

struct PairNarrowBfR36 {
    int a;
    int b : 8;
};

struct FullBfR36 {
    int fd : 32;
};

struct FullBfCtorR36 {
    int fd : 32;
    FullBfCtorR36(int f) : fd(f) {}
};

struct FullBfDmiR36 {
    int fd : 32 = open("a", 0);
};

struct WideBfR36 {
    long long fd : 40;
};

struct FullBf64R36 {
    long h : 64;
};

struct FullBfU32R36 {
    unsigned fd : 32;
};

template <int Bits>
struct TplBfR36 {
    int fd : Bits;
};

struct OuterNarrowBfR36 {
    NarrowBfR36 inner;
};

struct DerivedNarrowBfR36 : NarrowBfR36 {
    int tag;
};

union UnionNarrowBfR36 {
    int fd : 8;
};

struct PaddedNarrowBfR36 {
    int : 4;
    int fd : 8;
};

struct NarrowEnumBfR36 {
    EnumHandleR35 h : 8;
};

struct FullEnumBfR36 {
    EnumHandleR35 h : 32;
};

NarrowBfR36 g_narrow_bf_r36{};
FullBfR36 g_full_bf_r36{};

void bad_r36_narrow_bitfield_leaks(NarrowBfR36* out_narrow) {
    // Exact Codex reproducer.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfR36 h{};
        h.fd = fd;
        close(h.fd);
    }  // expected-warning {{resource handle leaked without release}}
    // Aggregate initialization.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfR36 h{fd};
        close(h.fd);
    }  // expected-warning {{resource handle leaked without release}}
    // Designated initialization.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfR36 h{.fd = fd};
        close(h.fd);
    }  // expected-warning {{resource handle leaked without release}}
    // Parenthesized aggregate initialization (C++20).
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfR36 h(fd);
        close(h.fd);
    }  // expected-warning {{resource handle leaked without release}}
    // Aggregate assignment.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfR36 h{};
        h = NarrowBfR36{fd};
        close(h.fd);
    }  // expected-warning {{resource handle leaked without release}}
    // Constructor member initializer.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfCtorR36 h(fd);
        close(h.fd);
    }  // expected-warning {{resource handle leaked without release}}
    // Constructor body assignment.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfBodyCtorR36 h(fd);
        close(h.fd);
    }  // expected-warning {{resource handle leaked without release}}
    // Direct acquisition into narrow bit-field (assignment, aggregate, designated, ctor, DMI).
    {
        NarrowBfR36 h{};
        h.fd = open("a", 0);  // expected-warning {{resource handle leaked without release}}
        close(h.fd);
    }
    {
        NarrowBfR36 h{open("a", 0)};  // expected-warning {{resource handle leaked without release}}
        close(h.fd);
    }
    {
        NarrowBfR36 h{.fd = open("a", 0)};  // expected-warning {{resource handle leaked without release}}
        close(h.fd);
    }
    {
        NarrowBfCtorR36 h(open("a", 0));
        close(h.fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        NarrowBfDmiR36 h{};  // expected-warning {{resource handle leaked without release}}
        close(h.fd);
    }
    {
        NarrowBfDmiR36 h;  // expected-warning {{resource handle leaked without release}}
        close(h.fd);
    }
    {
        NarrowBfDmiCopyR36 d{};
        if (d.fd < 0) return;
        close(d.copy);
    }  // expected-warning {{resource handle leaked without release}}
    // std::exchange into narrow bit-field.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfR36 h{};
        h.fd = std::exchange(fd, -1);  // expected-warning {{resource handle leaked without release}}
        close(h.fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfR36 h{std::exchange(fd, -1)};  // expected-warning {{resource handle leaked without release}}
        close(h.fd);
    }
    // Unsigned narrow, sign-changing full-width unsigned, 31-bit signed, 32-bit for 64-bit handle.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfU8R36 h{};
        h.fd = fd;
        close(h.fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfU32R36 h{};
        h.fd = fd;
        close(h.fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBf31R36 h{};
        h.fd = fd;
        close(h.fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        long h64 = acquire_h64_r34();
        if (h64 < 0) return;
        NarrowBf64R36 box{};
        box.h = h64;
        release_h64_r34(box.h);
    }  // expected-warning {{resource handle leaked without release}}
    {
        long h64 = acquire_h64_r34();
        if (h64 < 0) return;
        OverwideBfR36 box{};
        box.h = h64;
        release_h64_r34(box.h);
    }  // expected-warning {{resource handle leaked without release}}
    // Unsigned 32-bit handle into signed 32-bit bit-field (sign-changing).
    {
        unsigned int uh = acquire_u32_r33();
        if (uh == 0) return;
        FullBfR36 h{};
        h.fd = uh;
        release_u32_r33(h.fd);
    }  // expected-warning {{resource handle leaked without release}}
    // Escaping global / pointer narrow bit-field.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        g_narrow_bf_r36.fd = fd;
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        if (out_narrow) out_narrow->fd = fd;
    }  // expected-warning {{resource handle leaked without release}}
    // RAII aggregate with narrow bit-field.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfRaiiR36 r{fd};
    }  // expected-warning {{resource handle leaked without release}}
    // Lambda closing narrow bit-field copy.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        auto closer = [&fd] {
            NarrowBfR36 h{};
            h.fd = fd;
            close(h.fd);
        };
        closer();
    }  // expected-warning {{resource handle leaked without release}}
    // Validity guard through narrow bit-field assignment.
    {
        int fd = open("a", 0);
        NarrowBfR36 h{};
        if ((h.fd = fd) < 0) return;  // expected-warning {{resource handle leaked without release}}
        close(fd);
    }
    // Cross-self-read aggregate reassignment into narrow bit-field (with surviving alias vs sole owner).
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        PairNarrowBfR36 p{fd, -1};
        p = PairNarrowBfR36{-1, p.a};
        close(p.b);
    }  // expected-warning {{resource handle leaked without release}}
    {
        PairNarrowBfR36 p{open("a", 0), -1};
        if (p.a < 0) return;
        p = PairNarrowBfR36{-1, p.a};  // expected-warning {{overwriting open resource handle leaks previous resource}}
        close(p.b);
    }
    // Chained assignment through local and escaping narrow bit-fields.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfR36 h{};
        int fd2 = (h.fd = fd);
        close(fd2);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        int fd2 = (g_narrow_bf_r36.fd = fd);
        close(fd2);
    }  // expected-warning {{resource handle leaked without release}}
    {
        NarrowBfR36 h{};
        int fd2 = (h.fd = open("a", 0));  // expected-warning {{resource handle leaked without release}}
        close(fd2);
    }
    // Direct acquire into non-empty ctor (body-assign, member-init, derived/delegating).
    {
        NarrowBfBodyCtorR36 h(open("a", 0));  // expected-warning {{resource handle leaked without release}}
        close(h.fd);
    }
    {
        NarrowBfNonEmptyInitCtorR36 h(open("a", 0));  // expected-warning {{resource handle leaked without release}}
        close(h.fd);
    }
    {
        NarrowBfDelegatingNonEmptyCtorR36 h(open("a", 0));  // expected-warning {{resource handle leaked without release}}
        close(h.fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfNonEmptyInitCtorR36 h(fd);
        close(h.fd);
    }  // expected-warning {{resource handle leaked without release}}
    // Template, nested, derived, union, unnamed-padding, and enum narrow bit-fields.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        TplBfR36<8> h{};
        h.fd = fd;
        close(h.fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        OuterNarrowBfR36 o{{fd}};
        close(o.inner.fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        DerivedNarrowBfR36 d{{fd}, 0};
        close(d.fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        UnionNarrowBfR36 u{fd};
        close(u.fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        PaddedNarrowBfR36 p{fd};
        close(p.fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        PaddedNarrowBfR36 p{open("a", 0)};  // expected-warning {{resource handle leaked without release}}
        close(p.fd);
    }
    {
        EnumHandleR35 eh = acquire_enum_r35();
        NarrowEnumBfR36 box{};
        box.h = eh;
        release_enum_r35(box.h);
    }  // expected-warning {{resource handle leaked without release}}
    // std::exchange of aggregate containing narrow bit-field.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfR36 h{};
        (void)std::exchange(h, NarrowBfR36{fd});
        close(h.fd);
    }  // expected-warning {{resource handle leaked without release}}
    {
        NarrowBfR36 h{};
        (void)std::exchange(h, NarrowBfR36{open("a", 0)});  // expected-warning {{resource handle leaked without release}}
        close(h.fd);
    }
    // Wide bit-field copied into narrow bit-field still loses identity.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        WideBfR36 wide{fd};
        NarrowBfR36 narrow{};
        narrow.fd = wide.fd;
        close(narrow.fd);
    }  // expected-warning {{resource handle leaked without release}}
}

NarrowBfR36 bad_r36_return_narrow_bf_agg() {
    int fd = open("a", 0);
    if (fd < 0) return NarrowBfR36{-1};
    return NarrowBfR36{fd};  // expected-warning {{resource handle leaked without release}}
}

NarrowBfCtorR36 bad_r36_return_narrow_bf_ctor() {
    int fd = open("a", 0);
    if (fd < 0) return NarrowBfCtorR36(-1);
    return NarrowBfCtorR36(fd);  // expected-warning {{resource handle leaked without release}}
}

NarrowBfNonEmptyInitCtorR36 bad_r36_return_narrow_bf_nonempty_init_ctor() {
    int fd = open("a", 0);
    if (fd < 0) return NarrowBfNonEmptyInitCtorR36(-1);
    return NarrowBfNonEmptyInitCtorR36(fd);  // expected-warning {{resource handle leaked without release}}
}

NarrowBfBodyCtorR36 bad_r36_return_narrow_bf_body_ctor() {
    int fd = open("a", 0);
    if (fd < 0) return NarrowBfBodyCtorR36(-1);
    return NarrowBfBodyCtorR36(fd);  // expected-warning {{resource handle leaked without release}}
}

NarrowBfDelegatingNonEmptyCtorR36 bad_r36_return_narrow_bf_delegating_ctor() {
    int fd = open("a", 0);
    if (fd < 0) return NarrowBfDelegatingNonEmptyCtorR36(-1);
    return NarrowBfDelegatingNonEmptyCtorR36(fd);  // expected-warning {{resource handle leaked without release}}
}

NarrowBfNonEmptyInitCtorR36 bad_r36_return_cond_narrow_bf_nonempty_ctor(bool cond) {
    int fd1 = open("a", 0);
    if (fd1 < 0) return NarrowBfNonEmptyInitCtorR36(-1);
    int fd2 = open("b", 0);
    if (fd2 < 0) {
        close(fd1);
        return NarrowBfNonEmptyInitCtorR36(-1);
    }
    return NarrowBfNonEmptyInitCtorR36(cond ? fd1 : fd2);  // expected-warning 2 {{resource handle leaked without release}}
}

void good_r36_preserving_bitfields() {
    // Full-width signed 32-bit bit-field preserves all int descriptors.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        FullBfR36 h{};
        h.fd = fd;
        close(h.fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        FullBfR36 h{fd};
        close(h.fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        FullBfR36 h{.fd = fd};
        close(h.fd);
    }
    {
        FullBfR36 h{};
        h.fd = open("a", 0);
        if (h.fd < 0) return;
        close(h.fd);
    }
    {
        FullBfR36 h{open("a", 0)};
        if (h.fd < 0) return;
        close(h.fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        FullBfR36 h{};
        h.fd = std::exchange(fd, -1);
        close(h.fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        FullBfCtorR36 h(fd);
        close(h.fd);
    }
    {
        FullBfDmiR36 h{};
        if (h.fd < 0) return;
        close(h.fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        g_full_bf_r36.fd = fd;
    }
    // Wider 40-bit signed bit-field preserves 32-bit int and unsigned int handles.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        WideBfR36 h{};
        h.fd = fd;
        close(h.fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        WideBfR36 h{fd};
        close(h.fd);
    }
    {
        WideBfR36 h{};
        h.fd = open("a", 0);
        if (h.fd < 0) return;
        close(h.fd);
    }
    {
        WideBfR36 h{open("a", 0)};
        if (h.fd < 0) return;
        close(h.fd);
    }
    {
        long wide = open("a", 0);
        if (wide < 0) return;
        WideBfR36 h{};
        h.fd = std::exchange(wide, -1);
        close(h.fd);
    }
    {
        unsigned int uh = acquire_u32_r33();
        if (uh == 0) return;
        WideBfR36 h{};
        h.fd = uh;
        release_u32_r33(h.fd);
    }
    // Full-width 64-bit signed and 32-bit unsigned bit-fields.
    {
        long h64 = acquire_h64_r34();
        if (h64 < 0) return;
        FullBf64R36 box{};
        box.h = h64;
        release_h64_r34(box.h);
    }
    {
        unsigned int uh = acquire_u32_r33();
        if (uh == 0) return;
        FullBfU32R36 h{};
        h.fd = uh;
        release_u32_r33(h.fd);
    }
    // Narrow bit-field with surviving original handle properly closed stays warning-free.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfR36 h{};
        h.fd = fd;
        close(fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfR36 h{fd};
        close(fd);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfCtorR36 h(fd);
        close(fd);
    }
    // Template full-width, full-width enum, and wide->full bit-field round-trip stay warning-free.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        TplBfR36<32> h{};
        h.fd = fd;
        close(h.fd);
    }
    {
        EnumHandleR35 eh = acquire_enum_r35();
        FullEnumBfR36 box{};
        box.h = eh;
        release_enum_r35(box.h);
    }
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        WideBfR36 wide{fd};
        FullBfR36 full{};
        full.fd = wide.fd;
        close(full.fd);
    }
}

FullBfR36 good_r36_return_full_bf_agg() {
    int fd = open("a", 0);
    if (fd < 0) return FullBfR36{-1};
    return FullBfR36{fd};
}

FullBfNonEmptyInitCtorR36 good_r36_return_full_bf_nonempty_ctor() {
    int fd = open("a", 0);
    if (fd < 0) return FullBfNonEmptyInitCtorR36(-1);
    return FullBfNonEmptyInitCtorR36(fd);
}

void good_r36_full_bf_nonempty_ctor_direct() {
    FullBfNonEmptyInitCtorR36 h(open("a", 0));
    if (h.fd < 0) return;
    close(h.fd);
}

}  // namespace

// ===========================================================================
// Round 37 regressions: check wrapped handles (std::move / std::forward /
// std::as_const / std::move_if_noexcept / std::forward_like) when consumed by
// enclosing value conversions or ordinary function/operator arguments, while
// keeping bare reference binding, validity comparisons, discarded expressions,
// and overwrite/rebind/out-param idioms warning-free.
// ===========================================================================

int side_effect_r37();
size_t fread_r37(void* ptr, size_t size, size_t nmemb, FILE* stream);
void use_cref_r37(const int& fd);
void use_rref_r37(int&& fd);
void use_lref_r37(int& fd);
void take_ptr_r37(int* p);
void out_acquire_r37(SAFECPP_ACQUIRE_RESOURCE("fd") int& out);

struct HolderR37 {
    int fd;
};

struct CustomHandleR37 {
    int raw;
    void ping() const;
};
SAFECPP_ACQUIRE_RESOURCE("custom_r37") CustomHandleR37 acquire_custom_r37();
void release_custom_r37(SAFECPP_RELEASE_RESOURCE("custom_r37") CustomHandleR37 h);
void use_custom_val_r37(CustomHandleR37 h);
void use_custom_cref_r37(const CustomHandleR37& h);
void use_custom_rref_r37(CustomHandleR37&& h);

struct DmiMoveConsumeR37 {
    int a = open("a", 0);
    int b = (close(a), static_cast<int>(read(std::move(a), nullptr, 0)));
};

struct DmiMoveCopyR37 {
    int a = open("a", 0);
    int b = (close(a), 0);
    int c = std::move(a);
};

int g_fd_r37 = -1;
short g_short_r37 = -1;

struct NarrowBfR37 {
    int fd : 8;
};

struct CtorMemInitUacR37 {
    int a, b;
    CtorMemInitUacR37()
        : a(open("a", 0)), b((a >= 0 ? (close(a), static_cast<int>(read(std::move(a), nullptr, 0))) : 0)) {}
};

struct CtorMemInitOkCmpR37 {
    int a, b;
    CtorMemInitOkCmpR37()
        : a(open("a", 0)), b((a >= 0 ? (close(a), (std::move(a) < 0 ? 1 : 0)) : 0)) {}
};

struct CtorMemInitOkOpenR37 {
    int a, b;
    CtorMemInitOkOpenR37()
        : a(open("a", 0)), b((a >= 0 ? static_cast<int>(read(std::move(a), nullptr, 0)) : 0)) {}
};

int bad_r37_return_moved_closed_fd() {
    int fd = open("a", 0);
    if (fd < 0) return -1;
    close(fd);
    return std::move(fd);  // expected-warning {{use of resource handle after close/release}}
}

void bad_r37_wrapped_handle_use_after_close(bool cond) {
    // Exact Codex reproducer and wrapper variants.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        close(fd);
        read(std::move(fd), nullptr, 0);  // expected-warning {{use of resource handle after close/release}}
        read(std::forward<int>(fd), nullptr, 0);  // expected-warning {{use of resource handle after close/release}}
        read(std::as_const(fd), nullptr, 0);  // expected-warning {{use of resource handle after close/release}}
        read(std::move_if_noexcept(fd), nullptr, 0);  // expected-warning {{use of resource handle after close/release}}
        read(std::forward_like<int>(fd), nullptr, 0);  // expected-warning {{use of resource handle after close/release}}
        read(std::move(std::as_const(fd)), nullptr, 0);  // expected-warning {{use of resource handle after close/release}}
        read(std::ref(fd).get(), nullptr, 0);  // expected-warning {{use of resource handle after close/release}}
        read((side_effect_r37(), std::move(fd)), nullptr, 0);  // expected-warning {{use of resource handle after close/release}}
        read(std::move((side_effect_r37(), fd)), nullptr, 0);  // expected-warning {{use of resource handle after close/release}}
        use_cref_r37(std::as_const(fd));  // expected-warning {{use of resource handle after close/release}}
        use_rref_r37(std::move(fd));  // expected-warning {{use of resource handle after close/release}}
        use_lref_r37(std::forward<int&>(fd));  // expected-warning {{use of resource handle after close/release}}
        int copy = std::move(fd);  // expected-warning {{use of resource handle after close/release}}
        short narrow = std::move(fd);  // expected-warning {{use of resource handle after close/release}}
        int arith = std::move(fd) + 1;  // expected-warning {{use of resource handle after close/release}}
        (void)(std::move(fd) + 1);  // expected-warning {{use of resource handle after close/release}}
        HolderR37 box{std::move(fd)};  // expected-warning {{use of resource handle after close/release}}
        (void)copy;
        (void)narrow;
        (void)arith;
        (void)box;
        dup2(std::move(fd), 1);  // expected-warning {{use of resource handle after close/release}}
        close(std::move(fd));  // expected-warning {{double release/close of resource handle}}
    }
    // Pointer handle passed by value or dereferenced through wrappers.
    {
        FILE* fp = fopen("a", "r");
        if (!fp) return;
        fclose(fp);
        char buf[4];
        fread_r37(buf, 1, 1, std::move(fp));  // expected-warning {{use of resource handle after close/release}}
        (void)fgetc(std::as_const(fp));  // expected-warning {{use of resource handle after close/release}}
        (void)(*std::move(fp));  // expected-warning {{use of resource handle after close/release}}
        (void)(std::move(fp)->dummy);  // expected-warning {{use of resource handle after close/release}}
        (void)(std::move(fp)[0]);  // expected-warning {{use of resource handle after close/release}}
        (void)((side_effect_r37(), std::move(fp))->dummy);  // expected-warning {{use of resource handle after close/release}}
    }
    // Conditional expressions consuming wrapped closed handle.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        int fd2 = open("b", 0);
        if (fd2 < 0) {
            close(fd);
            return;
        }
        close(fd);
        read(cond ? std::move(fd) : fd2, nullptr, 0);  // expected-warning {{use of resource handle after close/release}}
        read(cond ? std::move(fd) : std::move(fd2), nullptr, 0);  // expected-warning {{use of resource handle after close/release}}
        int c = cond ? std::move(fd) : fd2;  // expected-warning {{use of resource handle after close/release}}
        (void)c;
        close(fd2);
    }
    // Member handle wrapped in std::move.
    {
        HolderR37 h{open("a", 0)};
        if (h.fd < 0) return;
        close(h.fd);
        read(std::move(h.fd), nullptr, 0);  // expected-warning {{use of resource handle after close/release}}
        read(std::move(h).fd, nullptr, 0);  // expected-warning {{use of resource handle after close/release}}
    }
    // Custom struct handle consumed via wrappers.
    {
        CustomHandleR37 ch = acquire_custom_r37();
        release_custom_r37(ch);
        use_custom_val_r37(std::move(ch));  // expected-warning {{use of resource handle after close/release}}
        use_custom_cref_r37(std::as_const(ch));  // expected-warning {{use of resource handle after close/release}}
        use_custom_rref_r37(std::move(ch));  // expected-warning {{use of resource handle after close/release}}
        std::move(ch).ping();  // expected-warning {{use of resource handle after close/release}}
    }
    // Inline DMI evaluation consuming wrapped closed field.
    {
        DmiMoveConsumeR37 d1{};  // expected-warning {{use of resource handle after close/release}}
        DmiMoveCopyR37 d2{};  // expected-warning {{use of resource handle after close/release}}
        (void)d1;
        (void)d2;
    }
    // Narrow bit-field assignment/init from closed handle (wrapped or direct).
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        close(fd);
        NarrowBfR37 h{};
        h.fd = std::move(fd);  // expected-warning {{use of resource handle after close/release}}
        h.fd = fd;  // expected-warning {{use of resource handle after close/release}}
        h.fd = static_cast<int>(std::move(fd));  // expected-warning {{use of resource handle after close/release}}
        NarrowBfR37 h2{std::move(fd)};  // expected-warning {{use of resource handle after close/release}}
        (void)h;
        (void)h2;
    }
    // Constructor member-initializer list consuming wrapped closed field.
    {
        CtorMemInitUacR37 s{};  // expected-warning {{use of resource handle after close/release}}
        (void)s;
    }
    // Explicit value-preserving and narrowing casts of wrapped closed handle emit a single UAC.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        close(fd);
        long wide = static_cast<long>(std::move(fd));  // expected-warning {{use of resource handle after close/release}}
        long wide2 = static_cast<long>(std::move(std::as_const(fd)));  // expected-warning {{use of resource handle after close/release}}
        long wide3 = 0;
        wide3 = static_cast<long>(std::move(fd));  // expected-warning {{use of resource handle after close/release}}
        short narrow = static_cast<short>(std::move(fd));  // expected-warning {{use of resource handle after close/release}}
        g_fd_r37 = static_cast<int>(std::move(fd));  // expected-warning {{use of resource handle after close/release}}
        g_short_r37 = static_cast<int>(std::move(fd));  // expected-warning {{use of resource handle after close/release}}
        double dbl = static_cast<long>(std::move(fd));  // expected-warning {{use of resource handle after close/release}}
        (void)wide;
        (void)wide2;
        (void)wide3;
        (void)narrow;
        (void)dbl;
    }
}

void good_r37_wrapped_handle_exempt_idioms(bool cond) {
    // Bare reference bindings, validity comparisons, discarded expressions, out-params,
    // overwrites, std::swap, std::exchange, and open-handle reads stay warning-free.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        close(fd);

        auto&& r1 = std::move(fd);
        const auto& cr1 = std::as_const(fd);
        int& r2 = std::forward<int&>(fd);
        auto&& r3 = cond ? std::move(fd) : std::move(fd);
        (void)r1;
        (void)cr1;
        (void)r2;
        (void)r3;

        if (std::move(fd) < 0) {}
        if (std::forward<int>(fd) == -1) {}
        if (std::as_const(fd) >= 0) {}
        if ((cond ? std::move(fd) : std::move(fd)) < 0) {}
        (void)std::move(fd);
        (void)std::as_const(fd);

        take_ptr_r37(&std::forward<int&>(fd));
        out_acquire_r37(std::forward<int&>(fd));
        close(fd);

        fd = open("b", 0);
        if (fd >= 0) {
            read(std::move(fd), nullptr, 0);
            close(fd);
        }

        std::forward<int&>(fd) = open("c", 0);
        if (fd >= 0) {
            read(std::as_const(fd), nullptr, 0);
            close(std::move(fd));
        }

        int fd_open = open("d", 0);
        if (fd_open >= 0) {
            // Discarded closed handle on comma LHS does not poison open RHS.
            read(((void)std::move(fd), fd_open), nullptr, 0);
            std::swap(std::forward<int&>(fd), fd_open);
            close(fd);
        }

        (void)std::exchange(std::forward<int&>(fd), open("e", 0));
        if (fd >= 0) close(fd);
    }
    // Pointer handle validity comparisons and boolean conversions.
    {
        FILE* fp = fopen("a", "r");
        if (!fp) return;
        fclose(fp);
        if (std::as_const(fp) == nullptr) {}
        if (!std::move(fp)) {}
        if (std::move(fp)) {}
        bool b1 = static_cast<bool>(std::move(fp));
        bool b2 = std::move(fp);
        (void)b1;
        (void)b2;
    }
    // Conditional branch closing a different fd than the moved open fd stays warning-free.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        int fd2 = open("b", 0);
        if (fd2 < 0) {
            close(fd);
            return;
        }
        read(cond ? (close(fd), std::move(fd2)) : (close(fd), std::move(fd2)), nullptr, 0);
        close(fd2);
    }
    // Narrow bit-field assigned from open wrapped handle (original properly closed) stays clean.
    {
        int fd = open("a", 0);
        if (fd < 0) return;
        NarrowBfR37 h{};
        h.fd = std::move(fd);
        close(fd);
        (void)h;
    }
    // Constructor member-initializer list with comparison or open wrapped handle stays clean.
    {
        CtorMemInitOkCmpR37 s1{};
        (void)s1;
        CtorMemInitOkOpenR37 s2{};
        if (s2.a >= 0) close(s2.a);
    }
}
