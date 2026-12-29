struct Win64Destructor {
    int value;
    ~Win64Destructor() noexcept;
};
struct Win64MemberOwner { Win64Destructor member; };
struct Win64Trivial { int value; };

extern char* escaped;
extern Win64Destructor make_win64_destructor();
extern void win64_sink() __attribute__((ms_abi));
extern void sysv_sink() __attribute__((sysv_abi));

void bad_win64_automatic_destructor() {  // expected-warning {{stack frame size of 'bad_win64_automatic_destructor' (16404 bytes) exceeds limit (16384 bytes)}}
    char bytes[16368];
    escaped = bytes;
    Win64Destructor value{};
}

void bad_win64_temporary_destructor() {  // expected-warning {{stack frame size of 'bad_win64_temporary_destructor' (16404 bytes) exceeds limit (16384 bytes)}}
    char bytes[16368];
    escaped = bytes;
    (void)make_win64_destructor();
}

void bad_win64_discarded_aggregate_destructor() {  // expected-warning {{stack frame size of 'bad_win64_discarded_aggregate_destructor' (16400 bytes) exceeds limit (16384 bytes)}}
    char bytes[16368];
    escaped = bytes;
    (void)Win64Destructor{};
}

void bad_win64_member_destructor() {  // expected-warning {{stack frame size of 'bad_win64_member_destructor' (16404 bytes) exceeds limit (16384 bytes)}}
    char bytes[16368];
    escaped = bytes;
    Win64MemberOwner value{};
}

void bad_win64_shared_shadow_space() {  // expected-warning {{stack frame size of 'bad_win64_shared_shadow_space' (16404 bytes) exceeds limit (16384 bytes)}}
    char bytes[16368];
    escaped = bytes;
    Win64Destructor value{};
    win64_sink();
}

void ok_win64_trivial_destructor_control() {
    char bytes[16368];
    escaped = bytes;
    Win64Trivial value{};
}

void ok_win64_sysv_call_control() {
    char bytes[16368];
    escaped = bytes;
    sysv_sink();
}

void ok_win64_nonautomatic_destructor_control() {
    char bytes[16368];
    escaped = bytes;
    extern Win64Destructor shared_value;
    (void)shared_value;
}

void bad_win64_by_value_param_destructor(Win64Destructor value) {  // expected-warning {{stack frame size of 'bad_win64_by_value_param_destructor' (16404 bytes) exceeds limit (16384 bytes)}}
    char bytes[16368];
    escaped = bytes;
    (void)value;
}

void ok_win64_reference_param_destructor_control(const Win64Destructor& value) {
    char bytes[16368];
    escaped = bytes;
    (void)value;
}

void ok_win64_trivial_by_value_param_control(Win64Trivial value) {
    char bytes[16368];
    escaped = bytes;
    (void)value;
}

extern void win64_cleanup(int*) __attribute__((ms_abi));
void bad_win64_cleanup_attr() {  // expected-warning {{stack frame size of 'bad_win64_cleanup_attr' (16404 bytes) exceeds limit (16384 bytes)}}
    char bytes[16368];
    escaped = bytes;
    int value __attribute__((cleanup(win64_cleanup))) = 0;
}

struct Win64MemberOfDtor {
    ~Win64MemberOfDtor() noexcept;
};
struct Win64DtorOwner {
    Win64MemberOfDtor member;
    ~Win64DtorOwner() noexcept;
};
inline Win64DtorOwner::~Win64DtorOwner() noexcept {  // expected-warning {{stack frame size of '~Win64DtorOwner' (16400 bytes) exceeds limit (16384 bytes)}}
    char bytes[16368];
    escaped = bytes;
}
