struct Win64VirtualBase { int value; };
struct Win64VirtualCtor : virtual Win64VirtualBase {
    Win64VirtualCtor(int first, int second, int third);
};
struct Win64PlainCtor {
    int storage[4];
    Win64PlainCtor(int first, int second, int third);
};
struct Win64HugeArgument { char bytes[32768]; };
struct Win64VariadicCtor { Win64VariadicCtor(int first, ...); };
struct Win64PassObjectSizeCtor {
    char storage[16];
    Win64PassObjectSizeCtor(void* const __attribute__((pass_object_size(0))),
                            int first, int second, int third, int fourth, int fifth);
};
struct Win64PassObjectSizeVirtualCtor : virtual Win64VirtualBase {
    char storage[16];
    Win64PassObjectSizeVirtualCtor(void* const __attribute__((pass_object_size(0))),
                                   int value);
};

extern char* escaped;
extern Win64HugeArgument win64_huge_argument;
extern void win64_pass_object_size_sink(
    void* const __attribute__((pass_dynamic_object_size(0))),
    int first, int second, int third, int fourth, int fifth);
extern void win64_pass_object_size_control(
    void* const __attribute__((pass_dynamic_object_size(0))),
    int first, int second, int third, int fourth);

void bad_win64_pass_object_size_call() {  // expected-warning {{stack frame size of 'bad_win64_pass_object_size_call' (16392 bytes) exceeds limit (16384 bytes)}}
    char bytes[16336];
    escaped = bytes;
    win64_pass_object_size_sink(bytes, 1, 2, 3, 4, 5);
}

void ok_win64_pass_object_size_call_control() {
    char bytes[16336];
    escaped = bytes;
    win64_pass_object_size_control(bytes, 1, 2, 3, 4);
}

void bad_win64_pass_object_size_constructor() {  // expected-warning {{stack frame size of 'bad_win64_pass_object_size_constructor' (16416 bytes) exceeds limit (16384 bytes)}}
    char bytes[16336];
    escaped = bytes;
    Win64PassObjectSizeCtor value(bytes, 1, 2, 3, 4, 5);
}

void bad_win64_pass_object_size_virtual_constructor() {  // expected-warning {{stack frame size of 'bad_win64_pass_object_size_virtual_constructor' (16408 bytes) exceeds limit (16384 bytes)}}
    char bytes[16336];
    escaped = bytes;
    Win64PassObjectSizeVirtualCtor value(bytes, 1);
}

void bad_win64_virtual_base_constructor() {  // expected-warning {{stack frame size of 'bad_win64_virtual_base_constructor' (16392 bytes) exceeds limit (16384 bytes)}}
    char bytes[16336];
    escaped = bytes;
    Win64VirtualCtor value(1, 2, 3);
}

void ok_win64_plain_constructor_control() {
    char bytes[16336];
    escaped = bytes;
    Win64PlainCtor value(1, 2, 3);
}

void bad_win64_variadic_constructor_ellipsis() {  // expected-warning {{stack frame size of 'bad_win64_variadic_constructor_ellipsis' (32833 bytes) exceeds limit (16384 bytes)}}
    Win64VariadicCtor value(0, win64_huge_argument);
}

void ok_win64_variadic_constructor_ellipsis_control() {
    Win64VariadicCtor value(0, 42);
}
