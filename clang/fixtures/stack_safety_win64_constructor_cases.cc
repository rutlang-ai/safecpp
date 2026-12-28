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

extern char* escaped;
extern Win64HugeArgument win64_huge_argument;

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
