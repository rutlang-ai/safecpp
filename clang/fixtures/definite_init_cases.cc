namespace definite_init {
struct Pair { int a, b = 7; };
struct Frame { Pair head, tail; unsigned mode : 2; };

int branches(bool flag) {
    int x, y;
    if (flag) x = 1;
    else x = 2;
    if (flag) y = 3;
    // expected-warning@+1 {{read before definite initialization of 'y'}}
    return x + y;
}

int early(bool flag) {
    int x;
    if (flag) return 0;
    x = 42;
    return x;
}

int loops(int n) {
    int last;
    for (int i = 0; i < n; ++i) {
        int item;
        if (i == 0) item = i;
        // expected-warning@+1 {{read before definite initialization of 'item'}}
        last = item;
    }
    // expected-warning@+1 {{read before definite initialization of 'last'}}
    return last;
}

int always_runs() {
    int value;
    do { value = 1; } while (false);
    return value;
}

void ops(bool flag) {
    // expected-warning@+1 {{read before definite initialization of 'self'}}
    int self = self;
    int count;
    // expected-warning@+1 {{read before definite initialization of 'count'}}
    ++count;
    int total;
    // expected-warning@+1 {{read before definite initialization of 'total'}}
    total += count;
    int* pointer;
    // expected-warning@+1 {{read before definite initialization of 'pointer'}}
    if (pointer) return;
    int unused;
    (void)sizeof(unused);
    static int persistent;
    int zero{};
    int ok = persistent + zero;
    if (false) ok = unused;
    int maybe;
    flag && (maybe = 2);
    // expected-warning@+1 {{read before definite initialization of 'maybe'}}
    ok += maybe;
}

int nested(bool flag) {
    Frame one, two;
    one.head.a = 1;
    if (flag) one.tail.a = 2;
    int ok = one.head.a + one.tail.b;
    // expected-warning@+1 {{read before definite initialization of 'one.tail.a'}}
    ok += one.tail.a;
    // expected-warning@+1 {{read before definite initialization of 'two.head.a'}}
    ok += two.head.a;
    // expected-warning@+1 {{read before definite initialization of 'one.mode'}}
    return ok + one.mode;
}

int stable_pointer() {
    Pair s;
    auto* ptr = &s;
    // expected-warning@+1 {{read before definite initialization of 's.a'}}
    int before = ptr->a;
    ptr->a = 2;
    return s.a + before;
}

int rebound_pointer() {
    Pair one, two;
    auto* ptr = &one;
    ptr = &two;
    ptr->a = 2;
    // expected-warning@+1 {{read before definite initialization of 'one.a'}}
    return one.a;
}

int value_init() {
    Frame f{};
    Pair a{.b = 2};
    Pair b;
    b = a;
    return f.head.a + f.tail.b + b.a;
}

int copy() {
    Pair src;
    // expected-warning@+1 {{read before definite initialization of 'src.a'}}
    Pair dst = src;
    return dst.b;
}

int aliases() {
    Pair s;
    auto& r = s;
    auto* const p = &s;
    // expected-warning@+1 {{read before definite initialization of 's.a'}}
    int x = p->a;
    r.a = 9;
    return x + p->a;
}

struct Packet {
    int id;
    int count = 0;
    int size;
    // expected-warning@+1 {{constructor may leave field 'this.size' uninitialized}}
    Packet(bool valid) : id(1) {
        if (!valid) return;
        size = 4;
    }
    Packet(int n) : id(n), size(id + count) {}
    Packet() : Packet(1) {}
    Packet(double n) {
        if (n < 0) throw 7;
        id = 0;
        size = 1;
    }
};

struct Order {
    int first, later;
    // expected-warning@+1 {{read before definite initialization of 'this.later'}}
    Order() : first(later), later(1) {}
};

struct Nested {
    Pair data;
    // expected-warning@+1 {{constructor may leave field 'this.data.a' uninitialized}}
    Nested() {}
    Nested(int n) { data.a = n; }
};

template <typename T>
T choose(bool ok) {
    T result;
    if (ok) result = T{};
    // expected-warning@+1 {{read before definite initialization of 'result'}}
    return result;
}

int instantiate() {
    auto f = []() {
        double x;
        // expected-warning@+1 {{read before definite initialization of 'x'}}
        return x;
    };
    return choose<int>(false) + int(f());
}

struct Defaults {
    int a;
    // expected-warning@+1 {{read before definite initialization of 'this.a'}}
    int b = a;
};
int default_expression() {
    Defaults data;
    return data.b;
}

struct Value {
    int x;
    Value() = default;
};
int zero_init() {
    Value zero{};
    Value other;
    // expected-warning@+1 {{read before definite initialization of 'other.x'}}
    return zero.x + other.x;
}

void fill_if(bool ok, int* dst) {
    if (ok) *dst = 1;
}

int outputs(int x) {
    Pair data;
    if (__builtin_add_overflow(x, 1, &data.a)) return data.a;
    int other;
    fill_if(false, &other);
    // expected-warning@+1 {{read before definite initialization of 'other'}}
    return data.a + other;
}

int select(int n) {
    int code;
    switch (n) {
    case 0: return 1;
    case 1: code = 2; break;
    default: code = 3; break;
    }
    return code;
}

Pair by_value() {
    Pair result;
    // expected-warning@+1 {{read before definite initialization of 'result.a'}}
    return result;
}

int conditional(bool flag) {
    int x, y = 1;
    // expected-warning@+1 {{read before definite initialization of 'x'}}
    int result = flag ? x : y;
    // expected-warning@+1 {{read before definite initialization of 'x'}}
    result += (y, x);
    int z;
    result += flag ? (z = 1, z) : y;
    return true ? result : x;
}

int capture() {
    int value;
    // expected-warning@+1 {{read before definite initialization of 'value'}}
    auto read = [value] { return value; };
    return read();
}
}  // namespace definite_init
