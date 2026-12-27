#include "safecpp/non_null.h"

using safecpp::non_null;
using safecpp::nullable_ptr;

void reject_default_construct() {
    non_null<int*> p;  // expected-error {{call to deleted constructor}}
}

void reject_nullptr_construct() {
    non_null<int*> p(nullptr);  // expected-error {{call to deleted constructor}}
}

void reject_nullptr_assign(int& x) {
    auto p = non_null<int*>::from_ref(x);
    p = nullptr;  // expected-error {{overload resolution selected deleted operator '='}}
}

void reject_nullptr_compare(int& x) {
    auto p = non_null<int*>::from_ref(x);
    (void)(p == nullptr);  // expected-error {{overload resolution selected deleted operator '=='}}
    (void)(p != nullptr);  // expected-error {{overload resolution selected deleted operator '!='}}
}

void reject_nullable_deref(nullable_ptr<int*> p) {
    (void)*p;  // expected-error {{indirection requires pointer operand}}
}

struct S {
    int v;
};

void reject_nullable_arrow(nullable_ptr<S*> p) {
    (void)p->v;  // expected-error {{member reference type 'nullable_ptr<S *>' is not a pointer}} expected-error {{no member named 'v'}}
}

void reject_discarded_results(nullable_ptr<int*> p, int& x) {
    auto fb = non_null<int*>::from_ref(x);
    p.value_or(fb);  // expected-error {{ignoring return value}}
    int* out = nullptr;
    p.try_unwrap(&out);  // expected-error {{ignoring return value}}
    non_null<int*>::from_ref(x);  // expected-error {{ignoring return value}}
}
