"""Compile one controlled edit per public gate, checking both diagnostic sets."""

from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
# Each snippet has one substitution site. Keep both variants valid C++.
PAIRS = {
    "u64-to-i64": (
        '#include "safecpp/range_int.h"\nusing namespace safecpp; i64 f(u32 n){return @;}',
        "n", "i64{n}", "explicit non-i64 to i64 conversion requires a range proof"),
    "overflow-result": (
        '#include "safecpp/checked_arithmetic.h"\n'
        '@ bool sum(int a,int b,int* out){if(safecpp::add_overflow(a,b,out))return false;return true;}',
        "[[nodiscard]]", "", "checked arithmetic status requires [[nodiscard]]"),
    "integer-arithmetic": (
        "int sum(int a,int b){return @;}",
        "a", "a+b", "integer arithmetic needs a range proof"),
    "nodiscard": (
        "@ int size();", "[[nodiscard]]", "", "non-void functions require [[nodiscard]]"),
    "address-addition": (
        "#include <stdint.h>\nbool f(const void* p,uintptr_t n,uintptr_t len,uintptr_t* end)"
        "{return !__builtin_add_overflow(@,len,end);}",
        "n", "reinterpret_cast<uintptr_t>(p)", "use bounded offsets for address arithmetic"),
    "explicit-cast-style": (
        "unsigned widen(unsigned short n){return @;}",
        "n", "static_cast<unsigned>(n)", "static_cast is prohibited"),
    "str-bound": (
        '#include "rut/common/types.h"\nbool fits(rut::Str s,rut::@ cap){return s.len.value() <= cap;}',
        "i64", "u32", "Str length bounds must use signed or checked range integers"),
    "numeric-accumulator": (
        '#include "rut/common/range_int.h"\nusing namespace rut; '
        'bool update(u32* value,u32* out,range_int<0,10> digit)'
        '{return (range_int{*value}.scaled_by<10>() + digit).to(@);}',
        "out", "value", "Narrow radix accumulator requires checked range storage"),
    "signed-buffer-arithmetic": (
        "void copy(char* o,const char* s,unsigned n,unsigned off){__builtin_memmove(o,s,@);}",
        "n", "n-off", "use i64 or range_int for buffer size and offset arithmetic"),
    "u32-parameters": (
        "void set(@ n);", "long", "unsigned", "32-bit unsigned parameter requires a named ABI or protocol type"),
    "mixed-sign-compare": (
        "bool fits(long i,@ len){return i<len;}",
        "long", "unsigned", "mixed signed and unsigned integer comparison"),
    "uaf-pointer-gate": (
        "struct Holder { @ opaque; };",
        "long", "void*", "persistent runtime field stores raw void* pointer"),
    "uaf-allocator-gate": (
        "namespace rut { struct SlicePool{void alloc();void safe();}; void f(SlicePool& p){p.@();} }",
        "safe", "alloc", "runtime calls raw SlicePool allocator/deallocator"),
    "uaf-heap-gate": (
        "void f(int* p){ @; }", "(void)p", "delete p", "runtime uses raw heap new/delete"),
    "uaf-cfg-gate": (
        '#include "safecpp/linear_type.h"\n'
        'struct SAFECPP_SLOT Slot { SAFECPP_VIEW const char* data() const; SAFECPP_INVALIDATES void reset(); };\n'
        'char get(Slot& a, Slot& b){auto p=a.data(); @.reset(); return *p;}',
        "b", "a", "use of pointer or reference alias after owning lease/slot"),
}


def main(clang, plugin):
    failures = []
    with tempfile.TemporaryDirectory() as directory:
        for gate, (source, good, bad, warning) in PAIRS.items():
            name = "safecpp-" + gate
            cmd = [clang, "-std=c++23", "-fsyntax-only", "-isystem", ROOT / "include",
                   "-isystem", ROOT / "tests/compat/include", "-Xclang", "-load", "-Xclang", plugin,
                   "-Xclang", "-add-plugin", "-Xclang", name, "-Xclang", "-verify"]
            if gate == "u32-parameters":
                cmd.extend(["-Xclang", "-plugin-arg-" + name, "-Xclang", directory])
            for variant, edit, expected in [
                ("safe", good, "expected-no-diagnostics"),
                ("unsafe", bad, "expected-warning {{" + warning + "}}"),
            ]:
                path = Path(directory) / f"{gate}-{variant}.cc"
                path.write_text(source.replace("@", edit) + " // " + expected + "\n")
                if subprocess.run([*cmd, path]).returncode:
                    failures.append(path.name)
    if failures:
        sys.exit("Unexpected diagnostics in " + ", ".join(failures))
    print(f"{len(PAIRS)} pairs passed")


if __name__ == "__main__":
    main(*sys.argv[1:])
