# Initialized memory checks in ordinary C++

Use the current checker for fixed local byte arrays with explicit stores
and known read lengths. Wider use needs better handling of library calls,
loops and views. A rejected program can mean that the checker cannot
model the operation.

## Reproduce the comparison

Build the Clang plugin as described in the [README](../README.md). Run
the [paired examples](../tests/test_initialized_examples.py) from the root.

```sh
python3 tests/test_initialized_examples.py build/safecpp check
```

Each pair consists of a working C++23 function and a single edit that
leaves at least one byte unwritten on a path to a read. The test runs
the real CFG checker on each file separately. It never executes the
examples. The standard library examples require the compiler's C++
headers. They add no dependencies to the freestanding headers.

## Current results with interval analysis

With Clang 23.1.6, **17 of 24** valid examples pass. **16 of 24** pairs
also get a specific missing-write diagnostic on the edited version.
The remaining accepted example uses a variable count. Its edit changes
the count to `x + 1`, which the checker rejects as unsupported.

The new passing pairs cover `memset`, `memcpy`, constant pointer offsets
and switch labels. Seven valid examples still fail, covering `std::copy_n`,
`std::array`, `fread`, `snprintf`, output helpers, correlated branches
and runtime aggregate initialization. The three boundary probes below
are unchanged.

The [interval fixtures](../clang/fixtures/uaf_interval_cases.cc) also
exercise `memmove`, overlap, guarded lengths and subviews. The
[branch test](../tests/test_initialized_intervals.py) compares all 256
pairs of four-byte write masks with every contiguous read interval,
including empty ranges. Its 3,840 expectations use an independent bitmap.

## Earlier results with loop tracking

The loop change accepted **13 of 24** valid examples. It reported a missing
write for the corresponding edit in **12 of 24** pairs, including the
fixed loop that stops one byte early. For the variable-length loop,
it accepts the same bounded length and rejects the edited `x + 1` as
unsupported. The other eleven valid examples still fail the check.
See the [loop tests](../clang/fixtures/uaf_loop_cases.cc) for early exits,
counter changes, overflow, subviews and conditional writes.

## Earlier results with span tracking

The span change distinguished **11 of 24** pairs. The `std_span` case
passes with both bytes initialized and diagnoses the missing second
write. The [span tests](../clang/fixtures/uaf_span_cases.cc) separately
exercise aliasing, subviews, branch joins, escape and view boundaries.
The baseline below records the original results for comparison.

## Baseline results

With Clang 23.1.6 on Linux at checker revision `ab7921f`, **10 of 24**
pairs passed the valid code and reported the missing write on the edited
code. The cases were chosen to exercise different idioms. These counts
do not estimate detection rates in a production codebase.

| Valid version | Edited version | Cases | Examples |
| --- | --- | ---: | --- |
| Pass | Unwritten | 10 | RGBA pixel, sensor sample, file magic, audio channels, sparse registers, do-while, template codec, macro encoder, two tracked buffers, loop-local item |
| Unsupported | Unsupported | 12 | Switch labels, fixed loop, dynamic loop, memcpy, memset, copy_n, array, span, fread, snprintf, offset slice, helper output |
| Unsupported | Unwritten | 1 | Aggregate initialized from function arguments |
| Unwritten | Unwritten | 1 | Repeated condition guarding a write and its read |

An unsupported result takes precedence over any later missing-write
diagnostic in the same example. The test requires the supported pairs
to keep working and every edited case to remain rejected. It permits
improvements on the remaining valid cases.

For example, the following write and read are guarded by the same
unchanged flag. The checker loses the relation when the two paths merge.

```cpp
SAFECPP_TRACK_INIT unsigned char value[2];
value[0] = x;
if (flag) value[1] = y;
if (flag) emit(value, 2);
```

Keeping the read inside the first branch preserves the proof. The
`switch` example exposed a separate limitation. A store immediately under
a case label has a different AST parent from a store inside a block.

## Three additional boundary probes

Both versions of each probe passed. These results limit what callers
can infer from a successful check.

- **Storage reuse.** Writing a new record over part of an older record
  leaves the old tail initialized. The checker has no new-record boundary.
- **Scalar source.** Assigning an uninitialized scalar to a tracked array
  counts as a store. The checker does not establish the scalar's origin.
- **Member storage.** The marker on a struct field is silently ignored.
  A marked local array and a marked field do not have the same coverage.

The probes are reported separately because they test properties beyond
definite assignment within one local array lifetime. A useful next step
is to diagnose unsupported annotation sites and support additional
library contracts. Keep library and external I/O
contracts explicit so callers can see which facts the checker trusts.
