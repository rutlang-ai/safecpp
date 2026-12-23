# Initialized memory checks in ordinary C++

Build the Clang plugin as described in the [README](../README.md). Run
the [paired examples](../tests/test_initialized_examples.py) from the
repository root with C++23 standard library headers available.

```sh
python3 tests/test_initialized_examples.py build/safecpp check
ctest --test-dir build --output-on-failure
```

## What the 24 pairs measure

Each valid function must pass. A single edit then leaves at least one
byte unwritten on a path to a read. The edited function must produce
the missing-write diagnostic. A rejection for unsupported syntax fails
the test. The launcher analyzes the examples without executing them.

| Examples | Pairs distinguished |
| --- | ---: |
| RGBA pixels, sensor samples, file signatures, audio channels, sparse registers, binary tags | 6/6 |
| Sample loops, fixed loops, variable prefixes, loop-local storage | 4/4 |
| Templates, macros, output helpers, repeated conditions | 4/4 |
| Memory copies, fills, standard algorithms, arrays and spans | 5/5 |
| File input and formatted text | 2/2 |
| Offset slices, aggregate initialization and transfers between buffers | 3/3 |
| Total | 24/24 |

## Four boundary cases

| Case | Original | Single edit |
| --- | --- | --- |
| Read the same scratch buffer again | Pass | Pass, the old byte is still initialized |
| Start a new record with `SAFECPP_RESET_INIT` | Pass | Reject the stale byte |
| Copy a local integer into a byte | Pass | Reject the uninitialized source |
| Read an annotated field on a local object | Pass | Reject the unwritten field byte |

The reset tells the checker when old contents cease to belong to the
current record. It emits no runtime clear or byte counter. Programs that
need actual zeroes must write them.

## Additional checks and limits

The [branch oracle](../tests/test_initialized_intervals.py) compares
all 256 pairs of four-byte write masks across 15 possible half-open
read intervals, including empty intervals. The [input fixtures](../clang/fixtures/uaf_input_cases.cc)
cover short reads, formatting truncation, instance isolation and reset
through shared views. The [callback fixtures](../clang/fixtures/uaf_callback_cases.cc)
cover direct writers, function pointers, lambdas, signed results,
callback input and stale subviews. The [assembly test](../tests/test_initialized_memory_codegen.cmake)
compares annotated and plain builds at `-O0`, `-O2` and `-O3`.

These results cover the listed patterns. The analysis relies on
`SAFECPP_READS` contracts and modeled library behavior. It cannot infer
arbitrary pointer aliases, asynchronous ownership, unannotated external
callback effects or general helper bodies. See the [supported forms](../README.md#short-reads-and-buffer-reuse)
for how to express a checkable read.
