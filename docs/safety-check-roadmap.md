# Safety check roadmap

**Proposal for safecpp, based on main at `a413e7d`.** Start with two
questions about reused storage. Which fields belong to the next object?
Which bytes may the next reader observe? In parallel, extend the existing
lifetime checks to preserve ownership information through more view types.

A pointer can still address live storage after the facts that justified a
read have expired. A pool can assign the storage to another request, a
callback can replace its contents, or an asynchronous operation can outlive
the call that submitted it. Each check below identifies the event that
changes what the caller may do.

## What exists today

| Existing mechanism | What it establishes | Where to extend it |
| --- | --- | --- |
| [Range integers](../include/safecpp/range_int.h), checked arithmetic and [byte spans](../include/safecpp/byte_span.h) | Representable arithmetic and containment relative to supplied bounds | Track initialized bytes separately from capacity and tie bounds to the actual owner. |
| [Linear and lifetime annotations](../include/safecpp/linear_type.h) | Clang typestate, scoped borrow constraints and parameter retention contracts | Express completion and reentrant calls that can end a borrow. |
| [Clang plugin](../clang/safecpp_plugin.cc) | Pointer, allocator and heap policies, intraprocedural tracking of aliases, escapes and invalidation | Preserve source relationships through aggregate views and callback boundaries. |
| [CLI](../README.md) and [contract fixtures](../clang/fixtures/uaf_contract_cases.cc) | Selectable checks, diagnostic reporting and testable contracts | Measure each new diagnostic on real compilation databases. |
| [TLC runner](../tla/tlc_runner.py) | Runs and classifies model checks | Model ordering constraints that depend on external events. |

The CLI groups `cfg` and `borrow` in one visitor. Its other default visitors
are `pointer`, `allocator` and `heap`. The plugin also provides numeric
policies through separate drivers. Rut's connection handles, shard model
and buffer epochs are examples of consumer policies. Keep the standalone
contracts usable without Rut headers.

## Lessons from public fixes, 2017–2026

This is a selection of upstream reports spanning ten calendar years.
The last column proposes a transferable design constraint. The reports
do not establish how often a defect occurs or whether a proposed checker
would have caught the original code.

| Public report | What went wrong | Constraint worth expressing |
| --- | --- | --- |
| [curl, 2017, CVE-2017-1000099](https://curl.se/mail/archive-2017-08/0012.html) | A file transfer exposed bytes from the wrong buffer. | Bind the readable range to the buffer that produced it. |
| [curl, 2018, CVE-2018-1000007](https://curl.se/docs/CVE-2018-1000007.html) | Redirects could carry authorization headers to another host. | Require an explicit decision when the destination changes. |
| [Envoy, 2021, GHSA-4987-27fx-x6cf](https://github.com/envoyproxy/envoy/security/advisories/GHSA-4987-27fx-x6cf) | Path matching and downstream interpretation could disagree. | Identify the path representation used for each decision. |
| [Linux, 2022, CVE-2022-0847](https://github.com/torvalds/linux/commit/9d2231c5d74e13b2a0546fee6737ee4446017903) | A reused pipe buffer retained stale flags. | Account for each field at the start of a new lifetime. |
| [OpenSSL, 2022, CVE-2022-3602](https://openssl-library.org/news/vulnerabilities/#CVE-2022-3602) | Certificate processing could write beyond an output buffer. | Keep the destination and remaining capacity together throughout decoding. |
| [curl, 2022, CVE-2022-32221](https://curl.se/docs/CVE-2022-32221.html) | Changing the request method could leave a previous read callback active. | Reset callbacks together with the state that selects them. |
| [curl, 2023, CVE-2023-38545](https://curl.se/docs/CVE-2023-38545.html) | A handshake decision could change across nonblocking calls. | Carry decisions needed after suspension in the continuation state. |
| [curl, 2024, CVE-2024-0853](https://curl.se/docs/CVE-2024-0853.html) | TLS session reuse affected certificate status verification. | Associate a verification result with the policy it satisfies. |
| [Firefox, 2026, bug 2029690](https://bugzilla.mozilla.org/show_bug.cgi?id=2029690) | Reentrant event handling changed the lifetime of pending work. | Require a lifetime guarantee across callbacks or reacquire the view. |
| [curl, 2026, CVE-2026-3784](https://curl.se/docs/CVE-2026-3784.html) | Proxy connection reuse could ignore a change of credentials. | Include the relevant identity in the reuse decision. |

## First three changes

### 1. Check complete reset of reusable objects

Start with an opt-in record contract. Require a policy for every field,
including newly added members. Separate fields that reset on acquisition,
immutable or deliberately preserved fields, generation counters and resources
that must be retired. Treat a retained callback and its context as a pair.

Use the AST to check policy coverage and prevent contradictory policies.
Then use control flow to check initialization on each successful path to
publication. A failed acquisition that never publishes an object has no
publication obligation. Require explicit summaries for helper functions
before crediting them with initializing fields. Model nested records and
unions separately before enabling them.

- **Reject** a new field without a policy and a reset that skips a required
  field on one successful path.
- **Accept** a preserved immutable ID, a fully initialized record and an
  early failure that releases the slot.
- **Runtime responsibility** includes generation exhaustion and any release
  that depends on outstanding work. A field annotation alone proves neither.

### 2. Separate writable capacity from initialized data

Use a bounded writer that owns the destination range. A successful write
commits only the bytes actually produced. A reader or send operation accepts
a view of the committed range. Keep the extent with the owner through
subviews. A single initialized length works only for a contiguous prefix.
For sparse writes, require an explicit range proof or withhold the view.

- **Reject** reading a writable reservation, committing from the wrong
  reservation when statically identifiable, or consuming an output on a
  path where its producer failed.
- **Accept** an empty commit, a short read followed by sending its committed
  prefix, and a checked subview within that prefix.
- **Runtime responsibility** includes checking external byte counts before
  conversion, remaining capacity and dynamic owner identity. Avoid clearing
  storage solely to satisfy the checker.

Pilot [Clang Safe Buffers](https://clang.llvm.org/docs/SafeBuffers.html)
and `-Wunsafe-buffer-usage` on a small directory. Probe compiler support for
`-Wunsafe-buffer-usage-in-libc-call`. Follow Chromium's
[incremental adoption](https://chromium.googlesource.com/chromium/src/%2B/refs/tags/125.0.6422.72/docs/unsafe_buffers.md)
and isolate unavoidable raw operations in reviewed primitives. These
warnings address bounds. Initialization requires a separate contract.

### 3. Extend borrow escape and invalidation tracking

The CFG visitor already checks scoped guard escapes, annotated view sources
and invalidating calls. `SAFECPP_NOESCAPE` and `SAFECPP_ASYNC_RETAINED`
describe parameter retention. Build on those contracts. First characterize
existing behavior with fixtures for aggregate views, subviews and callback
captures. Keep all possible owners when paths merge.

- **Reject** a derived view retained beyond its guard or read after a
  possible source was replaced.
- **Accept** an independent value copy, replacement of an unrelated owner
  and a fresh view acquired after replacement.
- **Analysis boundary** includes unknown return origins, indirect calls and
  declarations in separate translation units. Report coverage gaps separately
  from definite violations. Keep epoch checks where identity is dynamic.

Compare the fixtures against [Clang lifetime analysis](https://clang.llvm.org/docs/LifetimeSafety.html)
on supported toolchains before adding a custom diagnostic. Keep shared
contracts in headers so callers can see them.

## Further checks in suggested order

| Order | Check | Mechanism and acceptance criterion |
| --- | --- | --- |
| 4 | Bounded reads and writes | Keep cursor, owner and remaining capacity together. Accept exact fits and require a checked result for a dynamic length. |
| 5 | Object lifetime and byte operations | Check the operation's type requirements, alignment and construction state before raw storage is treated as an object. Flag bytewise copies of nontrivial owners. |
| 6 | Semantic integers | Distinguish bytes, elements, offsets, timestamps, durations, file descriptors and tokens. Require explicit checked conversions between units. |
| 7 | Storage invalidation | Extend whole-owner invalidation to region changes such as consume, rebind and arena reset. Preserve disjoint views only with a proven relationship. |
| 8 | Reentrant calls | Summarize which owners a callback may retire or replace. Require a stable lease or a fresh lookup after the call. See [Mozilla's callback analysis](https://bugzilla.mozilla.org/show_bug.cgi?id=1380423). |
| 9 | Asynchronous ownership | Track submission, cancellation requests, terminal completion and reclamation separately. Require evidence that all users are done before recycling storage. |
| 10 | Shard affinity | Use traits to constrain transferable messages and reject embedded shard-local borrows. Check dynamic shard identity at runtime. |
| 11 | Validation and typestate | Give parsed, normalized and authorized views distinct construction paths. Bind decisions to the input version and preserve required state across suspension. |
| 12 | Context and sensitive data | Require typed reuse keys, destination-aware forwarding and explicit redaction for logs. Compare dynamic policy and identity values at runtime. |

Additional candidates include nullability, moved-from values, ignored scope
guards, enum validation, blocking calls on event loops, stack budgets,
allocation quotas and ABI layout assertions. Prefer existing compiler
diagnostics and type constraints where they cover the contract.

## Adoption and verification

1. Use ordinary C++23 types, controlled construction and existing Clang
   annotations first. Keep the runtime freestanding. Place project-specific
   policies behind opt-in contracts or the consumer's integration layer.
2. Add paired failing and passing fixtures for each rule. Include aliases,
   early returns, branch joins and unrelated owners. Check the diagnostic
   location and reason. Exercise both standalone and consumer modes.
3. For asynchronous work, model submission failure, cancellation racing
   completion, close and reuse. Test each backend against the same observable
   resource contract. Model checking covers only the modeled transitions.
4. Compare clean and incremental runs on the same compilation database.
   Record compiler version, wall time, peak memory, findings by rule,
   reviewed false positives and unmodeled cases. Verify cache invalidation
   when contracts change and preserve CLI completion and SARIF behavior.
5. Promote a rule to required CI only after reviewing its diagnostics and
   documenting narrow exceptions. Verify generated code for proposed
   zero-cost abstractions. Keep dynamic checks for facts supplied by the OS
   or by other execution contexts.

The ordering reflects expected benefit, implementation effort and diagnostic
precision. It is a starting point for measurement. No overhead or detection
rate has been measured for these proposals.
