#pragma once

// Compile-time concurrency and thread-safety annotations for Clang.
//
// Consumed by the safecpp-concurrency-gate plugin:
//   - SAFECPP_NOT_SEND: marks a type or field as not safely transferable across
//     thread boundaries (analogous to Rust !Send).
//   - SAFECPP_NOT_SYNC: marks a type or field as not safely shareable via
//     pointer, reference, std::ref/std::cref, or by-ref capture across threads
//     (analogous to Rust !Sync).
//   - SAFECPP_SIGNAL_HANDLER: marks a function as an asynchronous signal
//     handler subject to async-signal-safety verification (CWE-479).
//   - SAFECPP_SPAWN_THREAD: marks a function or constructor as spawning work
//     on another thread for cross-thread Send/Sync and stack-address checks.

#if defined(__clang__)
#define SAFECPP_NOT_SEND [[clang::annotate("safecpp.not_send")]]
#define SAFECPP_NOT_SYNC [[clang::annotate("safecpp.not_sync")]]
#define SAFECPP_SIGNAL_HANDLER [[clang::annotate("safecpp.signal_handler")]]
#define SAFECPP_SPAWN_THREAD [[clang::annotate("safecpp.spawn_thread")]]
#else
#define SAFECPP_NOT_SEND
#define SAFECPP_NOT_SYNC
#define SAFECPP_SIGNAL_HANDLER
#define SAFECPP_SPAWN_THREAD
#endif
