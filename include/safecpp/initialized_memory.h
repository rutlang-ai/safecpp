#pragma once

// Contracts for safecpp check --checks cfg. No runtime state or instructions.
// Apply SAFECPP_TRACK_INIT to a local byte array. SAFECPP_READS marks a
// borrowed input pointer whose following parameter is the byte count.
#if defined(__clang__) && defined(SAFECPP_ANALYZE_INIT)
#define SAFECPP_TRACK_INIT [[clang::annotate("safecpp.track_init")]]
#define SAFECPP_READS [[clang::annotate("safecpp.reads")]]
#else
#define SAFECPP_TRACK_INIT
#define SAFECPP_READS
#endif
