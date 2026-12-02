#pragma once
#include <cstddef>
#include <cstdint>

// Fixed little-endian v1 wire layout. Never serialize a native C++ struct.
namespace lean {
namespace u01_kernel_wire {
constexpr std::uint64_t header_bytes = 4096, record_bytes = 48, capacity = 65536;
constexpr std::uint64_t file_bytes = header_bytes + record_bytes * capacity;
constexpr std::size_t magic = 0, version = 8, header_size = 16, record_size = 24,
    slot_capacity = 32, total_size = 40, endian_tag = 48, architecture = 56,
    pid = 64, start_ticks = 72, clock_id = 80, ready = 88,
    started = 96, completed = 104, active = 112, dropped = 120,
    poison = 128, ready_mono_ns = 136;
constexpr std::size_t sdk_sha256 = 256, upstream_commit = 320, context_sha256 = 384;
// SDK/context fields are exactly64 lowercase ASCII hex bytes; upstream exactly40.
// Every unspecified header byte is reserved and must remain zero.
constexpr std::size_t token = 0, start_ns = 8, end_ns = 16, thread_id = 24,
    flags = 32, commit = 40;
constexpr std::uint64_t requested_check = 1, returned_normally = 2,
    kind_shift = 8, kind_mask = 0xff00, flags_mask = 0xff03;
// Pinned declaration_kind: Axiom0 Definition1 Theorem2 Opaque3 Quot4
// MutualDefinition5 Inductive6. No other kind is valid in v1.
constexpr std::uint64_t setup_error = 1, capacity_error = 2,
    counter_overflow = 4, clock_error = 8, token_error = 16,
    config_error = 32, thread_error = 64, poison_mask = 127;
// clock_id1 = Linux CLOCK_MONOTONIC; architecture1=x86_64,2=aarch64.
// READY1 means initialized, not successful process completion. The supervisor
// validates counters, every slot, poison and OS exit after all writers exit.
// It must reject native-worker descendants absent independent proof of no
// observation before exec: a fresh valid READY can hide dropped pre-exec calls.
// Neither a sealed sidecar nor writer exit alone establishes complete coverage.
}
#if defined(SOLKEY_U01_KERNEL_OBSERVER) && SOLKEY_U01_KERNEL_OBSERVER
void u01_kernel_observer_ensure_initialized() noexcept;
std::uint64_t u01_kernel_observer_begin(bool requested_check,
                                      std::uint8_t declaration_kind) noexcept;
void u01_kernel_observer_end(std::uint64_t token, bool returned_normally) noexcept;
#else
inline void u01_kernel_observer_ensure_initialized() noexcept {}
inline std::uint64_t u01_kernel_observer_begin(bool, std::uint8_t) noexcept { return 0; }
inline void u01_kernel_observer_end(std::uint64_t, bool) noexcept {}
#endif
}
