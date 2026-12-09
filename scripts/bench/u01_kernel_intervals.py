"""Validate the approved native sidecar and partition calibrated wall intervals.

Pure consumers: no baseline writer, admission decision, SDK selection or process
supervisor. The caller must independently bind SDK/context/worker identities,
wait for OS exit and all possible writers, and establish common-clock alignment.
Reject descendants forked from native instrumented workers unless independent
evidence proves no observation before exec: a valid post-exec READY can conceal
previously dropped observations. Writer exit alone cannot establish completeness.
"""
from dataclasses import dataclass
import re
import struct

HEADER_BYTES = 4096
RECORD_BYTES = 48
CAPACITY = 65536
FILE_BYTES = HEADER_BYTES + RECORD_BYTES * CAPACITY
UPSTREAM = b"797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
PHASES = frozenset(("source-compile", "import-elaborate", "prepare", "walk", "close",
                    "kernel", "audit", "native-prepare", "native-check", "overhead"))


class KernelTelemetryError(ValueError):
    """Incomplete or inconsistent native telemetry; never an oracle verdict."""


def require(condition, message):
    if not condition:
        raise KernelTelemetryError(message)


def natural(value):
    return type(value) is int and value >= 0


@dataclass(frozen=True)
class WorkerBinding:
    pid: int
    start_ticks: int
    arch: int
    sdk_descriptor: str
    context_digest: str


@dataclass(frozen=True)
class Admission:
    token: int
    start_ns: int
    end_ns: int
    thread_id: int
    requested_check: bool
    declaration_kind: int
    returned_normally: bool


def read_sidecar(data, *, binding, lifetime_start_ns, lifetime_exit_ns):
    """Validate a final immutable snapshot taken after independently verified exit.

    This function cannot establish that the worker exited, no fork writer remains,
    or the claimed SDK was loaded; these are mandatory supervisor obligations.
    Fork/exec history must independently exclude lost pre-exec observations;
    otherwise native-worker descendants invalidate the whole measurement.
    A normal-return=false admission is preserved, not reclassified as telemetry loss.
    """
    require(isinstance(data, bytes) and len(data) == FILE_BYTES, "wrong sidecar size")
    require(natural(lifetime_start_ns) and natural(lifetime_exit_ns)
            and lifetime_start_ns <= lifetime_exit_ns, "invalid lifetime bounds")
    require(isinstance(binding, WorkerBinding), "independent worker binding required")
    require(natural(binding.pid) and binding.pid > 0 and natural(binding.start_ticks), "invalid worker binding")
    require(type(binding.arch) is int and binding.arch in (1, 2), "unsupported architecture")
    for value in (binding.sdk_descriptor, binding.context_digest):
        require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value), "invalid identity digest")
    require(data[:8] == b"U01KERN1", "unknown sidecar magic")
    fields = struct.unpack_from("<17Q", data, 8)
    (version, header, record, capacity, size, endian, arch, pid, ticks, clock,
     ready, started, completed, active, dropped, poison, ready_ns) = fields
    require((version, header, record, capacity, size, endian) ==
            (1, HEADER_BYTES, RECORD_BYTES, CAPACITY, FILE_BYTES, 0x0102030405060708), "unknown sidecar layout")
    require((pid, ticks, arch) == (binding.pid, binding.start_ticks, binding.arch), "worker identity mismatch")
    require(clock == 1 and ready == 1, "missing readiness or unknown clock")
    require(lifetime_start_ns <= ready_ns <= lifetime_exit_ns, "readiness outside worker lifetime")
    require(data[256:320] == binding.sdk_descriptor.encode("ascii"), "SDK identity mismatch")
    require(data[320:360] == UPSTREAM, "wrong upstream identity")
    require(data[384:448] == binding.context_digest.encode("ascii"), "run/selection/mode identity mismatch")
    require(not any(data[144:256] + data[360:384] + data[448:HEADER_BYTES]), "nonzero reserved header")
    require(poison == 0 and dropped == 0 and active == 0, "poisoned, lost or active admissions")
    require(started == completed and started <= CAPACITY, "incomplete admission counts")
    admissions = []
    for index in range(started):
        token, start, end, thread, flags, commit = struct.unpack_from("<6Q", data, HEADER_BYTES + index * RECORD_BYTES)
        require(token == index + 1 and commit == token, "lost, reused or uncommitted admission")
        require(ready_ns <= start <= end <= lifetime_exit_ns, "admission outside clock/lifetime bounds")
        require(thread > 0 and flags & ~0xFF03 == 0, "unknown thread or admission flags")
        kind = (flags >> 8) & 255
        require(kind in range(7), "unknown declaration kind")
        admissions.append(Admission(token, start, end, thread, bool(flags & 1), kind, bool(flags & 2)))
    require(not any(data[HEADER_BYTES + started * RECORD_BYTES:]), "unaccounted record data")
    return admissions


def interval_union(intervals):
    """Union wall intervals; overlapping calls must never be summed."""
    merged, validated = [], []
    for interval in intervals:
        require(isinstance(interval, (tuple, list)) and len(interval) == 2, "invalid interval")
        start, end = interval
        require(natural(start) and natural(end) and start <= end, "invalid interval")
        validated.append((start, end))
    for start, end in sorted(validated):
        if start == end:
            continue
        if merged and start <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(end, merged[-1][1]))
        else:
            merged.append((start, end))
    return merged


@dataclass(frozen=True)
class PhaseSpan:
    span_id: str
    parent_id: str
    phase: str
    start_ns: int
    end_ns: int


def partition_wall(*, start_ns, end_ns, root_id, phases, kernel_intervals):
    """Disjoint wall counts after independent clock calibration and coverage checks.

    Existing kernel wrapper spans are diagnostic only. Native kernel union wins;
    otherwise the deepest causal phase wins. Equal-label concurrent leaves union;
    incomparable different-label leaves fail. Residual time is overhead, but does
    not establish that missing required phase producers are covered.
    """
    require(natural(start_ns) and natural(end_ns) and start_ns <= end_ns, "invalid run lifetime")
    require(isinstance(root_id, str) and root_id, "run root required")
    spans = {}
    for span in phases:
        require(isinstance(span, PhaseSpan), "invalid phase span")
        require(isinstance(span.span_id, str) and span.span_id and span.span_id != root_id
                and span.span_id not in spans, "duplicate phase identity")
        require(isinstance(span.parent_id, str) and span.parent_id, "missing phase parent")
        require(isinstance(span.phase, str) and span.phase in PHASES, "unknown phase")
        require(natural(span.start_ns) and natural(span.end_ns)
                and start_ns <= span.start_ns <= span.end_ns <= end_ns, "phase outside lifetime")
        spans[span.span_id] = span
    # Validate direct containment, then collapse diagnostic kernel nodes.
    # Iterative resolution also rejects cycles without a Python recursion limit.
    for span in spans.values():
        if span.parent_id != root_id:
            require(span.parent_id in spans, "missing phase ancestry")
            owner = spans[span.parent_id]
            require(owner.start_ns <= span.start_ns and span.end_ns <= owner.end_ns, "child outside parent interval")
    parent = {}
    for name in spans:
        chain, seen, current = [], set(), name
        while current != root_id and current not in parent:
            require(current not in seen, "cyclic phase ancestry")
            seen.add(current)
            chain.append(current)
            current = spans[current].parent_id
        for current in reversed(chain):
            raw_parent = spans[current].parent_id
            parent[current] = (None if raw_parent == root_id else
                               parent[raw_parent] if spans[raw_parent].phase == "kernel" else raw_parent)
    raw_kernels = list(kernel_intervals)
    kernels = interval_union(raw_kernels)
    require(all(start_ns <= a <= b <= end_ns for a, b in raw_kernels), "kernel interval outside run")
    boundaries = {start_ns, end_ns}
    starts, ends = {}, {}
    for span in spans.values():
        if span.phase != "kernel" and span.start_ns != span.end_ns:
            boundaries.update((span.start_ns, span.end_ns))
            starts.setdefault(span.start_ns, []).append(span.span_id)
            ends.setdefault(span.end_ns, []).append(span.span_id)
    for a, b in kernels:
        boundaries.update((a, b))
    ordered = sorted(boundaries)
    totals = dict.fromkeys(PHASES, 0)
    leaf_counts = dict.fromkeys(PHASES, 0)
    active, children = set(), dict.fromkeys(spans, 0)
    kernel_index = 0
    for left, right in zip(ordered, ordered[1:]):
        for name in ends.get(left, []):
            if children[name] == 0:
                leaf_counts[spans[name].phase] -= 1
            active.remove(name)
            owner = parent[name]
            if owner is not None:
                children[owner] -= 1
                if owner in active and children[owner] == 0:
                    leaf_counts[spans[owner].phase] += 1
        for name in starts.get(left, []):
            active.add(name)
            if children[name] == 0:
                leaf_counts[spans[name].phase] += 1
            owner = parent[name]
            if owner is not None:
                if owner in active and children[owner] == 0:
                    leaf_counts[spans[owner].phase] -= 1
                children[owner] += 1
        while kernel_index < len(kernels) and kernels[kernel_index][1] <= left:
            kernel_index += 1
        if kernel_index < len(kernels) and kernels[kernel_index][0] <= left:
            phase = "kernel"
        else:
            labels = [label for label, count in leaf_counts.items() if count > 0]
            require(len(labels) <= 1, "ambiguous concurrent nonkernel phases")
            phase = labels[0] if labels else "overhead"
        totals[phase] += right - left
    require(sum(totals.values()) == end_ns - start_ns, "incomplete wall partition")
    return totals
