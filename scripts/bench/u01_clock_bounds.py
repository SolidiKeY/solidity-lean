"""Conservative ordering bounds from explicitly supplied causal probe brackets.

No probe collection, transport, clock calibration or production admission occurs.
The caller must independently establish the immutable worker identity, that every
probe and queried event uses the same monotonic local clock/domain, honest causal
send/receive brackets in the named reference clock, and complete provenance.
Each queried timestamp must independently come from an event within the supplied
worker lifetime; an integer alone proves neither an event nor its lifetime.

Only strict local ordering constrains a queried event. No linear clock relation,
midpoint, interpolation, extrapolation, drift rate or fixed skew is assumed.
"""
from dataclasses import asdict, dataclass


@dataclass(frozen=True)
class WorkerClockBinding:
    worker_identity: str
    local_clock: str
    reference_clock: str


@dataclass(frozen=True)
class Probe:
    local_ns: int
    send_ns: int
    receive_ns: int


def need(condition, message):
    if not condition:
        raise ValueError(message)


def natural(value):
    return type(value) is int and value >= 0


def bound_timestamp(binding, probes, local_ns, *, spawn_before_ns, exit_after_ns):
    """Bound one supplied event, using probes in sequential request order.

    Equal local readings have no inferred event order. Empty probes are explicitly
    permitted and return only the supplied outer lifetime, with incomplete probe
    coverage. A bracketed result still does not establish clock calibration.
    """
    need(type(binding) is WorkerClockBinding and
         all(type(value) is str and bool(value.strip()) for value in asdict(binding).values()),
         'missing or invalid worker/clock binding')
    need(natural(local_ns), 'invalid queried local timestamp')
    need(natural(spawn_before_ns) and natural(exit_after_ns) and
         spawn_before_ns <= exit_after_ns, 'invalid reference lifetime bounds')
    need(type(probes) in (tuple, list), 'missing explicit probe sequence')
    previous = None
    for probe in probes:
        need(type(probe) is Probe and all(natural(value) for value in asdict(probe).values()),
             'invalid probe values')
        need(spawn_before_ns <= probe.send_ns <= probe.receive_ns <= exit_after_ns,
             'reversed or outside-lifetime probe')
        if previous is not None:
            need(previous.local_ns <= probe.local_ns, 'local clock decreased in request order')
            need(previous.receive_ns <= probe.send_ns, 'overlapping or reordered probe requests')
        previous = probe
    before = [i for i,p in enumerate(probes) if p.local_ns < local_ns]
    after = [i for i,p in enumerate(probes) if local_ns < p.local_ns]
    equal = [i for i,p in enumerate(probes) if p.local_ns == local_ns]
    lower = max([spawn_before_ns]+[probes[i].send_ns for i in before])
    upper = min([exit_after_ns]+[probes[i].receive_ns for i in after])
    need(lower <= upper, 'inconsistent supplied causal bounds')
    return dict(kind='u01-supplied-clock-order-bounds',accepted=False,clockCalibrationProved=False,
        eventLifetimeProved=False,causalProvenanceProved=False,binding=asdict(binding),
        localNs=local_ns,spawnBeforeNs=spawn_before_ns,exitAfterNs=exit_after_ns,
        earliestNs=lower,latestNs=upper,uncertaintyWidthNs=upper-lower,
        probeCount=len(probes),probeBracketed=bool(before and after),
        coverage='strict-probes-both-sides' if before and after else 'incomplete-probe-coverage',
        earlierProbeIndices=before,laterProbeIndices=after,equalProbeIndices=equal,
        probes=[asdict(probe) for probe in probes],
        limitation='conditional on supplied same-clock causal provenance and event lifetime; no rate or alignment proof')
