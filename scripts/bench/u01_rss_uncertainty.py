"""Apply explicitly supplied clock uncertainty to pure RSS reconciliation.

This consumer does not establish clock calibration: the caller must independently
justify every supplied bound in the sample reference clock. There are no default
zero-error bounds or numerical allowances. No collection or producer API changes.
"""
from dataclasses import asdict, dataclass

from u01_rss import identity, natural, need, reconcile_rss


@dataclass(frozen=True)
class SpanBounds:
    earliest_start_ns: int
    latest_start_ns: int
    earliest_end_ns: int
    latest_end_ns: int


def validate_bounds(bounds, nominal):
    need(type(bounds) is SpanBounds and all(natural(v) for v in asdict(bounds).values()),
         'invalid uncertainty bounds')
    need(bounds.earliest_start_ns <= nominal.start_ns <= bounds.latest_start_ns and
         bounds.earliest_end_ns <= nominal.end_ns <= bounds.latest_end_ns,
         'uncertainty bounds do not contain nominal endpoints')
    # latest_start >= earliest_end is allowed: it has no definitely-active interior.


def definitely_contains(bounds, sample):
    return bounds.latest_start_ns <= sample.start_ns and sample.end_ns < bounds.earliest_end_ns


def reconcile_rss_uncertainty(workers, segments, snapshots, *, phase_bounds, worker_bounds):
    """Return base diagnostics only after all uncertainty checks succeed.

    phase_bounds is an exact index->SpanBounds dict; worker_bounds is an exact
    WorkerIdentity->SpanBounds dict. Lifetimes/phases are half-open, acquisition
    windows closed. Unmeasured phases retain the base consumer's None values.
    """
    result = reconcile_rss(workers, segments, snapshots)
    need(type(phase_bounds) is dict and all(type(k) is int for k in phase_bounds) and
         set(phase_bounds) == set(range(len(segments))), 'missing/extra phase uncertainty bounds')
    need(type(worker_bounds) is dict, 'missing worker uncertainty bounds')
    for key in worker_bounds:
        identity(key)
    need(set(worker_bounds) == {worker.identity for worker in workers},
         'missing/extra worker uncertainty bounds')
    for i, segment in enumerate(segments):
        validate_bounds(phase_bounds[i], segment)
    for worker in workers:
        validate_bounds(worker_bounds[worker.identity], worker)
    for sample, row in zip(snapshots, result['samples']):
        need(definitely_contains(phase_bounds[row['segmentIndex']], sample),
             'sample intersects uncertain phase boundary')
        for bounds in worker_bounds.values():
            possibly_alive = (bounds.earliest_start_ns <= sample.end_ns and
                              sample.start_ns < bounds.latest_end_ns)
            if possibly_alive:
                need(definitely_contains(bounds, sample), 'sample intersects uncertain worker lifetime')
    result.update(suppliedUncertaintyApplied=True,
        uncertaintyMeaning='supplied bounds checked, not calibrated; all endpoints in caller sample reference clock',
        phaseBounds=[dict(segmentIndex=i,**asdict(phase_bounds[i])) for i in range(len(segments))],
        workerBounds=[dict(pid=w.identity.pid,startTicks=w.identity.start_ticks,
                           **asdict(worker_bounds[w.identity])) for w in workers])
    return result
