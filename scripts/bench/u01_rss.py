"""Pure RSS sample reconciliation; no collection, admission, or budget acceptance.

Lifetimes/phases are half-open; acquisition windows are closed nanosecond
intervals on a caller-calibrated clock. Each
sample totals readings from one acquisition window, not per-process lifetime
maxima. Readings within a window need not be simultaneous: these totals and
peaks are observed estimates, not an exact peak or a guaranteed upper/lower bound on
the simultaneous tree peak. Complete discovery/registration and clock alignment
remain independent caller obligations, even when supplied data is consistent.
"""
from dataclasses import dataclass

from u01_kernel_intervals import PHASES


@dataclass(frozen=True)
class WorkerIdentity:
    pid: int
    start_ticks: int


@dataclass(frozen=True)
class WorkerLifetime:
    identity: WorkerIdentity
    start_ns: int
    end_ns: int


@dataclass(frozen=True)
class PhaseSegment:
    phase: str
    start_ns: int
    end_ns: int


@dataclass(frozen=True)
class RssReading:
    identity: WorkerIdentity
    rss_kib: int


@dataclass(frozen=True)
class RssSnapshot:
    start_ns: int
    end_ns: int
    readings: tuple[RssReading, ...]


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def natural(value):
    return type(value) is int and value >= 0


def identity(value):
    need(type(value) is WorkerIdentity and natural(value.pid) and value.pid > 0 and
         natural(value.start_ticks), 'invalid worker identity')
    return value


def interval(value):
    need(natural(value.start_ns) and natural(value.end_ns) and value.start_ns < value.end_ns,
         'invalid positive-duration interval')


def reconcile_rss(workers, segments, snapshots):
    """Validate supplied rosters and return acquisition-window estimates in KiB.

    Invalid/ambiguous samples or unobserved registered lifetimes raise ValueError.
    An entirely unsampled phase category produces an incomplete result with
    None for its phase peak. Unsampled occurrences remain explicit diagnostics.
    Phases absent from the supplied schedule are absent from phase results.
    """
    need(isinstance(workers, (list, tuple)) and isinstance(segments, (list, tuple)) and
         isinstance(snapshots, (list, tuple)), 'expected finite supplied sequences')
    need(workers, 'missing registered workers')
    need(segments, 'missing phase schedule')
    for i, segment in enumerate(segments):
        need(type(segment) is PhaseSegment and isinstance(segment.phase, str) and
             segment.phase in PHASES, 'unknown phase or segment')
        interval(segment)
        if i:
            need(segments[i-1].end_ns == segment.start_ns, 'phase schedule not disjoint contiguous')
    start, end = segments[0].start_ns, segments[-1].end_ns
    roster = {}
    for worker in workers:
        need(type(worker) is WorkerLifetime, 'invalid lifetime')
        key = identity(worker.identity)
        interval(worker)
        need(key not in roster, 'duplicate registered identity')
        need(start <= worker.start_ns < worker.end_ns <= end, 'lifetime outside schedule')
        for previous in roster.values():
            need(previous.identity.pid != key.pid or
                 previous.end_ns <= worker.start_ns or worker.end_ns <= previous.start_ns,
                 'overlapping lifetimes reuse PID')
        roster[key] = worker
    totals, counts, observed = [], [0]*len(segments), set()
    peaks = [None]*len(segments)
    gaps, widths, intervals = [], [], []
    previous_end, previous_start = start, None
    for sample in snapshots:
        need(type(sample) is RssSnapshot, 'invalid snapshot')
        interval(sample)
        need((previous_start is None or previous_end < sample.start_ns) and
             start <= sample.start_ns and sample.end_ns < end, 'unordered/overlapping/outside snapshot')
        choices = [i for i, phase in enumerate(segments)
                   if phase.start_ns <= sample.start_ns and sample.end_ns < phase.end_ns]
        need(len(choices) == 1, 'acquisition crosses phase boundary')
        index = choices[0]
        live = set()
        for key, worker in roster.items():
            if worker.start_ns <= sample.end_ns and sample.start_ns < worker.end_ns:
                need(worker.start_ns <= sample.start_ns and sample.end_ns < worker.end_ns,
                     'acquisition crosses worker lifetime boundary')
                live.add(key)
        need(live, 'no registered live worker observation')
        need(isinstance(sample.readings, (list, tuple)), 'missing readings')
        readings = {}
        for reading in sample.readings:
            need(type(reading) is RssReading, 'invalid RSS reading')
            key = identity(reading.identity)
            need(key not in readings, 'duplicate sampled identity')
            need(key in roster, 'unregistered sampled worker')
            need(natural(reading.rss_kib), 'RSS must be integer KiB')
            readings[key] = reading.rss_kib
        need(set(readings) == live, 'sample does not match complete registered live roster')
        observed.update(readings)
        total = sum(readings.values())
        totals.append(dict(startNs=sample.start_ns,endNs=sample.end_ns,segmentIndex=index,
            phase=segments[index].phase,workerCount=len(readings),totalRssKiB=total,
            readings=[dict(pid=k.pid,startTicks=k.start_ticks,rssKiB=v) for k,v in readings.items()]))
        counts[index] += 1
        peaks[index] = total if peaks[index] is None else max(peaks[index], total)
        gaps.append(sample.start_ns-previous_end)
        widths.append(sample.end_ns-sample.start_ns)
        if previous_start is not None:
            intervals.append(sample.start_ns-previous_start)
        previous_start, previous_end = sample.start_ns, sample.end_ns
    gaps.append(end-previous_end)
    need(observed == set(roster), 'registered worker lifetime has no observation')
    phase_results = {}
    for name in sorted({p.phase for p in segments}):
        indices = [i for i,p in enumerate(segments) if p.phase == name]
        values = [peaks[i] for i in indices if peaks[i] is not None]
        complete = bool(values)
        phase_results[name] = dict(sampleCount=sum(counts[i] for i in indices),
            segmentCount=len(indices),unsampledSegmentIndices=[i for i in indices if counts[i] == 0],
            observedPeakRssKiB=max(values) if values else None,
            availablePeakRssKiB=max(values) if complete else None,complete=complete)
    complete = all(row['complete'] for row in phase_results.values())
    return dict(kind='u01-rss-supplied-sample-reconciliation',accepted=False,
        suppliedCoverageComplete=complete,sampledSegmentsComplete=all(count > 0 for count in counts),
        coverageMeaning='every registered lifetime and every scheduled phase category has an attributable sample; not continuous coverage',
        processTreeCompletenessProved=False,clockCalibrationProved=False,
        peakMeaning='maximum of acquisition-window sums; non-simultaneous observed estimate, not exact tree peak',
        units=dict(rss='KiB',time='nanoseconds'),startNs=start,endNs=end,
        registeredWorkerCount=len(roster),sampleCount=len(totals),segmentCount=len(segments),
        observedPeakRssKiB=max((row['totalRssKiB'] for row in totals), default=None),
        availablePeakRssKiB=max((row['totalRssKiB'] for row in totals), default=None) if complete else None,
        phases=phase_results,segments=[dict(phase=p.phase,startNs=p.start_ns,endNs=p.end_ns,
            sampleCount=counts[i],observedPeakRssKiB=peaks[i]) for i,p in enumerate(segments)],
        acquisitionWidthsNs=widths,maxAcquisitionWidthNs=max(widths, default=None),
        observedStartIntervalsNs=intervals,maxObservedStartIntervalNs=max(intervals, default=None),
        uncoveredWindowGapsNs=gaps,maxUncoveredWindowGapNs=max(gaps),samples=totals)
