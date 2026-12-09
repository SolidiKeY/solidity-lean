"""Pure explicit clock-bound attribution tests; no producer or calibration claim."""
from dataclasses import replace
import unittest

from u01_rss import (WorkerIdentity as Identity, WorkerLifetime as Lifetime,
                     PhaseSegment as Phase, RssReading as Reading, RssSnapshot as Snapshot,
                     reconcile_rss)
from u01_rss_uncertainty import SpanBounds as Bounds, reconcile_rss_uncertainty


def exact(span):
    return Bounds(span.start_ns,span.start_ns,span.end_ns,span.end_ns)


class RssUncertainty(unittest.TestCase):
    def setUp(self):
        self.key = Identity(10,100)
        self.workers = [Lifetime(self.key,0,100)]
        self.phases = [Phase('prepare',0,50),Phase('walk',50,100)]
        self.samples = [Snapshot(10,12,(Reading(self.key,4),)),Snapshot(60,63,(Reading(self.key,8),))]
        self.pb = {i:exact(p) for i,p in enumerate(self.phases)}
        self.wb = {w.identity:exact(w) for w in self.workers}

    def run_case(self):
        return reconcile_rss_uncertainty(self.workers,self.phases,self.samples,
                                        phase_bounds=self.pb,worker_bounds=self.wb)

    def test_explicit_exact_bounds_preserve_base_result_and_nonacceptance(self):
        base = reconcile_rss(self.workers,self.phases,self.samples)
        result = self.run_case()
        for key,value in base.items():
            self.assertEqual(result[key],value)
        self.assertTrue(result['suppliedUncertaintyApplied'])
        self.assertFalse(result['accepted'])
        self.assertFalse(result['clockCalibrationProved'])
        self.assertFalse(result['processTreeCompletenessProved'])
        self.assertEqual(len(result['phaseBounds']),2)
        self.assertEqual(len(result['workerBounds']),1)

    def test_phase_uncertainty_and_closed_endpoint(self):
        self.pb[0] = Bounds(0,0,12,50)
        with self.assertRaisesRegex(ValueError,'uncertain phase'):
            self.run_case()  # closed end12 touches earliest possible boundary12
        self.pb[0] = Bounds(0,11,50,50)
        with self.assertRaisesRegex(ValueError,'uncertain phase'):
            self.run_case()
        self.pb[0] = Bounds(0,10,13,50)
        self.run_case()

    def test_nominally_absent_possibly_alive_worker_refused(self):
        child = Identity(11,101)
        self.workers.append(Lifetime(child,40,90))
        self.samples[1] = replace(self.samples[1],readings=self.samples[1].readings+(Reading(child,2),))
        self.wb[child] = Bounds(12,40,90,90)
        with self.assertRaisesRegex(ValueError,'uncertain worker'):
            self.run_case()  # possible birth at closed acquisition end12
        self.wb[child] = Bounds(13,40,90,90)
        self.run_case()

    def test_nominally_dead_possibly_alive_worker_refused(self):
        child = Identity(11,101)
        self.workers.append(Lifetime(child,0,50))
        self.samples[0] = replace(self.samples[0],readings=self.samples[0].readings+(Reading(child,2),))
        self.wb[child] = Bounds(0,0,50,61)
        with self.assertRaisesRegex(ValueError,'uncertain worker'):
            self.run_case()
        self.wb[child] = Bounds(0,0,50,60)
        self.run_case()  # half-open possible lifetime ends exactly at start60

    def test_missing_extra_or_implicit_bounds_refused(self):
        for bounds in ({},{0:self.pb[0]},dict(self.pb,extra=self.pb[0]),None):
            with self.subTest(bounds=bounds),self.assertRaises(ValueError):
                reconcile_rss_uncertainty(self.workers,self.phases,self.samples,
                                         phase_bounds=bounds,worker_bounds=self.wb)
        for bounds in ({},{**self.wb,Identity(12,102):exact(self.workers[0])},None):
            with self.subTest(bounds=bounds),self.assertRaises(ValueError):
                reconcile_rss_uncertainty(self.workers,self.phases,self.samples,
                                         phase_bounds=self.pb,worker_bounds=bounds)

    def test_invalid_bounds_and_missing_nominal_containment(self):
        for value in (True,-1,1.5,float('nan'),float('inf'),None,'0'):
            self.pb[0] = replace(exact(self.phases[0]),earliest_start_ns=value)
            with self.subTest(value=value),self.assertRaises(ValueError):
                self.run_case()
        for bounds in (Bounds(1,2,50,50),Bounds(0,0,51,60),Bounds(0,0,40,49)):
            self.pb[0] = bounds
            with self.subTest(bounds=bounds),self.assertRaises(ValueError):
                self.run_case()

    def test_no_safe_interior_and_unsampled_phase_remains_unknown(self):
        self.pb[1] = Bounds(40,80,70,100)
        with self.assertRaisesRegex(ValueError,'uncertain phase'):
            self.run_case()
        self.samples = self.samples[:1]
        result = self.run_case()
        self.assertIsNone(result['phases']['walk']['availablePeakRssKiB'])
        self.assertIsNone(result['phases']['walk']['observedPeakRssKiB'])
        self.assertFalse(result['suppliedCoverageComplete'])

    def test_base_input_is_validated_before_bounds_indexing(self):
        self.samples = [replace(self.samples[0],readings=())]
        with self.assertRaisesRegex(ValueError,'complete registered live roster'):
            reconcile_rss_uncertainty(self.workers,self.phases,self.samples,
                                     phase_bounds=None,worker_bounds=None)


if __name__ == '__main__':
    unittest.main()
