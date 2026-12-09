"""Pure supplied-sample controls; no process collection or benchmark acceptance."""
import unittest
from dataclasses import replace

from u01_rss import (WorkerIdentity as Identity, WorkerLifetime as Lifetime,
                     PhaseSegment as Phase, RssReading as Reading, RssSnapshot as Snapshot,
                     reconcile_rss)


class RssConsumer(unittest.TestCase):
    def setUp(self):
        self.a, self.b = Identity(10,100), Identity(11,101)
        self.workers = [Lifetime(self.a,0,100),Lifetime(self.b,0,100)]
        self.phases = [Phase('prepare',0,50),Phase('walk',50,100)]
        self.samples = [Snapshot(10,12,(Reading(self.a,90),Reading(self.b,10))),
                        Snapshot(60,63,(Reading(self.a,10),Reading(self.b,80)))]

    def run_samples(self, workers=None, phases=None, samples=None):
        return reconcile_rss(self.workers if workers is None else workers,
                             self.phases if phases is None else phases,
                             self.samples if samples is None else samples)

    def test_peak_is_max_of_window_sums_not_lifetime_maxima_or_single_worker(self):
        result = self.run_samples()
        self.assertEqual([r['totalRssKiB'] for r in result['samples']],[100,90])
        self.assertEqual(result['observedPeakRssKiB'],100)  # Not 170 or 90.
        self.assertEqual(result['phases']['prepare']['availablePeakRssKiB'],100)
        self.assertEqual(result['phases']['walk']['availablePeakRssKiB'],90)
        self.assertEqual(result['acquisitionWidthsNs'],[2,3])
        self.assertEqual(result['observedStartIntervalsNs'],[50])
        self.assertEqual(result['uncoveredWindowGapsNs'],[10,48,37])
        self.assertEqual(result['registeredWorkerCount'],2)
        self.assertEqual(result['sampleCount'],2)
        self.assertTrue(result['suppliedCoverageComplete'])
        self.assertFalse(result['accepted'])
        self.assertFalse(result['processTreeCompletenessProved'])
        self.assertFalse(result['clockCalibrationProved'])

    def test_missing_phase_is_unavailable_not_zero(self):
        result = self.run_samples(samples=self.samples[:1])
        self.assertFalse(result['suppliedCoverageComplete'])
        self.assertIsNone(result['availablePeakRssKiB'])
        self.assertIsNone(result['phases']['walk']['observedPeakRssKiB'])
        self.assertIsNone(result['phases']['walk']['availablePeakRssKiB'])
        self.assertEqual(result['observedPeakRssKiB'],100)

    def test_repeated_phase_retains_unsampled_occurrence_without_new_requirement(self):
        result = self.run_samples(phases=[Phase('walk',0,50),Phase('walk',50,100)],samples=self.samples[:1])
        phase = result['phases']['walk']
        self.assertEqual(phase['observedPeakRssKiB'],100)
        self.assertEqual(phase['unsampledSegmentIndices'],[1])
        self.assertEqual(phase['availablePeakRssKiB'],100)
        self.assertTrue(result['suppliedCoverageComplete'])
        self.assertFalse(result['sampledSegmentsComplete'])
        self.assertIsNone(result['segments'][1]['observedPeakRssKiB'])

    def test_crossing_and_touching_phase_boundaries_refused(self):
        for start,end in [(49,51),(49,50),(0,100)]:
            with self.subTest(start=start,end=end),self.assertRaises(ValueError):
                self.run_samples(samples=[replace(self.samples[0],start_ns=start,end_ns=end)])

    def test_unknown_gapped_overlapping_phase_schedules(self):
        for phases in ([Phase('new',0,100)], [Phase('walk',0,49),Phase('close',50,100)],
                       [Phase('walk',0,60),Phase('close',50,100)],[]):
            with self.subTest(phases=phases),self.assertRaises(ValueError):
                self.run_samples(phases=phases)

    def test_missing_duplicate_unregistered_and_wrong_start_identity(self):
        for readings in ((Reading(self.a,1),), (Reading(self.a,1),Reading(self.a,2)),
                         (Reading(self.a,1),Reading(Identity(11,102),2)),
                         (Reading(self.a,1),Reading(self.b,2),Reading(Identity(12,1),3))):
            with self.subTest(readings=readings),self.assertRaises(ValueError):
                self.run_samples(samples=[replace(self.samples[0],readings=readings)])

    def test_lifetime_crossings_and_unseen_short_lifetime_refused(self):
        for start,end in ((11,100),(0,12),(12,100)):
            with self.subTest(start=start,end=end),self.assertRaisesRegex(ValueError,'lifetime boundary'):
                self.run_samples(workers=[Lifetime(self.a,start,end),self.workers[1]])
        with self.assertRaisesRegex(ValueError,'no observation'):
            self.run_samples(workers=self.workers+[Lifetime(Identity(12,1),20,21)])

    def test_pid_reuse_requires_disjoint_lifetimes_and_exact_identity(self):
        reused = Identity(self.a.pid,200)
        workers = [Lifetime(self.a,0,50),Lifetime(reused,50,100)]
        samples = [Snapshot(10,12,(Reading(self.a,2),)),Snapshot(60,62,(Reading(reused,3),))]
        self.assertEqual(self.run_samples(workers=workers,samples=samples)['observedPeakRssKiB'],3)
        with self.assertRaisesRegex(ValueError,'reuse PID'):
            self.run_samples(workers=[Lifetime(self.a,0,51),Lifetime(reused,50,100)],samples=samples)
        with self.assertRaisesRegex(ValueError,'duplicate registered'):
            self.run_samples(workers=[self.workers[0],self.workers[0]])

    def test_empty_live_window_is_not_a_zero_measurement(self):
        workers = [Lifetime(self.a,0,50)]
        samples = [Snapshot(10,12,(Reading(self.a,1),)),Snapshot(60,63,())]
        with self.assertRaisesRegex(ValueError,'no registered live worker observation'):
            self.run_samples(workers=workers,samples=samples)

    def test_explicit_live_worker_zero_rss_remains_numeric(self):
        samples = [replace(s,readings=(Reading(self.a,0),Reading(self.b,0))) for s in self.samples]
        result = self.run_samples(samples=samples)
        self.assertEqual(result['availablePeakRssKiB'],0)
        self.assertTrue(result['suppliedCoverageComplete'])
        self.assertTrue(all(p['availablePeakRssKiB'] == 0 for p in result['phases'].values()))

    def test_numeric_validation_and_overbudget_values(self):
        for value in (True,-1,1.5,float('nan'),float('inf'),None,'1'):
            with self.subTest(value=value),self.assertRaises(ValueError):
                self.run_samples(samples=[replace(self.samples[0],readings=(Reading(self.a,value),Reading(self.b,1)))])
            with self.subTest(time=value),self.assertRaises(ValueError):
                self.run_samples(samples=[replace(self.samples[0],start_ns=value)])
        huge = 2**60
        samples = [replace(s,readings=(Reading(self.a,huge),Reading(self.b,1))) for s in self.samples]
        self.assertEqual(self.run_samples(samples=samples)['observedPeakRssKiB'],huge+1)

    def test_unordered_windows_and_missing_observations(self):
        for samples in ([],list(reversed(self.samples)),[self.samples[0],self.samples[0]]):
            with self.subTest(samples=samples),self.assertRaises(ValueError):
                self.run_samples(samples=samples)

    def test_empty_roster_never_yields_vacuous_zero_peak(self):
        for samples in ([],[Snapshot(10,12,()),Snapshot(60,63,())]):
            with self.subTest(samples=samples),self.assertRaisesRegex(ValueError,'missing registered workers'):
                reconcile_rss([],self.phases,samples)


if __name__ == '__main__':
    unittest.main()
