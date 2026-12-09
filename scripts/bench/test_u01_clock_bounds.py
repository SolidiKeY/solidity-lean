"""Pure causal-order bounds; no clock sampling or production telemetry."""
from dataclasses import FrozenInstanceError, replace
from itertools import combinations_with_replacement
import unittest

from u01_clock_bounds import Probe, WorkerClockBinding, bound_timestamp


class ClockBounds(unittest.TestCase):
    def setUp(self):
        self.binding = WorkerClockBinding('worker:pid10:start100','worker-monotonic','reference-monotonic')
        self.probes = [Probe(10,110,120),Probe(20,130,140),Probe(30,150,160)]

    def bounds(self, timestamp=25, probes=None, binding=None, start=100, end=200):
        return bound_timestamp(self.binding if binding is None else binding,
            self.probes if probes is None else probes,timestamp,spawn_before_ns=start,exit_after_ns=end)

    def test_intersection_uses_strict_causal_extrema(self):
        result = self.bounds()
        self.assertEqual((result['earliestNs'],result['latestNs']),(130,160))
        self.assertEqual(result['earlierProbeIndices'],[0,1])
        self.assertEqual(result['laterProbeIndices'],[2])
        self.assertEqual(result['uncertaintyWidthNs'],30)
        self.assertTrue(result['probeBracketed'])
        for field in ('accepted','clockCalibrationProved','eventLifetimeProved','causalProvenanceProved'):
            self.assertFalse(result[field])

    def test_equal_local_readings_never_imply_order(self):
        result = self.bounds(20)
        self.assertEqual((result['earliestNs'],result['latestNs']),(110,160))
        self.assertEqual(result['equalProbeIndices'],[1])
        probes = [Probe(20,110,120),Probe(20,130,140)]
        result = self.bounds(20,probes=probes)
        self.assertEqual((result['earliestNs'],result['latestNs']),(100,200))
        self.assertFalse(result['probeBracketed'])
        self.assertEqual(result['equalProbeIndices'],[0,1])

    def test_no_rate_interpolation_or_extrapolation(self):
        probes = [Probe(1,110,120),Probe(10**30,121,122)]
        result = self.bounds(10**20,probes=probes)
        self.assertEqual((result['earliestNs'],result['latestNs']),(110,122))
        result = self.bounds(10**40,probes=probes)
        self.assertEqual((result['earliestNs'],result['latestNs']),(121,200))
        result = self.bounds(0,probes=probes)
        self.assertEqual((result['earliestNs'],result['latestNs']),(100,120))

    def test_explicit_empty_probes_return_outer_lifetime_not_zero_uncertainty(self):
        result = self.bounds(probes=[])
        self.assertEqual((result['earliestNs'],result['latestNs']),(100,200))
        self.assertEqual(result['uncertaintyWidthNs'],100)
        self.assertEqual(result['coverage'],'incomplete-probe-coverage')
        self.assertFalse(result['probeBracketed'])
        with self.assertRaisesRegex(ValueError,'explicit probe sequence'):
            bound_timestamp(self.binding,None,25,spawn_before_ns=100,exit_after_ns=200)
        with self.assertRaises(TypeError):
            bound_timestamp(self.binding,[],25)

    def test_noninteger_negative_boolean_or_nonfinite_values_rejected(self):
        for value in (True,-1,1.5,float('nan'),float('inf'),None,'1'):
            with self.subTest(value=value),self.assertRaises(ValueError):
                self.bounds(value)
            with self.subTest(lifetime=value),self.assertRaises(ValueError):
                self.bounds(start=value)
            for field in ('local_ns','send_ns','receive_ns'):
                with self.subTest(field=field,value=value),self.assertRaises(ValueError):
                    self.bounds(probes=[replace(self.probes[0],**{field:value})])

    def test_reverse_overlap_and_outside_lifetime_rejected(self):
        for probes in ([Probe(1,120,110)],[Probe(1,99,110)],[Probe(1,190,201)],
                       [Probe(20,110,120),Probe(10,130,140)],
                       [Probe(10,110,130),Probe(20,120,140)],list(reversed(self.probes))):
            with self.subTest(probes=probes),self.assertRaises(ValueError):
                self.bounds(probes=probes)
        with self.assertRaisesRegex(ValueError,'lifetime'):
            self.bounds(start=200,end=100)

    def test_touching_requests_and_quantized_clock_are_allowed(self):
        result = self.bounds(15,probes=[Probe(10,110,120),Probe(20,120,120),Probe(20,120,140)])
        self.assertEqual((result['earliestNs'],result['latestNs']),(110,120))
        self.assertEqual(result['probeCount'],3)

    def test_finite_monotonic_clock_models_contain_actual_event_time(self):
        # External finite-model control, not a proof over all clocks. Probe
        # causality comes from chosen true reference ticks, independently of
        # the bound formula. Plateaus and jumps are both enumerated.
        for clock in combinations_with_replacement(range(3),6):
            probes = [Probe(clock[1],0,2),Probe(clock[4],3,5)]
            for actual_tick, local in enumerate(clock):
                with self.subTest(clock=clock,actual_tick=actual_tick):
                    result = self.bounds(local,probes=probes,start=0,end=5)
                    self.assertLessEqual(result['earliestNs'],actual_tick)
                    self.assertGreaterEqual(result['latestNs'],actual_tick)

    def test_binding_explicit_immutable_and_nonempty(self):
        for binding in ({},'worker',WorkerClockBinding('','a','b'),
                        WorkerClockBinding('worker',' ','ref'),WorkerClockBinding('worker','clock',None)):
            with self.subTest(binding=binding),self.assertRaisesRegex(ValueError,'binding'):
                self.bounds(binding=binding)
        with self.assertRaisesRegex(ValueError,'binding'):
            bound_timestamp(None,[],1,spawn_before_ns=0,exit_after_ns=2)
        with self.assertRaises(FrozenInstanceError):
            self.binding.local_clock = 'changed'


if __name__ == '__main__':
    unittest.main()
