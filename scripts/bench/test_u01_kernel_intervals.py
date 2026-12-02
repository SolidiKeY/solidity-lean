import struct
import random
import unittest
from u01_kernel_intervals import (Admission, WorkerBinding, PhaseSpan, KernelTelemetryError,
    read_sidecar, interval_union, partition_wall, FILE_BYTES, HEADER_BYTES, UPSTREAM)

BINDING = WorkerBinding(123, 456, 1, 'a' * 64, 'b' * 64)


def sidecar(records=()):
    data = bytearray(FILE_BYTES)
    data[:8] = b'U01KERN1'
    struct.pack_into('<17Q', data, 8, 1, 4096, 48, 65536, FILE_BYTES,
                     0x0102030405060708, 1, 123, 456, 1, 1,
                     len(records), len(records), 0, 0, 0, 10)
    data[256:320] = b'a' * 64
    data[320:360] = UPSTREAM
    data[384:448] = b'b' * 64
    for index, record in enumerate(records):
        struct.pack_into('<6Q', data, HEADER_BYTES + 48 * index,
                         index + 1, *record, index + 1)
    return bytes(data)


def read(data):
    return read_sidecar(data, binding=BINDING, lifetime_start_ns=0, lifetime_exit_ns=100)


class NativeTests(unittest.TestCase):
    def test_ready_zero_is_distinct_from_missing(self):
        self.assertEqual(read(sidecar()), [])
        for data in (b'', bytes(FILE_BYTES), sidecar()[:-1]):
            with self.assertRaises(KernelTelemetryError): read(data)

    def test_concurrent_records_and_kernel_rejection_are_preserved(self):
        data = sidecar([(30, 70, 123, (2 << 8) | 3), (20, 40, 124, (6 << 8))])
        result = read(data)
        self.assertEqual(result, [Admission(1, 30, 70, 123, True, 2, True),
                                  Admission(2, 20, 40, 124, False, 6, False)])
        self.assertEqual(interval_union([(r.start_ns, r.end_ns) for r in result]), [(20, 70)])

    def test_header_corruption(self):
        original = sidecar([(20, 30, 123, 3)])
        cases = [(8, 2), (16, 8), (24, 8), (32, 1), (40, 0), (48, 0),
                 (56, 2), (64, 124), (72, 0), (80, 2), (88, 0), (96, 2),
                 (104, 0), (112, 1), (120, 1), (128, 1), (136, 101), (144, 1)]
        for offset, value in cases:
            data = bytearray(original)
            struct.pack_into('<Q', data, offset, value)
            with self.subTest(offset=offset), self.assertRaises(KernelTelemetryError): read(bytes(data))
        for offset in (0, 256, 320, 360, 384, 448, FILE_BYTES - 1):
            data = bytearray(original)
            data[offset] ^= 1
            with self.subTest(offset=offset), self.assertRaises(KernelTelemetryError): read(bytes(data))

    def test_slot_corruption(self):
        original = sidecar([(20, 30, 123, 3)])
        for word, value in ((0, 2), (1, 9), (1, 31), (2, 101), (3, 0), (4, 4), (4, 7 << 8), (5, 0)):
            data = bytearray(original)
            struct.pack_into('<Q', data, HEADER_BYTES + word * 8, value)
            with self.subTest(word=word, value=value), self.assertRaises(KernelTelemetryError): read(bytes(data))

    def test_union(self):
        self.assertEqual(interval_union([(7, 9), (1, 5), (3, 8), (9, 10), (6, 6)]), [(1, 10)])
        for intervals in ([('bad', 1)], [(True, 1)], [(2, 1)], [(1,)]):
            with self.assertRaises(KernelTelemetryError): interval_union(intervals)

    def test_nested_partition_no_double_count(self):
        phases = [PhaseSpan('outer', 'run', 'walk', 10, 90),
                  PhaseSpan('wrapper', 'outer', 'kernel', 20, 80),
                  PhaseSpan('inner', 'wrapper', 'close', 30, 70)]
        totals = partition_wall(start_ns=0, end_ns=100, root_id='run', phases=phases,
                                kernel_intervals=[(40, 60), (45, 50), (50, 65)])
        self.assertEqual({k:v for k,v in totals.items() if v},
                         {'overhead':20, 'walk':40, 'close':15, 'kernel':25})

    def test_cross_worker_equal_labels_union_and_ambiguity_rejection(self):
        phases = [PhaseSpan('a', 'run', 'walk', 0, 60), PhaseSpan('b', 'run', 'walk', 40, 100)]
        totals = partition_wall(start_ns=0, end_ns=100, root_id='run', phases=phases, kernel_intervals=[])
        self.assertEqual(totals['walk'], 100)
        phases[1] = PhaseSpan('b', 'run', 'close', 40, 100)
        with self.assertRaisesRegex(KernelTelemetryError, 'ambiguous'):
            partition_wall(start_ns=0, end_ns=100, root_id='run', phases=phases, kernel_intervals=[])
        totals = partition_wall(start_ns=0, end_ns=100, root_id='run', phases=phases, kernel_intervals=[(40, 60)])
        self.assertEqual((totals['walk'], totals['kernel'], totals['close']), (40, 20, 40))

    def test_ancestry_and_lifetime_reject(self):
        cases = [[PhaseSpan('a', 'missing', 'walk', 0, 100)],
                 [PhaseSpan('a', 'a', 'walk', 0, 100)],
                 [PhaseSpan('a', 'b', 'walk', 0, 100), PhaseSpan('b', 'a', 'walk', 0, 100)],
                 [PhaseSpan('a', 'run', 'walk', 20, 80), PhaseSpan('b', 'a', 'close', 0, 100)],
                 [PhaseSpan('run', 'run', 'walk', 0, 100)]]
        for phases in cases:
            with self.subTest(phases=phases), self.assertRaises(KernelTelemetryError):
                partition_wall(start_ns=0, end_ns=100, root_id='run', phases=phases, kernel_intervals=[])
        for intervals in [[(90, 101)], [(101, 101)]]:
            with self.assertRaises(KernelTelemetryError):
                partition_wall(start_ns=0, end_ns=100, root_id='run', phases=[], kernel_intervals=intervals)

    def test_partition_matches_discrete_reference(self):
        rng = random.Random(4808)
        for trial in range(150):
            spans = []
            for i in range(20):
                owner = rng.choice([None] + spans)
                lo, hi = (0, 30) if owner is None else (owner.start_ns, owner.end_ns)
                a = rng.randint(lo, hi)
                b = rng.randint(a, hi)
                spans.append(PhaseSpan(str(i), 'run' if owner is None else owner.span_id,
                                       rng.choice(['walk', 'close', 'kernel']), a, b))
            kernels = [tuple(sorted([rng.randrange(31), rng.randrange(31)])) for _ in range(4)]
            expected = {'walk':0, 'close':0, 'kernel':0, 'overhead':0}
            ambiguous = False
            by_id = {s.span_id:s for s in spans}
            for tick in range(30):
                if any(a <= tick < b for a,b in kernels):
                    expected['kernel'] += 1
                    continue
                active = [s for s in spans if s.phase != 'kernel' and s.start_ns <= tick < s.end_ns]
                ancestors = set()
                for s in active:
                    parent = s.parent_id
                    while parent != 'run':
                        ancestors.add(parent)
                        parent = by_id[parent].parent_id
                labels = {s.phase for s in active if s.span_id not in ancestors}
                if len(labels) > 1:
                    ambiguous = True
                    break
                expected[next(iter(labels), 'overhead')] += 1
            rng.shuffle(spans)
            with self.subTest(trial=trial):
                if ambiguous:
                    with self.assertRaisesRegex(KernelTelemetryError, 'ambiguous'):
                        partition_wall(start_ns=0, end_ns=30, root_id='run', phases=spans, kernel_intervals=kernels)
                else:
                    actual = partition_wall(start_ns=0, end_ns=30, root_id='run', phases=spans, kernel_intervals=kernels)
                    self.assertEqual({k:v for k,v in actual.items() if v}, {k:v for k,v in expected.items() if v})

    def test_deep_tree_without_python_recursion(self):
        phases = [PhaseSpan(str(n), str(n-1) if n else 'run', 'walk', 0, 100) for n in range(2000)]
        totals = partition_wall(start_ns=0, end_ns=100, root_id='run', phases=list(reversed(phases)), kernel_intervals=[])
        self.assertEqual(totals['walk'], 100)


if __name__ == '__main__':
    unittest.main()
