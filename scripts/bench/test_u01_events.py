"""Protocol controls, including output from the actual JS emitter."""
import copy
import io
import json
from pathlib import Path
import subprocess
import unittest
from u01_events import EventError, MAX_RECORD_BYTES, validate_worker

ROOT = Path(__file__).resolve().parents[2]
IDENTITY = dict(runId="run", workerId="123:456", clockId="node-hrtime", selectionId="selected(signature)", mode="certified")
COVERAGE = "u01-js-entrypoints-v1-partial"


def encoded(events):
    return b"".join((json.dumps(event) + "\n").encode() for event in events)


def validate(raw):
    return validate_worker(io.BytesIO(raw), identity=IDENTITY,
                           parent_span_id="supervisor", coverage_id=COVERAGE)


class EventsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        code = """
import {createTelemetry} from './scripts/bench/telemetry.mjs';
const t = createTelemetry({schemaVersion:1, runId:'run', selectionId:'selected(signature)',
mode:'certified', parentSpanId:'supervisor'}, {workerId:'123:456', write:b=>process.stdout.write(b)});
const a = t.begin('walk'), b = t.begin('kernel');
t.end(b, 'error'); t.end(a, 'ok'); t.finish();
"""
        cls.raw = subprocess.check_output(["node", "--input-type=module", "-e", code], cwd=ROOT)
        cls.events = [json.loads(line) for line in cls.raw.splitlines()]

    def test_real_js_nested_stream(self):
        self.assertEqual(validate(self.raw), self.events)
        # Operation error is preserved; framing validity says nothing about proof verdict.
        self.assertEqual(self.events[2]["outcome"], "error")

    def test_loss_truncation_duplicates_and_trailing(self):
        variants = [b"", self.raw[:-1], encoded(self.events[:-1]),
                    encoded(self.events[1:]), encoded(self.events[:1] + self.events),
                    self.raw + b"\n", b" " * MAX_RECORD_BYTES + b"\n"]
        for raw in variants:
            with self.subTest(raw=raw[:80]), self.assertRaises(EventError):
                validate(raw)

    def test_field_and_identity_corruption(self):
        cases = [(0, "schemaVersion", True), (0, "sequence", True), (0, "workerId", "other"),
                 (0, "selectionId", "other"), (0, "mode", "fast"), (0, "clockId", "other"),
                 (0, "monoNs", "1.5"), (1, "monoNs", "0"), (0, "phase", []),
                 (0, "phase", "unknown"), (0, "parentSpanId", "missing"),
                 (1, "parentSpanId", "supervisor"), (1, "spanId", "123:456:1"),
                 (0, "outcome", "ok"), (2, "outcome", None), (2, "spanId", "other"),
                 (4, "lastSequence", True), (4, "spanCount", 99),
                 (4, "coverageId", "complete"), (0, "spanId", "\ud800")]
        for index, key, value in cases:
            events = copy.deepcopy(self.events)
            events[index][key] = value
            with self.subTest(key=key, value=value), self.assertRaises(EventError):
                validate(encoded(events))

    def test_unknown_missing_duplicate_fields(self):
        events = copy.deepcopy(self.events)
        events[0]["extra"] = 1
        with self.assertRaises(EventError): validate(encoded(events))
        del events[0]["extra"]
        del events[0]["phase"]
        with self.assertRaises(EventError): validate(encoded(events))
        with self.assertRaises(EventError):
            validate(self.raw.replace(b'"schemaVersion":1', b'"schemaVersion":1,"schemaVersion":1', 1))

    def test_non_object_and_nonfinite(self):
        for raw in (b"[]\n", b"null\n", b'{"event":NaN}\n', b"\xff\n", b"[" * 20000 + b"0" + b"]" * 20000 + b"\n"):
            with self.subTest(raw=raw), self.assertRaises(EventError): validate(raw)

    def test_external_parent_collision(self):
        events = copy.deepcopy(self.events)
        original = events[0]["spanId"]
        for event in events:
            for key in ("spanId", "parentSpanId"):
                if event.get(key) == original:
                    event[key] = "supervisor"
        with self.assertRaisesRegex(EventError, "reused span id"):
            validate(encoded(events))

    def test_derived_span_length(self):
        code = """
import {createTelemetry} from './scripts/bench/telemetry.mjs';
const t = createTelemetry({schemaVersion:1, runId:'run', selectionId:'selected(signature)',
mode:'certified', parentSpanId:'supervisor'}, {workerId:'x'.repeat(4096), write:b=>process.stdout.write(b)});
const a = t.begin('walk'), b = t.begin('kernel');
t.end(b, 'ok'); t.end(a, 'ok'); t.finish();
"""
        raw = subprocess.check_output(["node", "--input-type=module", "-e", code], cwd=ROOT)
        self.assertEqual(len(validate_worker(io.BytesIO(raw), identity={**IDENTITY, "workerId":"x"*4096},
                                            parent_span_id="supervisor", coverage_id=COVERAGE)), 5)

    def test_unbalanced_finish(self):
        events = copy.deepcopy(self.events)
        events = events[:2] + events[-1:]
        events[-1]["sequence"] = 3
        events[-1]["lastSequence"] = 2
        with self.assertRaisesRegex(EventError, "unfinished spans"):
            validate(encoded(events))


if __name__ == "__main__":
    unittest.main()
