"""Strict U01 per-worker event framing. Not coverage or measurement acceptance.

The caller supplies independently registered worker/run identities and the reviewed
producer coverage id. This module cannot establish source coverage, clock alignment,
process lifetime, phase RSS, admission or a successful verifier verdict.
"""
import json
import re

MAX_RECORD_BYTES = 65536
PHASES = frozenset(("source-compile", "import-elaborate", "prepare", "walk", "close",
                    "kernel", "audit", "native-prepare", "native-check", "overhead"))
COMMON = frozenset(("schemaVersion", "runId", "workerId", "sequence", "monoNs",
                    "clockId", "selectionId", "mode", "event"))
SPAN = frozenset(("spanId", "parentSpanId", "phase", "outcome"))
FINISH = frozenset(("lastSequence", "spanCount", "coverageId"))
IDENTITY = frozenset(("runId", "workerId", "clockId", "selectionId", "mode"))


class EventError(ValueError):
    """The worker stream cannot be used for measurement."""


def _require(condition, message):
    if not condition:
        raise EventError(message)


def _text(value, limit=4096):
    # Match the JS producer's UTF-16 code-unit bound, including non-BMP text.
    try:
        return (isinstance(value, str) and 0 < len(value.encode("utf-16-le")) // 2 <= limit)
    except UnicodeError:
        return False


def _object(pairs):
    result = {}
    for key, value in pairs:
        _require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def validate_worker(stream, *, identity, parent_span_id, coverage_id):
    """Read a bounded binary JSONL stream and return its validated events.

    Callers must also require exactly the registered set of worker streams. An
    explicitly supplied partial coverage id permits protocol tests only; it is
    never promoted here to a claim of complete production telemetry.
    """
    _require(set(identity) == IDENTITY, "exact worker identity required")
    _require(all(_text(v) for v in identity.values()), "invalid worker identity")
    _require(identity["mode"] in ("fast", "certified"), "invalid mode")
    _require(_text(parent_span_id) and _text(coverage_id), "invalid producer context")
    events, stack, seen = [], [], set()
    last_time, finished = -1, False
    while True:
        raw = stream.readline(MAX_RECORD_BYTES + 1)
        if not raw:
            break
        _require(isinstance(raw, bytes), "binary event stream required")
        _require(not finished, "trailing record after finish")
        _require(len(raw) <= MAX_RECORD_BYTES and raw.endswith(b"\n"),
                 "oversized or truncated event record")
        try:
            event = json.loads(raw.decode("utf-8"), object_pairs_hook=_object,
                               parse_constant=lambda _: (_ for _ in ()).throw(EventError("nonfinite JSON")))
        except (ValueError, UnicodeError, RecursionError) as error:
            raise EventError(f"invalid event JSON: {error}") from error
        _require(isinstance(event, dict), "event must be an object")
        kind = event.get("event")
        _require(kind in ("begin", "end", "finish"), "unknown event")
        _require(set(event) == COMMON | (FINISH if kind == "finish" else SPAN),
                 "unexpected or missing event fields")
        _require(type(event["schemaVersion"]) is int and event["schemaVersion"] == 1,
                 "unknown schema")
        _require(type(event["sequence"]) is int and event["sequence"] == len(events) + 1,
                 "lost or duplicate sequence")
        _require(all(event[key] == value for key, value in identity.items()),
                 "worker identity mismatch")
        stamp = event["monoNs"]
        _require(isinstance(stamp, str) and re.fullmatch(r"[0-9]{1,32}", stamp),
                 "invalid monotonic timestamp")
        now = int(stamp)
        _require(now >= last_time, "backwards clock")
        last_time = now
        if kind == "finish":
            _require(not stack, "unfinished spans")
            _require(type(event["lastSequence"]) is int and event["lastSequence"] == len(events),
                     "incorrect last sequence")
            _require(type(event["spanCount"]) is int and event["spanCount"] == len(seen),
                     "incorrect span count")
            _require(event["coverageId"] == coverage_id, "unreviewed producer coverage")
            finished = True
        else:
            _require(_text(event["spanId"], MAX_RECORD_BYTES) and _text(event["parentSpanId"], MAX_RECORD_BYTES), "invalid span identity")
            _require(isinstance(event["phase"], str) and event["phase"] in PHASES, "unknown phase")
            if kind == "begin":
                _require(event["spanId"] not in seen and event["spanId"] != parent_span_id, "reused span id")
                _require(event["outcome"] is None, "begin outcome must be null")
                _require(event["parentSpanId"] == (stack[-1]["spanId"] if stack else parent_span_id),
                         "incorrect parent span")
                seen.add(event["spanId"])
                stack.append(event)
            else:
                _require(bool(stack), "end without begin")
                _require(all(event[key] == stack[-1][key] for key in ("spanId", "parentSpanId", "phase")),
                         "unbalanced end")
                _require(event["outcome"] in ("ok", "error", "cancelled"), "invalid end outcome")
                stack.pop()
        events.append(event)
    _require(finished, "missing finish record")
    return events
