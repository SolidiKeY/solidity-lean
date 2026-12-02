"""H4585 numerical budgets only; not admission, telemetry or baseline acceptance.

Call only with validated source-to-verdict milliseconds and simultaneous tree
RSS in KiB. These functions do not interpret producer output or change its
interface. The eventual complete-suite runner must validate identities, trust,
phase coverage and every selected declaration before using these calculations.
No baseline is written or refreshed here. Missing numbers raise ValueError.
"""
from decimal import Decimal
import math


WALL_CAP = {"fast": Decimal(10000), "certified": Decimal(60000)}
RSS_CAP = Decimal(4194304)


def number(value):
    """Reject booleans, strings, negative and nonfinite observations."""
    if type(value) not in (int, float):
        raise ValueError("observation must be a finite nonnegative number")
    if value < 0 or (isinstance(value, float) and not math.isfinite(value)):
        raise ValueError("observation must be a finite nonnegative number")
    return Decimal(str(value))


def repetition_maximum(values):
    if not isinstance(values, (list, tuple)) or len(values) != 3:
        raise ValueError("exactly three measured repetitions required")
    return max(number(value) for value in values)


def function_violations(mode, wall_ms, tree_rss_kib, *, baseline=None):
    """Return exceeded caps for one declaration/mode; equality passes.

    baseline, when supplied, is (three wall observations, three tree RSS
    observations) for the same accepted declaration/mode. None selects only
    absolute checks for the first baseline candidate, never acceptance of it.
    Returning [] establishes numerical compliance only.
    """
    if mode not in WALL_CAP:
        raise ValueError("mode must be fast or certified")
    wall = repetition_maximum(wall_ms)
    rss = repetition_maximum(tree_rss_kib)
    wall_cap, rss_cap = WALL_CAP[mode], RSS_CAP
    if baseline is not None:
        if not isinstance(baseline, (list, tuple)) or len(baseline) != 2:
            raise ValueError("baseline requires wall and RSS repetitions")
        wall_cap = min(wall_cap, repetition_maximum(baseline[0]) * Decimal("1.20") + 100)
        rss_cap = min(rss_cap, repetition_maximum(baseline[1]) * Decimal("1.10") + 16384)
    return [name for name, value, cap in
            (("wallMs", wall, wall_cap), ("treeRssKiB", rss, rss_cap)) if value > cap]


def fast_percentile_violations(wall_repetitions, *, selected_count):
    """Nearest-rank p50/p95 over each declaration's maximum of three.

    selected_count must come from the complete selected manifest, not observed
    successes. Identity/uniqueness checks belong to the caller; equal counts
    alone do not establish completeness. Missing repetitions cannot be dropped.
    """
    if type(selected_count) is not int or selected_count <= 0:
        raise ValueError("nonempty selected declaration denominator required")
    if not isinstance(wall_repetitions, (list, tuple)) or len(wall_repetitions) != selected_count:
        raise ValueError("observations must cover the selected denominator")
    maxima = sorted(repetition_maximum(row) for row in wall_repetitions)
    return [name for name, percent, cap in (("fastP50WallMs", 50, 1000), ("fastP95WallMs", 95, 10000))
            if maxima[(percent * selected_count + 99) // 100 - 1] > cap]
