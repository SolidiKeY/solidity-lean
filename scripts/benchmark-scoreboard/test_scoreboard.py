#!/usr/bin/env python3
"""Self-test of scoreboard.py (run: python3 -B scripts/benchmark-scoreboard/test_scoreboard.py)."""
import io, json, os, subprocess, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import census as C  # noqa: E402
import scoreboard as S  # noqa: E402

PART1 = '''import Foo
/-! doc: `md% M "row" { C: [f ✓ t] }` is the notation -/
syntax "md% " ident : term
def census1 : List Entry := [
  md% Algorithms.Gcd { Gcd: [gcd ✓] },  -- comment ]
  md% Bytes.Hex "Lookup; `hexDigit` unknown (closer lacks mask-as-modulo), \\"quoted\\" [x]." {
  Hex: [hexDigit ⁇ hexTarget, «exists» ✓ exists_obligation] }]
'''
PART2 = '''def census2 : List Entry := [
  md% Tokens.T "Token. `transfer`: unknown at guarded two-key frames. `mint` unknown: pay ledger rule missing." {
  T: [transfer ⁇, mint ⁇ mint_obligation, burn ✗ burn_refuted], U: [] }, md% Empty { } ]
def census : List Entry := census1 ++ census2
'''


def g(*a, cwd):
    return subprocess.run(["git", *a], cwd=cwd, check=True, capture_output=True, text=True,
                          env=dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
                                   GIT_COMMITTER_EMAIL="t@t")).stdout.strip()


class Repo(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(); self.d = self.tmp.name
        g("init", "-q", "-b", "master", cwd=self.d)
        self.put(PART1, PART2)
        for m in ("Algorithms/Gcd", "Bytes/Hex", "Tokens/T", "Empty"): self.write(f"{C.CORPUS_DIR}/{m}.lean", "-- m\n")
        self.base = self.commit("base")
        self.pin = os.path.join(self.d, "baseline.json")
        with open(self.pin, "w") as f: json.dump({"proved": 2, "refuted": 1, "unknown": 3, "total": 6}, f)

    def tearDown(self): self.tmp.cleanup()

    def write(self, path, text):
        p = os.path.join(self.d, path); os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w", encoding="utf-8") as f: f.write(text)

    def put(self, p1, p2):
        self.write(C.CENSUS_FILES[0], p1); self.write(C.CENSUS_FILES[1], p2)

    def commit(self, msg):
        g("add", "-A", cwd=self.d); g("commit", "-q", "--allow-empty", "-m", msg, cwd=self.d)
        return g("rev-parse", "HEAD", cwd=self.d)

    def rows(self): return S.rows(C.load(self.d))

    def check(self, **kw):
        out = io.StringIO(); ok = S.check(self.rows(), self.d, self.base, self.pin, out=out, **kw)
        return ok, out.getvalue()

    def test_parse_counts(self):
        rs = self.rows()
        self.assertEqual(S.counts(rs), {"proved": 2, "refuted": 1, "unknown": 3, "total": 6})
        hex_ = [r for r in rs if r["module"] == "Bytes.Hex"]
        self.assertEqual([(r["fn"], r["verdict"], r["ref"]) for r in hex_],
                         [("hexDigit", "unknown", "hexTarget"), ("exists", "proved", "exists_obligation")])
        self.assertIn('"quoted" [x]', hex_[0]["gap"])

    def test_coverage(self):
        self.assertEqual(S.coverage(C.load(self.d), self.d), ([], []))
        self.write(f"{C.CORPUS_DIR}/New.lean", "-- new\n")
        self.assertEqual(S.coverage(C.load(self.d), self.d), (["New"], []))

    def test_reasons(self):
        reasons = S.load_reasons()
        by = {r["fn"]: S.classify(r, reasons)[0] for r in self.rows() if r["verdict"] == "unknown"}
        self.assertEqual(by, {"hexDigit": "bitwise laws", "transfer": "two-key or mapping frame closer",
                              "mint": "pay ledger rule missing"})
        out = io.StringIO(); S.report(self.rows(), reasons, out)
        self.assertIn("2 proved / 1 refuted / 3 unknown of 6", out.getvalue())

    def test_unchanged_passes(self):
        ok, rep = self.check(); self.assertTrue(ok, rep)

    def test_proof_lowers_unknown(self):
        self.put(PART1, PART2.replace("transfer ⁇", "transfer ✓")); self.commit("prove")
        ok, rep = self.check(); self.assertTrue(ok, rep); self.assertIn("unknown -1", rep)
        self.assertIn("lower the pin", rep)
        self.assertTrue(S.update(self.rows(), self.pin, out=io.StringIO()))
        with open(self.pin) as f: self.assertEqual(json.load(f)["unknown"], 2)

    def test_new_unknown_fails(self):
        self.put(PART1, PART2.replace("U: []", "U: [g ⁇]")); self.commit("more")
        ok, rep = self.check(); self.assertFalse(ok)
        self.assertIn("exceeds the pinned 3", rep); self.assertIn("new unknown Tokens.T.U.g", rep)
        self.assertFalse(S.update(self.rows(), self.pin, out=io.StringIO()))

    def test_proved_to_unknown_fails(self):
        self.put(PART1.replace("gcd ✓", "gcd ⁇"), PART2); self.commit("regress")
        ok, rep = self.check(); self.assertFalse(ok); self.assertIn("at the merge base", rep)

    def test_pin_is_a_floor(self):
        with open(self.pin, "w") as f: json.dump({"unknown": 2}, f)
        ok, rep = self.check(); self.assertFalse(ok); self.assertIn("exceeds the pinned 2", rep)

    def test_removal_fails_unless_opted_in(self):
        self.put(PART1, PART2.replace("transfer ⁇, ", "")); self.commit("drop")
        ok, rep = self.check(); self.assertFalse(ok); self.assertIn("removed unknown Tokens.T.T.transfer", rep)
        ok, rep = self.check(allow_removed=True); self.assertTrue(ok, rep)

    def test_bad_census_errors(self):
        self.put(PART1.replace("gcd ✓", "gcd"), PART2)
        with self.assertRaises(ValueError): C.load(self.d)
        self.put("def nothing := 1\n", PART2)
        with self.assertRaisesRegex(ValueError, "census1"): C.load(self.d)

    def test_comment_and_string_markers(self):
        self.put(PART1.replace("-- comment ]", "-- comment /- ]").replace("Lookup;", "Lookup /- x;"), PART2)
        self.assertEqual(S.counts(self.rows())["total"], 6)

    def test_per_merge_not_netted(self):
        run = lambda *x: subprocess.run([sys.executable, "-B", os.path.join(HERE, "scoreboard.py"), "check", "--root",
                                         self.d, "--base", self.base, "--baseline", self.pin, *x],
                                        capture_output=True, text=True, cwd=self.d)
        for i, (p2, msg) in enumerate(((PART2.replace("U: []", "U: [g ⁇]"), "raise"),
                                       (PART2.replace("U: []", "U: [g ⁇]").replace("transfer ⁇", "transfer ✓"), "lower"))):
            g("checkout", "-q", "-b", f"l{i}", cwd=self.d); self.put(PART1, p2); self.commit(msg)
            g("checkout", "-q", "master", cwd=self.d); g("merge", "-q", "--no-ff", f"l{i}", "-m", f"m{i}", cwd=self.d)
        self.assertEqual(run().returncode, 0, run().stdout)
        r = run("--per-merge"); self.assertEqual(r.returncode, 1, r.stdout); self.assertIn("new unknown Tokens.T.U.g", r.stdout)

    def test_cli(self):
        r = subprocess.run([sys.executable, "-B", os.path.join(HERE, "scoreboard.py"), "check", "--root", self.d,
                            "--base", self.base, "--baseline", self.pin], capture_output=True, text=True, cwd=self.d)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr); self.assertIn("benchmark-scoreboard: PASS", r.stdout)


class Live(unittest.TestCase):
    def test_repository_census(self):
        root = S.repo_root(); entries = C.load(root)
        self.assertEqual(S.coverage(entries, root), ([], []))
        c = S.counts(S.rows(entries))
        with open(S.BASELINE) as f: pin = json.load(f)
        self.assertLessEqual(c["unknown"], pin["unknown"])


if __name__ == "__main__":
    unittest.main()
