#!/usr/bin/env python3
"""Refute-first: test goal statements on random instances before a lane proves them.

  run.py                         every open goal of the roadmap
  run.py GOAL...                 these goals (a full name or its last part)
  run.py --module M --decl D     a plan step's goal_decl: any `def D : Prop` of module M
  run.py --self-test             planted statements: the false ones must be caught

Prints one JSON object per goal, with `verdict` one of statement-false, false-until-data,
no-counterexample, partly-tested, untested; `--text` prints a readable report instead. The verdicts and
their evidence are described in Solidity/Tools/RefuteFirst/Statement.lean.

It builds the modules it needs first. Do not start two runs, or a run beside another build, in one
checkout while something is left to build: a process can then die of SIGBUS.

Exit 0 = no statement is false, 1 = some statement-false, 2 = none is, but a goal or one of
its conjuncts could not be run (an error or a timeout).
"""
import argparse, collections, concurrent.futures, json, os, pathlib, re, signal, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
ALL = "Solidity.Tools.RefuteFirst.All"
PIN = re.compile(r"\b(open|proved|unstated) (Solidity\.\S+) ←")
STEP = re.compile(r"\bplan (\S+)")
GOAL = re.compile(r"^@\[goal\b.*?\]\s*(?:(?:/--.*?-/|noncomputable|protected)\s*)*def\s+(\S+)", re.S | re.M)


def registry(root=ROOT):
    """Goal name -> module, from the `@[goal …]` tags under Solidity/Goals."""
    goals = {}
    for path in sorted((root / "Solidity/Goals").rglob("*.lean")):
        text = path.read_text()
        module = ".".join(path.relative_to(root).with_suffix("").parts)
        for m in GOAL.finditer(text):
            scope = []
            for kind, name in re.findall(r"^(?:noncomputable )?(namespace|section|mutual|end)\b[ \t]*(\S*)",
                                         text[:m.start()], re.M):
                if kind == "end":
                    scope and scope.pop()
                else:
                    scope.append(name if kind == "namespace" else "")
            goals[".".join([s for s in scope if s] + [m[1]])] = module
    return goals


def pins(root=ROOT):
    """Goal name -> (status, plan step), from the `#roadmap` pins under Solidity/Examples/Goals.
    `proved` wins: a pin of a module that does not import the proof reads `open`."""
    status = {}
    for path in sorted((root / "Solidity/Examples/Goals").rglob("*.lean")):
        for line in path.read_text().splitlines():
            if m := PIN.search(line):
                step = STEP.search(line, m.end())
                if status.get(m[2], ("",))[0] != "proved":
                    status[m[2]] = (m[1], step and step[1].rstrip(","))
    return status


def lean(module, command, timeout):
    """The messages of one command, or an error."""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", prefix="refute-") as f:
        f.write(f"import {ALL}\nimport {module}\n{command}\n")
        f.flush()
        # not `lake env lean`: that reads .lake/build, where Lake leaves the old `.olean` of a
        # module whose current one it took from its artifact cache
        p = subprocess.Popen(["lake", "-q", "lean", f.name, "--", "--json", "--tstack=131072"], cwd=ROOT,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                             start_new_session=True)
        try:
            out, err = p.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            return [], f"timed out after {timeout} s"
        finally:
            # `lean` is a child of `lake`: end the whole group this call started
            if p.poll() is None:
                os.killpg(p.pid, signal.SIGKILL)
                p.communicate()
    infos, errors = [], []
    for line in out.splitlines():
        try:
            message = json.loads(line)
        except ValueError:
            errors.append(line)
            continue
        (errors if message["severity"] == "error" else infos).append(message["data"])
    if not errors and p.returncode:
        errors.append(err.strip() or f"lean exited with code {p.returncode}")
    return infos, "\n".join(errors)


def count(goal, module, timeout):
    infos, error = lean(module, f"#refute_parts {goal}", timeout)
    found = re.search(r"parts (\d+)", " ".join(infos))
    return (int(found[1]), "") if found else (0, error or "no answer")


def part(goal, module, k, args):
    infos, error = lean(module, f"#refute_first json {goal} (part := {k}) (cases := {args.cases}) "
                                f"(seed := {args.seed}) (size := {args.size})", args.timeout)
    for data in infos:
        if data.startswith("{"):
            return json.loads(data)
    gap = {"statement": f"conjunct {k}", "evidence": "", "tried": 0, "discarded": 0,
           "witness": None, "gaps": [" ".join(error.split())[:300] or "no answer"]}
    return {"goal": goal, "verdict": "untested", "data": None, "parts": [gap], "error": True}


def verdict(parts, data):
    """`Report.verdict` over the conjuncts of a goal."""
    if any(p["witness"] is not None for p in parts):
        return "false-until-data" if data else "statement-false"
    tested = [p["discarded"] < p["tried"] for p in parts]
    return "no-counterexample" if all(tested) and not any(p["gaps"] for p in parts) else "partly-tested" if any(tested) else "untested"


def merge(reports):
    """One report from those of a goal's conjuncts."""
    parts = [p for r in reports for p in r["parts"]]
    data = next((r["data"] for r in reports if r["data"]), None)
    return {"goal": reports[0]["goal"], "verdict": verdict(parts, data), "data": data, "parts": parts}


PLANTED = {"subtraction": "statement-false", "guarded": "statement-false", "side": "untested",
           "beside": "statement-false", "heap": "statement-false",
           "reverse": "no-counterexample", "half": "partly-tested", "inner": "partly-tested", "rare": "untested", "unseen": "untested"}


def self_test():
    """The planted statements of SelfTest.lean through this script, and the goal listing."""
    module = "Solidity.Tools.RefuteFirst.SelfTest"
    r = subprocess.run([sys.executable, __file__, "--module", module,
                        *(a for n in PLANTED for a in ("--decl", f"{module}.{n}"))],
                       capture_output=True, text=True)
    got = {x["goal"].rsplit(".", 1)[1]: x["verdict"] for x in map(json.loads, r.stdout.splitlines())}
    ok = got == PLANTED and r.returncode == 1
    goals = registry()
    lost = sorted(set(pins()) - set(goals))
    print(f"planted: {'ok' if ok else f'exit {r.returncode}, {got} {r.stderr}'}")
    print(f"goals: {len(goals)}, pinned but not found: {', '.join(lost) or 'none'}")
    return 0 if ok and not lost else 1


def text(report):
    lines = [f"{report['verdict']} {report['goal']}"
             + (f" (plan {report['step']})" if report.get("step") else "")
             + (f": {report['data']}" if report.get("data") else "")]
    for p in report["parts"]:
        done = p["tried"] - p["discarded"]
        state = (f"FALSE ({p['evidence']})" if p["witness"] is not None
                 else f"ok ({p['evidence']}, {done} of {p['tried']} cases)" if done else "untested")
        lines.append(f"  {state}: {p['statement']}")
        lines += [f"      {w}" for w in p["witness"] or []] + [f"    gap: {g}" for g in p["gaps"]]
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("goals", nargs="*")
    ap.add_argument("--module", help="the module of --decl")
    ap.add_argument("--decl", action="append", default=[], help="a proposition of --module")
    ap.add_argument("--proved", action="store_true",
                    help="the proved goals: a control, none may come out false")
    ap.add_argument("--cases", type=int, default=100)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--size", type=int, default=6)
    ap.add_argument("--timeout", type=int, default=100, help="seconds for each conjunct")
    ap.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    ap.add_argument("--text", action="store_true")
    ap.add_argument("--list", action="store_true", help="only list the goals that would run")
    ap.add_argument("--no-build", action="store_true", help="the modules are already built")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    if bool(args.decl) != bool(args.module):
        ap.error("--module and --decl go together")

    modules, status = registry(), pins()
    if args.decl:
        chosen = {d: args.module for d in args.decl}
    elif args.goals:
        chosen = {}
        for g in args.goals:
            names = [n for n in modules if n == g or n.endswith("." + g)]
            if len(names) != 1:
                ap.error(f"{g}: {'ambiguous: ' + ', '.join(names) if names else 'no such goal'}")
            chosen[names[0]] = modules[names[0]]
    else:
        # a goal no pin mentions is run too: better one test more than one missed
        chosen = {n: m for n, m in modules.items()
                  if (status.get(n, ("open",))[0] == "proved") == args.proved}
    if args.list:
        for n, m in chosen.items():
            print(n, status.get(n, ("unpinned", None))[0], status.get(n, (None, None))[1] or "-", m)
        return 0
    if not args.no_build:
        r = subprocess.run(["lake", "build", ALL, *sorted(set(chosen.values()))], cwd=ROOT,
                           capture_output=True, text=True)
        if r.returncode:
            print(r.stdout + r.stderr, file=sys.stderr)
            return 2

    failed, false = False, False
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        counts = {g: pool.submit(count, g, m, args.timeout) for g, m in chosen.items()}
        parts = collections.defaultdict(list)
        errors = {}
        for g, f in counts.items():
            n, errors[g] = f.result()
            parts[g] = [pool.submit(part, g, chosen[g], k, args) for k in range(n)]
        for g in chosen:
            if not parts[g]:
                failed = True
                print(f"{g}: {errors[g]}", file=sys.stderr)
                continue
            reports = [f.result() for f in parts[g]]
            failed |= any(r.get("error") for r in reports)
            report = merge(reports)
            report["step"] = status.get(g, (None, None))[1]
            false |= report["verdict"] == "statement-false"
            print(text(report) if args.text else json.dumps(report), flush=True)
    return 1 if false else 2 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
