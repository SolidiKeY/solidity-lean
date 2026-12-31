import Solidity.Examples.Tactics.SmtRefute.Replay
import Solidity.Syntax.Contract

/-!
# Mutation kills: the SMT refuter

Checks on definitions of `Tools/SmtRefute/{Leaf,Replay,Run}.lean` that fail under a
one-change mutant of the definition which the refuter's own modules and pins
(`Examples/Tactics/SmtRefute/`) accepted. No solver is needed: queries are compared as
text, models are fixed, and the solver process is a shell script printing fixed answers.

The checks are about the tool, not about soundness: the counterexample in a row it reports is
`certified: false`, and `Assignment.not_valid_of_replay` turns a replay into a refutation only
from a proof that the interpreter evaluates the obligation to `ff`.
-/

namespace Solidity.Examples.MutationKills.SmtRefute

open Lean Solidity Solidity.Decide Solidity.Tools Solidity.Tools.SmtRefute
open Solidity.Examples.Tactics.SmtRefute.Replay (closedSpecs)

def Probe : Contract := { vars := [
  ("n", .prim .uint), ("k", .prim .uint), ("flag", .prim .bool), ("xs", .ref (.array (.prim .uint))),
  ("m", .ref (.mapping .uint (.prim .uint))), ("tok", .ref (.struct "Token"))] }

/-! ## The query (`Leaf.lean`) -/

/-- What the printer makes of a term: definedness, value, facts asserted. -/
def enc {s : Srt} (t : LTm Probe s) : String × String × List String :=
  let ((d, v), s) := (tm t).run {}
  (d, v, s.facts.toList)

def u (k : Nat) : LTm Probe (.val .uint) := .var k
def i (k : Nat) : LTm Probe (.val .int) := .var k
def root (r : Name) {T : Ty} (h : Probe.rootType r = some T) : LTm Probe (.path T) := .app0 (.root r h)
def xs : LTm Probe (.path (.ref (.array (.prim .uint)))) := root "xs" rfl
def flag : LTm Probe (.path (.prim .bool)) := root "flag" rfl

/-- The part of a query after its declarations. -/
def asserts (q : Query) : List String := (q.text.splitOn "\n").filter (·.startsWith "(assert")

-- Bounds and literals. Mutants: `uB`, `iB` off by a bit; `intLit` without its sign;
-- `range .int` that of `uint`; `primSort .bool` an `Int`.
#guard uB == "115792089237316195423570985008687907853269984665640564039457584007913129639936"
#guard iB == "57896044618658097711785492504343953926634992332820282019728792003956564819968"
#guard (intLit 5, intLit (-5)) == ("5", "(- 5)")
#guard range "x" .int == s!"(and (<= (- {iB}) x) (< x {iB}))"
#guard [PrimTy.bool, .uint, .int].map primSort == ["Bool", "Int", "Int"]

-- Names stay distinct. Mutants: `sanitize` drops other characters; `srtStr` prints a memory
-- value's sort as a storage value's; `declare` repeats a declaration.
#guard sanitize "a.b" == "a_46_b"
#guard srtStr (.mv .uint) != srtStr (.sv .uint)
#guard ((Tools.SmtRefute.declare "a" "A" *> Tools.SmtRefute.declare "a" "A").run {}).2.decls == #["A"]

-- Every fact is kept, and a false conjunct is false. Mutants: `fact` keeps the first; `conj`
-- reads a `false` conjunct as `true`.
#guard ((fact "a" *> fact "b").run {}).2.facts == #["a", "b"]
#guard conj ["x", "true", "false"] == "false"

-- KeY integers are SMT integers. Mutant: `sortOf .kint` an uninterpreted sort.
#guard ((sortOf .kint).run {}).1 == "Int"

-- A halting `bool` term has the value `false`, next to the definedness `false`. Mutant: `junk` says `true`.
#guard enc (.err : LTm Probe (.val .bool)) == ("false", "false", [])

-- An abstracted operator keeps its definedness predicate and its result's range.
-- Mutants: `abstractApp` without `d_…`; `rangeOf` always `true`.
#guard ((abstractApp "o" [] (.val .uint)).run {}).1 == ("d_" ++ sanitize "o:->vuint", "f_" ++ sanitize "o:->vuint")
#guard ((abstractApp "o" [] (.val .uint)).run {}).2.facts == #[range ("f_" ++ sanitize "o:->vuint") .uint]

-- `true` keys the cell `1`, as `denote?` reads it back. Mutant: `keyOf` swaps the branches.
#guard keyOf .bool "b" == "(ite b 1 0)"

-- An absent location reads its default. Mutants: `obsFacts` without that fact; `dflt .bool` `true`.
#guard (enc (.obsW flag)).2.2 == ["true", "(=> (not (oh (proot \"flag\"))) (= (ow_bool (proot \"flag\")) false))"]

-- Solidity's division truncates and its remainder takes the dividend's sign.
-- Mutants: `tdiv`, `tmod` on absolute values or Euclidean.
#guard tdiv "x" "y" ==
  "(ite (= (< x 0) (< y 0)) (div (abs x) (abs y)) (- (div (abs x) (abs y))))"
#guard tmod "x" "y" == "(ite (< x 0) (- (mod (abs x) (abs y))) (mod (abs x) (abs y)))"

-- Mutants: `numBinop` reads `<` as `<=`; leaves subtraction unchecked.
#guard numBinop .lt .uint "x" "y" == some ("true", "(< x y)")
#guard numBinop .sub .uint "x" "y" == some (range "(- x y)" .uint, "(- x y)")

-- A length and a word at one path are two observations. Mutant: `observe` compares paths only.
#guard ((observe ⟨"p", true, .uint, "l"⟩ *> observe ⟨"p", false, .uint, "w"⟩).run {}).2.obs.length == 2

-- The cast to `int` wraps, and an index into a dynamic array is below its length.
-- Mutants: `tm` reads the cast as the identity; drops the bound.
#guard (enc (.app1 (.unop .toInt rfl) (u 0))).2.1 == s!"(ite (< x_uint_0 {iB}) x_uint_0 (- x_uint_0 {uB}))"
#guard (enc (.app2 (.at (.arr .dyn)) xs (u 0))).1 == "(and (oh (proot \"xs\")) (< x_uint_0 (ol (proot \"xs\"))))"

-- Premises and binder ranges stay in the formula. Mutants: `fml` drops an implication's
-- premise; the bound variable's range.
#guard ((fml (.imp (.eq (u 0) (u 1)) (.eq (i 2) (i 3)))).run {}).1 ==
  "(=> (= x_uint_0 x_uint_1) (= x_int_2 x_int_3))"
#guard ((fml (.all 0 .uint (.eq (u 0) (u 0)))).run {}).1 ==
  s!"(forall ((x_uint_0 Int)) (=> {range "x_uint_0" .uint} (= x_uint_0 x_uint_0)))"

-- The query negates `premises → goal`. Mutants: `openSpine` drops a premise; `query` negates the goal alone.
#guard (asserts (query (C := Probe) (.imp (.eq (u 0) (u 1)) (.eq (u 1) (u 0))))).getLast? ==
  some "(assert (not (=> (= x_uint_0 x_uint_1) (= x_uint_1 x_uint_0))))"

/-! ## The leaf's preparation (`Leaf.lean`) -/

def nIs (v : PrimTy.uint.Denote) {Γ : Ctx} : Fml Probe Γ :=
  .eq (.app2 .find (.app0 .storage) (.app0 (.root "n" rfl))) (.app0 (.lit v))
def zero : PrimTy.uint.Denote := ⟨0, by decide⟩
def seven : PrimTy.uint.Denote := ⟨7, by decide⟩

/-- A well-formedness premise in front of an equation is dropped. Mutant: `leafFormula` unprepared. -/
theorem leafFormula_wellFormed {C : Contract} {p : PrimTy} (s : Tm C [] .st) (a b : Tm C [] (.val p)) :
    leafFormula ⟨[], .nil, .imp (.wellFormed s) (.eq a b)⟩ = .eq a b := rfl

/-- An equation in front of an equation is kept. Mutant: `prepare` drops an implication's premise. -/
theorem leafFormula_imp {C : Contract} {p q : PrimTy} (a b : Tm C [] (.val p)) (c d : Tm C [] (.val q)) :
    leafFormula ⟨[], .nil, .imp (.eq a b) (.eq c d)⟩ = .imp (.eq a b) (.eq c d) := rfl

-- A captured anonymous local is opened as one more quantifier. Mutant: `positions?` forgets it.
#guard (binderPositions (leafFormula (C := Probe) ⟨[], .nil, .all (.user "x") .uint
  (.anon [⟨.val .uint, .here⟩] (.eq (.pvV .here) (.app0 (.lit seven))))⟩) 0).length == 2

-- A leaf with a program is `modal`, not one the reduction fails on. Mutant: `leafKind` says so.
#guard match leafKind (C := Probe) ⟨[], .nil, dl[Probe]{ ⟨ n = 1; ⟩ n = 1 }⟩ with
  | .modal => true | _ => false

/-! ## The answer and the terms asked for (`Replay.lean`) -/

-- Mutants: `SExp.parse` ignores trailing input; `getValues` reads a pair without a value as `0`;
-- `SExp.toString` drops the separators; `SExp.path?` reverses the steps.
#guard SExp.parse "a b" == none
#guard getValues "((x 1) (y))" == none
#guard (SExp.list [.atom "+", .atom "x", .atom "1"]).toString == "(+ x 1)"
#guard ((SExp.parse "(pidx (pfld (proot \"r\") \"S.f\") 3)").bind SExp.path?).map (fun (r, ss) =>
  (r, ss.map fun | .idx k => k.toString | .fld f => f)) == some ("r", ["S.f", "3"])

/-- Two parameters, a mapping cell under the first, a length and `msg.value`. -/
def fixedQuery : Query where
  text := ""
  abstracted := []
  obs := [⟨"(pidx (proot \"m\") x_uint_0)", false, .uint, "w"⟩, ⟨"(proot \"xs\")", true, .uint, "l"⟩]
  envs := [(.msgValue, "e")]
  consts := [(0, .uint, "x_uint_0"), (1, .uint, "x_uint_1")]

-- Mutants: `Query.paths` skips lengths; `Query.terms` skips transaction values; `Query.getValue`
-- asks nothing without parameters.
#guard fixedQuery.terms == ["x_uint_0", "x_uint_1", "x_uint_0", "w", "l", "e"]
#guard { fixedQuery with consts := [], obs := [] }.getValue == some "(get-value (e))"

/-! ## The candidate (`Replay.lean`) -/

def two : Fml Probe [] := .all (.user "x") .uint (.all (.user "y") .uint .tt)

-- Signs survive. Mutants: `denote? .int` on the absolute value; `callValue .int` a `uint`.
#guard (denote? .int (-3)).map (·.val) == some (-3)
#guard (Tools.SmtRefute.callValue .int (-3)).map (·.num?) == some (some (-3))

-- A hidden binder takes a position. Mutant: `binderPositions` does not count it.
#guard (binderPositions (C := Probe) (Γ := []) (.bind .box (.user "p") .old (.all (.user "x") .uint .tt)) 0).map (·.1) == [1]

-- Parameters by position, an observation's keys before its value. Mutant: `assignment?` matches
-- a parameter by type only.
#guard (assignment? two fixedQuery [4, 5, 4, 9, 2, 6]).map (fun a =>
    (a.args.map (·.2.num?), a.storage.map (fun o => (o.root, o.steps, o.len, o.value)), a.envs.map (·.2))) ==
  some ([some 4, some 5], [("m", ["4"], false, 9), ("xs", [], true, 2)], [6])

-- A model without an observation's value is no candidate. Mutant: `assignment?` reads it as `0`.
#guard (assignment? two fixedQuery [4, 5, 4, 9]).isNone

def lit (v : PrimTy.uint.Denote) : SVal (.prim .uint) := .prim v

/-- A storage of `Probe`, by what is observed. -/
def built (obs : List Fixed) (T : Ty) : SVal T := buildVal obs [] T

-- Elements by index, up to the observed length. Mutants: `maxLen` `0`; `vecOf` repeats an index.
#guard (built [⟨"xs", [], true, 2⟩, ⟨"xs", ["1"], false, 7⟩] (.ref (.array (.prim .uint)))).beq
  (.array (.cons (lit zero) (.cons (lit seven) .nil)) .nil (by decide))
-- A word at an array's own path is not its length. Mutant: `buildVal` confuses the two.
#guard (built [⟨"xs", [], false, 2⟩] (.ref (.array (.prim .uint)))).beq (.array .nil .nil (by decide))
-- Mutants: `fieldsOf` fills in defaults; `buildVal` keeps the default entries only.
#guard (built [⟨"tok", ["Token.value"], false, 7⟩] (.ref (.struct "Token"))).beq (.struct (.cons (lit seven) .nil))
#guard (built [⟨"m", ["3"], false, 7⟩, ⟨"m", ["4"], false, 0⟩] (.ref (.mapping .uint (.prim .uint)))).beq
  (.map (.cons ⟨3, by decide⟩ (lit seven) .nil) (lit zero))
-- Observations go to their own root. Mutant: `buildStorage` gives every root all of them.
#guard (buildStorage [⟨"n", [], false, 7⟩] [("n", .prim .uint), ("k", .prim .uint)]).beq
  (.cons (lit seven) (.cons (lit zero) .nil))

-- Mutants: `Assignment.state` drops the balance; reads `msg.value` as `msg.sender`.
#guard
  let σ : State Probe [] := { args := [], storage := [], envs := [(.msgSender, 3), (.msgValue, 4), (.selfBalance, 5)],
                              ints := [] : Assignment }.state
  (σ.tx.msgSender.val, σ.tx.msgValue.val, σ.selfBalance.val) == (3, 4, 5)

-- Replay reads the model's storage, and tries quantifiers on the model's integers.
-- Mutants: `Assignment.replay` at the initial state; on the arguments' integers only.
#guard { args := [], storage := [⟨"n", [], false, 7⟩], envs := [], ints := [] : Assignment }.replay (nIs seven) == .tt
#guard { args := [], storage := [], envs := [], ints := [123456789] : Assignment }.replay (C := Probe)
  (.all (.user "x") .uint (.not (.eq (.pvV .here) (.app0 (.lit ⟨123456789, by decide⟩))))) == .ff

-- A replayed model is not a certificate. Mutant: `Assignment.json` claims one.
#guard ((default : Assignment).json.getObjValAs? Bool "certified").toOption == some false

/-! ## The solver process (`Run.lean`), a script printing fixed answers -/

def expect (what : String) (ok : Bool) : IO Unit := unless ok do throw (IO.userError what)

/-- Run `k` with a shell script as the solver; the process is stopped and collected. -/
def withScript {α : Type} (script : String) (k : Solver → IO α) (args : Array String := #[]) : IO α := do
  let z ← IO.Process.spawn { cmd := "sh", args := #["-c", script, "sh"] ++ args,
                             stdin := .piped, stdout := .piped, stderr := .null }
  try k z finally
    try z.kill catch _ => pure ()
    discard z.wait

/-- The result of `act`, or `none` after ten seconds without one. -/
def within (act : IO String) : IO (Option String) := do
  let task ← IO.asTask act .dedicated
  for _ in [0:200] do
    if ← IO.hasFinished task then return some (← IO.ofExcept task.get)
    IO.sleep 50
  return none

/-- A solver that answers `lines`, whatever it is asked. -/
def answering {α : Type} (lines : Array String) (k : Solver → IO α) : IO α :=
  withScript "printf '%s\\n' \"$@\"; exec cat >/dev/null" k lines

/-- A file holding a solver script that logs its first line and never decides; `k` gets both paths.
The script finds the log beside itself, so no path is quoted in it. -/
def withLogger {α : Type} (k : (cmd log : String) → IO α) : IO α :=
  IO.FS.withTempDir fun dir => do
    let cmd := (dir / "solver").toString
    let log := (dir / "log").toString
    IO.FS.writeFile cmd "#!/bin/sh\nhead -n 1 > \"${0%/*}/log\"\necho unknown\nexec cat >/dev/null\n"
    IO.setAccessRights cmd ⟨⟨true, true, true⟩, {}, {}⟩
    k cmd log

-- `unknown` is not `sat`, an exit or an error before the answer is an `error`.
-- Mutants: `checkAnswer` turns `unknown` into `sat`; an exit into `sat`; forgets the error.
#guard_msgs in
#eval do
  expect "unknown" ((← answering #["unknown"] (·.checkAnswer)) == "unknown")
  expect "exit" ((← withScript "exit 0" (·.checkAnswer)) == "error solver exited")
  expect "error" ((← answering #["(error \"e\")", "sat"] (·.checkAnswer)) == "error (error \"e\")")

-- An answer runs to its closing parenthesis, whatever its strings hold. Mutants: `depth` counts
-- parentheses in strings; `sexpAnswer` stops at the first line.
#guard depth "((proot \"(\")" == 1
#guard_msgs in
#eval do
  expect "answer" ((← answering #["((x 1)", " (y 2))"] (·.sexpAnswer)) == "((x 1)\n (y 2))")

-- A command reaches the solver at once. Mutant: `Solver.send` does not flush (`within` then ends
-- the wait).
#guard_msgs in
#eval do
  let reply ← withScript "exec cat" fun z => do z.send "ping\n"; within z.stdout.getLine
  expect "send" (reply == some "ping\n")

-- A failure while sending the options gives no solver. (The option is longer than a 64 KiB pipe, so
-- writing it to a missing command fails; a short one may not, and `start` may then return a process
-- that has exited.) Mutant: `Solver.start` throws.
#guard_msgs in
#eval do
  expect "start" ((← Solver.start "/nonexistent-solver" (10 ^ 70000)).isNone)

/-! ## One leaf (`Run.lean`) -/

/-- `n = 0`: false where a model gives `n` another value. -/
def goal : Fml Probe [] := nIs zero

/-- The outcome of the leaf `n = 0` on the obligation `φ`, by the solver's answers. -/
def outcome (φ : Fml Probe []) (lines : Array String) : IO String :=
  answering lines fun z => return (← refuteLeaf z φ ⟨[], .nil, goal⟩).key

-- `refuted` needs `sat`, a model read, and the replay's `ff`. Mutants: `refuteLeaf` takes a replay
-- that is not `tt`, or any; takes `unknown` or an error as `sat`; an unread model, or `unsat`, as a
-- refutation. `LeafOutcome.key` names `unknown` `unsat`.
/-- info: ["refuted", "satNotReplayed", "satNotReplayed", "satNotReplayed", "unknown", "error", "error", "unsat"] -/
#guard_msgs in
#eval do
  let forall_ : Fml Probe [] := .all (.user "x") .uint .tt
  return [← outcome goal #["sat", "((n 7))"], ← outcome goal #["sat", "((n 0))"],
    ← outcome .tt #["sat", "((n 7))"], ← outcome forall_ #["sat", "((n 7))"],
    ← outcome goal #["unknown", "((n 7))"], ← outcome goal #["(error \"e\")", "sat", "((n 7))"],
    ← outcome goal #["sat", "((n (/ 1 2)))"], ← outcome goal #["unsat"]]

/-! ## One request (`Run.lean`)

`store(x)` (`value = x;`) with a specification that fails only at `x = 123456789`: the direct
check leaves it pending, and a model gives the argument. -/

def pendingRequest : IO Json := do
  let text := (← closedSpecs "store").compress.replace "value == x" "value != 123456789"
  IO.ofExcept (Json.parse text)

/-- The status of each row, and whether the row carries a counterexample. -/
def statuses (r : Except String Json) : Option (List (Option String × Bool)) := do
  let rows ← (r.toOption.bind (·.getArr?.toOption))
  return rows.toList.map fun row => ((row.getObjValAs? String "status").toOption,
    (row.getObjVal? "counterexample").toOption.isSome)

/-- The model's values, in the order the query asks for them. -/
def model (x : Nat) : Array String := #["sat", s!"((a {x}) (b {x}) (c 0) (d 0))"]

-- Mutants: `refuteGoal` drops the witness, or skips exactly the goals without a callback;
-- `refute` tries the decided rows only, reports `proved`, or `refuted` without a witness.
/--
info: (some [(some "pending", false)], some [(some "refuted", true)], some [(some "pending", false)])
-/
#guard_msgs in
#eval do
  let request ← pendingRequest
  let run (z : Option Solver) := return statuses (← refute z request)
  return (← run none, ← answering (model 123456789) (run ·), ← answering (model 5) (run ·))

-- A row is tried on its own function's goals: the same name and the same declaration id.
-- Mutants: `refuteRow` compares only the id, or only the name.
/-- info: (true, false, false) -/
#guard_msgs in
#eval do
  let .ok (_, goals) := DirectRuntime.checkWithGoals (← pendingRequest) | throw (IO.userError "check")
  let id := goals[0]?.map fun (g : DirectRuntime.RequestGoalCapture) => g.sourceId
  let tried (fn : String) (id : Option Int) := answering (model 123456789) fun z => return (← refuteRow z goals
    (Json.mkObj [("function", toJson fn), ("sourceId", toJson id)])).1.isSome
  return (← tried "store" id, ← tried "other" id, ← tried "store" (id.map (· + 1)))

-- `--timeout` reaches the solver. Mutants: `Solver.start` sends no timeout; `main` ignores the option.
#guard_msgs in
#eval withLogger fun cmd log => do
  let file := log ++ ".json"
  IO.FS.writeFile file (← pendingRequest).compress
  let (_, code) ← IO.FS.withIsolatedStreams (Solidity.Tools.SmtRefute.main ["--z3", cmd, "--timeout", "1234", file])
  expect "timeout" (code == 0 && (← IO.FS.readFile log) == "(set-option :timeout 1234)\n")

/-! ## Axioms -/

/-- info: 'Solidity.Examples.MutationKills.SmtRefute.leafFormula_wellFormed' depends on axioms: [propext] -/
#guard_msgs in #print axioms leafFormula_wellFormed
/-- info: 'Solidity.Examples.MutationKills.SmtRefute.leafFormula_imp' depends on axioms: [propext] -/
#guard_msgs in #print axioms leafFormula_imp

end Solidity.Examples.MutationKills.SmtRefute
