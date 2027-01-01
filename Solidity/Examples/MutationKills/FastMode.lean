import Solidity.Tools.FastMode.Engine
import Solidity.Tools.FastMode.Meta

/-!
# Mutation kills: the fast-mode engine

Theorems and checks on definitions of `Tools/FastMode/Engine.lean` and
`Tools/FastMode/Meta.lean` that fail under one-change mutants of them (protocol of
`docs/audits/direction-tools/mutation-run/`); no module but the library roots imports the
two, so every mutant survived before.  Some comments name the mutants.  `asserting_valid`,
`wrong_not_valid`, `kept_valid` and `pays_valid` are the normal route's side of a comparison.

The theorems are kernel-checked.  The `run_cmd` and `#guard` checks evaluate the engine on
fixed small obligations; they are tests, not proofs about every input.  From `scripted` on,
local macros replace the search tactics by scripts that fail in a chosen way, so that the
checks `searchExtended` makes after a search are exercised one at a time.
-/

local elab "open_private " xs:ident* " from " mod:ident " in " ns:ident : command =>
  Lean.Elab.Command.modifyScope fun sc => { sc with openDecls := xs.toList.map (fun id =>
    Lean.OpenDecl.explicit id.getId
      (Lean.mkPrivateNameCore mod.getId (ns.getId ++ id.getId))) ++ sc.openDecls }

open_private Stronger.formula Stronger.sound prepareLeaf primitivePositions arithmeticLeaf
  stopStatement
  from Solidity.Tools.FastMode.Engine in Solidity.Tools.FastMode
open_private standardProof callbackValue closed
  from Solidity.Tools.FastMode.Meta in Solidity.Tools.FastMode

namespace Solidity.Examples.MutationKills.FastMode

open Lean Solidity.Tools.FastMode Solidity.Frontend

/-! ## The leaf preparation -/

section Preparation
variable {C : Contract} {Γ Δ : Ctx}

/-- `wellFormed(storage) → φ`: a premise the preparation drops. -/
def guarded (φ : Fml C Γ) : Fml C Γ := .imp (.wellFormed (.app0 .storage)) φ

/-- Both sides of a conjunction are prepared, in their order. -/
theorem prepare_and (a b : Fml C Γ) :
    Stronger.formula (prepareLeaf 2 (.and (guarded a) (guarded b))) = .and a b := rfl

/-- The clean-tail premise and the well-formedness premise are dropped. -/
theorem prepare_cleanTail (a : Fml C Γ) :
    Stronger.formula (prepareLeaf 2 (.imp (Fml.cleanTail C) (guarded a))) = a := rfl

/-- Any other equation stays a premise, over the prepared conclusion. -/
theorem prepare_premise (s t : Tm C Γ (.val .uint)) (a : Fml C Γ) :
    Stronger.formula (prepareLeaf 2 (.imp (.eq s t) (guarded a))) = .imp (.eq s t) a := rfl

theorem prepare_upd (m : Modality) (U : Upd C Γ Δ) (a : Fml C Δ) :
    Stronger.formula (prepareLeaf 2 (.upd m U (guarded a))) = .upd m U a := rfl

theorem prepare_all (x : Var) (p : PrimTy) (a : Fml C (.val p :: Γ)) :
    Stronger.formula (prepareLeaf 2 (.all x p (guarded a))) = .all x p a := rfl

/-- A hidden binder of a value becomes a quantifier, which the arithmetic reads. -/
theorem prepare_bindValue (m : Modality) (x : Var) (p : PrimTy) (a : Fml C (.val p :: Γ)) :
    Stronger.formula (prepareLeaf 2 (.bind m x (.val p) (guarded a))) = .all x p a := rfl

theorem prepare_bindOld (m : Modality) (x : Var) (a : Fml C (.old :: Γ)) :
    Stronger.formula (prepareLeaf 2 (.bind m x .old (guarded a))) = .bind m x .old a := rfl

/-- A finished program is gone after one step. -/
theorem prepare_modal (m : Modality) (a : Fml C Γ) :
    Stronger.formula (prepareLeaf 1 (.modal m .nil .nil a)) = symex 1 (.modal m .nil .nil a) :=
  rfl

theorem positions_value (p : PrimTy) (i : Idx Γ (.val p)) :
    (primitivePositions [⟨.val p, i⟩]).map (·.1) = some [⟨p, i⟩] := rfl

/-- **A leaf that `arithmeticLeaf` closes is valid.**  The engine's other route to a proved
verdict, `directResult` on the whole obligation, is not covered.  Mutants: close it when
`prepared.modalFree` alone holds; close every leaf. -/
theorem arithmeticLeaf_valid (H : Hyps C [] Γ) (φ : Fml C Γ) (h : arithmeticLeaf H φ = some []) :
    Fml.Valid (H.wrap φ) := by
  have hleaf (h : SpecProposal.leaf H φ = some []) : Fml.Valid (H.wrap φ) :=
    (SpecProposal.leaf_sound (R := .all) H φ [] h Seq.SLeaf.nil).sound
  unfold arithmeticLeaf at h
  split at h
  · exact hleaf ‹_›
  · dsimp only at h
    split at h
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      obtain ⟨⟨hv⟩, _⟩ := Option.isSome_iff_exists.1 hc.2
      exact fun σ => Stronger.sound _ σ (hv σ)
    · exact hleaf h

end Preparation

/-! ## Small obligations -/

/-- One `uint`: the counterexample search reads it. -/
def Small : Contract := { vars := [("n", .prim .uint)] }

/-- An array: the counterexample search refuses it, so a false obligation stays pending. -/
def Arr : Contract := { vars := [("m", .ref (.array (.prim .uint)))] }

section Formulas
variable {C : Contract} {Γ : Ctx}

def nat (n : Int) (h : PrimTy.uint.inRange n = true := by rfl) : Tm C Γ (.val .uint) :=
  .app0 (.lit (p := .uint) ⟨n, h⟩)

/-- `1 = 2` -/
def wrong : Fml C Γ := .eq (nat 1) (nat 2)

/-- `φ` under `n` premises `true`. -/
def deep (n : Nat) (φ : Fml C []) : Fml C [] := Nat.repeat (Fml.imp .tt) n φ

def box (s : Stmt C Γ Γ) (φ : Fml C Γ) : Fml C Γ := .modal .box (.cons s .nil) .nil φ

/-- `[assert(b);] φ` -/
def asserting (b : Bool) (φ : Fml C Γ) : Fml C Γ := box (.assert (.simple (.bool b))) φ

/-- `[if (b) { assert(false); }] true`, for every `b`: false where `b` holds. -/
def branching : Fml C [] := .all (.user "b") .bool <|
  box (.ite (.simple (.local .here)) (.cons (.assert (.simple (.bool false))) .nil) .nil) .tt

/-- `∀ x, {anon(x)} x = x`: the closers of the walk do not read `anon`, the preparation
turns it into a quantifier. -/
def anonymous : Fml C [] :=
  .all (.user "x") .uint (.anon [⟨_, .here⟩] (.eq (.pvV .here) (.pvV .here)))

/-- `{ bool ok; (ok, ) = address(1).call{value: 1}(""); }` -/
def payment : Prog C [] [] :=
  .cons (.block (.cons (.declLocal .bool (.user "ok") none)
    (.cons (.send .here (.simple (.lit 1 rfl)) (.simple (.lit 1 rfl)) true) .nil))) .nil

end Formulas

/-! ## Verdicts of the walk -/

def field (key : String) (j : Json) : Json := (j.getObjVal? key).toOption.getD .null

/-- The status of a row and the ids of its open branches. -/
def verdict (j : Json) : String × List String :=
  (((j.getObjValAs? String "status").toOption.getD "none"),
    (((j.getObjValAs? (Array Json) "openBranches").toOption.getD #[]).map fun b =>
      ((b.getObjValAs? String "id").toOption.getD "")).toList)

def firstBranch (j : Json) : Json := ((field "openBranches" j).getArrVal? 0).toOption.getD .null

def run (C : Contract) (φ : Fml C []) : Json := result C φ "{}" ["y", "x"]

-- An open leaf stays open and is listed; mutants: any residue is `proved`; no branch is
-- listed; an open leaf gives no residue at all; `program` and `exit` exchanged.
#guard verdict (run Arr wrong) == ("pending", ["open/1"])
#guard field "stop" (firstBranch (run Arr wrong)) == Json.mkObj [("kind", "exit")]

-- A walk out of steps is not a proof.  Mutant: `residue.all List.isEmpty`.
#guard verdict (run Arr (deep 1100 wrong)) == ("pending", ["root"])

-- Both branches of an `if` count.  Mutant: every split refutes its branches.
#guard verdict (run Arr branching) == ("pending", ["open/1"])
#guard (field "names" (firstBranch (run Arr branching))) ==
  Json.arr #[Json.mkObj [("key", (0 : Nat)), ("name", "b")]]

-- Closed only by the walk with the prepared leaf.  Mutants: no preparation, `anon` not
-- prepared, one step of budget.
#guard verdict (run Arr anonymous) == ("proved", [])
#guard (directResult Arr anonymous |> verdict).1 == "pending"

-- A leaf the preparation leaves a program in is not closed.  Mutant: no `modalFree` test.
#guard (arithmeticLeaf .nil (.not (asserting true wrong) : Fml Arr [])).map List.length == some 1

-- What the walk leaves, the counterexample search still decides, and the parameter is the
-- source's, by position.  Mutants: no fallback; the index off by one.
#guard verdict (run Small wrong) == ("refuted", [])
#guard (field "arguments" (field "counterexample" (run Small
    (.all (.user "x") .uint (.eq (.pvV .here) (nat 2)))))).getArrVal? 0 |>.toOption
  |>.any (field "paramIndex" · == (1 : Nat))

-- A `status` in the metadata does not overwrite the verdict.
#guard verdict (result Arr wrong "{\"status\":\"proved\"}" []) == ("pending", ["open/1"])

/-! The normal route on two of these: a proof where fast mode says `proved`, a refutation
of `wrong`, which it says is `refuted`. -/

#guard verdict (run Small (asserting true .tt)) == ("proved", [])
theorem asserting_valid : Fml.Valid (asserting (C := Small) true .tt) := by sol_prove

theorem wrong_not_valid : ¬ Fml.Valid (wrong (C := Small)) :=
  fun h => absurd (h (State.init Small)) (by
    simp only [wrong, nat, holds, Tm.denote, Op0.denote]; decide)

/-! ## Where the walk stopped -/

-- The premise before the conclusion; for an empty program its frames, the first one first.
#guard stopStatement [] (.imp (box .revert .tt) (asserting true .tt) : Fml Arr []) ==
  some (some "revert();")
#guard stopStatement [] (.modal .box .nil (.pop .block .refl (.seq (.cons .revert .nil)
  (.seq (.cons (.assert (.simple (.bool true))) .nil) .nil))) .tt : Fml Arr []) ==
  some (some "revert();")
#guard field "sequent" (firstBranch (run Arr (.havoc (box .revert wrong)))) ==
  "intrinsic sequent outside the first-order printer fragment"

/-! ## Requests -/

/-- Two rows without a formula, the second with metadata that is not JSON. -/
def rows : List (Int × Input) :=
  [(1, ⟨Small, none, "{\"status\":\"unsupported\"}", []⟩), (2, ⟨Small, none, "?", []⟩)]

-- The row asked for; a row without an obligation keeps its status; unreadable metadata
-- claims nothing; an unknown row is a gap.
#guard dispatch rows "{\"sourceId\":1}" == "{\"results\":[{\"status\":\"unsupported\"}]}"
#guard dispatch rows "{\"sourceId\":2}" == "{\"results\":[{}]}"
#guard dispatch rows "{\"sourceId\":3}" == "{\"gap\":\"no selected obligation\"}"

/-! ## Imported rows -/

def row (name : String) (id : Int) (tag : Tag := .box) : ImportRow :=
  { name, sourceId := id, tag, params := [], status := .elaborated, reason := "" }

/-- One clean function, so its obligation has the clean-tail premise. -/
def Quiet : Contract := { vars := [("n", .prim .uint)] }
def Quiet.idle : Prog Quiet [] [] := .nil
def Quiet.idle.problem : Fml Quiet [] := .modal .box idle .nil .tt
def Quiet.report : List ImportRow := [row "idle" 1]

namespace Small
def idle : Prog Small [] [] := .nil
def idle.problem : Fml Small [] := .modal .box idle .nil .tt
def pays : Prog Small [] [] := payment
def pays.problem : Fml Small [] := .modal .box pays .nil .tt
/-- A recursive function, one frame of it. -/
def recur : Prog Small [] [] := .cons (.callRec "recur" 1 .nil .none (fun _ => .nil)) .nil
def recur.problem : Fml Small [] := .modal .box recur .nil .tt
def recurPays : Prog Small [] [] :=
  .cons (.callRec "recurPays" 1 .nil .none (fun _ => payment)) .nil
def recurPays.problem : Fml Small [] := .modal .box recurPays .nil .tt
/-- `n = 1; address(1).call{value: 1}(""); assert(n == 1);`: valid where the callee does not
call back (`kept_valid`), open where it may, and so write `n`. -/
def kept : Prog Small [] [] :=
  let n : Loc Small [] (.prim .uint) := .root "n" rfl
  .cons (.assign n (.val (.simple (.lit 1 rfl)))) <| payment.join <|
    .cons (.assert (.binop .eqB rfl rfl (.read n) (.simple (.lit 1 rfl)))) .nil
def kept.problem : Fml Small [] := .modal .box kept .nil .tt
def skipped.problem : Fml Small [] := .tt

open Elab Term in
local elab "doubled% " n:num t:term : term => do
  let φ ← elabTerm t none
  n.getNat.foldM (fun _ _ φ => Meta.mkAppM ``Fml.and #[φ, φ]) φ

/-- `pays.problem` conjoined with itself to a tree of over 12288 nodes, past which
`testingShares` tries shared residues first.  Without code, so that the engine reads the tree. -/
noncomputable def many.problem : Fml Small [] :=
  doubled% 9 (Fml.modal (C := Small) .box pays .nil .tt)

def report : List ImportRow := [row "idle" 1, row "pays" 2, row "recur" 3, row "recurPays" 4,
  row "skipped" 5 .skip, row "many" 6, row "kept" 7]
end Small

open Elab Command

def expect (what : String) (ok : Bool) : CommandElabM Unit :=
  unless ok do throwError "fast mode: {what}"

/-- `#fast_meta` on the rows `ids`: what it writes. -/
def checkRows (N : Ident) (sourceIds : List Int) : CommandElabM Json :=
  IO.FS.withTempFile fun _ path => do
    elabCheckExtended (← `(#fast_meta $N ids $(Syntax.mkStrLit (toJson sourceIds).compress):str
      to $(Syntax.mkStrLit path.toString):str))
    ofExcept (Json.parse (← IO.FS.readFile path))

def checkRow (N : Ident) (id : Int) : CommandElabM Json := do
  ofExcept ((← checkRows N [id]).getArrVal? 0)

def readingOf (N : Ident) (id : Int) : CommandElabM Json :=
  IO.FS.withTempFile fun _ path => do
    elabListReadings (← `(#fast_readings $N ids $(Syntax.mkStrLit (toJson [id]).compress):str
      to $(Syntax.mkStrLit path.toString):str))
    return field "reading" (← ofExcept
      ((← ofExcept (Json.parse (← IO.FS.readFile path))).getArrVal? 0))

/-- The answer of an exported function for one row. -/
def answer (exported : String → String) (id : Int) : Json :=
  let reply := (Json.parse (exported (Json.mkObj [("sourceId", toJson id)]).compress)).toOption
  ((field "results" (reply.getD .null)).getArrVal? 0).toOption.getD .null

/-- `test` of the function `#fast_export` defines, whose declaration is then dropped. -/
def guardExport (N : Ident) (test : Term) : CommandElabM Unit := do
  let env ← getEnv
  try
    elabExportInput (← `(#fast_export $N:ident))
    elabCommand (← `(#guard $test $(mkIdent `fastInput)))
  finally setEnv env

-- `result` tests for callbacks only after its first walk, so `#fast_export` must refuse `kept`.
-- A skipped row is not judged, and the clean reading is announced with its premise.
def plainExport (f : String → String) : Bool :=
  verdict (answer f 1) == ("proved", []) && field "reading" (answer f 1) == "solc"
def refusingExport (f : String → String) : Bool :=
  [7, 3].all (fun id => verdict (answer f id) == ("unsupported", [])) &&
    verdict (answer f 5) == ("skip", [])
def cleanExport (f : String → String) : Bool :=
  verdict (answer f 1) == ("proved", []) && field "reading" (answer f 1) == "clean" &&
    ((field "obligation" (answer f 1)).compress.splitOn "cleanTail").length == 2

run_cmd guardExport (mkIdent ``Small) (mkIdent ``plainExport)
run_cmd guardExport (mkIdent ``Small) (mkIdent ``refusingExport)
run_cmd guardExport (mkIdent ``Quiet) (mkIdent ``cleanExport)
run_cmd do
  expect "readings" ((← readingOf (mkIdent ``Quiet) 1) == "clean" &&
    (← readingOf (mkIdent ``Small) 1) == "solc" && (← readingOf (mkIdent ``Small) 2) == "solc")

/-! ## The search behind `#fast_meta` -/

theorem kept_valid : Fml.Valid Small.kept.problem := by sol_prove

/-- The callback reading of the payment, by the normal route. -/
theorem pays_valid :
    ValidT (C := Small) (.noCallback invariant[Small]) Small.pays.problem := by sol_prove

-- Fast mode agrees, in the `solc` reading.
run_cmd do
  let pays ← checkRow (mkIdent ``Small) 2
  expect "payment proved" (verdict pays == ("proved", []) && field "reading" pays == "solc" &&
    field "nativeStrategy" pays == "sol_prove")
  expect "callback after a write" ((verdict (← checkRow (mkIdent ``Small) 7)).1 == "pending")

/-- What `scripted` does next, as an option of the current scope. -/
def scripting (script : String) (k : CommandElabM α) : CommandElabM α :=
  withScope (fun scope => { scope with
    opts := (scope.opts.setString `fastMode.script script).setBool `pp.notation false }) k

/-- The search `called`, replaced: leave the goal, fail, or assign it a wrong term. -/
local elab "scripted " called:str : tactic => do
  let goal ← Tactic.getMainGoal
  let options ← getOptions
  let good := mkConst ``pays_valid
  let close (proof : Expr) : Tactic.TacticM Unit := do
    goal.assign proof
    Tactic.setGoals []
  -- an ordinary exception would hand the goal on to the replaced search
  let stop : Tactic.TacticM Unit := throwMaxRecDepthAt .missing
  match options.getString `fastMode.script with
  | "open" => pure ()
  | "callback" => unless called.getString == "rec_auto_c" do stop
  | "metavariable" => close (← Meta.mkFreshExprMVar (← goal.getType))
  | "ill-typed" => close (mkApp (mkConst ``Nat.succ) (mkConst ``True.intro))
  | "other statement" => close (mkConst ``True.intro)
  | "untrusted" => close (mkApp (.lam `h (mkConst ``True) good .default) (mkConst ``Lean.trustCompiler))
  | "unshared" => if options.getBool `sol.prove.sharedResidues then stop
  | "allowance" =>
    -- the first attempt spends half of the budget; the second must get no more than the rest
    let half := Core.getMaxHeartbeats options / 2
    if options.getBool `sol.prove.sharedResidues then
      IO.addHeartbeats half
      stop
    let allowed := (← readThe Core.Context).maxHeartbeats
    unless 0 < allowed && allowed ≤ half do stop
  | "exhausted" =>
    IO.addHeartbeats (← readThe Core.Context).maxHeartbeats
    stop
  | _ => stop

local macro_rules
  | `(tactic| sol_prove) => `(tactic| scripted "sol_prove")
  | `(tactic| rec_auto) => `(tactic| scripted "rec_auto")
  | `(tactic| rec_auto_c) => `(tactic| scripted "rec_auto_c")

/-- The status, the open branches, the reason and the search of one scripted row. -/
def scriptedRow (script : String) (id : Int) : CommandElabM ((String × List String) × Json × Json) :=
  scripting script do
    let j ← checkRow (mkIdent ``Small) id
    return (verdict j, field "reason" j, field "nativeStrategy" j)

-- No script gets `proved`: an open goal, a failure, a hole, a term the kernel rejects, a
-- proof of something else, an axiom outside the standard three.
run_cmd do
  let left ← scripting "open" (checkRow (mkIdent ``Small) 2)
  expect "open goal" (verdict left == ("pending", ["open/1"]) &&
    ((firstBranch left).getObjValAs? String "sequent").toOption.any (·.contains '⊢'))
  expect "failure" ((← scriptedRow "fail" 2).1 == ("error", []))
  for (script, status, reason) in [
      ("metavariable", "error", "incomplete proof term"),
      ("ill-typed", "error", "native candidate failed detached kernel checking"),
      ("other statement", "error", "native candidate does not have the exact source target type"),
      ("untrusted", "unsupported", "proof uses nonstandard axioms")] do
    let ((s, _), r, _) ← scriptedRow script 2
    expect s!"{script}: {s} {r}" (s == status && r == Json.str reason)

-- Recursive rows: the search follows the reading, and a failed one proves nothing.
run_cmd do
  let (v, _, strategy) ← scriptedRow "fail" 3
  expect "recursion" (v == ("pending", ["root"]) && strategy == "rec_auto")
  let (v, _, strategy) ← scriptedRow "callback" 4
  expect "recursive payment" (v == ("pending", ["open/1"]) && strategy == "rec_auto_c")

-- A large goal is tried again without shared residues, on what is left of one budget.
run_cmd do
  let (v, _, _) ← scriptedRow "unshared" 6
  expect "second attempt" (v == ("pending", ["open/1"]))
  let (v, _, _) ← scriptedRow "allowance" 6
  expect "second attempt's allowance" (v == ("pending", ["open/1"]))
  let ((s, _), r, _) ← scriptedRow "exhausted" 6
  expect "budget" (s == "error" && r == "proof proposal exhausted the original heartbeat budget")

-- Ordinary and skipped rows are refused, not proved; `dispatch rows` above covers an unknown row.
run_cmd do
  let ((s, _), r, _) ← scriptedRow "open" 1
  expect "ordinary row" (s == "error" &&
    r == "native extended entry received an ordinary reading")
  let refusal ← try discard <| checkRow (mkIdent ``Small) 5; pure "accepted"
    catch error => error.toMessageData.toString
  expect s!"skipped row: {refusal}"
    (refusal == "native extended entry requires an eligible source obligation")

/-! ## The classifiers and the audit -/

run_cmd liftTermElabM do
  let type ← Meta.mkAppM ``Fml #[mkConst ``Small, toExpr ([] : Ctx)]
  -- An unknown formula has no callback classification.
  let guessed ← Meta.withLocalDeclD `φ type fun φ =>
    try discard <| callbackValue φ; pure "a value" catch error => error.toMessageData.toString
  unless guessed == "native callback classification did not reduce to a Boolean" do
    throwError "callback classification of a variable: {guessed}"
  -- A term with a delayed part is finished.
  if (← closed (← `((by exact 0 : Nat)))).hasMVar then throwError "unfinished term"
  -- An axiom is found behind a theorem.
  let env ← getEnv
  addDecl <| .thmDecl { name := `behind, levelParams := [], type := mkConst ``True,
                        value := mkConst ``Lean.trustCompiler }
  let accepted ← standardProof (mkConst `behind)
  setEnv env
  if accepted then throwError "nonstandard axioms behind a theorem"
  unless ← standardProof (mkConst ``pays_valid) do throwError "standard proof refused"

/-- info: 'Solidity.Examples.MutationKills.FastMode.arithmeticLeaf_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms arithmeticLeaf_valid
/-- info: 'Solidity.Examples.MutationKills.FastMode.pays_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pays_valid

end Solidity.Examples.MutationKills.FastMode
