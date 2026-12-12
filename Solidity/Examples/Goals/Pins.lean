import Solidity.Goals
import Solidity.AuditData.RegenerationSound
import Solidity.Automation.Summary.Sound
import Solidity.Backend.CompilerEndpoint
import Solidity.Backend.CompilerOptimized
import Solidity.Backend.CompilerTotal
import Solidity.Backend.CompilerTotalWide
import Solidity.Backend.CompilerTotalWideStructural
import Solidity.Backend.Payments.Headlines
import Solidity.Calculus.RuleShapes
import Solidity.Controls.OffPath
import Solidity.Correctness.IntrinsicSession.Main
import Solidity.Correctness.IntrinsicSession.Storage
import Solidity.Correctness.Panic.Main
import Solidity.Correctness.Panic.Provenance
import Solidity.Dedup.Preserved
import Solidity.Docs.ProseCalibrated
import Solidity.Docs.ProseRatio
import Solidity.Examples.Goals.YulAcceptedCompilesWithArtifact.AcceptedArtifact
import Solidity.Goals.PanicRun
import Solidity.Goals.PanicSource
import Solidity.Hash.CompilerCorrect.Prefix
import Solidity.LeanInventory.Sound
import Solidity.Syntax.Elab.Lower
import Solidity.Theorems
import Solidity.TrustSurface.Closed
import Solidity.Yul.Checks.Arithmetic
import Solidity.Yul.Layout.Main
import Solidity.Yul.Layout.Pilot

/-! Temporary-environment controls for statement pinning. -/

open Lean Elab Command

-- Both evaluations start from the same environment and use identical declaration names.
run_cmd do
  let evaluate (sources : List String) : CommandElabM (List Nat) :=
    withoutModifyingEnv do
      for source in sources do
        elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command source)
      match Solidity.GoalPins.digest (← getEnv) 96
          `Solidity.Examples.Goals.Pins.Fixture.target with
      | .ok bytes => pure bytes
      | .error err => throwError "fixture digest failed: {Solidity.GoalPins.errorLabel err}"
  let endpoint := fun (premise : String) => [
    "def Solidity.Examples.Goals.Pins.Fixture.EndpointWith (compile : Nat → Option Nat) (refused : Nat → Nat → Nat → Bool) (Input AgreesExact : Nat → Nat → Nat → Nat → Prop) : Prop := ∀ b, compile b = none ∨ ∃ r, compile b = some r ∧ ∀ L frame, (refused r L frame = true ∧ ∀ world, ¬ Input r L frame world) ∨ (" ++ premise ++ "∀ world, Input r L frame world → AgreesExact r L frame world)",
    "@[goal Solidity.Examples.Goals.Pins.Fixture.proof] def Solidity.Examples.Goals.Pins.Fixture.target : Prop := Solidity.Examples.Goals.Pins.Fixture.EndpointWith (fun _ => none) (fun _ _ _ => false) (fun _ _ _ _ => True) (fun _ _ _ _ => True)"]
  let original ← evaluate (endpoint "refused r L frame = false ∧ ")
  let weakened ← evaluate (endpoint "")
  unless original != weakened do
    throwError "endpoint premise removal did not change its pin"
  let data := fun (extra : String) => [
    "inductive Solidity.Examples.Goals.Pins.Fixture.Data where | first | second " ++ extra,
    "@[goal Solidity.Examples.Goals.Pins.Fixture.proof] def Solidity.Examples.Goals.Pins.Fixture.target : Prop := ∀ x : Solidity.Examples.Goals.Pins.Fixture.Data, x = x"]
  let two ← evaluate (data "")
  let three ← evaluate (data "| third")
  unless two == three do
    throwError "data constructor addition changed its folded pin"
  for name in [`Solidity.Examples.Goals.Pins.Fixture.EndpointWith,
      `Solidity.Examples.Goals.Pins.Fixture.Data,
      `Solidity.Examples.Goals.Pins.Fixture.target] do
    if (← getEnv).contains name then
      throwError "pin fixture escaped its temporary environment: {name}"

private def fixturePinRow (bytes : List Nat) : String :=
  "#goal_pin Solidity.Examples.Goals.Pins.Fixture.target \"H503\" gp_bytes " ++
    String.intercalate " " (bytes.map toString) ++ " end gp_fuel 24"

/-- error: goal pin: digest mismatch for Solidity.Examples.Goals.Pins.Fixture.target -/
#guard_msgs in
run_cmd withoutModifyingEnv do
  elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command
    "@[goal Solidity.Examples.Goals.Pins.Fixture.proof] def Solidity.Examples.Goals.Pins.Fixture.target : Prop := True")
  let .ok bytes := Solidity.GoalPins.digest (← getEnv) 24
      `Solidity.Examples.Goals.Pins.Fixture.target
    | throwError "wrong-byte fixture digest failed"
  unless bytes.length == 32 do throwError "wrong-byte fixture digest is not 32 bytes"
  let wrong := bytes.modify 0 (fun byte => (byte + 1) % 256)
  unless wrong != bytes do throwError "wrong-byte fixture did not change a byte"
  let row := fixturePinRow wrong
  elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command row)

/-- error: goal pin: duplicate entry for Solidity.Examples.Goals.Pins.Fixture.target -/
#guard_msgs in
run_cmd withoutModifyingEnv do
  elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command
    "@[goal Solidity.Examples.Goals.Pins.Fixture.proof] def Solidity.Examples.Goals.Pins.Fixture.target : Prop := True")
  let .ok bytes := Solidity.GoalPins.digest (← getEnv) 24
      `Solidity.Examples.Goals.Pins.Fixture.target
    | throwError "duplicate-row fixture digest failed"
  let row := fixturePinRow bytes
  elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command row)
  unless (Solidity.GoalPins.pinExt.getState (← getEnv)).any
      (·.goal == `Solidity.Examples.Goals.Pins.Fixture.target) do
    throwError "duplicate-row fixture did not register its first row"
  elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command row)

run_cmd do
  let env ← getEnv
  if env.contains `Solidity.Examples.Goals.Pins.Fixture.target ||
      (Solidity.GoalPins.pinExt.getState env).any
        (·.goal == `Solidity.Examples.Goals.Pins.Fixture.target) then
    throwError "duplicate-row fixture escaped its temporary environment"

-- Preserve the old traversal bodies and their complete returned state, not just digest values.
run_cmd withoutModifyingEnv do
  let privateIdent (suffix : Name) : CommandElabM (TSyntax `ident) := do
    let name := mkPrivateNameCore `Solidity.Tools.GoalPins suffix
    unless (← getEnv).contains name do throwError "missing private traversal helper {name}"
    pure (mkIdent name)
  let collectCertified ← privateIdent `Solidity.GoalPins.collectCertified
  let queryState ← privateIdent `Solidity.GoalPins.QueryState
  let queryTrees ← privateIdent `Solidity.GoalPins.QueryState.trees
  let queryTypes ← privateIdent `Solidity.GoalPins.QueryState.types
  let queryTypeCount ← privateIdent `Solidity.GoalPins.QueryState.typeCount
  let queryMk ← privateIdent `Solidity.GoalPins.QueryState.mk
  let queryStep ← privateIdent `Solidity.GoalPins.queryStep
  let deriveQueries ← privateIdent `Solidity.GoalPins.deriveQueries
  let deriveCached ← privateIdent `Solidity.GoalPins.deriveCached
  let oldMemo := mkIdent `Solidity.GoalPins.FullStateFixture.oldMemo
  let oldQueries := mkIdent `Solidity.GoalPins.FullStateFixture.oldQueries
  let memoStateEq := mkIdent `Solidity.GoalPins.FullStateFixture.memo_state_eq
  let queriesStateEq := mkIdent `Solidity.GoalPins.FullStateFixture.queries_state_eq
  elabCommand (← `(private def $oldMemo:ident (env : Lean.Environment) :
      (fuel : Nat) → (task : Solidity.Goals.GoalPinSpecV2.Task) →
      StateM (Solidity.GoalPins.Cache env) (Solidity.GoalPins.Certified env fuel task)
    | 0, task => pure ⟨.error .resource, rfl⟩
    | fuel + 1, task => do
      let cache ← get
      if let some value := Solidity.GoalPins.lookup env (fuel + 1) task cache then
        return value
      let value ← match h : Solidity.Goals.GoalPinSpecV2.step env fuel task with
        | .error err =>
          pure ⟨.error err, by rw [Solidity.GoalPins.derive, h]; rfl⟩
        | .ok (lab, tasks) => do
          let output ← ($collectCertified:ident) env fuel (($oldMemo:ident) env fuel) tasks
          let result := output.val.map (fun trees => Solidity.Goals.GoalPinSpecV2.Tree.node lab trees)
          pure ⟨result, by
            rw [Solidity.GoalPins.derive, h]
            exact congrArg (Except.map (Solidity.Goals.GoalPinSpecV2.Tree.node lab)) output.property⟩
      modify (Solidity.GoalPins.save env (fuel + 1) task value)
      return value))
  elabCommand (← `(private def $oldQueries:ident (env : Lean.Environment) :
      (fuel : Nat) → (task : Solidity.Goals.GoalPinSpecV2.Task) →
      StateM (($queryState:ident) env) (Solidity.GoalPins.Certified env fuel task)
    | 0, task => pure ⟨.error .resource, rfl⟩
    | fuel + 1, task => do
      let cache ← get
      if let some value := Solidity.GoalPins.lookup env (fuel + 1) task (($queryTrees:ident) cache) then
        return value
      let next ← ($queryStep:ident) env fuel task
      let value ← match h : next.val with
        | .error err =>
          pure ⟨.error err, by
            have hs := next.property.trans h
            rw [Solidity.GoalPins.derive, hs]; rfl⟩
        | .ok (lab, tasks) => do
          have hs := next.property.trans h
          let output ← ($collectCertified:ident) env fuel (($oldQueries:ident) env fuel) tasks
          let result := output.val.map (fun trees => Solidity.Goals.GoalPinSpecV2.Tree.node lab trees)
          pure ⟨result, by
            rw [Solidity.GoalPins.derive, hs]
            exact congrArg (Except.map (Solidity.Goals.GoalPinSpecV2.Tree.node lab)) output.property⟩
      modify fun state => ($queryMk:ident)
        (Solidity.GoalPins.save env (fuel + 1) task value (($queryTrees:ident) state))
        (($queryTypes:ident) state) (($queryTypeCount:ident) state)
      return value))
  elabCommand (← `(private theorem $memoStateEq:ident (env : Lean.Environment)
      (fuel : Nat) (task : Solidity.Goals.GoalPinSpecV2.Task) (state : Solidity.GoalPins.Cache env) :
      (($oldMemo:ident) env fuel task).run state =
        (Solidity.GoalPins.deriveMemo env fuel task).run state := by
    induction fuel generalizing task state with
    | zero => rfl
    | succ fuel ih =>
      have visits : ($oldMemo:ident) env fuel = Solidity.GoalPins.deriveMemo env fuel := by
        funext task state
        exact ih task state
      simp only [$oldMemo:ident, Solidity.GoalPins.deriveMemo, $deriveCached:ident] at *
      simp_all <;> rfl))
  elabCommand (← `(private theorem $queriesStateEq:ident (env : Lean.Environment)
      (fuel : Nat) (task : Solidity.Goals.GoalPinSpecV2.Task) (state : ($queryState:ident) env) :
      (($oldQueries:ident) env fuel task).run state = (($deriveQueries:ident) env fuel task).run state := by
    induction fuel generalizing task state with
    | zero => rfl
    | succ fuel ih =>
      have visits : ($oldQueries:ident) env fuel = ($deriveQueries:ident) env fuel := by
        funext task state
        exact ih task state
      simp only [$oldQueries:ident, $deriveQueries:ident, $deriveCached:ident] at *
      simp_all <;> rfl))

/-! Reusing a normalized query preserves the complete certified lookup result. -/
open Lean Elab Command Solidity.Goals.GoalPinSpecV2 Solidity.GoalPins
namespace Solidity.Examples.Goals.Pins.PreparedLookupFixture
run_cmd withoutModifyingEnv do
  let entryName := mkPrivateNameCore `Solidity.Tools.GoalPins `Solidity.GoalPins.CountStreamV2.Entry
  unless (← getEnv).contains entryName do throwError "missing private helper {entryName}"
  let entry := mkIdent entryName
  let projection (field : Lean.Name) : CommandElabM Ident := do
    let name := entryName ++ field
    unless (← getEnv).contains name do throwError "missing private projection {name}"
    pure (mkIdent name)
  let entryFuel ← projection `fuel
  let entryTask ← projection `task
  let entrySupport ← projection `selfSupport
  let entryResult ← projection `result
  let entryProof ← projection `proof
  let countedName := mkPrivateNameCore `Solidity.Tools.GoalPins `Solidity.GoalPins.CountStreamV2.Counted
  unless (← getEnv).contains countedName do throwError "missing private helper {countedName}"
  let counted := mkIdent countedName
  let sameName := mkPrivateNameCore `Solidity.Tools.GoalPins `Solidity.GoalPins.CountStreamV2.sameTaskModulo
  unless (← getEnv).contains sameName do throwError "missing private helper {sameName}"
  let same := mkIdent sameName
  let forgetName := mkPrivateNameCore `Solidity.Tools.GoalPins `Solidity.GoalPins.forgetTask
  unless (← getEnv).contains forgetName do throwError "missing private helper {forgetName}"
  let forget := mkIdent forgetName
  let transportName := mkPrivateNameCore `Solidity.Tools.GoalPins `Solidity.GoalPins.count_eq_of_active_membership
  unless (← getEnv).contains transportName do throwError "missing private helper {transportName}"
  let transport := mkIdent transportName
  let monoName := mkPrivateNameCore `Solidity.Tools.GoalPins `Solidity.GoalPins.CountStreamV2.countSpec_mono
  unless (← getEnv).contains monoName do throwError "missing private helper {monoName}"
  let mono := mkIdent monoName
  let currentName := mkPrivateNameCore `Solidity.Tools.GoalPins `Solidity.GoalPins.CountStreamV2.find
  unless (← getEnv).contains currentName do throwError "missing private helper {currentName}"
  let current := mkIdent currentName
  elabCommand (← `(
    def findBefore (env : Environment) (fuel : Nat) (task : Task) :
        List (($entry:ident) env) → Option (($counted:ident) env fuel task)
      | [] => none
      | entry :: rest =>
        if hf : fuel = (($entryFuel:ident) entry) then
          match ($same:ident) (($forget:ident) task) (($forget:ident) (($entryTask:ident) entry)) (($entrySupport:ident) entry) with
          | none => findBefore env fuel task rest
          | some ⟨ht⟩ => some ⟨(($entryResult:ident) entry), by
              cases hf
              exact (($transport:ident) env (($entryFuel:ident) entry) task (($entryTask:ident) entry) ht).trans (($entryProof:ident) entry)⟩
        else if hle : (($entryFuel:ident) entry) ≤ fuel then
          match hr : (($entryResult:ident) entry) with
          | .ok (some n) =>
            match ($same:ident) (($forget:ident) task) (($forget:ident) (($entryTask:ident) entry)) (($entrySupport:ident) entry) with
            | none => findBefore env fuel task rest
            | some ⟨ht⟩ => some ⟨.ok (some n), by
                have hs := ($mono:ident) env (($entryFuel:ident) entry) fuel (($entryTask:ident) entry) n hle ((($entryProof:ident) entry).trans hr)
                exact (($transport:ident) env fuel task (($entryTask:ident) entry) ht).trans hs⟩
          | _ => findBefore env fuel task rest
        else findBefore env fuel task rest
  ))
  elabCommand (← `(
    theorem find_exact (env : Environment) (fuel : Nat) (task : Task)
        (prepared : { t // t = ($forget:ident) task }) (entries : List (($entry:ident) env)) :
        ($current:ident) env fuel task prepared entries = findBefore env fuel task entries := by
      rcases prepared with ⟨normalized, he⟩
      cases he
      induction entries with
      | nil => rfl
      | cons entry rest ih =>
        rcases entry with ⟨ef, et, es, er, ep, hn⟩
        have bridge (a b : Task) (h : a = b)
            (support : { flag : Bool // flag = true →
              (sameLocals a.locals a.locals).isSome = true ∧
              (sameExpr a.expression a.expression).isSome = true }) :
            ($same:ident) (($forget:ident) task) b
                ⟨support.val, fun hs => h ▸ support.property hs⟩ =
              (($same:ident) (($forget:ident) task) a support).map
                (fun w => (⟨h ▸ w.down⟩ : PLift (ActiveMembership.TaskRel (($forget:ident) task) b))) := by
          cases h
          cases ($same:ident) (($forget:ident) task) a support with
          | none => rfl
          | some witness => cases witness; rfl
        have transported := bridge (($forget:ident) et) et hn es
        by_cases hf : fuel = ef
        · cases hc : ($same:ident) (($forget:ident) task)
              (($forget:ident) et) es with
          | none =>
            simpa only [$current:ident, findBefore, transported, Option.map_none, Option.map_some, hf, hc, ↓reduceIte, ↓reduceDIte] using ih
          | some witness =>
            cases witness
            simp only [$current:ident, findBefore, transported, Option.map_none, Option.map_some, hf, hc, ↓reduceIte, ↓reduceDIte]
        · by_cases hle : ef ≤ fuel
          · cases er with
            | error err =>
              simpa only [$current:ident, findBefore, transported, Option.map_none, Option.map_some, hf, hle, ↓reduceIte, ↓reduceDIte] using ih
            | ok result =>
              cases result with
              | none =>
                simpa only [$current:ident, findBefore, transported, Option.map_none, Option.map_some, hf, hle, ↓reduceIte, ↓reduceDIte] using ih
              | some n =>
                cases hc : ($same:ident) (($forget:ident) task)
                    (($forget:ident) et) es with
                | none =>
                  simpa only [$current:ident, findBefore, transported, Option.map_none, Option.map_some, hf, hle, hc, ↓reduceIte, ↓reduceDIte] using ih
                | some witness =>
                  cases witness
                  simp only [$current:ident, findBefore, transported, Option.map_none, Option.map_some, hf, hle, hc, ↓reduceIte, ↓reduceDIte]
          · simpa only [$current:ident, findBefore, transported, Option.map_none, Option.map_some, hf, hle, ↓reduceIte, ↓reduceDIte] using ih))
end Solidity.Examples.Goals.Pins.PreparedLookupFixture

/-! Reusing prepared inference preserves its complete cache update and returned value. -/
open Lean Elab Command Solidity.Goals.GoalPinSpecV2 Solidity.GoalPins
namespace Solidity.Examples.Goals.Pins.InferencePreparationFixture
run_cmd withoutModifyingEnv do
  let resolve (name : Lean.Name) : CommandElabM Ident := do
    let actual := mkPrivateNameCore `Solidity.Tools.GoalPins name
    unless (← getEnv).contains actual do throwError "missing private helper {actual}"
    pure (mkIdent actual)
  let stateType ← resolve `Solidity.GoalPins.QueryState
  let entryType ← resolve `Solidity.GoalPins.InferEntry
  let entryMk ← resolve `Solidity.GoalPins.InferEntry.mk
  let stateMk ← resolve `Solidity.GoalPins.QueryState.mk
  let current ← resolve `Solidity.GoalPins.rememberInference
  let find ← resolve `Solidity.GoalPins.findInference
  let infer ← resolve `Solidity.GoalPins.inferClosed
  let trees ← resolve `Solidity.GoalPins.QueryState.trees
  let types ← resolve `Solidity.GoalPins.QueryState.types
  let count ← resolve `Solidity.GoalPins.QueryState.typeCount
  let leafEq ← resolve `Solidity.GoalPins.inferenceLeaf_eq
  -- Replace only reserved parsed identifiers with the verified private helpers above.
  let replacements : Array (Lean.Name × Ident) := #[
    (`inferenceFixtureStateType, stateType),
    (`inferenceFixtureEntryType, entryType),
    (`inferenceFixtureEntryMk, entryMk),
    (`inferenceFixtureStateMk, stateMk),
    (`inferenceFixtureCurrent, current),
    (`inferenceFixtureFind, find),
    (`inferenceFixtureInfer, infer),
    (`inferenceFixtureTrees, trees),
    (`inferenceFixtureTypes, types),
    (`inferenceFixtureCount, count),
    (`inferenceFixtureLeafEq, leafEq)]
  let elaborate (source : String) : CommandElabM Unit := do
    let parsed ← ofExcept <| Parser.runParserCategory (← getEnv) `command source
    let parsed ← parsed.replaceM fun node => do
      if node.isIdent then
        match replacements.find? (fun replacement => replacement.1 == node.getId) with
        | some (_, replacement) => pure (some replacement.raw)
        | none => pure none
      else pure none
    elabCommand parsed
  elaborate "def rememberBefore (env : Environment) (task : Task) :
      StateM ((inferenceFixtureStateType) env) Unit := do
    let state ← get
    if ((inferenceFixtureCount) state) ≥ 65536 ∨ (!task.locals.isEmpty && (let e := erase task.expression; e.isBVar || e.isSort || e.isLit)) then return
    let input := (task.locals, erase task.expression)
    let key := close input.1 input.2
    if ((inferenceFixtureFind) env key (((inferenceFixtureTypes) state).getD (Hashable.hash key) [])).isSome then return
    let entry : (inferenceFixtureEntryType) env := (inferenceFixtureEntryMk) input ((inferenceFixtureInfer) env key) rfl
    modify fun state => (inferenceFixtureStateMk) ((inferenceFixtureTrees) state) (((inferenceFixtureTypes) state).insert (Hashable.hash key)
      (entry :: ((inferenceFixtureTypes) state).getD (Hashable.hash key) [])) (((inferenceFixtureCount) state) + 1)"
  elaborate "theorem state_exact (env : Environment) (task : Task)
      (state : (inferenceFixtureStateType) env) :
      (((inferenceFixtureCurrent) env task).run state).2 = ((rememberBefore env task).run state).2 := by
    rcases state with ⟨trees, types, count⟩
    dsimp only [inferenceFixtureCurrent, rememberBefore, StateT.run, getThe, MonadStateOf.get,
      MonadStateOf.modifyGet, bind, StateT.bind, get, StateT.get, pure, StateT.pure,
      Functor.map, StateT.map, modify, modifyGet, StateT.modifyGet]
    rw [inferenceFixtureLeafEq]
    by_cases hskip : count ≥ 65536 ∨ (!task.locals.isEmpty &&
      ((erase task.expression).isBVar || (erase task.expression).isSort ||
        (erase task.expression).isLit)) = true
    · rw [if_pos hskip, if_pos hskip]
      rfl
    · rw [if_neg hskip, if_neg hskip]
      cases hfind : (inferenceFixtureFind) env (close task.locals (erase task.expression))
          (types.getD (Hashable.hash (close task.locals (erase task.expression))) []) <;>
        simp [StateT.bind, StateT.pure, StateT.modifyGet] <;> rfl"
  elaborate "theorem value_exact (env : Environment) (task : Task)
      (state : (inferenceFixtureStateType) env) :
      (((inferenceFixtureCurrent) env task).run state).1.val = inferred env task :=
    (((inferenceFixtureCurrent) env task).run state).1.property.symm"
end Solidity.Examples.Goals.Pins.InferencePreparationFixture

/-! Reusing the prepared closed input preserves the whole oracle result. -/
namespace Solidity.Examples.Goals.Pins.InferenceOracleFixture
run_cmd withoutModifyingEnv do
  let helper (name : Lean.Name) : Ident :=
    mkIdent (mkPrivateNameCore `Solidity.Tools.GoalPins name)
  let cache := helper `Solidity.GoalPins.InferCache
  let find := helper `Solidity.GoalPins.findInference
  let current := helper `Solidity.GoalPins.inferenceOracle
  elabCommand (← `(def oracleBefore (env : Environment) (cache : ($cache:ident) env) (task : Task) :
      { r : Except Error Expr // inferred env task = r } :=
    let key := close task.locals (erase task.expression)
    match ($find:ident) env key (cache.getD (Hashable.hash key) []) with
    | some value => ⟨value.val, value.property⟩
    | none => ⟨inferred env task, rfl⟩))
  elabCommand (← `(theorem oracle_exact (env : Environment) (cache : ($cache:ident) env) (task : Task) :
      ($current:ident) env cache task = oracleBefore env cache task := rfl))
end Solidity.Examples.Goals.Pins.InferenceOracleFixture

-- Exhaustively compare the complete result with the former implementation.
example (a b : Lean.BinderInfo) : Solidity.GoalPins.sameBinder a b =
    (by cases a <;> cases b <;> first | exact some ⟨rfl⟩ | exact none) := by
  cases a <;> exact Lean.BinderInfo.rec rfl rfl rfl rfl b

/-! Prepared saving agrees with the former complete cache transition. -/
namespace Solidity.Examples.Goals.Pins.PreparedSaveFixture
run_cmd withoutModifyingEnv do
  let helper (name : Lean.Name) : CommandElabM Ident := do
    let name := mkPrivateNameCore `Solidity.Tools.GoalPins name
    unless (← getEnv).contains name do throwError "missing private helper {name}"
    pure (mkIdent name)
  let supportEq ← helper `Solidity.GoalPins.selfExprSupport_eq
  let localsSupportEq ← helper `Solidity.GoalPins.selfLocalsSupport_eq
  let save ← helper `Solidity.GoalPins.CountStreamV2.save
  let cache ← helper `Solidity.GoalPins.CountStreamV2.Cache
  let cacheMk ← helper `Solidity.GoalPins.CountStreamV2.Cache.mk
  let entries ← helper `Solidity.GoalPins.CountStreamV2.Cache.entries
  let count ← helper `Solidity.GoalPins.CountStreamV2.Cache.count
  let previous ← helper `Solidity.GoalPins.CountStreamV2.Cache.previous
  let entryMk ← helper `Solidity.GoalPins.CountStreamV2.Entry.mk
  let counted ← helper `Solidity.GoalPins.CountStreamV2.Counted
  let spec ← helper `Solidity.GoalPins.CountStreamV2.countSpec
  let forget ← helper `Solidity.GoalPins.forgetTask
  let transport ← helper `Solidity.GoalPins.derive_forget_active
  -- Replace only reserved parsed identifiers with the verified private helpers above.
  let replacements : Array (Lean.Name × Ident) := #[
    (`saveFixtureSupportEq, supportEq),
    (`saveFixtureLocalsSupportEq, localsSupportEq),
    (`saveFixtureSave, save),
    (`saveFixtureCache, cache),
    (`saveFixtureCacheMk, cacheMk),
    (`saveFixtureEntries, entries),
    (`saveFixtureCount, count),
    (`saveFixturePrevious, previous),
    (`saveFixtureEntryMk, entryMk),
    (`saveFixtureCounted, counted),
    (`saveFixtureSpec, spec),
    (`saveFixtureForget, forget),
    (`saveFixtureTransport, transport)]
  let elaborate (source : String) : CommandElabM Unit := do
    let parsed ← ofExcept <| Parser.runParserCategory (← getEnv) `command source
    let parsed ← parsed.replaceM fun node => do
      if node.isIdent then
        match replacements.find? (fun replacement => replacement.1 == node.getId) with
        | some (_, replacement) => pure (some replacement.raw)
        | none => pure none
      else pure none
    elabCommand parsed
  elaborate "def saveBefore (env : Environment) (fuel : Nat) (task : Task) (key : UInt64)
      (value : (saveFixtureCounted) env fuel task) (state : (saveFixtureCache) env) : (saveFixtureCache) env :=
    let saved := (saveFixtureForget) task
    if !task.locals.isEmpty && (saved.expression.isBVar || saved.expression.isSort || saved.expression.isLit) then state else
    let normalized := saved
    let supported := (sameLocals normalized.locals normalized.locals).isSome &&
      (sameExpr normalized.expression normalized.expression).isSome
    let base : (saveFixtureCache) env := if (saveFixtureCount) state < 131072 then state
      else (saveFixtureCacheMk) {} 0 ((saveFixtureEntries) state)
    (saveFixtureCacheMk)
      (((saveFixtureEntries) base).insert key ((saveFixtureEntryMk) fuel saved ⟨supported, fun h => by
        rw [show (saveFixtureForget) saved = normalized from ActiveMembership.normalizeTask_idem task]
        exact Bool.and_eq_true_iff.mp h⟩ value.val (by
          simpa only [saved, saveFixtureSpec, saveFixtureTransport] using value.property)
        (ActiveMembership.normalizeTask_idem task) :: ((saveFixtureEntries) base).getD key []))
      ((saveFixtureCount) base + 1) ((saveFixturePrevious) base)"
  elaborate "theorem state_exact (env : Environment) (fuel : Nat) (task : Task) (key : UInt64)
      (prepared : { t : Task // t = (saveFixtureForget) task })
      (value : (saveFixtureCounted) env fuel task) (state : (saveFixtureCache) env) :
      (saveFixtureSave) env fuel task key prepared value state = saveBefore env fuel task key value state := by
    obtain ⟨t, h⟩ := prepared
    cases h
    have hl : ((saveFixtureForget) task).locals = task.locals := by
      simp only [saveFixtureForget, ActiveMembership.normalizeTask]
      split <;> rfl
    simp only [saveFixtureSave, saveBefore, saveFixtureSupportEq, saveFixtureLocalsSupportEq]
    simp only [hl]"
end Solidity.Examples.Goals.Pins.PreparedSaveFixture

/-! The shared recursive layer preserves the former complete comparator result. -/
namespace Solidity.Examples.Goals.Pins.ComparatorFixture
open Lean Solidity.GoalPins RecursiveComparator
run_cmd withoutModifyingEnv do
  elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command
    "def oldSameExpr : (a b : Expr) → Option (PLift (a = b))
  | .bvar a, .bvar b => if h : a = b then some ⟨congrArg Expr.bvar h⟩ else none
  | .sort a, .sort b =>
    (sameLevel a b).bind fun h =>
    some ⟨congrArg Expr.sort h.down⟩
  | .const a us, .const b vs =>
    if h : a = b then
      (sameLevels us vs).bind fun k =>
      some ⟨congr (congrArg Expr.const h) k.down⟩
    else none
  | .app a b, .app c d =>
    (oldSameExpr a c).bind fun h =>
    (oldSameExpr b d).bind fun k =>
    some ⟨congr (congrArg Expr.app h.down) k.down⟩
  | .lam n t b i, .lam m u c j =>
    if hn : n = m then
      (oldSameExpr t u).bind fun ht =>
      (oldSameExpr b c).bind fun hb =>
      (sameBinder i j).bind fun hi =>
      some ⟨congr (congr (congr (congrArg Expr.lam hn) ht.down) hb.down) hi.down⟩
    else none
  | .forallE n t b i, .forallE m u c j =>
    if hn : n = m then
      (oldSameExpr t u).bind fun ht =>
      (oldSameExpr b c).bind fun hb =>
      (sameBinder i j).bind fun hi =>
      some ⟨congr (congr (congr (congrArg Expr.forallE hn) ht.down) hb.down) hi.down⟩
    else none
  | .letE n t v b d, .letE m u w c e =>
    if hn : n = m then
      if hd : d = e then
        (oldSameExpr t u).bind fun ht =>
        (oldSameExpr v w).bind fun hv =>
        (oldSameExpr b c).bind fun hb =>
        some ⟨congr (congr (congr (congr (congrArg Expr.letE hn) ht.down) hv.down) hb.down) hd⟩
      else none
    else none
  | .lit a, .lit b =>
    (sameLiteral a b).bind fun h =>
    some ⟨congrArg Expr.lit h.down⟩
  | .proj n i a, .proj m j b =>
    if hn : n = m then
      if hi : i = j then
        (oldSameExpr a b).bind fun h =>
        some ⟨congr (congr (congrArg Expr.proj hn) hi) h.down⟩
      else none
    else none
  | _, _ => none")
  elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command
    "private def leaves : Leaves := ⟨sameLevel, sameLevels, sameBinder, sameLiteral⟩")
  elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command
    "private theorem old_unfolds : Unfolds leaves oldSameExpr := by
  intro a b
  cases b <;> cases a <;> rfl")
  elabCommand (← ofExcept <| Parser.runParserCategory (← getEnv) `command
    "/-- Complete Option equality, with no self-support or supported-input premise. -/
theorem exact_old (b a : Expr) : sameExpr a b = oldSameExpr a b := by
  revert a
  apply (measure (fun e : Expr => sizeOf e)).wf.induction b
  intro b ih a
  rw [sameExpr, ← old_unfolds]
  change layer leaves a b (fun x y _ => sameExpr x y) =
    layer leaves a b (fun x y _ => oldSameExpr x y)
  apply congrArg (layer leaves a b)
  funext x y hc
  exact ih y (child_size hc) x")
end Solidity.Examples.Goals.Pins.ComparatorFixture

/-! The forest executor preserves the former complete state transition. -/
namespace Solidity.Examples.Goals.Pins.ForestTransitionFixture
run_cmd withoutModifyingEnv do
  let helper (name : Lean.Name) : CommandElabM Ident := do
    let name := mkPrivateNameCore `Solidity.Tools.GoalPins name
    unless (← getEnv).contains name do throwError "missing private helper {name}"
    pure (mkIdent name)
  let certified ← helper `Solidity.GoalPins.CountStreamV2.feedChildren
  let raw ← helper `Solidity.GoalPins.CountStreamV2.feedChildrenRaw
  let equation ← helper `Solidity.GoalPins.CountStreamV2.feedChildrenRaw.eq_2
  let state ← helper `Solidity.GoalPins.CountStreamV2.State
  let fed ← helper `Solidity.GoalPins.CountStreamV2.Fed
  let count ← helper `Solidity.GoalPins.CountStreamV2.count
  -- Reserved parsed identifiers are replaced only by the verified private helpers above.
  let replacements : Array (Lean.Name × Ident) := #[
    (`forestCertified, certified), (`forestRaw, raw), (`forestEquation, equation),
    (`forestState, state), (`forestFed, fed), (`forestCount, count)]
  let elaborate (source : String) : CommandElabM Unit := do
    let parsed ← ofExcept <| Parser.runParserCategory (← getEnv) `command source
    let parsed ← parsed.replaceM fun node => do
      if node.isIdent then
        match replacements.find? (fun replacement => replacement.1 == node.getId) with
        | some (_, replacement) => pure (some replacement.raw)
        | none => pure none
      else pure none
    elabCommand parsed
  elaborate "def beforeRun {α : Type} (env : Environment) (push : α → Nat → α)
      (fuel : Nat) (recur : (t : Task) → (s : α) → StateM (forestState env) (forestFed env fuel t push s))
      (tasks : List Task) (s : α) : StateM (forestState env) (Except Error α) := do
    match tasks with
    | [] => return .ok (push s 0)
    | t :: ts =>
      let amount ← (forestCount) env fuel t
      match amount.val with
      | .error err => return .error err
      | .ok none => return .error .unsupported
      | .ok (some n) =>
        let before := (Solidity.Goals.GoalPinSpec.Encoding.number n).foldl push (push s 1)
        let child ← recur t before
        match child.val with
        | .error err => return .error err
        | .ok after => beforeRun env push fuel recur ts after
    termination_by structural tasks"
  elaborate "example {α : Type} (env : Environment) (push : α → Nat → α)
      (fuel : Nat) (recur : (t : Task) → (s : α) → StateM (forestState env) (forestFed env fuel t push s))
      (tasks : List Task) (s : α) (st : forestState env) :
      (((forestCertified) env push fuel recur tasks s st).1.val,
        ((forestCertified) env push fuel recur tasks s st).2) = beforeRun env push fuel recur tasks s st := by
    change (forestRaw) env push fuel recur tasks s st = beforeRun env push fuel recur tasks s st
    have hraw := (forestEquation) env push fuel recur
    induction tasks generalizing s st with
    | nil => rfl
    | cons t ts ih =>
      simp only [hraw, beforeRun]
      cases hc : (forestCount) env fuel t st with
      | mk amount next =>
        simp only [hc, bind, StateT.bind, pure]
        cases ha : amount.val with
        | error err => simp only; rfl
        | ok size =>
          cases size with
          | none => simp only; rfl
          | some n =>
            simp only
            cases hf : recur t ((Solidity.Goals.GoalPinSpec.Encoding.number n).foldl push (push s 1)) next with
            | mk child afterState =>
              simp only [hf, bind, StateT.bind]
              cases he : child.val with
              | error err => simp only; rfl
              | ok after => simp only; exact ih _ _"
end Solidity.Examples.Goals.Pins.ForestTransitionFixture

/-! Sharing the erased input preserves the complete query result and cache state. -/
namespace Solidity.Examples.Goals.Pins.PreparedCoreFixture
run_cmd withoutModifyingEnv do
  let resolve (name : Lean.Name) : CommandElabM Ident := do
    let actual := mkPrivateNameCore `Solidity.Tools.GoalPins name
    unless (← getEnv).contains actual do throwError "missing private helper {actual}"
    pure (mkIdent actual)
  let state ← resolve `Solidity.GoalPins.QueryState
  let types ← resolve `Solidity.GoalPins.QueryState.types
  let label ← resolve `Solidity.GoalPins.LabelMaker
  let remember ← resolve `Solidity.GoalPins.rememberInference
  let oracle ← resolve `Solidity.GoalPins.inferenceOracle
  let core ← resolve `Solidity.GoalPins.stepWithInferenceCore
  let current ← resolve `Solidity.GoalPins.queryStep
  let replacements : Array (Lean.Name × Ident) := #[
    (`preparedCoreState, state), (`preparedCoreLabel, label),
    (`preparedCoreRemember, remember), (`preparedCoreOracle, oracle),
    (`preparedCoreCurrent, current), (`preparedCoreRun, core), (`preparedCoreTypes, types)]
  let elaborate (source : String) : CommandElabM Unit := do
    let parsed ← ofExcept <| Parser.runParserCategory (← getEnv) `command source
    let parsed ← parsed.replaceM fun node => do
      if node.isIdent then
        match replacements.find? (fun replacement => replacement.1 == node.getId) with
        | some (_, replacement) => pure (some replacement.raw)
        | none => pure none
      else pure none
    elabCommand parsed
  elaborate "def coreBefore (initial : Except Error Expr) (inferFn : Task → Except Error Expr)
    (mkLabel : preparedCoreLabel) (env : Environment) (fuel : Nat) (task : Task) :=
    preparedCoreRun initial inferFn mkLabel env fuel task (erase task.expression)"
  elaborate "def queryBefore (env : Environment) (fuel : Nat) (task : Task) :
    StateM (preparedCoreState env)
      { r : Except Error (Label × List Task) // step env fuel task = r } := do
  match hr : raw task.params task.locals.length (erase task.expression) with
  | .error _ => return ⟨step env fuel task, rfl⟩
  | .ok source =>
    let initial ← preparedCoreRemember env task
    let state ← get
    let oracle := fun t => (preparedCoreOracle env (preparedCoreTypes state) t).val
    let mkLabel : preparedCoreLabel :=
      fun tag names numbers extras => .ok ⟨tag, task.params ++ names,
        task.params.length :: task.locals.length :: numbers, source :: extras⟩
    return ⟨coreBefore initial.val oracle mkLabel env fuel task, by
      have hLabel : mkLabel = (fun tag names numbers extras => label task tag names numbers extras) := by
        funext tag names numbers extras
        rw [label, hr]
        rfl
      have hOracle : oracle = inferred env :=
        funext fun t => (preparedCoreOracle env (preparedCoreTypes state) t).property.symm
      have hCore : step env fuel task = (do
          let _ ← raw task.params task.locals.length (erase task.expression)
          coreBefore (inferred env task) (inferred env)
            (fun tag names numbers extras => label task tag names numbers extras) env fuel task) := rfl
      rw [hCore, hr]
      simp only [bind, Except.bind, ← initial.property, hOracle, hLabel]⟩"
  elaborate "theorem query_exact (env : Environment) (fuel : Nat) (task : Task) :
    preparedCoreCurrent env fuel task = queryBefore env fuel task := by rfl"
end Solidity.Examples.Goals.Pins.PreparedCoreFixture
