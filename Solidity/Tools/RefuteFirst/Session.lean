import Solidity.Tools.RefuteFirst.Elab
import Solidity.Tools.RefuteFirst.SessionModel

/-!
# Refute-first: the session lift

`SessionLiftV3 D` says that a contract and the Source program its spelling elaborates to
show the same session: every event of the Source session is one of the lowered session, in
order (`AgreesV3`). `SessionLiftV4 D` changes only which bodies `D` binds, and keeps
`LiftV3 D`, which has `AgreesV3 D`: a mismatch of events refutes both. Both sides run here on a random contract of scalar variables and
functions, deployed once and then sent a few requests, and the event lists are compared.

**Why a mismatch refutes `SessionLiftV3 D` and `SessionLiftV4 D` for every `D`.** The probe follows the
statement's own definitions:

* the unit spells the contract as `Origin` asks: one plain contract, `Decode.stateVars` of
  its variables, no constructor, functions with no parameters, returns or modifiers, bodies
  by `Decode.tables1.items` (`items_spellsT`); the compilation is `ctorArgs := fun _ => some []`,
  `entries` picks the function by the first four bytes, as `entryOf` does. `Names` holds because
  the unit and the contract have the same functions. `Accepted` and `Origin.enters` are checked by running the elaborator:
  every entry must elaborate, to a program `okProg` returns a proof of `ProgOk` for;
* the environment is allowed and `ToDeployed`: every request is addressed to the created
  address, and is issued only when the history has the successful deployment;
* the lowered session is `runOf` at a bound with no failures; it is computed by `sessionF`,
  which `sessionF_sound` proves to give the events of `run` whenever the fuel suffices (a
  case where it does not is discarded). `Ready` needs the hash guard: a contract of scalar
  roots hashes nothing (`ready_of_hashed_nil`);
* for the events only `D.fuel` is read, for the horizon. `AgreesV3` compares at every horizon
  `D.fuel n` and Source step count, and a shorter target horizon only shows fewer events,
  so an event of the Source session that the full lowered session does not have at its
  place is missing at every `D.fuel n`.

What stays argued, neither proved nor run, is `Names`, `Origin.plain`, `Origin.spelled` and
`Origin.entries` of the first step, the hash guard and the last step. What the elaborator returns
is run and not proved, as it is `partial`. Hence the evidence `modelled`.
-/

namespace Solidity.Tools.RefuteFirst.Session

open Solidity Solidity.Goals.Shrink.Lowering Solidity.Correctness.Lowering.Total
open Solidity.Roadmap (SessionEnv Event Outcome)
open Solidity.ContractWorld (World Handle Entry Context)
open Solidity.Semantics.IntrinsicSession
open Solidity.Lowering.V08.EnvironmentProjection (liftWord liftAddress requestContext)

/-! ## The accepted fragment, checked -/

section Accepted

open Solidity.Backend.AbiWorld.PublicCompilerTotal

variable {C : Contract}

/-- A value over scalar roots and locals, with its proof of acceptance. -/
def okVal {Γ : Ctx} : {p : PrimTy} → (v : Val C Γ p) → Option (PLift (ValOk v))
  | _, .simple (.lit n h) => some ⟨.lit n h⟩
  | _, .simple (.bool b) => some ⟨.bool b⟩
  | _, .simple (.local i) => some ⟨.local i⟩
  | _, .read (.root r h) => some ⟨.read (.root r h)⟩
  | _, .binop op h hq a b => do return ⟨.binop op h hq (← okVal a).1 (← okVal b).1⟩
  | _, .unop op h hq a => do return ⟨.unop op h hq (← okVal a).1⟩
  | _, .ternary c a b => do return ⟨.ternary (← okVal c).1 (← okVal a).1 (← okVal b).1⟩
  | _, _ => none

mutual
/-- A statement of the scalar part of the accepted fragment that keeps the alias kinds. -/
def okStmt (K : Kinds) : {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → Option (PLift (∃ K', StmtOk K s K' ∧ K' = K))
  | _, _, .assign (.root r h) (.val v) => do return ⟨_, .assign (.root r h) (← okVal v).1, rfl⟩
  | _, _, .require c => do return ⟨_, .require (← okVal c).1, rfl⟩
  | _, _, .assert c => do return ⟨_, .assert (← okVal c).1, rfl⟩
  | _, _, .revert => some ⟨_, .revert, rfl⟩
  | _, _, .ite c t e => do
    return ⟨_, .ite (← okVal c).1 (← okProg K t).1 (← okProg K e).1, rfl⟩
  | _, _, .block b => do return ⟨_, .block (← okProg K b).1, rfl⟩
  | _, _, .call f .nil .none b => do return ⟨_, .callNone f .nil (← okProg [] b).1, rfl⟩
  | _, _, _ => none
/-- **A program of the accepted fragment**, if this checker recognizes it: the proof is the
`ProgOk` that `Compilation.Accepted` asks. -/
def okProg (K : Kinds) : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → Option (PLift (ProgOk K P))
  | _, _, .nil => some ⟨.nil⟩
  | _, _, .cons s P => do
    let s ← okStmt K s
    let P ← okProg K P
    return ⟨by obtain ⟨_, h, rfl⟩ := s.1; exact .cons h P.1⟩
end

end Accepted

/-! ## The two sessions of a contract -/

local instance : FreshNames := productionNames

/-- The unit that spells `C`, as `Origin` asks. -/
def unitOf (C : Contract) : Option (Source.Syn .unit) := do
  let vars ← Decode.stateVars C.vars
  let rec append : Source.Syn (.list (.part false)) → Source.Syn (.list (.part false)) →
      Source.Syn (.list (.part false))
    | .nil, t => t
    | .cons a r, t => .cons a (append r t)
  let rec functions : List (Name × FunDecl) → Option (Source.Syn (.list (.part false)))
    | [] => some .nil
    | (f, d) :: rest => do
      let body ← Decode.tables1.items .body d.body
      return .cons (.function (.ident f) .nil (some .pub) none .nil false none .nil
        (.some (.block body))) (← functions rest)
  return .unit (.cons (.contract false "C" .none .nil (append vars (← functions C.funs))) .nil)

def address (n : Nat) (h : n < 2 ^ 160 := by decide) : Roadmap.Address := ⟨n, h⟩

/-- The parameters both sides read: the real hash, no precompile. -/
def fixed : Roadmap.Fixed where
  evm := { keccak := Roadmap.Evm.keccakWord, keccak_lt := fun _ => Nat.mod_lt _ (by decide),
           precompile := fun _ _ => none, precompileGas := fun _ _ => 0 }
  ledger := fun balance _ a => balance a
  regionLen := 1
  rootSlots := 1

/-- The session: a deployment, then one request per input in `calls`, each only once the
history has the deployment (`SessionEnv.ToDeployed`). -/
def environment (calls : List Roadmap.Bytes) : SessionEnv :=
  let target := fixed.createAddress (address 5) ⟨0, by decide⟩
  let created (h : List Event) : Bool := h.any fun
    | .deploy s v a (.success _) (some t) =>
      s = address 5 && v = ⟨0, by decide⟩ && a = [] && t = target
    | _ => false
  { deployer := address 5
    deployNonce := ⟨0, by decide⟩
    deployValue := ⟨0, by decide⟩
    deployArgs := []
    balance := fun _ => ⟨0, by decide⟩
    hasCode := fun _ _ => false
    requests := fun h i => do
      let input ← calls[i]?
      if created h then
        some (.request ⟨address 5, target, ⟨0, by decide⟩, ⟨0, by decide⟩, input⟩)
      else none
    callee := fun _ => .answer (.success []) }

/-- One line for an event of these sessions. -/
def eventText : Event → String
  | .deploy _ _ _ o a => s!"deploy: {outcomeText o}{if a.isSome then ", created" else ""}"
  | .tx _ _ _ _ i o => s!"request {i}: {outcomeText o}"
  | e => (repr e).pretty 1000
where outcomeText : Outcome → String
  | .success d => s!"success {d}"
  | .revert d => s!"revert {d}"

/-- The Source session, to 60 steps, and the events of the lowered one; none when a premise of
the statement fails or cannot be checked. -/
def sessions (C : Contract) (calls : List Name) :
    Option (Roadmap.Prefix Event Outcome × List Event) := Id.run do
  let some u := unitOf C | return none
  let some el := Source.elaborate (Source.resolveUnit { pipeline := .legacy } u) | return none
  let P := srcProgOf el fixed "C"
  -- the dispatch table: each function by its selector
  let table := C.funs.map fun (f, _) => (Source.selector (f ++ "()"), f)
  let env := environment (calls.filterMap fun f => (table.find? (·.2 = f)).map (·.1))
  let c : Compilation := {
    C, ctorArgs := fun _ => some []
    entries := fun input => (table.lookup (input.take 4)).map fun f => ⟨f, [], fun _ _ => .ok [], false⟩ }
  -- `Compilation.Accepted` and `Origin.enters`, function by function
  for (input, _) in table do
    match c.entry input with
    | none => return none
    | some en => if (okProg [] en.body).isNone then return none
  let code := loweredCode c
  let some lowered := sessionF code.main code.roles code.ctor code.entry fixed env 200 (calls.length + 1)
    | return none
  return some (Source.sessionAtEvents P env 60, lowered)

/-- **One case**: the Source events that the lowered session does not have at their place, if
any. A Source session that stopped early shows a mismatch, but not that it agrees. -/
def compare (C : Contract) (calls : List Name) : ModelRes := Id.run do
  let some (⟨source, final⟩, lowered) := sessions C calls | return .discarded
  if source.isPrefixOf lowered then return if final.isSome then .held else .discarded
  let i := ((source.zip lowered).takeWhile fun (a, b) => a = b).length
  let at' (l : List Event) := (l[i]?.map eventText).getD "no event"
  return .hit [Arb.text C, s!"requests {calls}", s!"event {i} of the Source session: {at' source}",
    s!"event {i} of the lowered session: {at' lowered}"]

/-- Smaller contracts and sessions that still disagree, in at most `fuel` more cases. -/
def minimize (fuel : Nat) (C : Contract) (calls : List Name) (tr : List String) : List String := Id.run do
  let mut best := (C, calls, tr)
  let mut left := fuel
  let mut go := true
  while go do
    go := false
    let (C, calls, _) := best
    for (C', calls') in (shrinkList (fun _ => []) calls).map (C, ·) ++ (Arb.shrink C).map (·, calls) do
      if left = 0 then break
      left := left - 1
      if calls'.all fun f => C'.funs.any (·.1 = f) then
        if let .hit t := compare C' calls' then
          best := (C', calls', t); go := true; break
  return best.2.2

/-- The statement without `delete`, which the accepted fragment has not. -/
def noDelete : RawStmt → Option RawStmt
  | .delete _ => none
  | .ite c t e => some (.ite c (t.filterMap noDelete) (e.filterMap noDelete))
  | .block b => some (.block (b.filterMap noDelete))
  | s => some s

/-- A random contract and one to three requests of its functions. -/
def draw (n : Nat) : Gen ModelRes := do
  let C ← genContract n
  let C := { C with funs := C.funs.map fun (f, d) => (f, plainFun (d.body.filterMap noDelete)) }
  let calls ← times (1 + (← randBelow 3)) (pickD "f" (C.funs.map (·.1)))
  return match compare C calls with
  | .hit tr => .hit (minimize 80 C calls tr)
  | r => r

def gaps : List String := [
  "events only: the storage relation `D.globRel`, the bodies bound by `D` and the backward clause of `PassCorrect` are not run",
  "scalar variables, no constructor, no value, no loop, no `delete`, no call, one pipeline (legacy)"]

/-- The gaps of a goal `CallerBound ∧ ∃ D, … ∧ SessionLift D`. -/
def composedGaps : List String := gaps ++
  ["`∃ D`: a hit refutes the session lift for every `D`; the other conjuncts under it are not run"]

instance : ModelProbe Solidity.Goals.sessionLiftV3DiagramV4 := ⟨draw, gaps⟩
instance : ModelProbe Solidity.Goals.sessionLiftV4DiagramV4 := ⟨draw, gaps⟩
instance : ModelProbe Solidity.Goals.loweringBySimulationV5 := ⟨draw, composedGaps⟩
instance : ModelProbe Solidity.Goals.loweringBySimulationV6 := ⟨draw, composedGaps⟩

end Solidity.Tools.RefuteFirst.Session
