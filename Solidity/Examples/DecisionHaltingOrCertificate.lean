import Solidity.Calculus.DecisionHaltingOrCertificate
import Solidity.Calculus.Decision
import Solidity.Calculus.Surface
import Solidity.Calculus.CloseFrame
import Solidity.Calculus.DecisionHaltingOrBoundary
import Solidity.Examples.DecisionHaltingOrGaps

/-! # Positive-key certificate clients and the zero-key boundary
No closer is registered here; the partial-OR floor family now decides these members.
-/
namespace Solidity.Examples.DecisionHaltingOrCertificate
open Solidity.Decide Solidity.Decide.ResidueReason

def Probe : Contract := contract!{ mapping(uint => uint) balances; uint value; }
def roots : PartialOrRoots Probe := ⟨"value", "balances", rfl, rfl⟩
def claim (key : PrimTy.uint.Denote) : Fml Probe [] :=
  roots.sourceClaim (.user "i") (.user "j") (uintOfNat 0) key (uintOfNat 0)
def member (key : PrimTy.uint.Denote) :
    PartialOrBlockAt roots (uintOfNat 0) key (uintOfNat 0) (claim key) :=
  ⟨.user "i", .user "j", rfl⟩

theorem positive_valid (key : PrimTy.uint.Denote) (hk : 0 < key.1) :
    Fml.Valid (claim key) := (member key).valid_positive hk

theorem positive_validH (key : PrimTy.uint.Denote) (hk : 0 < key.1) :
    Fml.ValidH (claim key) := (member key).validH_positive hk

theorem one_valid : Fml.ValidH (claim (uintOfNat 1)) :=
  positive_validH _ (by decide +kernel)
theorem two_valid : Fml.ValidH (claim (uintOfNat 2)) :=
  positive_validH _ (by decide +kernel)

private theorem initial_read {Γ : Ctx} (σ : State Probe Γ)
    (hs : σ.storage = Storage.init Probe) (key : Tm Probe Γ (.val .uint))
    (value : PrimTy.uint.Denote) (hk : key.eval σ = some value) :
    (roots.mapRead key).eval σ = some (uintOfNat 0) := by
  simp only [PartialOrRoots.mapRead, Tm.eval_app2, Tm.eval_app0, Op0.eval_eq_evalM,
    Op0.evalM, Op2.eval_eq_evalM, Op2.evalM, hk, Option.bind_eq_bind,
    Option.bind_some, Storage.atT]
  change (σ.storage.find ((SRef.ofRoot "balances" (by rfl) :
    SRef Probe (.ref (.mapping .uint (.prim .uint)))).index .map value)).bind
      (fun v => some v.view) = some (uintOfNat 0)
  rw [hs]
  rw [Storage.find_init_total _ (by simp only [CloseS.index_append, CloseS.path_append,
    CloseS.path_ofRoot, Path.append_nil, Path.index_map, Path.total])]
  rfl

/-- The antecedent is inhabited, independently of the partial guard. -/
theorem initial_block : holds (State.init Probe)
    (roots.sourceBlock (.user "i") (.user "j") (uintOfNat 0)) := by
  intro i j _hg
  exact (holds_eq_of_eval (x := uintOfNat 0) (y := uintOfNat 0)
    (initial_read _ rfl _ i rfl) (by rfl)).mpr rfl

/-- The same shortcut is unavailable at zero in an actual initial state. -/
theorem zero_guard_halts : roots.sourceGuard.denote
    (((State.init Probe).push (t := .val .uint) (uintOfNat 0)).push
      (t := .val .uint) (uintOfNat 0)) = none := by rfl

theorem zero_not_positive : ¬ (0 < (uintOfNat 0).1) := by decide +kernel

theorem one_target : (claim (uintOfNat 1)).inTarget {} = true := by rfl
/- Formerly unknown and uncovered; the partial-OR floor family now decides both
(`Calculus/DecisionPartialOrFloor.lean`). -/
/-- info: true -/
#guard_msgs in #eval (claim (uintOfNat 1)).Covered
/-- info: "proved" -/
#guard_msgs in #eval (match decideGoal (claim (uintOfNat 1)) with
  | .proved => "proved" | .refuted _ => "refuted" | .unknown => "unknown")
/-- info: "refuted" -/
#guard_msgs in #eval (match decideGoal (claim (uintOfNat 0)) with
  | .proved => "proved" | .refuted _ => "refuted" | .unknown => "unknown")


/-- A genuinely false member of the same source family, with no positivity restriction. -/
def unequalClaim (key : PrimTy.uint.Denote) : Fml Probe [] :=
  roots.sourceClaim (.user "i") (.user "j") (uintOfNat 0) key (uintOfNat 1)

def unequalMember (key : PrimTy.uint.Denote) :
    PartialOrBlockAt roots (uintOfNat 0) key (uintOfNat 1) (unequalClaim key) :=
  ⟨.user "i", .user "j", rfl⟩

/-- The concrete initialized-state countermodel includes the key-zero boundary. -/
theorem unequal_zero_refutedH :
    ¬ Fml.holdsH (State.init Probe) (unequalClaim (uintOfNat 0)) :=
  (unequalMember _).initial_refutesH (by decide +kernel)

theorem unequal_two_refutedH :
    ¬ Fml.holdsH (State.init Probe) (unequalClaim (uintOfNat 2)) :=
  (unequalMember _).initial_refutesH (by decide +kernel)

#print axioms Solidity.Decide.ResidueReason.PartialOrRoots.mapRead_initial
#print axioms Solidity.Decide.ResidueReason.PartialOrRoots.sourceBlock_initial
#print axioms Solidity.Decide.ResidueReason.PartialOrRoots.sourceClaim_initial_refutes
#print axioms Solidity.Decide.ResidueReason.PartialOrBlockAt.initial_refutes
#print axioms Solidity.Decide.ResidueReason.PartialOrBlockAt.initial_refutesH
#print axioms unequal_zero_refutedH
#print axioms unequal_two_refutedH

end Solidity.Examples.DecisionHaltingOrCertificate

/-! # Inhabited partial-OR reason and preserved semantic controls
The source classifier does not inspect a verdict. Existing valid and false
mapping claims inhabit it, while covered Boolean OR controls stay outside.
-/
namespace Solidity.Examples.DecisionHaltingOrReason
open Solidity.Decide Solidity.Decide.ResidueReason
open Solidity.Examples.DecisionHaltingOrGaps
set_option Elab.async false

def roots : PartialOrRoots FloorProbe := ⟨"value", "balances", rfl, rfl⟩

def oneMember : PartialOrBlockAt roots (uintOfNat 0) (uintOfNat 1) (uintOfNat 0)
    (floorClaim 1) := ⟨.user "i", .user "j", rfl⟩
def zeroMember : PartialOrBlockAt roots (uintOfNat 0) (uintOfNat 0) (uintOfNat 0)
    (floorClaim 0) := ⟨.user "i", .user "j", rfl⟩
def badMember : PartialOrBlockAt roots (uintOfNat 0) (uintOfNat 1) (uintOfNat 1)
    floorBad := ⟨.user "i", .user "j", rfl⟩

theorem one_classified : (floorClaim 1).partialOrBlockAt roots
    (uintOfNat 0) (uintOfNat 1) (uintOfNat 0) = true := partialOrBlockAt_complete oneMember
theorem zero_classified : (floorClaim 0).partialOrBlockAt roots
    (uintOfNat 0) (uintOfNat 0) (uintOfNat 0) = true := partialOrBlockAt_complete zeroMember
theorem bad_classified : floorBad.partialOrBlockAt roots
    (uintOfNat 0) (uintOfNat 1) (uintOfNat 1) = true := partialOrBlockAt_complete badMember

theorem actual_roots : (leafOf? (floorClaim 1)).map
    (fun ψ => (apfRoots .uint ψ).2.names) = some ["balances"] := by decide +kernel

/-- Exact original guard, through source preparation and the actual parser. -/
theorem actual_guard_refused (Bs : List Parameter) :
    ((floorGuard.toL (((SymS.init (C := FloorProbe)).pushQ .uint).pushQ .uint)).map
      (fun t => t.elim.condSimp)).bind (fun t =>
        (ApfTm.ofTerm? roots.roots false t).map (fun h => h.guardB .uint [0, 1] Bs)) = some false :=
  roots.translated_guard_refused Bs

/-- Guard occurrence extracted from the actual complete prepared source leaf. -/
theorem actual_leaf_guard_refused : ((leafOf? (floorClaim 1)).bind fun ψ =>
    match ψ with
    | .imp (.all _ _ (.all _ _ (.imp (.eq a _) _))) _ =>
      (ApfTm.ofTerm? roots.roots false a).map (fun h => h.guardB .uint [0, 1] [])
    | _ => none) = some false := by decide +kernel

def totalGuard : Tm FloorProbe [.val .uint, .val .uint] (.val .bool) :=
  .app2 (.binop .or rfl)
    (.app2 (.binop .and rfl) orderGuard
      (.app2 (.binop .lt (p := .uint) rfl) keyI scalar))
    (.app2 (.binop .le (p := .uint) rfl) keyI keyI)
theorem total_guard_accepted :
    ((totalGuard.toL (((SymS.init (C := FloorProbe)).pushQ .uint).pushQ .uint)).map
      (fun t => t.elim.condSimp)).bind (fun t =>
        (ApfTm.ofTerm? roots.roots false t).map (fun h => h.guardB .uint [0, 1] [])) = some true := by
  decide +kernel

def claimWith (g : Tm FloorProbe [.val .uint, .val .uint] (.val .bool)) : Fml FloorProbe [] :=
  .imp (.all (.user "i") .uint (.all (.user "j") .uint
    (.imp (.eq g (.app0 (.lit true))) (.eq (atKey keyI) (natLit 0)))))
    (.eq (atKey (natLit 1)) (natLit 0))

theorem total_guard_outside : (claimWith totalGuard).partialOrBlockAt roots
    (uintOfNat 0) (uintOfNat 1) (uintOfNat 0) = false := by decide +kernel
theorem no_or_outside : (claimWith (.app2 (.binop .and rfl) orderGuard partialGuard)).partialOrBlockAt roots
    (uintOfNat 0) (uintOfNat 1) (uintOfNat 0) = false := by decide +kernel

def closedOr : Fml FloorProbe [] := .eq
  (.app2 (.binop .or (p := .bool) rfl) (.app0 (.lit true)) (.app0 (.lit false))) (.app0 (.lit true))

theorem closed_outside : closedOr.partialOrBlockAt roots
    (uintOfNat 0) (uintOfNat 1) (uintOfNat 0) = false := by rfl
theorem closed_covered : closedOr.Covered = true := by decide +kernel
private def provedCheck : LeafVerdict FloorProbe → Bool
  | .proved => true
  | _ => false

theorem closed_proved : decideGoal closedOr = .proved := by
  have h : provedCheck (decideGoal closedOr) = true := by decide +kernel
  cases hd : decideGoal closedOr with
  | proved => rfl
  | refuted σ => rw [hd] at h; cases h
  | unknown => rw [hd] at h; cases h

end Solidity.Examples.DecisionHaltingOrReason
