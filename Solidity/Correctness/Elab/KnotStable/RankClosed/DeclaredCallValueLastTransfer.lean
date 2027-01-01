import Solidity.Correctness.Elab.KnotStable.RankClosed.CallValueGeneratedValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLevelHoist

/-!
# Last-component transfer for declared call-value requests

`levels` compares the seven `CallValueClauses` sites with the original
`#callValue` reader. The generated member statement counts its receiver and
operands at this level. The memory chain counts its tag and candidate calls
and retains either original failure leaf. Each site stays at or below the
parent level, so `transfer` leaves no last-component inequality at a tie.
`declaredCallValue` combines this transfer with the landed generated-value
site bounds once the earlier schemes pay and the extra payment agrees.
-/

namespace Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueLastTransfer
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional CallArm
open CallTrailing (Follows count count_le count_self last params tallies tally top)
open EntryLevelHoist (chain_le stmt_le)
open NestedCallLift (CallValueClauses callValueBounds_iff_clauses)
open CallValueGeneratedValue (PaymentTransfer PushPowerOnly statementValue)
open DispatchReserve (Pays Scheme)

variable {C : Contract} {sc : ElabScope} {h : RawExpr} {rest : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {rn sf : Bool}

local notation "parent" => (Call.callRet callValueName (h :: rest) res w false false rn sf)
local notation "lev" => CallTrailing.level C (params sc)
local notation "tal" => tally C (params sc)
local notation "argsTally" => tallies C (params sc)

private theorem parent_level :
    lev parent = 2 * (rest.length + 2 + argsTally (h :: rest)) := by
  simp only [CallTrailing.level, tally, count_self, List.length_cons]

private theorem operand_tally {e : RawExpr} (he : Operand (h :: rest) e) :
    tal e ≤ argsTally (h :: rest) := by
  rcases he with he | ⟨_, rfl⟩
  · generalize h :: rest = args at he ⊢
    induction args with
    | nil => cases he
    | cons a args ih =>
      rcases List.mem_cons.mp he with rfl | he
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih he) (Nat.le_max_right _ _)
  · exact Nat.zero_le _

private theorem leaf_level {s : RawStmt} {n : Nat} (leaf : s.blocks = [])
    (bound : top C (params sc) s ≤ n) : lev (.stmt s) ≤ n :=
  stmt_le.mpr ⟨bound, fun _ mem => by
    rw [leaf] at mem
    cases mem⟩

private theorem failure_level {fail : RawStmt} (shape : fail = .revert ∨ fail = panicRevert) :
    lev (.stmt fail) ≤ 0 := by
  rcases shape with rfl | rfl
  · exact leaf_level (s := .revert) rfl (Nat.le_refl _)
  have bytes (bs : List Nat) : argsTally (bs.map RawExpr.num) = 0 := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp only [List.map_cons, tallies, tally, ih, Nat.max_self]
  have literal (bs : List Nat) : tal (.bytesLit bs) = 0 := by
    have free : count bytesLitName (bs.map RawExpr.num).length = 0 :=
      if_pos (TryPushCodings.Written.fixed (by decide : bytesLitName ∈ TryPushCodings.fixedNames))
    simp only [RawExpr.bytesLit, tally, free, bytes, Nat.add_zero]
  apply leaf_level (s := panicRevert) rfl
  simp only [panicRevert, top, RawStmt.exprs, tallies, literal, Nat.max_self, Nat.mul_zero, Nat.le_refl]

private theorem member_level {r r' : RawExpr} {g : String} {s : RawStmt}
    (shape : h = .field r g) (receiver : r' = r ∨ r' = .env .selfAddress)
    (generated : GeneratedExtCall r' g rest s) :
    lev (.stmt s) ≤ lev parent := by
  have own : 2 * argsTally (r' :: rest) ≤ lev parent := by
    rw [parent_level, shape]
    rcases receiver with rfl | rfl <;> simp only [tallies, tally, Nat.zero_max] <;> omega
  have stop : lev (.stmt .revert) ≤ lev parent :=
    Nat.le_trans (failure_level (fail := .revert) (.inl rfl)) (Nat.zero_le _)
  cases generated with
  | plain rets =>
    apply stmt_le.mpr
    refine ⟨own, ?_⟩
    simp only [RawStmt.blocks, List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl | rfl) u hu
    · cases hu
    all_goals rw [List.mem_singleton.mp hu]; exact stop
  | result rets x v =>
    have copy : lev (.stmt (.assign (.name x) (.name v))) ≤ lev parent :=
      leaf_level rfl (Nat.zero_le _)
    apply stmt_le.mpr
    refine ⟨own, ?_⟩
    simp only [RawStmt.blocks, List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl | rfl) u hu
    · rw [List.mem_singleton.mp hu]; exact copy
    all_goals rw [List.mem_singleton.mp hu]; exact stop

/-- All seven sites have level at most the declared call-value reader's level. -/
theorem levels [FreshNames] :
    CallValueClauses C sc h rest res w rn fun i => lev i ≤ lev parent := by
  constructor
  case named =>
    intro g _
    have paid := count_le g rest.length
    rw [parent_level]
    simp only [CallTrailing.level, tally, tallies]
    omega
  case callee =>
    intro ty y
    apply leaf_level rfl
    have low := operand_tally (C := C) (sc := sc) (h := h) (rest := rest) (.inl (.head _))
    rw [parent_level]
    simp only [top, RawStmt.exprs, Option.toList, tallies, Nat.max_zero] at *
    omega
  case captured =>
    intro k
    exact CallTrailing.candidate_level (seName k) h rest rest (Nat.le_refl _) (Nat.le_refl _)
      res res w false false rn sf
  case member => exact fun _ _ _ _ => member_level
  case capture =>
    rintro _ s ⟨e, T, y, he, rfl | rfl | rfl⟩ <;> apply leaf_level rfl <;>
      have low := operand_tally (C := C) (sc := sc) he <;>
      rw [parent_level] <;>
      simp only [top, RawStmt.exprs, Option.toList, tallies, Nat.max_zero] at * <;> omega
  case destination =>
    exact fun _ _ _ => leaf_level rfl (Nat.zero_le _)
  case memoryChain =>
    intro _ tag dst as cands fail ht names arity _ _ failure
    apply chain_le
    · have low := operand_tally (C := C) (sc := sc) ht
      rw [parent_level]
      omega
    · exact Nat.le_trans (failure_level failure) (Nat.zero_le _)
    · intro c _
      have paid := count_le c.1 as.length
      have zero : argsTally as = 0 := by
        clear arity paid
        induction as with
        | nil => rfl
        | cons a as ih =>
          obtain ⟨x, rfl⟩ := names a (.head _)
          have tail := ih (fun b hb => names b (.tail _ hb))
          simp only [tallies, tally, tail, Nat.max_self]
      rw [parent_level, zero]
      omega

/-- The reached-site transfer behind any preceding rank, at every declared reader. -/
theorem transfer [FreshNames] {α : Type} (p : Call → ElabScope → α)
    {t : Call → ElabScope → Nat} (base : Follows C t) :
    EntryDeclaredCallValue.Transfer C p (last C t) := by
  intro h rest res w rn sf sc _
  exact (levels (sf := sf)).mono fun i low _ drop =>
    CallTrailing.transfer base (base _ _ _ _ drop) (Nat.le_of_lt drop) low

/-- At the original declared reader the last component itself drops at every clause. -/
theorem last_drops [FreshNames] {t : Call → ElabScope → Nat} (base : Follows C t)
    (declared : sc.funs.all (·.1 != callValueName) = false) :
    CallValueClauses C sc h rest res w rn fun i => last C t i sc < last C t parent sc := by
  have drops := callValueBounds_iff_clauses.mp
    (RaisedDeclaredCallValue.refined_bounds (C := C) declared h rest res w rn sf)
  exact (transfer (fun _ _ => ()) base h rest res w rn sf sc declared).map₂
    (fun _ transferSite drop => transferSite rfl drop) drops

/-- Assemble the declared comparison when the earlier generated-value schemes pay at their reader. -/
theorem declaredCallValue [FreshNames] {A B : ElabScope → Scheme} {V t : Call → ElabScope → Nat}
    (base : Follows C t)
    (leading : ∀ sc, sc.funs.all (·.1 != callValueName) = false → Pays (A sc) sc callValueName)
    (payment : ∀ sc, sc.funs.all (·.1 != callValueName) = false → Pays (B sc) sc callValueName)
    (power : ElabScope → RawStmt → List RawExpr)
    (silent : ∀ sc, sc.funs.all (·.1 != callValueName) = false → PushPowerOnly (power sc))
    (agrees : ∀ sc, sc.funs.all (·.1 != callValueName) = false → PaymentTransfer B V sc (power sc)) :
    RankCompose.DeclaredCallValue C (EntryDeclaredCallValue.rank (statementValue A) V (last C t)) :=
  EntryDeclaredCallValue.declaredCallValue leading payment
    (fun _ _ _ _ declared => CallValueGeneratedValue.statement_sites declared)
    (fun sc _ _ _ declared =>
      CallValueGeneratedValue.payment_sites declared (silent sc declared) (agrees sc declared))
    (transfer _ base)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueLastTransfer.levels' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms levels
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueLastTransfer.transfer' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueLastTransfer.last_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms last_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueLastTransfer.declaredCallValue' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declaredCallValue

end Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueLastTransfer
