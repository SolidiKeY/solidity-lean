import Solidity.Correctness.Elab.KnotStable.DeclaredCallValue
import Solidity.Syntax.Elab.MeasureV3.StatementChildren

/-!
# `CallValueBounds` does not repeat the known conflict

`bounds_conflict` (in the examples of `ElabTotal`) excludes a potential that meets
`CallBounds` at `g()` and decreases from the statement `g();` to that call. The
inequalities at `#callValue(h, rest…)` leave room for that decrease: `callPot` meets
them at every parent and decreases from `#callValue(args…);`, `x = #callValue(args…);`
and `T y = #callValue(args…);` to the call, and from a statement to the children of
its blocks, so also through a generated chain to a call `dst = g(…);` in it
(`callPot_edges`, for every `g` but the marker of a byte literal).

`callPot` is a witness for this one arm, no candidate for the potential of the goal: it
charges nothing for a call below an operator other than a member read. Nothing here
proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.CallArm.DeclaredCallValue
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional

mutual
  /-- One for a call and one for each argument, nested calls included. A byte
  literal counts as an atom, although it is spelled as a call; a member read counts
  as its receiver, which an external call takes over. -/
  def charge : RawExpr → Nat
    | .field e _ => charge e
    | .call f args => if f = bytesLitName then 0 else charges args + 1
    | _ => 0
  /-- One for each argument, and its charge. -/
  def charges : List RawExpr → Nat
    | [] => 0
    | e :: es => charge e + 1 + charges es
end

/-- The charges of a statement's own expressions; a call statement counts as its call. -/
def ownCharges : RawStmt → List Nat
  | .call _ args => [charges args + 1]
  | s => s.exprs.map charge

/-- The largest charge in a statement, its blocks included. -/
def stmtCharge (s : RawStmt) : Nat := (s.flatMapDeep ownCharges).foldr max 0

/-- The witness: the charge, scaled to dominate a chain with one test per function of `C`. -/
def callPot (C : Contract) : Call → ElabScope → Nat
  | .hoist e, _ => (2 * C.funs.length + 6) * charge e
  | .stmt s, _ => (2 * C.funs.length + 6) * stmtCharge s + CalleeKernel.stmtWeight s
  | .callRet _ args _ _ _ _ _ _, _ => (2 * C.funs.length + 6) * (charges args + 1)

private theorem max_le {xs : List Nat} {b : Nat} (h : ∀ x ∈ xs, x ≤ b) : xs.foldr max 0 ≤ b := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih => exact Nat.max_le.mpr ⟨h x (by simp), ih fun y hy => h y (by simp [hy])⟩

private theorem le_max {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs <;> grind

/-- A member's charge lies strictly below that of its list. -/
theorem charge_lt {e : RawExpr} {es : List RawExpr} (h : e ∈ es) : charge e < charges es := by
  induction es <;> grind [charges, List.not_mem_nil]

private theorem names_charges {as : List RawExpr} (h : DispatchNames as) :
    charges as = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨x, rfl⟩ := h a (by simp)
    simp [charges, charge, ih fun b hb => h b (by simp [hb])]; omega

private theorem length_le (es : List RawExpr) : es.length ≤ charges es := by
  induction es <;> grind [charges]

private theorem call_charge_le (f : String) (args : List RawExpr) :
    charge (.call f args) ≤ charges args + 1 := by
  rw [charge]; split <;> omega

variable (C : Contract)

/-- `callPot` decreases from a statement to each child of its blocks. -/
theorem callPot_child {s child : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks)
    (hc : child ∈ b) (sc : ElabScope) :
    callPot C (.stmt child) sc < callPot C (.stmt s) sc := by
  have h₁ : stmtCharge child ≤ stmtCharge s := max_le fun x hx => le_max <| by
    rw [RawStmt.flatMapDeep_eq]
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨b, hb, List.mem_flatMap.mpr ⟨child, hc, hx⟩⟩))
  have h₁ := Nat.mul_le_mul_left (2 * C.funs.length + 6) h₁
  have h₂ := (ElabV2.mem_le hc).2.2
  have h₃ := (ElabV2.block_le hb).2.2
  simp only [callPot]
  omega

/-- A statement whose charge is at most that of the parent's arguments, and whose
weight is that of a chain, lies below the parent. -/
private theorem below {s : RawStmt} {args : List RawExpr} (charge : stmtCharge s ≤ charges args)
    (weight : CalleeKernel.stmtWeight s ≤ 2 * C.funs.length + 5) {sc : ElabScope}
    {f : String} {res : Option (Var × PrimTy)} {w : Nat} {t c rn sf : Bool} :
    callPot C (.stmt s) sc < callPot C (.callRet f args res w t c rn sf) sc := by
  have := Nat.mul_le_mul_left (2 * C.funs.length + 6) charge
  simp only [callPot, Nat.mul_add, Nat.mul_one] at *
  omega

private theorem memoryChain_le {as : List RawExpr} (tag : RawExpr) (dst : String)
    {fail : RawStmt} (cands : List (String × Nat)) (hf : fail = .revert ∨ fail = panicRevert) :
    stmtCharge (memoryChain tag dst as fail cands) ≤ charges as + 1 ∧
      CalleeKernel.stmtWeight (memoryChain tag dst as fail cands) ≤ 2 * cands.length + 1 := by
  induction cands with
  | nil =>
    rcases hf with rfl | rfl <;>
      simp [memoryChain, panicRevert, RawExpr.bytesLit, stmtCharge, ownCharges, charge,
        RawStmt.flatMapDeep, RawStmt.exprs, CalleeKernel.stmtWeight]
  | cons c cands ih =>
    have := call_charge_le c.1 as
    change stmtCharge (.ite (.binop .eqB tag (.num c.2)) [.assign (.name dst) (.call c.1 as)]
        [memoryChain tag dst as fail cands]) ≤ _ ∧
      CalleeKernel.stmtWeight (.ite (.binop .eqB tag (.num c.2))
        [.assign (.name dst) (.call c.1 as)] [memoryChain tag dst as fail cands]) ≤ _
    refine ⟨max_le fun x hx => ?_, ?_⟩
    · simp [RawStmt.flatMapDeep, ownCharges, RawStmt.exprs, charge.eq_3] at hx
      rcases hx with rfl | rfl | hx
      · exact Nat.zero_le _
      · exact this
      · exact Nat.le_trans (le_max hx) ih.1
    · simp only [CalleeKernel.stmtWeight, CalleeKernel.listWeight, List.length_cons]; omega

/-- **`callPot` meets `CallValueBounds`** at every parent `#callValue(h, rest…)`,
so `DeclaredCallValue` holds there (`declaredCallValue_of_bounds`). -/
theorem callPot_bounds [FreshNames] (h : RawExpr) (rest : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (t rn sf : Bool) (sc : ElabScope) :
    CallValueBounds C (callPot C) sc h rest res w rn
      (callPot C (.callRet callValueName (h :: rest) res w t false rn sf) sc) := by
  have head : charges rest < charges (h :: rest) := by rw [charges]; omega
  have operand {e : RawExpr} (he : Operand (h :: rest) e) : charge e ≤ charges (h :: rest) := by
    rcases he with he | ⟨z, rfl⟩ <;> first | exact Nat.le_of_lt (charge_lt he) | exact Nat.zero_le _
  have capture : ∀ s, Capture (Operand (h :: rest)) s → callPot C (.stmt s) sc <
      callPot C (.callRet callValueName (h :: rest) res w t false rn sf) sc := by
    rintro s ⟨e, T, y, he, rfl | rfl | rfl⟩ <;>
      refine below C ?_ (by simp [CalleeKernel.stmtWeight]) <;>
      simpa [stmtCharge, ownCharges, RawStmt.flatMapDeep, RawStmt.exprs] using operand he
  constructor
  case named => exact fun g _ =>
    Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ head) (by omega)
  case callee => exact fun ty y => capture _ ⟨h, _, y, .inl (by simp), .inl rfl⟩
  case capture => exact fun _ => capture
  case destination =>
    exact fun _ T y => below C (by simp [stmtCharge, ownCharges, RawStmt.flatMapDeep,
      RawStmt.exprs]) (by simp [CalleeKernel.stmtWeight])
  case captured =>
    intro k
    have := call_charge_le (seName k) rest
    refine below C ?_ ?_ <;> cases res <;>
      simp [candidateCall, stmtCharge, ownCharges, RawStmt.flatMapDeep, RawStmt.exprs,
        charge.eq_3, CalleeKernel.stmtWeight] <;> omega
  case member =>
    rintro r r' g s rfl hr hs
    refine below C (max_le fun x hx => ?_) ?_
    · have recv : charge r' ≤ charges (RawExpr.field r g :: rest) := by
        rcases hr with rfl | rfl
        · have := charge_lt (List.mem_cons_self (a := RawExpr.field r' g) (l := rest))
          rw [charge] at this; omega
        · exact Nat.zero_le _
      have arg (a) (ha : a ∈ rest) := operand (.inl (List.mem_cons_of_mem _ ha))
      cases hs <;> simp [ownCharges, RawStmt.flatMapDeep, RawStmt.exprs, charge.eq_3] at hx <;>
        grind [charge]
    · cases hs <;> simp only [CalleeKernel.stmtWeight, CalleeKernel.listWeight] <;> omega
  case memoryChain =>
    intro _ tag dst as cands fail _ hn hl hc _ hf
    have chain := memoryChain_le (as := as) tag dst cands hf
    refine below C ?_ (by omega)
    have := names_charges hn
    have := length_le rest
    omega

/-- `callPot` decreases from `f(args…);`, `x = f(args…);` and `T y = f(args…);` to the
call, for every `f` but the marker of a byte literal. -/
theorem callPot_edges {f : String} (hf : f ≠ bytesLitName) (sc : ElabScope) (s : RawStmt)
    (args : List RawExpr) (hs : s = .call (.name f) args ∨ (∃ l, s = .assign l (.call f args)) ∨
      ∃ T y, s = .decl T y (some (.call f args)))
    (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) :
    callPot C (.callRet f args res w t c rn sf) sc < callPot C (.stmt s) sc := by
  have : charges args + 1 ≤ stmtCharge s := by
    rcases hs with rfl | ⟨l, rfl⟩ | ⟨T, y, rfl⟩ <;>
      simp [stmtCharge, ownCharges, RawStmt.flatMapDeep, RawStmt.exprs, charge, hf] <;> omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ this)
    (Nat.lt_add_of_pos_right (CalleeKernel.stmtWeight_pos s))

/-- **No conflict at `#callValue`**: one potential meets the inequalities at every parent
that declares the name, decreases from the statement `#callValue(h);` to its call at the same `h`, and
from a statement to the children of its blocks. -/
theorem no_conflict [FreshNames] : ∃ p : Call → ElabScope → Nat,
    (∀ h rest res w rn sf sc, sc.funs.all (·.1 != callValueName) = false →
      CallValueBounds C p sc h rest res w rn
        (p (.callRet callValueName (h :: rest) res w false false rn sf) sc)) ∧
    (∀ h w t c rn sf sc, p (.callRet callValueName [h] none w t c rn sf) sc <
      p (.stmt (.call (.name callValueName) [h])) sc) ∧
    ∀ (s child : RawStmt) (b : List RawStmt), b ∈ s.blocks → child ∈ b → ∀ sc,
      p (.stmt child) sc < p (.stmt s) sc :=
  ⟨callPot C, fun h rest res w rn sf sc _ => callPot_bounds C h rest res w false rn sf sc,
    fun h w t c rn sf sc => callPot_edges C (by decide) sc _ [h] (.inl rfl) none w t c rn sf,
    fun _ _ _ => callPot_child C⟩

end Solidity.ElabKnotLaws.CallArm.DeclaredCallValue
