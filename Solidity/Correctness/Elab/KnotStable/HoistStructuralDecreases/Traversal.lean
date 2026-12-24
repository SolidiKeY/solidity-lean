import Solidity.Correctness.Elab.KnotStable.HoistStructuralDecreases.Binary
import Solidity.Correctness.Elab.KnotStable.HoistStructuralDecreases.Ternary

/-! The whole structural traversal: every site is below the traversed expression,
and every result is `Hoisted`, for calls that return what `R` allows. -/
namespace Solidity.ElabAgree.HoistStructuralDecreases
open Semantics ElabControlProof ElabCaptureProof
open HoistCallTailDecreases (operands)
variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop} {k : DecodeKnot C}
  {sc : ElabScope}

/-- An invocation at the reader `sc`, of the hoist or statement entry, whose
potential is below `m`. The callRet entry never occurs in the traversal. -/
def BelowAt (p : ElabV2.Call → ElabScope → Nat) (sc : ElabScope) (m : Nat)
    (site : DecodeSite) : Prop :=
  site.scope = sc ∧ (match site.entry with | .callRet .. => False | _ => True) ∧
    p site.entry sc < m

/-- An ordinary call is its own site; every other expression bounds its sites strictly. -/
def bound (p : ElabV2.Call → ElabScope → Nat) (sc : ElabScope) (e : RawExpr) : Nat :=
  match e with
  | .call .. => p (.hoist e) sc + 1
  | _ => p (.hoist e) sc

/-- What the knot returns for ordinary calls at `sc` lies in `R`. For the total
relation this holds of every knot. -/
def CallOutputs (R : RawExpr → RawExpr → Prop) (k : DecodeKnot C) (sc : ElabScope) : Prop :=
  ∀ f args st memo out st' memo', k (.hoist (.call f args)) sc st memo = .ok ((out, st'), memo') →
    R (.call f args) out.2

omit [FreshNames] in
theorem num_fold (n : Nat) : (RawExpr.num n).foldConst = .ok (.num n) := by
  simp [RawExpr.foldConst, RawExpr.constRat?, pure, Except.pure]

/-- One structural step, from bounded traces of the operands and statements. -/
theorem step_sat {Q : DecodeSite → Prop} {W : DecodeKnot C → ElabRec C}
    {H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr)}
    {S : DecodeKnot C → List RawStmt → ElabM (SProg C)} (e : RawExpr)
    (structural : ElabHoist.structural e = true)
    (child : ∀ a ∈ operands e, Sat k sc Q (fun K => H K a) (fun o => Hoisted C R a o.2))
    (literal : ∀ n, 1 < e.nodes → Sat k sc Q (fun K => H K (.num n)) (fun o => o.2 = .num n))
    (stmts : ∀ ss, (∀ s ∈ ss, Generated C R e s) → Sat k sc Q (fun K => S K ss) (fun _ => True)) :
    Sat k sc Q (fun K => hoistWith C (armRec W H S K) e) (fun o => Hoisted C R e o.2) := by
  cases fold : e.foldConst with
  | error err =>
    intro st memo
    have failed : hoistWith C (armRec W H S k) e sc st memo = .error err := by
      unfold hoistWith
      rw [fold]
      rfl
    exact ⟨[], decodeHoistFoldError_trace C k (armRec W H S) e err fold sc st memo, by simp,
      fun out st' memo' run => by cases failed.symm.trans run⟩
  | ok f =>
    rcases ElabHoist.foldConst_same_or_lit e f fold with rfl | lit
    · cases f <;> simp only [ElabHoist.structural, Bool.false_eq_true] at structural
      all_goals first
        | exact (terminal_sat fold trivial).mono (fun _ h => h) (fun _ h => h ▸ .refl _)
        | exact field_sat fold (child _ (by simp [operands]))
        | exact unop_sat fold (.name _) ((child _ (by simp [operands])).mono (fun _ h => h)
            fun _ h => .unop h)
        | exact named_result_sat fold (.inl ⟨_, rfl⟩) (child _ (by simp [operands]))
        | exact named_result_sat fold (.inr ⟨_, rfl⟩) (child _ (by simp [operands]))
        | exact index_sat fold child
        | exact binop_arm_sat fold child stmts
        | exact ternary_sat fold child stmts
        | exact modular_sat fold child
        | exact assign_sat fold (child _ (by simp [operands])) stmts
        | exact opAssign_sat fold stmts
    · unfold RawExpr.isLit at lit
      split at lit
      · exact (terminal_sat fold trivial).mono (fun _ h => h)
          (fun _ h => h ▸ .atom (.inl rfl))
      · rename_i n
        have large : 1 < e.nodes := by
          cases e <;> simp only [RawExpr.nodes]
          case num m => rw [num_fold] at fold; cases fold
          case name | bool | env => cases fold
          case tuple => cases fold
          case call | named => cases structural
          all_goals first
            | (rename_i a _; have := RawExpr.nodes_pos a; omega)
            | (rename_i a; have := RawExpr.nodes_pos a; omega)
        exact unop_sat fold (.name e) ((literal n large).mono (fun _ h => h)
          fun o h => by rw [h]; exact .atom (.inl rfl))
      · contradiction

variable {p : ElabV2.Call → ElabScope → Nat}

/-- Named arguments reach their one ordinary call, every other fallback its own entry. -/
theorem fallback_sat (B : StructuralBounds C R p sc) (outputs : CallOutputs R k sc)
    {W : DecodeKnot C → ElabRec C} (e : RawExpr) (unstructured : ElabHoist.structural e = false) :
    Sat k sc (BelowAt p sc (bound p sc e))
      (fun K => ElabHoist.namedClosure C (W K) (fun a => K (.hoist a)) e)
      (fun o => Hoisted C R e o.2) := by
  cases e <;> simp only [ElabHoist.structural, Bool.true_eq_false] at unstructured
  case call f args =>
    exact .call (fun _ _ => ⟨rfl, trivial, Nat.lt_succ_self _⟩)
      fun st memo out st' memo' run => .call (outputs f args st memo out st' memo' run)
  case named f ns args =>
    have fold : (RawExpr.named f ns args).foldConst = .ok (.named f ns args) := rfl
    change Sat k sc _ (fun K => hoistWith C {W K with hoist := fun a => K (.hoist a)}
      (.named f ns args)) _
    open_arm fold
    dsimp only
    split
    · exact .const obs_throw
    · split
      · rename_i matched
        simp only [Bool.and_eq_true, beq_iff_eq] at matched
        have call : NamedCall C (.named f ns args) _ := .intro matched.1 matched.2
        split
        · exact .const obs_throw
        · exact .call (fun _ _ => ⟨rfl, trivial, B.named _ _ call⟩)
            fun st memo out st' memo' run => .named call (outputs f _ st memo out st' memo' run)
      · exact .const obs_throw

omit [FreshNames] in
theorem operand_nodes {e a : RawExpr} (h : a ∈ operands e) : a.nodes < e.nodes := by
  cases e <;> simp only [operands, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals
    simp only [RawExpr.nodes]
    rcases h with rfl | rfl | rfl <;> omega

/-- Enough fuel for the nodes gives every site below the expression. -/
theorem fuel_sat (B : StructuralBounds C R p sc) (outputs : CallOutputs R k sc)
    (W : DecodeKnot C → (RawExpr → ElabM (SProg C × RawExpr)) → ElabRec C)
    (W' : DecodeKnot C → ElabRec C) (fuel : Nat) (e : RawExpr) (enough : e.nodes ≤ fuel) :
    Sat k sc (BelowAt p sc (bound p sc e))
      (fun K => ElabHoist.hoistFuel C (W K) (elabStmtsPWith C fun s => K (.stmt s))
        (ElabHoist.namedClosure C (W' K) fun a => K (.hoist a)) fuel e)
      (fun o => Hoisted C R e o.2) := by
  induction fuel generalizing e with
  | zero => have := RawExpr.nodes_pos e; omega
  | succ n ih =>
    cases structural : ElabHoist.structural e with
    | false =>
      simp only [ElabHoist.hoistFuel, structural, Bool.false_eq_true, if_false]
      exact fallback_sat B outputs e structural
    | true =>
      simp only [ElabHoist.hoistFuel, structural, if_true]
      have own : bound p sc e = p (.hoist e) sc := by
        cases e <;> first | rfl | cases structural
      refine step_sat e structural (fun a ha => ?_) (fun m large => ?_) (fun ss hs => ?_)
      · have less := operand_nodes ha
        refine (ih a (by omega)).mono (fun site h => ⟨h.1, h.2.1, ?_⟩) (fun _ h => h)
        have below := B.operand e a ha
        have := h.2.2
        rw [own]
        unfold bound at this
        split at this <;> omega
      · cases n with
        | zero => omega
        | succ n =>
          simp only [ElabHoist.hoistFuel, ElabHoist.structural, if_true]
          exact terminal_sat (num_fold m) trivial
      · exact .stmts fun s mem _ _ => ⟨rfl, trivial, own ▸ B.generated e s (hs s mem)⟩

/-- The production traversal, bounded as a whole. -/
theorem hoist_sat (B : StructuralBounds C R p sc) (outputs : CallOutputs R k sc) (e : RawExpr) :
    Sat k sc (BelowAt p sc (bound p sc e)) (fun K => (callBodyRec C K).hoist e)
      (fun o => Hoisted C R e o.2) :=
  fuel_sat B outputs _ _ e.nodes e (Nat.le_refl _)

end Solidity.ElabAgree.HoistStructuralDecreases
