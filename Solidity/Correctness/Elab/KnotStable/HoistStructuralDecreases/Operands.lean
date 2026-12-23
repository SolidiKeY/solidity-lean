import Solidity.Correctness.Elab.KnotStable.HoistStructuralDecreases.Trace
import Solidity.Correctness.Elab.KnotStable.HoistStructuralDecreases.Bounds
import Solidity.Correctness.Elab.KnotStable.HoistStructuralDecreases.Captures

/-! Bounded traces of the operand helpers shared by the structural arms. -/
namespace Solidity.ElabAgree.HoistStructuralDecreases
open Semantics ElabControlProof ElabCallArgsGood
variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop} {k : DecodeKnot C} {sc : ElabScope}
  {Q : DecodeSite → Prop}

omit [FreshNames] in
theorem Hoisted.name (e : RawExpr) (x : String) : Hoisted C R e (.name x) :=
  .atom (Or.inr ⟨x, rfl⟩)

omit [FreshNames] in
/-- A capture of a hoisted value is a hoisted value. -/
theorem Hoisted.capture {e v : RawExpr} (h : Hoisted C R e v) {op : ElabM (SProg C × RawExpr)}
    (shape : Obs op (fun out => out.2 = v ∨ ∃ x, out.2 = .name x)) :
    Obs op (fun out => Hoisted C R e out.2) :=
  obs_mono shape fun _ => fun
    | .inl same => same ▸ h
    | .inr ⟨x, eq⟩ => eq ▸ .name e x

/-- Each prepared argument comes from some argument of the list. -/
theorem args_sat {H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr)} {args : List RawExpr}
    (child : ∀ a ∈ args, Sat k sc Q (fun K => H K a) (fun o => Hoisted C R a o.2)) :
    Sat k sc Q (fun K => hoistArgsWith C (H K) args)
      (fun o => ∀ v ∈ o.2, ∃ a ∈ args, Hoisted C R a v) := by
  induction args with
  | nil => exact .const (obs_pure (by simp))
  | cons a args ih =>
    refine .bind (child a List.mem_cons_self) ?_
    rintro ⟨P, v⟩ hv
    dsimp only at hv ⊢
    have tail := ih fun b hb => child b (List.mem_cons_of_mem _ hb)
    have last (Pc : SProg C) (w : RawExpr) (hw : Hoisted C R a w) :
        Sat k sc Q (fun K => do
          let (S, as) ← hoistArgsWith C (H K) args
          pure (P ++ Pc ++ S, w :: as)) (fun o => ∀ v ∈ o.2, ∃ a' ∈ a :: args, Hoisted C R a' v) := by
      refine .bind tail ?_
      rintro ⟨S, as⟩ has
      refine .const (obs_pure fun x hx => ?_)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨a, List.mem_cons_self, hw⟩
      · exact (has x hx).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
    refine .cond (fun _ => ?_) (fun _ => ?_)
    · exact .bind (.const (hv.capture (captureExpr_shape C v))) fun o ho => last o.1 o.2 ho
    · exact .bind (.const (hv.capture (captureBefore_shape C v args))) fun o ho => last o.1 o.2 ho

/-- Both binary schedules return the operator with its operands in place. -/
theorem binop_sat {H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr)} {op : BinOp}
    {a b : RawExpr} (child : ∀ x ∈ [a, b], Sat k sc Q (fun K => H K x) (fun o => Hoisted C R x o.2)) :
    Sat k sc Q (fun K => hoistBinopWith C (H K) op a b)
      (fun o => Hoisted C R (.binop op a b) o.2) := by
  have pair (x y) (hx : x ∈ [a, b]) (hy : y ∈ [a, b]) :
      Sat k sc Q (fun K => hoistPairWith C (H K) x y)
        (fun o => Hoisted C R x o.2.1 ∧ Hoisted C R y o.2.2) := by
    unfold hoistPairWith
    refine .bind (child x hx) ?_
    rintro ⟨P, v⟩ hv
    refine .skip fun _ => .skip fun _ => ?_
    dsimp only at hv ⊢
    split
    all_goals
      first
      | refine .bind (.const (hv.capture (captureExpr_shape C v))) ?_
      | refine .bind (.const (hv.capture (captureBefore_shape C v [y]))) ?_
      rintro ⟨Pc, w⟩ hw
      refine .skip fun _ => ?_
      split
      · exact .bind (child y hy) fun o ho => .const (obs_pure ⟨hw, ho⟩)
      · exact .const (obs_pure ⟨hw, .refl y⟩)
  unfold hoistBinopWith
  dsimp only
  split
  · exact .bind (pair a b (by simp) (by simp)) fun o ho => .const (obs_pure (.binop ho.1 ho.2))
  · exact .bind (pair b a (by simp) (by simp)) fun o ho => .const (obs_pure (.binop ho.2 ho.1))

end Solidity.ElabAgree.HoistStructuralDecreases
