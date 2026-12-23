import Solidity.Correctness.Elab.KnotStable.HoistStructuralDecreases.Arms

/-! The conditional arm: string branches, type probes and the selected blocks. -/
namespace Solidity.ElabAgree.HoistStructuralDecreases
open Semantics ElabControlProof ElabCaptureProof ElabCallArgsGood HoistBranchConditional
variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop} {k : DecodeKnot C}
  {sc : ElabScope} {Q : DecodeSite → Prop} {W : DecodeKnot C → ElabRec C}
  {H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr)}
  {S : DecodeKnot C → List RawStmt → ElabM (SProg C)}

/-- The effectful conditional, over the transparent copy of its production path. -/
theorem ternary_typed_sat {c c' a b : RawExpr} (P : SProg C) (hc : Hoisted C R c c')
    (child : ∀ x ∈ [a, b], Sat k sc Q (fun K => H K x) (fun o => Hoisted C R x o.2))
    (stmts : ∀ ss, (∀ s ∈ ss, Generated C R (.ternary c a b) s) →
      Sat k sc Q (fun K => S K ss) (fun _ => True)) :
    Sat k sc Q (fun K => decodeTernaryTyped C (H K) (S K) P c' a b)
      (fun o => Hoisted C R (.ternary c a b) o.2) := by
  have any {x} (hx : x ∈ [a, b]) := (child x hx).mono (fun _ h => h) (fun _ _ => trivial)
  unfold decodeTernaryTyped
  refine .skip fun _ => .skip fun _ => ?_
  refine .bind (P := fun _ => True) (by split <;> exact any (by simp)) ?_
  rintro ⟨_, typed⟩ -
  refine .skip fun ⟨_, t⟩ => .skip fun _ => .skip fun _ => .skip fun _ => ?_
  have probe (x : RawExpr) (hx : x ∈ [a, b]) : Sat k sc Q (fun K => do
      let saved ← get
      let memo ← getThe CallMemo
      let (_, e) ← H K x
      let ⟨_, t⟩ ← synthM C e
      let loc := match t with | .mpath .. => true | _ => false
      let ty := t.ty
      set saved
      modifyThe CallMemo fun _ => memo
      pure (ty, loc)) (fun _ => True) :=
    .skip fun _ => .skip fun _ => .bind (any hx) fun _ _ => .const fun _ _ _ _ _ _ _ => trivial
  dsimp only
  split
  · refine .bind (probe a (by simp)) fun _ _ => .bind (probe b (by simp)) fun _ _ => ?_
    dsimp only
    refine .cond (fun _ => ?_) (fun _ => .const obs_throw)
    refine .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => ?_
    refine .bind (stmts _ fun s hs => List.mem_singleton.mp hs ▸ .ternaryMemory ..) fun _ _ => ?_
    refine .skip fun _ => .bind (stmts _ fun s hs => List.mem_singleton.mp hs ▸ .ternaryIf hc) ?_
    exact fun _ _ => .const (obs_pure (.name _ _))
  · split
    · refine .skip fun _ => .skip fun _ => .bind (stmts _ fun s hs => ?_) fun _ _ =>
        .const (obs_pure (.name _ _))
      rcases List.mem_cons.mp hs with rfl | hs
      · exact .ternaryValue ..
      · exact List.mem_singleton.mp hs ▸ .ternaryIf hc
    · exact .const obs_throw

theorem ternary_sat {e c a b : RawExpr} (fold : e.foldConst = .ok (.ternary c a b))
    (child : ∀ x ∈ [c, a, b], Sat k sc Q (fun K => H K x) (fun o => Hoisted C R x o.2))
    (stmts : ∀ ss, (∀ s ∈ ss, Generated C R (.ternary c a b) s) →
      Sat k sc Q (fun K => S K ss) (fun _ => True)) :
    Sat k sc Q (fun K => hoistWith C (armRec W H S K) e)
      (fun o => Hoisted C R (.ternary c a b) o.2) := by
  open_arm fold
  refine .bind (child c (by simp)) ?_
  rintro ⟨P, c'⟩ hc
  dsimp only at hc ⊢
  refine .cond (fun _ => ?_) (fun _ => ?_)
  · refine .skip fun x => .bind (stmts _ fun s hs => ?_) fun _ _ => .const (obs_pure (.name _ _))
    rcases List.mem_cons.mp hs with rfl | hs
    · exact .ternaryMemory ..
    · exact List.mem_singleton.mp hs ▸ .ternaryIf hc
  · refine .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => ?_
    refine .cond (fun _ => ?_) (fun _ => .const ?_)
    · exact ternary_typed_sat P hc (fun x hx => child x (List.mem_cons_of_mem _ hx)) stmts
    · repeat first
        | ((with_reducible apply obs_pure); first | exact .name _ _ | exact .ternary hc)
        | (with_reducible exact obs_throw)
        | ((with_reducible apply obs_any); intro x)
        | split

end Solidity.ElabAgree.HoistStructuralDecreases
