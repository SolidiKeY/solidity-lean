import Solidity.Correctness.Elab.KnotStable.HoistStructuralDecreases.Operands

/-! Bounded traces of the structural arms without a condition: each site belongs
to a hoisted operand or to a `Generated` statement, and each result is `Hoisted`. -/
namespace Solidity.ElabAgree.HoistStructuralDecreases
open Semantics ElabControlProof ElabCaptureProof ElabCallArgsGood

/-- The record a structural arm runs with: its operands through `H`, its
generated statements through `S`, every other field from `W`. -/
abbrev armRec {C : Contract} [FreshNames] (W : DecodeKnot C → ElabRec C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C)) (K : DecodeKnot C) : ElabRec C :=
  {W K with hoist := H K, elabStmtsP := S K,
            hoistArgs := hoistArgsWith C (H K), hoistBinop := hoistBinopWith C (H K)}

variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop} {k : DecodeKnot C}
  {sc : ElabScope} {Q : DecodeSite → Prop} {W : DecodeKnot C → ElabRec C}
  {H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr)}
  {S : DecodeKnot C → List RawStmt → ElabM (SProg C)}

/-- Open a structural arm at its folded constructor. -/
scoped macro "open_arm " fold:ident : tactic => `(tactic| (
  try unfold armRec
  unfold hoistWith
  rw [show (liftM (RawExpr.foldConst _) : ElabM RawExpr) = _ from
    congrArg (fun x : Except String RawExpr => (liftM x : ElabM RawExpr)) $fold]
  simp -zeta only [show ∀ e : RawExpr, (liftM (Except.ok e : Except String RawExpr) : ElabM RawExpr) =
    pure e from fun _ => rfl, pure_bind]))

/-- Atoms and tuples reach no callback; atoms are returned as folded. -/
theorem terminal_sat {e f : RawExpr} (fold : e.foldConst = .ok f)
    (terminal : match f with
      | .num _ | .name _ | .bool _ | .env _ | .tuple _ => True
      | _ => False) :
    Sat k sc Q (fun K => hoistWith C (armRec W H S K) e) (fun o => o.2 = f) := by
  open_arm fold
  cases f <;> try contradiction
  all_goals first
    | exact .const (obs_pure rfl)
    | exact .const obs_throw

theorem field_sat {e a : RawExpr} {f : String} (fold : e.foldConst = .ok (.field a f))
    (child : Sat k sc Q (fun K => H K a) (fun o => Hoisted C R a o.2)) :
    Sat k sc Q (fun K => hoistWith C (armRec W H S K) e) (fun o => Hoisted C R (.field a f) o.2) := by
  open_arm fold
  refine .bind child ?_
  rintro ⟨P, v⟩ hv
  dsimp only at hv ⊢
  have plain : Sat k sc Q (fun _ => (pure (P, .field v f) : ElabM (SProg C × RawExpr)))
      (fun o => Hoisted C R (.field a f) o.2) := .const (obs_pure (.field hv))
  split
  · refine .skip fun Γ => ?_
    split
    · exact .bind (.const (hv.capture (captureExpr_shape C v))) fun o ho =>
        .const (obs_pure (.field ho))
    · exact .bind (.const (hv.capture (captureExpr_shape C v))) fun o ho =>
        .const (obs_pure (.field ho))
    · exact plain
  · exact plain

/-- `P` is any property of the rebuilt operation that every captured name has. -/
theorem unop_sat {e a : RawExpr} {op : UnOp} {P : RawExpr → Prop}
    (fold : e.foldConst = .ok (.unop op a)) (name : ∀ x, P (.name x))
    (child : Sat k sc Q (fun K => H K a) (fun o => P (.unop op o.2))) :
    Sat k sc Q (fun K => hoistWith C (armRec W H S K) e) (fun o => P o.2) := by
  open_arm fold
  refine .bind child ?_
  rintro ⟨Pa, v⟩ hv
  refine .bind (.const (narrowCapture_shape C (.unop op v))) fun o ho => .const (obs_pure ?_)
  rcases ho with eq | ⟨x, eq⟩
  · exact eq ▸ hv
  · exact eq ▸ name x

/-- An increment and a new array return the name of their capture. -/
theorem named_result_sat {e f a : RawExpr} (fold : e.foldConst = .ok f)
    (shape : (∃ op, f = .incDec op a) ∨ ∃ T, f = .newArr T a)
    (child : Sat k sc Q (fun K => H K a) (fun o => Hoisted C R a o.2)) :
    Sat k sc Q (fun K => hoistWith C (armRec W H S K) e) (fun o => Hoisted C R f o.2) := by
  open_arm fold
  rcases shape with ⟨op, rfl⟩ | ⟨T, rfl⟩
  all_goals
    refine .bind child ?_
    rintro ⟨P, v⟩ hv
    refine .const ?_
    dsimp only
    repeat first
      | exact obs_throw
      | ((with_reducible apply obs_pure); exact .name _ _)
      | ((with_reducible apply obs_any); intro x)
      | split

theorem index_sat {e a b : RawExpr} (fold : e.foldConst = .ok (.index a b))
    (child : ∀ x ∈ [a, b], Sat k sc Q (fun K => H K x) (fun o => Hoisted C R x o.2)) :
    Sat k sc Q (fun K => hoistWith C (armRec W H S K) e) (fun o => Hoisted C R (.index a b) o.2) := by
  open_arm fold
  refine .bind (child a (by simp)) ?_
  rintro ⟨P, v⟩ hv
  dsimp only at hv ⊢
  have rest (Pc : SProg C) (w : RawExpr) (hw : Hoisted C R a w) : Sat k sc Q (fun K => do
      let (S, i) ← H K b
      pure (P ++ Pc ++ S, .index w i)) (fun o => Hoisted C R (.index a b) o.2) :=
    .bind (child b (by simp)) fun o ho => .const (obs_pure (.index hw ho))
  split
  · refine .skip fun Γ => ?_
    dsimp only
    split
    · exact .bind (.const (forceArg_atom C v)) fun o ho => rest o.1 o.2 (.atom ho)
    · exact .bind (.const (hv.capture (captureExpr_shape C v))) fun o ho => rest o.1 o.2 ho
  · refine .skip fun _ => .skip fun _ => ?_
    split
    · exact .bind (.const (hv.capture (captureExpr_shape C v))) fun o ho => rest o.1 o.2 ho
    · refine .skip fun _ => ?_
      split
      · exact .bind (child b (by simp)) fun o ho => .const (obs_pure (.index hv ho))
      · exact .const (obs_pure (.index hv (.refl b)))

theorem modular_sat {e a b m : RawExpr} {op : ModOp} (fold : e.foldConst = .ok (.modular op a b m))
    (child : ∀ x ∈ [a, b, m], Sat k sc Q (fun K => H K x) (fun o => Hoisted C R x o.2)) :
    Sat k sc Q (fun K => hoistWith C (armRec W H S K) e)
      (fun o => Hoisted C R (.modular op a b m) o.2) := by
  open_arm fold
  refine .skip fun Γ => ?_
  have finish : Sat k sc Q (fun K => (if C.evalOrder.modularLeftToRight then do
        let (P, args) ← hoistArgsWith C (H K) [a, b, m]
        let [a, b, m] := args | throw "internal: modular argument capture changed arity"
        return (P, .modular op a b m)
      else do
        let (P, m) ← H K m
        let (Pc, m) ← captureExpr C m
        let Γ ← nctx
        let guard ← checkIn C Γ .bool (.binop .neB m (.num 0))
        let (Q, args) ← hoistArgsWith C (H K) [b, a]
        let [b, a] := args | throw "internal: modular argument capture changed arity"
        let sc ← read
        let check := if sc.selfFrame || sc.retainFailureData then panicStmt 0x12 guard
          else .require guard
        pure (P ++ Pc ++ [.of Γ check] ++ Q, .modular op a b m) : ElabM (SProg C × RawExpr)))
      (fun o => Hoisted C R (.modular op a b m) o.2) := by
    refine .cond (fun _ => ?_) (fun _ => ?_)
    · refine .bind (args_sat child) ?_
      rintro ⟨P, args⟩ hargs
      dsimp only at hargs ⊢
      split
      · obtain ⟨x, mx, hx⟩ := hargs _ (List.mem_cons_self)
        obtain ⟨y, my, hy⟩ := hargs _ (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨z, mz, hz⟩ := hargs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        exact .const (obs_pure (.modular mx my mz hx hy hz))
      · exact .const obs_throw
    · refine .bind (child m (by simp)) ?_
      rintro ⟨P, v⟩ hv
      refine .bind (.const (hv.capture (captureExpr_shape C v))) ?_
      rintro ⟨Pc, w⟩ hw
      refine .skip fun _ => .skip fun _ => ?_
      refine .bind (args_sat fun x hx => child x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        exact hx.elim (fun h => .inr (.inl h)) .inl)) ?_
      rintro ⟨P', args⟩ hargs
      dsimp only at hargs ⊢
      have back {x} (hx : x ∈ [b, a]) : x ∈ [a, b, m] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        exact hx.elim (fun h => .inr (.inl h)) .inl
      split
      · obtain ⟨y, my, hy⟩ := hargs _ (List.mem_cons_self)
        obtain ⟨x, mx, hx⟩ := hargs _ (List.mem_cons_of_mem _ List.mem_cons_self)
        exact .skip fun _ => .const (obs_pure (.modular (back mx) (back my) (by simp) hx hy hw))
      · exact .const obs_throw
  dsimp only
  split
  · split
    · exact .const obs_throw
    · exact finish
  · exact finish

theorem assign_sat {e l r : RawExpr} (fold : e.foldConst = .ok (.assign l r))
    (child : Sat k sc Q (fun K => H K r) (fun o => Hoisted C R r o.2))
    (stmts : ∀ ss, (∀ s ∈ ss, Generated C R (.assign l r) s) →
      Sat k sc Q (fun K => S K ss) (fun _ => True)) :
    Sat k sc Q (fun K => hoistWith C (armRec W H S K) e)
      (fun o => Hoisted C R (.assign l r) o.2) := by
  open_arm fold
  refine .bind child fun o _ => .skip fun Γ => ?_
  have write (Pc : SProg C) (v : RawExpr) (hv : CaptureAtom v) : Sat k sc Q (fun K => do
      let T ← S K [.assign l v]
      pure (o.1 ++ Pc ++ T, v)) (fun o => Hoisted C R (.assign l r) o.2) :=
    .bind (stmts _ fun s hs => List.mem_singleton.mp hs ▸ .assign hv)
      fun _ _ => .const (obs_pure (.atom hv))
  dsimp only
  split
  · exact .bind (.const (forceArg_atom C o.2)) fun v hv => write v.1 v.2 hv
  · exact .bind (.const (captureExpr_atom C o.2)) fun v hv => write v.1 v.2 hv

theorem opAssign_sat {e l r : RawExpr} {op : BinOp} (fold : e.foldConst = .ok (.opAssign op l r))
    (stmts : ∀ ss, (∀ s ∈ ss, Generated C R (.opAssign op l r) s) →
      Sat k sc Q (fun K => S K ss) (fun _ => True)) :
    Sat k sc Q (fun K => hoistWith C (armRec W H S K) e)
      (fun o => Hoisted C R (.opAssign op l r) o.2) := by
  open_arm fold
  split
  · exact .const obs_throw
  · rename_i pure_target
    exact .bind (stmts _ fun s hs => List.mem_singleton.mp hs ▸ .opAssign (by simpa using pure_target))
      fun _ _ => .const (obs_pure .opAssign)

end Solidity.ElabAgree.HoistStructuralDecreases
