import Solidity.Correctness.Elab.KnotStable.HoistStructuralDecreases.Arms

/-! The binary arm: guarded power, short-circuit operators, ordinary schedules. -/
namespace Solidity.ElabAgree.HoistStructuralDecreases
open Semantics ElabControlProof ElabCaptureProof ElabCallArgsGood HoistBranchConditional
variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop} {k : DecodeKnot C}
  {sc : ElabScope} {Q : DecodeSite → Prop} {W : DecodeKnot C → ElabRec C}
  {H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr)}
  {S : DecodeKnot C → List RawStmt → ElabM (SProg C)}

/-- The guarded power arm captures both operands as atoms. -/
theorem power_operands_sat {x y : RawExpr}
    (first : Sat k sc Q (fun K => H K x) (fun _ => True))
    (last : Sat k sc Q (fun K => H K y) (fun _ => True)) :
    Sat k sc Q (fun K => eagerArgsWith C (H K) [x, y] false [some .uint, some .uint])
      (fun o => ∃ u v, o.2 = [u, v] ∧ CaptureAtom u ∧ CaptureAtom v) := by
  have forced (e : RawExpr) : Obs (forceArg C e (some .uint)) (fun o => CaptureAtom o.2) :=
    fun sc st m o st' m' run => forceArg_captureAtom C e .uint sc st st' m m' o run
  simp only [eagerArgsWith, List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil,
    bind_assoc, pure_bind, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine .bind first fun _ _ => .skip fun _ => .bind (.const (forced _)) fun u hu => ?_
  exact .bind last fun _ _ => .skip fun _ => .bind (.const (forced _)) fun v hv =>
    .const (obs_pure ⟨u.2, v.2, rfl, hu, hv⟩)

theorem binop_arm_sat {e a b : RawExpr} {op : BinOp} (fold : e.foldConst = .ok (.binop op a b))
    (child : ∀ x ∈ [a, b], Sat k sc Q (fun K => H K x) (fun o => Hoisted C R x o.2))
    (stmts : ∀ ss, (∀ s ∈ ss, Generated C R (.binop op a b) s) →
      Sat k sc Q (fun K => S K ss) (fun _ => True)) :
    Sat k sc Q (fun K => hoistWith C (armRec W H S K) e)
      (fun o => Hoisted C R (.binop op a b) o.2) := by
  open_arm fold
  have rest : Sat k sc Q (fun K => (if op.shortCircuits then do
        let (P, a) ← H K a
        if b.hasCall || b.hasIncDec || hasNarrow C (← ctx) b ||
            powerDataNeeded C (← read) (← ctx) b then
          let x := toString (← freshCapture "se")
          let test := if op == .and then RawExpr.name x else .unop .not (.name x)
          let Q ← S K [.decl (.named "bool") x (some a), .ite test [.assign (.name x) b] []]
          return (P ++ Q, .name x)
        pure (P, .binop op a b)
      else do
        let (P, e) ← hoistBinopWith C (H K) op a b
        let (Q, e) ← narrowCapture C e
        pure (P ++ Q, e) : ElabM (SProg C × RawExpr)))
      (fun o => Hoisted C R (.binop op a b) o.2) := by
    refine .cond (fun short => ?_) (fun _ => ?_)
    · refine .bind (child a (by simp)) ?_
      rintro ⟨P, v⟩ hv
      refine .skip fun _ => .skip fun _ => .skip fun _ => .cond (fun _ => ?_) (fun _ => ?_)
      · exact .skip fun x => .bind (stmts _ fun s hs => .shortCircuit short hv hs)
          fun _ _ => .const (obs_pure (.name _ _))
      · exact .const (obs_pure (.binop hv (.refl b)))
    · exact .bind (binop_sat child) fun o ho =>
        .bind (.const (ho.capture (narrowCapture_shape C o.2))) fun _ hv => .const (obs_pure hv)
  refine .skip fun scope => ?_
  dsimp only
  split
  · rename_i guarded
    have pow : op = .pow := by
      simp only [Bool.and_eq_true, beq_iff_eq] at guarded
      exact guarded.1.1.1
    subst pow
    refine .skip fun Γ => ?_
    split
    · refine .skip fun Γw => ?_
      have any {x} (hx : x ∈ [a, b]) := (child x hx).mono (fun _ h => h) (fun _ _ => trivial)
      refine .bind (P := fun o => ∃ u v, o.2 = [u, v] ∧ CaptureAtom u ∧ CaptureAtom v) ?_ ?_
      · split
        · exact power_operands_sat (any (by simp)) (any (by simp))
        · exact power_operands_sat (any (by simp)) (any (by simp))
      · rintro ⟨P, values⟩ ⟨u, v, rfl, hu, hv⟩
        dsimp only
        split
        all_goals
          refine .skip fun r => .skip fun i => ?_
          first
          | exact .bind (stmts _ fun s hs => .power hu hv (.intro _ _ _) hs)
              fun _ _ => .const (obs_pure (.name _ _))
          | exact .bind (stmts _ fun s hs => .power hv hu (.intro _ _ _) hs)
              fun _ _ => .const (obs_pure (.name _ _))
    · exact rest
  · exact rest

end Solidity.ElabAgree.HoistStructuralDecreases
