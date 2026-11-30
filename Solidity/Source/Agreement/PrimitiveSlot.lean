import Solidity.Source.Agreement.NormalStep

/-! Primitive-local read and write transport through the existing Source and
model indices. Integer values retain their intrinsic range proofs. These are
local-state facts and an actual initialization consumer, not a heap simulation. -/
namespace Solidity.Source.Agreement
variable {E : Env} {C : Contract} {R : List STy} {M : Bool} {k : SCtx}

def sourcePrimitiveSlot (p : PrimTy) (tail : List PrimTy) : (pre : List PrimTy) →
    Source.Idx (sourceContext (pre ++ p::tail)) (sourceTy p)
  | [] => .here
  | _::ps => .there (sourcePrimitiveSlot p tail ps)

def modelPrimitiveSlot (p : PrimTy) (tail : List PrimTy) : (pre : List PrimTy) →
    Solidity.Idx (modelContext (pre ++ p::tail)) (.val p)
  | [] => .here
  | _::ps => .there (modelPrimitiveSlot p tail ps)

theorem sourcePrimitiveSlot_depth (p : PrimTy) (pre tail : List PrimTy) :
    (sourcePrimitiveSlot p tail pre).toNat = pre.length := by
  induction pre with
  | nil => rfl
  | cons q ps ih => exact congrArg Nat.succ ih

theorem modelPrimitiveSlot_depth (p : PrimTy) (pre tail : List PrimTy) :
    (modelPrimitiveSlot p tail pre).toNat = pre.length := by
  induction pre with
  | nil => rfl
  | cons q ps ih => exact congrArg Nat.succ ih

theorem primitive_slot_position (p : PrimTy) (pre tail : List PrimTy) :
    (sourcePrimitiveSlot p tail pre).toNat = (modelPrimitiveSlot p tail pre).toNat :=
  (sourcePrimitiveSlot_depth p pre tail).trans (modelPrimitiveSlot_depth p pre tail).symm

theorem primitive_slot_get_related (D : Layout) (C : Contract) (H : HTy)
    (p : PrimTy) (pre tail : List PrimTy)
    (ls : Locals D (sourceContext (pre ++ p::tail)))
    (ws : TEnv C H (modelContext (pre ++ p::tail)))
    (related : LocalsRel D C H (pre ++ p::tail) ls ws) :
    PrimitiveRel D p (ls.get (sourcePrimitiveSlot p tail pre))
      (TEnv.get (modelPrimitiveSlot p tail pre) ws) := by
  induction pre with
  | nil => cases related with | cons head rest => exact head
  | cons q ps ih => cases related with | cons head rest => exact ih _ _ rest

theorem primitive_slot_set_related (D : Layout) (C : Contract) (H : HTy)
    (p : PrimTy) (pre tail : List PrimTy)
    (ls : Locals D (sourceContext (pre ++ p::tail)))
    (ws : TEnv C H (modelContext (pre ++ p::tail)))
    (v : Source.Val D (sourceTy p)) (w : p.Denote)
    (value : PrimitiveRel D p v w)
    (related : LocalsRel D C H (pre ++ p::tail) ls ws) :
    LocalsRel D C H (pre ++ p::tail)
      (ls.set (sourcePrimitiveSlot p tail pre) v)
      (TEnv.set (modelPrimitiveSlot p tail pre) w ws) := by
  induction pre with
  | nil => cases related with | cons head rest => exact .cons value rest
  | cons q ps ih => cases related with | cons head rest => exact .cons head (ih _ _ rest)

theorem primitive_slot_source_set_other (D : Layout) (p : PrimTy) (pre tail : List PrimTy)
    (ls : Locals D (sourceContext (pre ++ p::tail))) (v : Source.Val D (sourceTy p))
    {ty : STy} (j : Source.Idx (sourceContext (pre ++ p::tail)) ty)
    (different : (sourcePrimitiveSlot p tail pre).toNat ≠ j.toNat) :
    (ls.set (sourcePrimitiveSlot p tail pre) v).get j = ls.get j := by
  induction pre with
  | nil =>
    cases ls with
    | cons head rest =>
      cases j with
      | here => exact False.elim (different rfl)
      | there j => rfl
  | cons q ps ih =>
    cases ls with
    | cons head rest =>
      cases j with
      | here => rfl
      | there j => exact ih rest j (fun h => different (congrArg Nat.succ h))

theorem primitive_slot_model_set_other (C : Contract) (H : HTy)
    (p : PrimTy) (pre tail : List PrimTy)
    (ws : TEnv C H (modelContext (pre ++ p::tail))) (v : p.Denote)
    {ty : LTy} (j : Solidity.Idx (modelContext (pre ++ p::tail)) ty)
    (different : (modelPrimitiveSlot p tail pre).toNat ≠ j.toNat) :
    TEnv.get j (TEnv.set (modelPrimitiveSlot p tail pre) v ws) = TEnv.get j ws := by
  induction pre with
  | nil =>
    cases j with
    | here => exact False.elim (different rfl)
    | there j => rfl
  | cons q ps ih =>
    cases j with
    | here => rfl
    | there j => exact ih ws.2 j (fun h => different (congrArg Nat.succ h))

theorem primitive_source_implicit (E : Env) (p : PrimTy) :
    STy.implicit E.isBase E.mapFree (sourceTy p) (sourceTy p) = true := by
  cases p <;> rfl

theorem primitive_related_ofModel (D : Layout) (p : PrimTy)
    (s : Source.Val D (sourceTy p)) (v : p.Denote)
    (related : PrimitiveRel D p s v) : s = ofModel D p v := by
  cases related <;> rfl

theorem primitive_read_init_source (p : PrimTy) (pre tail : List PrimTy)
    (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Ph E))
    (ls : Locals E.layout (sourceContext (pre ++ p::tail))) (st : St E) :
    (execS G F (n+2) nps ph
      (.declInit (.local (sourcePrimitiveSlot p tail pre)) (primitive_source_implicit E p) : RStmt E R M k
        (sourceContext (pre ++ p::tail)) (sourceContext (p::pre ++ p::tail))) ls).run
      (.nil, st) = (.ok (.normal (.cons (ls.get (sourcePrimitiveSlot p tail pre)) ls)),
        (.nil, st)) := by
  cases p <;> rfl

theorem primitive_read_init_model (p : PrimTy) (pre tail : List PrimTy) (name : Var)
    (model : Solidity.State C (modelContext (pre ++ p::tail))) :
    Solidity.Stmt.runC (.declLocal p name
      (some (.simple (.local (modelPrimitiveSlot p tail pre))))) model =
      .ok ⟨model.push (TEnv.get (modelPrimitiveSlot p tail pre) model.env),
        List.prefix_refl _⟩ := by
  rfl

theorem primitive_read_init_step (p : PrimTy) (pre tail : List PrimTy) (name : Var)
    (G : Glob E) (F : Fr) (nps : Nat) (ph : Option (Ph E)) :
    NormalStmtObligation (C := C) (R := R) (M := M) (k := k)
      (pre ++ p::tail) (p::pre ++ p::tail) G F nps ph
      (.declInit (.local (sourcePrimitiveSlot p tail pre)) (primitive_source_implicit E p))
      (.declLocal p name (some (.simple (.local (modelPrimitiveSlot p tail pre))))) := by
  intro ls st model related fuel ls' journal ran
  cases fuel with
  | zero => cases ran
  | succ n => cases n with
    | zero => cases ran
    | succ n =>
      rw [primitive_read_init_source] at ran
      have he : (.cons (ls.get (sourcePrimitiveSlot p tail pre)) ls) = ls' :=
        Source.Out.normal.inj (Except.ok.inj (Prod.mk.inj ran).1)
      subst ls'
      exact ⟨⟨model.push (TEnv.get (modelPrimitiveSlot p tail pre) model.env), List.prefix_refl _⟩,
        primitive_read_init_model p pre tail name model,
        LocalsRel.cons (primitive_slot_get_related E.layout C model.H p pre tail ls model.env related) related⟩

end Solidity.Source.Agreement
