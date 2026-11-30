import Solidity.Source.Agreement.NormalComposition

namespace Solidity.Source.Agreement

variable {E : Env} {C : Contract} {R : List STy} {M : Bool} {k : SCtx}

theorem skip_step (ps : List PrimTy) (G : Glob E) (F : Fr)
    (nps : Nat) (ph : Option (Ph E)) :
    NormalStmtObligation (C := C) (R := R) (M := M) (k := k)
      ps ps G F nps ph .skip (.block .nil) := by
  intro ls st model related n ls' journal ran
  cases n with
  | zero => cases ran
  | succ n =>
    change (Except.ok (Source.Out.normal ls), (.nil, st)) =
      (Except.ok (Source.Out.normal ls'), journal) at ran
    have he : ls = ls' := Source.Out.normal.inj (Except.ok.inj (Prod.mk.inj ran).1)
    subst ls'
    exact ⟨⟨model, List.prefix_refl _⟩, rfl, related⟩

theorem two_skips_source (ps : List PrimTy) (G : Glob E) (F : Fr)
    (n nps : Nat) (ph : Option (Ph E))
    (ls : Locals E.layout (sourceContext ps)) (st : St E) :
    (execItems G F (n+3) nps ph
      (.stmt (.skip : RStmt E R M k _ _) (.stmt .skip .nil)) ls).run (.nil, st) =
      (.ok (.normal ls), (.nil, st)) := by
  rfl

theorem two_skips_agree (ps : List PrimTy) (G : Glob E) (F : Fr)
    (nps : Nat) (ph : Option (Ph E)) :
    NormalLocalsObligation (C := C) (R := R) (M := M) (k := k)
      ps ps G F nps ph (.stmt .skip (.stmt .skip .nil))
      (.cons (.block .nil) (.cons (.block .nil) .nil)) := by
  exact normal_two G F nps ph .skip .skip (.block .nil) (.block .nil)
    (skip_step ps G F nps ph) (skip_step ps G F nps ph)

theorem two_skips_client (ps : List PrimTy) (G : Glob E) (F : Fr)
    (n nps : Nat) (ph : Option (Ph E))
    (model : Solidity.State C (modelContext ps)) (st : St E) :
    (execItems G F (n+3) nps ph
      (.stmt (.skip : RStmt E R M k _ _) (.stmt .skip .nil))
      (localsOfModel E.layout C model.H ps model.env)).run (.nil, st) =
        (.ok (.normal (localsOfModel E.layout C model.H ps model.env)), (.nil, st)) ∧
    ∃ out, Prog.runC (.cons (.block .nil) (.cons (.block .nil) .nil)) model = .ok out ∧
      StateLocalsRel E C ps (localsOfModel E.layout C model.H ps model.env) out.st := by
  refine ⟨two_skips_source ps G F n nps ph _ st, ?_⟩
  exact (two_skips_agree (R := R) (M := M) (k := k) ps G F nps ph)
    _ st model (stateLocals_total E C ps model) (n+3) _ (.nil, st)
    (two_skips_source (R := R) (M := M) (k := k) ps G F n nps ph _ st)

theorem zero_horizon (ps : List PrimTy) (G : Glob E) (F : Fr)
    (nps : Nat) (ph : Option (Ph E))
    (ls : Locals E.layout (sourceContext ps)) (st : St E) :
    (execItems G F 0 nps ph (.nil : RItems E R M k _ _) ls).run (.nil, st) =
      (.error .timeout, (.nil, st)) := by
  rfl

theorem early_return (ps : List PrimTy) (G : Glob E) (F : Fr)
    (n nps : Nat) (ph : Option (Ph E))
    (ls : Locals E.layout (sourceContext ps)) (st : St E) :
    (execItems G F (n+2) nps ph
      (.stmt (.ret rfl : RStmt E [] M k _ _) (.stmt .skip .nil)) ls).run (.nil, st) =
      (.ok (.ret ls), (.nil, st)) := by
  rfl

theorem skip_revert_refused (ps : List PrimTy) (G : Glob E) (F : Fr)
    (nps : Nat) (ph : Option (Ph E))
    (model : Solidity.State C (modelContext ps)) (st : St E) :
    ¬ NormalStmtObligation (C := C) (R := R) (M := M) (k := k) ps ps G F nps ph .skip .revert := by
  intro producer
  obtain ⟨out, ran, _⟩ := producer _ st model (stateLocals_total E C ps model)
    1 _ (.nil, st) rfl
  cases ran

end Solidity.Source.Agreement
