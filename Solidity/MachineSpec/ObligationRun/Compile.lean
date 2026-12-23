import Solidity.MachineSpec.ObligationRun.Fit

/-!
# A clause's terms read no more than the clause names

`term_blind`: in a `Plain` context a term that fits (`Fit`) compiles to one that
denotes the same in any two states that agree on what it names (`Blind`).
-/

namespace Solidity.MachineSpec

open Semantics

variable {C : Contract} {K : Name → Prop} {F : Prop} {L : List (String × PrimTy)}
  {Γ Δ : NCtx} {σ : State C Γ.ctx} {τ : State C Δ.ctx}

theorem path_blind {ctx : SpecCtx C} (hc : Plain ctx) (e : SpecExpr)
    (hf : Fit K F ctx.locals e) (IH : ∀ k : SpecExpr, sizeOf k < sizeOf e → TermBlind K F ctx k)
    {T : Ty} {p : NPTerm C} (h : e.path C ctx = .ok (T, p)) : BlindPath K F ctx.locals p := by
  cases e with
  | name x =>
    simp only [SpecExpr.path, hc.refs, lookupBy] at h
    split at h
    · cases h
    · rename_i hl
      split at h
      · cases h; exact .root (hf.names x (by simp only [SpecExpr.names]; exact List.mem_cons_self)
          (Option.not_isSome_iff_eq_none.1 hl))
      · cases h
  | field e f =>
    simp only [SpecExpr.path] at h
    obtain ⟨⟨T, p⟩, hp, h⟩ := bind_ok h
    have hb := path_blind hc e hf.field
      (fun k h => IH k (Nat.lt_trans h (by simp only [SpecExpr.field.sizeOf_spec]; omega))) hp
    dsimp only at h
    repeat' split at h
    all_goals first | cases h; done | (cases h; exact hb.field f)
  | index e k =>
    simp only [SpecExpr.path] at h
    obtain ⟨⟨T, p⟩, hp, h⟩ := bind_ok h
    have hb := path_blind hc e hf.index.1
      (fun k h => IH k (Nat.lt_trans h (by simp only [SpecExpr.index.sizeOf_spec]; omega))) hp
    dsimp only at h
    split at h
    · obtain ⟨⟨q, t⟩, ht, h⟩ := bind_ok h
      have ht := IH k (by simp only [SpecExpr.index.sizeOf_spec]; omega) hf.index.2 ht
      dsimp only at h
      split at h <;> first | cases h; done | (cases h; exact hb.at ht)
    · obtain ⟨⟨q, t⟩, ht, h⟩ := bind_ok h
      cases h; exact hb.at (IH k (by simp only [SpecExpr.index.sizeOf_spec]; omega) hf.index.2 ht)
    · obtain ⟨⟨q, t⟩, ht, h⟩ := bind_ok h
      cases h; exact hb.at (IH k (by simp only [SpecExpr.index.sizeOf_spec]; omega) hf.index.2 ht)
    · cases h
  | _ => simp only [SpecExpr.path] at h; cases h

theorem read_blind {ctx : SpecCtx C} (hc : Plain ctx) (e : SpecExpr)
    (hf : Fit K F ctx.locals e) (IH : ∀ k : SpecExpr, sizeOf k < sizeOf e → TermBlind K F ctx k)
    {q : PrimTy} {t : NTerm C} (h : e.read C ctx = .ok (q, t)) : Blind K F ctx.locals t := by
  unfold SpecExpr.read at h
  split at h
  · rename_i e
    obtain ⟨r, hr, h⟩ := bind_ok h
    cases memPath_none hc e hr
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨⟨T, p⟩, hp, h⟩ := bind_ok h
    have hb := path_blind hc e hf.field
      (fun k h => IH k (Nat.lt_trans h (by simp only [SpecExpr.field.sizeOf_spec]; omega))) hp
    dsimp only at h
    split at h <;> cases h
    · rw [hc.storage]; exact hb.len
    · exact .num _
  · obtain ⟨r, hr, h⟩ := bind_ok h
    cases memPath_none hc e hr
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨⟨T, p⟩, hp, h⟩ := bind_ok h
    have hb := path_blind hc e hf IH hp
    dsimp only at h
    split at h <;> cases h
    rw [hc.storage]; exact hb.find

theorem Blind.env {k : EnvKey} (hk : F ∨ k = .selfBalance ∨ k = .selfAddress) :
    Blind (C := C) K F L (NTerm.env k) := .app0 _ _ fun _ _ hb ha ht => by
  rcases hk with hk | rfl | rfl
  · simp only [Op0.denote, State.envVal, hb, ht hk]
  · simp only [Op0.denote, State.envVal, hb]
  · simp only [Op0.denote, State.envVal, ha]

theorem dot_blind {ctx : SpecCtx C} {b m : String} (hf : Fit K F ctx.locals (.field (.name b) m))
    {k : Bool} {v : NTm.VSort} {t : NTerm C}
    (read : (do let (p, t) ← SpecExpr.read C ctx (.field (.name b) m); pure (NTm.VSort.prim p, t)) =
      .ok (v, t) → Blind K F ctx.locals t)
    (h : SpecExpr.term C ctx (.field (.name b) m) k = .ok (v, t)) : Blind K F ctx.locals t := by
  have key : ∀ {k}, EnvKey.ofParts b m = some k → F := fun hk => hf.env.resolve_right fun h => by
    simp only [SpecExpr.any, SpecExpr.foldMap, envNode, hk, Option.isSome_some, if_true] at h
    cases h
  unfold SpecExpr.term at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | exact read h
    | (cases h; first | exact .env (.inr (.inl rfl)) | exact .num _ | exact .env (.inl (key ‹_›)))
    | exact nomatch (h : (Except.error _ : Except String _) = Except.ok (v, t))

theorem binop_blind {op : BinOp} {a b : SpecExpr} {x : (NTm.VSort × NTerm C) × NTm.VSort × NTerm C}
    {v : NTm.VSort} {t : NTerm C} (hx : Blind K F L x.1.2 ∧ Blind K F L x.2.2) (h : (do
    let ((pa, ta), (pb, tb)) := x
    if pa = .kint || pb = .kint then
      unless (pa = .kint || pa = .prim .uint || a.isNum) &&
          (pb = .kint || pb = .prim .uint || b.isNum) do
        throw s!"operands of {BinOp.sym op} of types {pa.toStr} and {pb.toStr}"
      if op.zArith then return (.kint, .binop op ta tb)
      if op.zCmp then return (.prim .bool, .binop op ta tb)
      throw s!"operator {BinOp.sym op} does not take a KeY `int`"
    let (.prim pa', .prim pb') := (pa, pb) | throw "internal: a KeY `int` operand"
    let p := if a.isNum then pb' else pa'
    unless a.isNum || b.isNum || pa' = pb' do
      throw s!"operands of {BinOp.sym op} of types {pa'.toStr} and {pb'.toStr}"
    unless op.accepts p do throw s!"operator {BinOp.sym op} does not take {p.toStr}"
    pure (.prim (op.ret p), .binop op ta tb) : Except String (NTm.VSort × NTerm C)) = .ok (v, t)) :
    Blind K F L t := by
  obtain ⟨⟨pa, ta⟩, pb, tb⟩ := x
  obtain ⟨ha, hb⟩ := hx
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; exact ha.binop op hb)
    | exact nomatch (h : (Except.error _ : Except String _) = Except.ok _)

theorem term_step {ctx : SpecCtx C} (hc : Plain ctx) (e : SpecExpr)
    (hf : Fit K F ctx.locals e) (IH : ∀ k : SpecExpr, sizeOf k < sizeOf e → TermBlind K F ctx k)
    {k : Bool} {v : NTm.VSort} {t : NTerm C} (h : e.term C ctx k = .ok (v, t)) : Blind K F ctx.locals t := by
  have read : ∀ {e' : SpecExpr}, sizeOf e' ≤ sizeOf e → Fit K F ctx.locals e' →
      (do let (p, t) ← SpecExpr.read C ctx e'; pure (NTm.VSort.prim p, t)) = .ok (v, t) →
      Blind K F ctx.locals t := fun {e'} hle hf h => by
    obtain ⟨⟨p, t⟩, hr, h⟩ := bind_ok h
    cases h; exact read_blind hc e' hf (fun k hk => IH k (Nat.lt_of_lt_of_le hk hle)) hr
  have h₀ := h
  unfold SpecExpr.term at h
  split at h
  · cases h; exact .num _
  · obtain ⟨_, -, h⟩ := bind_ok h
    cases h; exact .app0 _ _ fun _ _ _ _ _ => rfl
  · cases h; exact .app0 _ _ fun _ _ _ _ _ => rfl
  · rw [hc.ensures] at h; cases h
  · rw [hc.ensures] at h; cases h
  · rename_i a
    obtain ⟨⟨p, t⟩, ht, h⟩ := bind_ok h
    have hb := IH a (by simp only [SpecExpr.net.sizeOf_spec]; omega) (by fit_part hf) ht
    rw [hc.ledger] at h
    dsimp only at h
    split at h <;> cases h
    exact .app1 _ hb _ fun _ _ hn => by funext d; cases d <;> first | rfl | exact congrArg some (hn _)
  · rename_i x
    split at h
    · rename_i hl
      cases h; exact .pvV hl
    · rw [hc.ensures] at h
      split at h
      · rename_i h' _; cases h'
      · split at h
        · cases h; exact .env (.inr (.inr rfl))
        · exact read (Nat.le_refl _) hf h
  · exact dot_blind hf (read (Nat.le_refl _) hf) h₀
  · exact read (Nat.le_refl _) hf h
  · exact read (Nat.le_refl _) hf h
  · split at h <;> cases h
    · exact .app0 _ _ fun _ _ _ _ _ => rfl
    · exact .num _
  · rename_i op a _
    obtain ⟨⟨p, t⟩, ht, h⟩ := bind_ok h
    have hb := IH a (by simp only [SpecExpr.unop.sizeOf_spec]; omega) (by fit_part hf) ht
    dsimp only at h
    split at h
    · cases h
      refine .syn rfl fun {_ _ σ τ} hs => ?_
      refine (Blind.checks (.num 0) hs .kint).bind fun _ _ e => ?_
      refine (hb.checks hs .kint).bind fun _ _ e' => ?_
      exact congrArg (Sigma.mk _) (by simp only [Tm.denote, Op2.denote]; rw [e, e'])
    · split at h
      · split at h
        · cases h; exact hb.unop op
        · exact nomatch (h : (Except.error _ : Except String _) = Except.ok _)
      · exact nomatch (h : (Except.error _ : Except String _) = Except.ok _)
  · rename_i op a b
    obtain ⟨_, ht, h⟩ := bind_ok h
    refine binop_blind ?_ h
    unfold SpecExpr.termPair at ht
    obtain ⟨l, hl, ht⟩ := bind_ok ht
    obtain ⟨r, hr, ht⟩ := bind_ok ht
    cases ht
    exact ⟨IH a (by simp only [SpecExpr.binop.sizeOf_spec]; omega) hf.binop.1 hl,
      IH b (by simp only [SpecExpr.binop.sizeOf_spec]; omega) hf.binop.2 hr⟩
  all_goals cases h

/-- What a term compiles to reads no more than `Sees` keeps. -/
theorem term_blind {ctx : SpecCtx C} (hc : Plain ctx) (e : SpecExpr) : TermBlind K F ctx e :=
  fun hf => term_step hc e hf fun k _ => term_blind hc k
termination_by sizeOf e

/-- info: 'Solidity.MachineSpec.term_blind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms term_blind

end Solidity.MachineSpec
