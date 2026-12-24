import Solidity.Correctness.Elab.KnotStable.CallDecreases.Prefixes

/-! What the successful external dispatch prefix generates, read off its run. -/
namespace Solidity.ElabKnotLaws.CallArm
open Semantics ElabV2 ElabAgree ElabAgree.CallDispatchConditional
variable (C : Contract) [FreshNames]

attribute [local irreducible] fnParts? fnRefElem? fnRefStruct? fnCompTy? fnInternal
  FunDecl.sigTy? FunDecl.extTy? fnReachable fnTaken fnExternalEntry fnSelector?
  dispatchCaptures freshCapture extCallStmt fnTyOf? fnTyOfExpr extRecv?

/-- One capture of an external dispatch: a part of the callee value, the
cleaned receiver, or an argument. -/
def ExtCapture (f : String) (args : List RawExpr) (s : RawStmt) : Prop :=
  ∃ T y e, s = .decl T y (some e) ∧
    (e = .binop .div (.name f) (.num selShift) ∨
      (∃ a, e = .binop .sub (.name f) (.binop .mul (.name a) (.num selShift))) ∨
      (∃ a, e = .call "address" [.name a]) ∨ e ∈ args)

theorem extDispatchInputs_out {sc : ElabScope} {f : String} {ps : List String}
    {args : List RawExpr} {r sl : String} {pre : List RawStmt} {as : List RawExpr}
    (h : Out sc (extDispatchInputs C f ps args) (r, sl, pre, as)) :
    (∀ s ∈ pre, ExtCapture f args s) ∧ (∀ a ∈ as, Operand args a) ∧
      as.length ≤ args.length := by
  unfold extDispatchInputs at h
  dsimp -zeta only at h
  obtain ⟨a, _, h⟩ := h.bind
  obtain ⟨sl', _, h⟩ := h.bind
  extract_lets sl₁ source pre₀ recv as₀ finish at h
  have hpre : ∀ s ∈ pre₀, ExtCapture f args s := by
    intro s hs
    simp only [pre₀, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨_, _, _, rfl, .inl rfl⟩
    · exact ⟨_, _, _, rfl, .inr (.inl ⟨_, rfl⟩)⟩
  have hf (pre₁ : List RawStmt) (r₁ : String) (u : PUnit)
      (hp : ∀ s ∈ pre₁, ExtCapture f args s)
      (h : Out sc (finish pre₁ r₁ u) (r, sl, pre, as)) :
      (∀ s ∈ pre, ExtCapture f args s) ∧ (∀ a ∈ as, Operand args a) ∧
        as.length ≤ args.length := by
    dsimp only [finish] at h
    obtain ⟨⟨as₂, pre₂⟩, hl, h⟩ := h.bind
    have hv := congrArg (·.2.2) (Out.pure_value h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
    have := out_forIn_prefix (sc := sc) (seen := [])
      (fun (seen : List (RawExpr × String)) (st : MProd (List RawExpr) (List RawStmt)) =>
        (∀ s ∈ st.2, ExtCapture f args s) ∧ (∀ a ∈ st.1, Operand args a) ∧
          st.1.length ≤ seen.length) ?_ ⟨hp, by simp [as₀], by simp [as₀]⟩ hl
    · refine ⟨this.1, this.2.1, Nat.le_trans this.2.2 ?_⟩
      simp only [List.nil_append, List.length_zip]
      omega
    · rintro seen ⟨x, c⟩ ⟨as₃, pre₃⟩ res hx ⟨h₁, h₂, h₃⟩ hstep
      have hx := (List.of_mem_zip hx).1
      dsimp only at hstep h₁ h₂ h₃
      split at hstep
      · refine ⟨_, Out.pure_value hstep, h₁, fun a ha => ?_, by simpa using h₃⟩
        rcases List.mem_append.mp ha with ha | ha
        · exact h₂ a ha
        · cases List.mem_singleton.mp ha; exact .inl hx
      · obtain ⟨y, _, hstep⟩ := hstep.bind
        refine ⟨_, Out.pure_value hstep, fun s hs => ?_, fun a ha => ?_, by simpa using h₃⟩
        · rcases List.mem_append.mp hs with hs | hs
          · exact h₁ s hs
          · cases List.mem_singleton.mp hs
            exact ⟨_, _, _, rfl, .inr (.inr (.inr hx))⟩
        · rcases List.mem_append.mp ha with ha | ha
          · exact h₂ a ha
          · cases List.mem_singleton.mp ha; exact .inr ⟨_, rfl⟩
  split at h
  · obtain ⟨c, _, h⟩ := h.bind
    refine hf _ _ PUnit.unit (fun s hs => ?_) h
    rcases List.mem_append.mp hs with hs | hs
    · exact hpre s hs
    · cases List.mem_singleton.mp hs
      exact ⟨_, _, _, rfl, .inr (.inr (.inl ⟨_, rfl⟩))⟩
  · exact hf _ _ PUnit.unit hpre h

/-- The complete successful external prefix. -/
theorem extPrefix_out {sc : ElabScope} {f ty : String} {ps rs : List String}
    {args : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat} {new : Bool}
    {pre disp : List RawStmt} {Γ : ECtx}
    (h : Out sc (extDispatchPrefix C f ty ps rs args res w new) (pre, disp, Γ)) :
    (∀ s ∈ pre, ExtCapture f args s) ∧
      ∃ r sl as n s, disp = [s] ∧ (∀ a ∈ as, Operand args a) ∧
        as.length ≤ args.length ∧ n ≤ C.funs.length ∧ SelectorChain r sl as n s := by
  unfold extDispatchPrefix at h
  dsimp only at h
  split at h
  · simp only [pure_bind] at h
    split at h
    · obtain ⟨_, ht, _⟩ := h.bind
      exact (Out.not_throw ht).elim
    · obtain ⟨⟨r, sl, pre', as⟩, hi, h⟩ := h.bind
      obtain ⟨hp, ha, hl⟩ := extDispatchInputs_out C hi
      obtain ⟨cands, hc, h⟩ := h.bind
      obtain ⟨other, ho, h⟩ := h.bind
      obtain ⟨disp', hd, h⟩ := h.bind
      obtain ⟨st, _, h⟩ := h.bind
      have hc : cands.length ≤ C.funs.length := by
        have := out_forIn_prefix (sc := sc) (seen := [])
          (fun (seen : List (Name × FunDecl)) (cs : List (String × Nat)) =>
            cs.length ≤ seen.length) ?_ (Nat.le_refl _) hc
        · simpa using this
        · rintro seen ⟨g, d⟩ cs r - hi hstep
          have keep : cs.length ≤ (seen ++ [(g, d)]).length := by simp; omega
          dsimp only at hstep
          repeat' split at hstep
          all_goals exact ⟨_, Out.pure_value hstep, by simpa using by omega⟩
      have hd : ∃ s, disp' = [s] ∧ SelectorChain r sl as cands.length s := by
        have := out_forIn_prefix (sc := sc) (seen := [])
          (fun (seen : List (String × Nat)) (d : List RawStmt) =>
            ∃ s, d = [s] ∧ SelectorChain r sl as seen.length s) ?_
          ⟨other, rfl, .other (extCallStmt_out ho)⟩ hd
        · simpa using this
        · rintro seen ⟨g, sel⟩ d res - ⟨s, rfl, hs⟩ hstep
          obtain ⟨t, ht, hstep⟩ := hstep.bind
          refine ⟨_, Out.pure_value hstep, _, rfl, ?_⟩
          rw [List.length_append]
          exact .test g sel hs (extCallStmt_out ht)
      obtain ⟨s, rfl, hs⟩ := hd
      have he : pre = pre' ∧ disp = [s] := by
        cases new <;> rcases res with _ | ⟨x, q⟩ <;> dsimp only at h
        all_goals first
          | (cases Out.pure_value h; exact ⟨rfl, rfl⟩)
          | (obtain ⟨_, _, h⟩ := h.bind; cases Out.pure_value h; exact ⟨rfl, rfl⟩)
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hp, r, sl, as, _, s, rfl, ha, hl, hc, hs⟩
  · obtain ⟨_, ht, _⟩ := h.bind
    exact (Out.not_throw ht).elim

end Solidity.ElabKnotLaws.CallArm
