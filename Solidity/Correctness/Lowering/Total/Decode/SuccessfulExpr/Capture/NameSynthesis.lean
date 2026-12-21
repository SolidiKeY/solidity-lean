import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Base
/-! Arbitrary-depth intrinsic name selection discharges scalar child synthesis without spelling injectivity. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
variable (C : Contract) [FreshNames]

private theorem selected_find (Γ : NCtx) (x : Var) (t : LTy)
    (found : Γ.lookupTy x = some t) : ∃ i, Γ.find x t = .ok i := by
  induction Γ with
  | nil => cases found
  | cons pair tail ih =>
    rcases pair with ⟨y, u⟩
    by_cases same : y = x
    · simp only [NCtx.lookupTy, if_pos same] at found
      cases Option.some.inj found
      subst y
      exact ⟨⟨.here, rfl⟩, by simp only [NCtx.find, ↓reduceDIte]⟩
    · simp only [NCtx.lookupTy, if_neg same] at found
      obtain ⟨⟨idx, named⟩, success⟩ := ih found
      exact ⟨⟨.there idx, named⟩, by simp only [NCtx.find, dif_neg same, success]⟩

/-- The selected intrinsic scalar slot supplies an actual successful name-synthesis child. -/
theorem synth_name_selected_scalar (locals : ECtx) (x : String) (p : PrimTy)
    (found : locals.toNCtx.lookupTy (Var.ofName x) = some (.val p)) :
    ∃ v, synth C locals.toNCtx (.name x) = .ok (.val p v) := by
  obtain ⟨⟨idx, named⟩, success⟩ := selected_find locals.toNCtx (Var.ofName x) (.val p) found
  refine ⟨.simple (.local idx), ?_⟩
  rw [synth]
  simp only [found, NCtx.idx, success, Except.map, bind, Except.bind]
  rfl

/-- Actual name capture either keeps the spelling or captures the selected intrinsic primitive.
Width and metadata remain the actual string-based computations; no agreement between the
intrinsic selected name and the Source-selected binding is assumed or concluded. -/
theorem capture_name_selected_scalar (locals : ECtx) (x : String) (p : PrimTy)
    (found : locals.toNCtx.lookupTy (Var.ofName x) = some (.val p))
    {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.name x) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    memo1 = memo ∧
    ((out = ([], .name x) ∧ locals1 = locals ∧ next1 = next) ∨
      ∃ v : Val C locals.toNCtx.ctx p,
        out = ([.of locals.toNCtx (.declLocal p (.fresh "se" next) (some v))],
          .name (toString (Var.fresh "se" next))) ∧
        locals1 = (toString (Var.fresh "se" next), .val p (widthIn C locals (.name x))
          (scalarShape C locals (.name x))) :: locals ∧ next1 = next + 1 ∧
        checkFresh C locals (toString (Var.fresh "se" next)) = .ok ()) := by
  obtain ⟨v, synthesis⟩ := synth_name_selected_scalar C locals x p found
  obtain ⟨memoEq, outcome, _⟩ := captureExpr_success C (.name x) sc locals next memo out locals1 next1 memo1 run
  refine ⟨memoEq, ?_⟩
  cases outcome with
  | kept => exact .inl ⟨rfl, rfl, rfl⟩
  | scalar q w child fresh =>
    obtain ⟨t, ht, hv⟩ := child
    cases Except.ok.inj (ht.symm.trans synthesis)
    have eq := Option.some.inj hv
    cases eq
    exact .inr ⟨v, rfl, rfl, rfl, fresh⟩
  | storage R path child fresh => cases Except.ok.inj (child.symm.trans synthesis)
  | memory R path child fresh => cases Except.ok.inj (child.symm.trans synthesis)
/-- The selected intrinsic alias supplies its actual storage-reference synthesis child. -/
theorem synth_name_selected_alias (locals : ECtx) (x : String) (R : RefTy)
    (found : locals.toNCtx.lookupTy (Var.ofName x) = some (.alias R)) :
    ∃ sp, synth C locals.toNCtx (.name x) = .ok (.path (.ref R) sp) := by
  obtain ⟨⟨idx, named⟩, success⟩ := selected_find locals.toNCtx (Var.ofName x) (.alias R) found
  refine ⟨.alias idx, ?_⟩
  rw [synth]
  simp only [found, NCtx.idx, success, Except.map, bind, Except.bind]
  rfl

/-- A map-free selected memory slot supplies its actual reference synthesis child. -/
theorem synth_name_selected_mem (locals : ECtx) (x : String) (R : RefTy)
    (found : locals.toNCtx.lookupTy (Var.ofName x) = some (.mem R))
    (hm : (Ty.ref R).mapFree = true) :
    ∃ mp, synth C locals.toNCtx (.name x) = .ok (.mpath (.ref R) mp) := by
  obtain ⟨⟨idx, named⟩, success⟩ := selected_find locals.toNCtx (Var.ofName x) (.mem R) found
  refine ⟨.var idx hm, ?_⟩
  rw [synth]
  simp only [found, NCtx.idx, success, Except.map, bind, Except.bind]
  split
  · rfl
  · rename_i h; simp_all

/-- Mapping-bearing selected memory slots refuse before attempting their intrinsic index. -/
theorem synth_name_selected_mem_refused (locals : ECtx) (x : String) (R : RefTy)
    (found : locals.toNCtx.lookupTy (Var.ofName x) = some (.mem R))
    (hm : (Ty.ref R).mapFree = false) :
    synth C locals.toNCtx (.name x) =
      .error s!"{x} is a memory local of a type that holds a mapping" := by
  rw [synth]
  simp only [found]
  split
  · rename_i h; simp_all
  · rfl

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
