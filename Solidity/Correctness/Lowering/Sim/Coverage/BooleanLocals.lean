import Solidity.Correctness.Lowering.Sim.Coverage.BooleanSpelling

/-! Boolean caller-local resolution for `Solidity.Goals.loweringBySimulation`.
These facts use the actual Source resolver; names need not be distinct and
locals retain their normal precedence over declarations and builtins. -/
namespace Solidity.Correctness.Lowering.Sim.Coverage.BooleanDomain

private theorem index_bool {names : List String} {x : String} (h : x ∈ names) :
    ∃ i, names.idxOf? x = some i ∧
      (names.map (fun _ => Source.STy.bool))[i]? = some .bool := by
  induction names with
  | nil => simp only [List.not_mem_nil] at h
  | cons y ys ih =>
    by_cases hy : y = x
    · subst y
      exact ⟨0, by simp only [List.idxOf?_cons, BEq.rfl, ↓reduceIte], rfl⟩
    · have hx : x ∈ ys := (List.mem_cons.mp h).resolve_left (Ne.symm hy)
      obtain ⟨i, hi, ht⟩ := ih hx
      exact ⟨i + 1, by simp only [List.idxOf?_cons, beq_iff_eq, hy, ↓reduceIte, hi, Option.map_some], by simpa only [List.map_cons, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff, and_true] using ht⟩

/-- A bound Boolean caller name resolves to a Boolean local, even if repeated. -/
theorem bound_local {Γ : Source.Ctx} {names : List String} {x : String}
    (hΓ : Γ.locals = names.map (fun y => (y, Source.STy.bool))) (hx : x ∈ names) :
    ∃ i, Γ.resolve x = some (.loc i) ∧ Γ.tys[i]? = some .bool := by
  obtain ⟨i, hi, ht⟩ := index_bool hx
  refine ⟨i, ?_, ?_⟩
  · simp only [Source.Ctx.resolve, Source.Env.resolve, hΓ, List.map_map, Function.comp_def, List.map_id_fun', id_eq, hi]
  · simpa only [Source.Ctx.tys, hΓ, List.map_map, Function.comp_def, List.getElem?_map, Option.map_eq_some_iff, and_true] using ht

/-- Every selected name resolves to a Boolean local at its actual first binding. -/
def BoundNames (Γ : Source.Ctx) (names : List String) : Prop :=
  ∀ x ∈ names, ∃ i, Γ.resolve x = some (.loc i) ∧ Γ.tys[i]? = some .bool

theorem bound_names {Γ : Source.Ctx} {names : List String}
    (hΓ : Γ.locals = names.map (fun y => (y, Source.STy.bool))) : BoundNames Γ names :=
  fun _ hx => bound_local hΓ hx

private theorem primitive_index {ps : List (String × PrimTy)} {x : String}
    (h : (ps.find? (fun q => q.1 == x)).map Prod.snd = some .bool) :
    ∃ i, (ps.map Prod.fst).idxOf? x = some i ∧
      (ps.map (fun q => Source.Agreement.sourceTy q.2))[i]? = some .bool := by
  induction ps with
  | nil => cases h
  | cons yp ps ih =>
    rcases yp with ⟨y, p⟩
    by_cases hy : y = x
    · subst y
      have hp : p = .bool := by simpa [List.find?_cons] using h
      subst p
      exact ⟨0, by simp [List.idxOf?_cons], rfl⟩
    · have ht : (ps.find? (fun q => q.1 == x)).map Prod.snd = some .bool := by
        simpa [List.find?_cons, hy] using h
      obtain ⟨i, hi, hb⟩ := ih ht
      exact ⟨i + 1, by simp only [List.map_cons, List.idxOf?_cons, beq_iff_eq,
        hy, ↓reduceIte, hi, Option.map_some], by simpa only [List.map_cons,
        List.getElem?_cons_succ] using hb⟩

/-- Raw first-binding lookup implies actual Source resolution after primitive decoding. -/
theorem primitive_bound_names {Γ : Source.Ctx} {ps : List (String × PrimTy)}
    {names : List String}
    (hΓ : Γ.locals = ps.map (fun (x, p) => (x, Source.Agreement.sourceTy p)))
    (h : ∀ x ∈ names, (ps.find? (fun q => q.1 == x)).map Prod.snd = some .bool) :
    BoundNames Γ names := by
  intro x hx
  obtain ⟨i, hi, ht⟩ := primitive_index (h x hx)
  refine ⟨i, ?_, ?_⟩
  · simp only [Source.Ctx.resolve, Source.Env.resolve, hΓ, List.map_map,
      Function.comp_def, hi]
  · simpa only [Source.Ctx.tys, hΓ, List.map_map, Function.comp_def] using ht

/-- Boolean-only locals satisfy the raw first-binding condition, including repeats. -/
theorem boolean_first_binding {names : List String} {x : String} (hx : x ∈ names) :
    ((names.map (fun y => (y, PrimTy.bool))).find? (fun q => q.1 == x)).map Prod.snd =
      some .bool := by
  induction names with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hy : y = x
    · subst y; simp
    · have ht : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm hy)
      simpa [List.find?_cons, hy] using ih ht

/-- Actual lvalue inference succeeds at every positive fuel on a bound name. -/
theorem bound_lval_infer_at {Γ : Source.Ctx} {names : List String} {x : String}
    (hΓ : BoundNames Γ names) (hx : x ∈ names)
    (n : Nat) : ∃ d : Source.LVal Γ (.ident x) .bool,
      Source.LVal.inferN (n + 1) Γ (.ident x) = some ⟨.bool, d⟩ := by
  obtain ⟨i, hr, ht⟩ := hΓ x hx
  simp only [Source.LVal.inferN]
  split
  · rename_i j hj
    have ji : j = i := by simpa only [hr, Option.some.injEq, Source.Denot.loc.injEq] using hj.symm
    subst j
    split
    · rename_i τ hτ
      have tb : τ = .bool := by simpa only [ht, Option.some.injEq] using hτ.symm
      subst τ
      exact ⟨_, rfl⟩
    · simp_all only [reduceCtorEq]
  · simp_all only [Option.some.injEq, reduceCtorEq]
  · simp_all only [Option.some.injEq, Source.Denot.loc.injEq, imp_false, forall_eq']

/-- Actual expression inference selects the bound Boolean local. -/
theorem bound_typed_infer_at {Γ : Source.Ctx} {names : List String} {x : String}
    (hΓ : BoundNames Γ names) (hx : x ∈ names)
    (n : Nat) : ∃ d : Source.Typed Γ (.ident x) .bool,
      Source.Typed.inferN (n + 1) Γ (.ident x) = some ⟨.bool, d⟩ := by
  obtain ⟨i, hr, ht⟩ := hΓ x hx
  unfold Source.Typed.inferN
  dsimp only [Source.tryConst, Source.Syn.const, Option.orElse]
  split
  · rename_i j hj
    have ji : j = i := by simpa only [hr, Option.some.injEq, Source.Denot.loc.injEq] using hj.symm
    subst j
    split
    · rename_i τ hτ
      have tb : τ = .bool := by simpa only [ht, Option.some.injEq] using hτ.symm
      subst τ
      exact ⟨_, rfl⟩
    · simp_all only [reduceCtorEq]
  · simp_all only [Option.some.injEq, reduceCtorEq]
  · simp_all only [Option.some.injEq, reduceCtorEq]
  · simp_all only [Option.some.injEq, Source.Denot.loc.injEq, imp_false, forall_eq']

/-- Compatibility lvalue inference for the established Boolean-only context. -/
theorem bound_lval_infer {Γ : Source.Ctx} {names : List String} {x : String}
    (hΓ : Γ.locals = names.map (fun y => (y, Source.STy.bool))) (hx : x ∈ names)
    (n : Nat) : ∃ d : Source.LVal Γ (.ident x) .bool,
      Source.LVal.inferN (n + 1) Γ (.ident x) = some ⟨.bool, d⟩ :=
  bound_lval_infer_at (bound_names hΓ) hx n

/-- Compatibility expression inference for the established Boolean-only context. -/
theorem bound_typed_infer {Γ : Source.Ctx} {names : List String} {x : String}
    (hΓ : Γ.locals = names.map (fun y => (y, Source.STy.bool))) (hx : x ∈ names)
    (n : Nat) : ∃ d : Source.Typed Γ (.ident x) .bool,
      Source.Typed.inferN (n + 1) Γ (.ident x) = some ⟨.bool, d⟩ :=
  bound_typed_infer_at (bound_names hΓ) hx n

end Solidity.Correctness.Lowering.Sim.Coverage.BooleanDomain
