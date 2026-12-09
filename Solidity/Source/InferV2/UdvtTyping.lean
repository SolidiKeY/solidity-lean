import Solidity.Source.InferV2.Udvt

/-!
# Source inference v2 for UDVT conversions: bridge and soundness

The checked API of `Solidity/Source/InferV2/Udvt.lean`.

* v1 compatibility: `infer_of_v1` (a v1 answer is the v2 answer, embedded),
  `inferTy_of_v1`, `HasTypeV2.of_v1`.
* Unfolding: `infer_wrapE`, `infer_unwrapE`, `infer_paren`.
* Acceptance and refusal of one step: `wrapStep_some`, `wrapStep_refused`,
  `unwrapStep_some`, `unwrapStep_mismatch`, `unwrapStep_notUdvt`, and the
  inferer forms `infer_wrap`, `infer_unwrap`, `infer_wrap_refused`,
  `infer_unwrap_mismatch`.
* Soundness against `UdvtTyped.wrap` and `UdvtTyped.unwrap`: `TypedV2.sound`
  for derivations whose conversion operand is a v1 derivation (`TypedV2.Flat`),
  which is where the rules' `HasType` child premise applies; `HasTypeV2.of_udvt_wrap`
  and `HasTypeV2.of_udvt_unwrap` are the converse.  A nested conversion has no
  `UdvtTyped` derivation to compare with, since the rule's operand is `HasType`.
-/

namespace Solidity.Source.InferV2

variable {Γ : Ctx}

/-- v2 typing as a proposition. -/
def HasTypeV2 (Γ : Ctx) (e : Syn .expr) (τ : STy) : Prop := Nonempty (TypedV2 Γ e τ)

theorem HasTypeV2.of_v1 {e : Syn .expr} {τ : STy} (h : HasType Γ e τ) : HasTypeV2 Γ e τ :=
  h.elim fun d => ⟨.v1 d⟩

theorem HasTypeV2.wrap {T : String} {x : Syn .expr} {d : Decl} {el : Elem} {σ : STy}
    (hr : Γ.resolve T = Option.some (.decls [d])) (hl : d.underlying? = Option.some el)
    (hx : HasTypeV2 Γ x σ) (hi : σ.implicit Γ.isBase Γ.mapFree (el.ty .memory) = true) :
    HasTypeV2 Γ (wrapE T x) (.udvt ⟨d.scope, d.name⟩) :=
  hx.elim fun dx => ⟨.wrap hr hl dx hi⟩

theorem HasTypeV2.unwrap {T : String} {x : Syn .expr} {d : Decl} {el : Elem}
    (hr : Γ.resolve T = Option.some (.decls [d])) (hl : d.underlying? = Option.some el)
    (hx : HasTypeV2 Γ x (.udvt ⟨d.scope, d.name⟩)) : HasTypeV2 Γ (unwrapE T x) (el.ty .memory) :=
  hx.elim fun dx => ⟨.unwrap hr hl dx⟩

theorem HasTypeV2.paren {e : Syn .expr} {τ : STy} (h : HasTypeV2 Γ e τ) :
    HasTypeV2 Γ (.tuple (.some e) .nil) τ :=
  h.elim fun d => ⟨.paren d⟩

/-! ## v1 compatibility -/

theorem v1OrElse_some {e : Syn .expr} {r : Inferred Γ e} (h : Typed.infer Γ e = Option.some r)
    (alt : Option (InferredV2 Γ e)) : v1OrElse Γ e alt = Option.some (ofV1 r) := by
  simp only [v1OrElse, h]

theorem v1OrElse_none {e : Syn .expr} (h : Typed.infer Γ e = Option.none)
    (alt : Option (InferredV2 Γ e)) : v1OrElse Γ e alt = alt := by
  simp only [v1OrElse, h]

/-- **v1 bridge**: a v1 answer is the v2 answer, with the v1 derivation embedded. -/
theorem infer_of_v1 {e : Syn .expr} {r : Inferred Γ e} (h : Typed.infer Γ e = Option.some r) :
    TypedV2.infer Γ e = Option.some (ofV1 r) :=
  v1OrElse_some h _

theorem inferTy_of_v1 {e : Syn .expr} {r : Inferred Γ e} (h : Typed.infer Γ e = Option.some r) :
    inferTy Γ e = Option.some r.1 := by
  simp only [inferTy, infer_of_v1 h, Option.map, ofV1]

/-- v2 adds answers only where v1 refuses. -/
theorem infer_new {e : Syn .expr} {τ : STy} {t : TypedV2 Γ e τ}
    (h : TypedV2.infer Γ e = Option.some ⟨τ, t⟩) (hn : ∀ d : Typed Γ e τ, t ≠ .v1 d) :
    Typed.infer Γ e = Option.none := by
  cases hv : Typed.infer Γ e with
  | none => rfl
  | some r =>
    rw [infer_of_v1 hv] at h
    cases h
    exact absurd rfl (hn r.2)

/-- Every inferred answer is a v2 typing. -/
theorem inferTy_sound {e : Syn .expr} {τ : STy} (h : inferTy Γ e = Option.some τ) : HasTypeV2 Γ e τ := by
  unfold inferTy at h
  cases hr : TypedV2.infer Γ e with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; cases h; exact ⟨r.2⟩

/-! ## Unfolding the inferer -/

theorem infer_call (T m : String) (x : Syn .expr) :
    TypedV2.infer Γ (.call (.member (.ident T) m) (.positional (.cons x .nil))) =
      v1OrElse Γ _ (convStep Γ T m x (TypedV2.infer Γ x)) :=
  rfl

theorem infer_wrapE (T : String) (x : Syn .expr) :
    TypedV2.infer Γ (wrapE T x) = v1OrElse Γ _ (wrapStep Γ T x (TypedV2.infer Γ x)) :=
  infer_call T "wrap" x

theorem infer_unwrapE (T : String) (x : Syn .expr) :
    TypedV2.infer Γ (unwrapE T x) = v1OrElse Γ _ (unwrapStep Γ T x (TypedV2.infer Γ x)) :=
  infer_call T "unwrap" x

theorem infer_paren (a : Syn .expr) :
    TypedV2.infer Γ (.tuple (.some a) .nil) =
      v1OrElse Γ _ ((TypedV2.infer Γ a).map fun r => ⟨r.1, .paren r.2⟩) :=
  rfl

/-! ## One conversion step -/

section
variable {T : String} {x : Syn .expr} {d : Decl} {el : Elem}

theorem wrapStep_some {σ : STy} (hr : Γ.resolve T = Option.some (.decls [d]))
    (hl : d.underlying? = Option.some el) (dx : TypedV2 Γ x σ)
    (hi : σ.implicit Γ.isBase Γ.mapFree (el.ty .memory) = true) :
    wrapStep Γ T x (Option.some ⟨σ, dx⟩) =
      Option.some ⟨.udvt ⟨d.scope, d.name⟩, .wrap hr hl dx hi⟩ := by
  unfold wrapStep
  split
  · next d' hr' =>
    obtain rfl : d' = d := by
      have h := hr'.symm.trans hr
      injection h with h; injection h with h; injection h
    split
    · next el' hl' =>
      obtain rfl : el' = el := Option.some.inj (hl'.symm.trans hl)
      simp only [dif_pos hi]
    · next hl' => exact absurd (hl'.symm.trans hl) (by simp)
  · next hne => exact absurd hr (hne d)

/-- **Rejected underlying conversion**: no implicit conversion to the underlying type. -/
theorem wrapStep_refused {σ : STy} (hr : Γ.resolve T = Option.some (.decls [d]))
    (hl : d.underlying? = Option.some el) (dx : TypedV2 Γ x σ)
    (hi : σ.implicit Γ.isBase Γ.mapFree (el.ty .memory) = false) :
    wrapStep Γ T x (Option.some ⟨σ, dx⟩) = Option.none := by
  unfold wrapStep
  split
  · next d' hr' =>
    obtain rfl : d' = d := by
      have h := hr'.symm.trans hr
      injection h with h; injection h with h; injection h
    split
    · next el' hl' =>
      obtain rfl : el' = el := Option.some.inj (hl'.symm.trans hl)
      simp only [hi, Bool.false_eq_true, dite_false]
    · rfl
  · rfl

theorem unwrapStep_some (hr : Γ.resolve T = Option.some (.decls [d]))
    (hl : d.underlying? = Option.some el) (dx : TypedV2 Γ x (.udvt ⟨d.scope, d.name⟩)) :
    unwrapStep Γ T x (Option.some ⟨.udvt ⟨d.scope, d.name⟩, dx⟩) =
      Option.some ⟨el.ty .memory, .unwrap hr hl dx⟩ := by
  unfold unwrapStep
  split
  · next d' hr' =>
    obtain rfl : d' = d := by
      have h := hr'.symm.trans hr
      injection h with h; injection h with h; injection h
    split
    · next el' hl' =>
      obtain rfl : el' = el := Option.some.inj (hl'.symm.trans hl)
      simp only [dite_true]
    · next hl' => exact absurd (hl'.symm.trans hl) (by simp)
  · next hne => exact absurd hr (hne d)

/-- **Mismatched nominal identity**: the operand is another user-defined value type. -/
theorem unwrapStep_mismatch {T' : DeclName} (hr : Γ.resolve T = Option.some (.decls [d]))
    (dx : TypedV2 Γ x (.udvt T')) (hT : T' ≠ ⟨d.scope, d.name⟩) :
    unwrapStep Γ T x (Option.some ⟨.udvt T', dx⟩) = Option.none := by
  unfold unwrapStep
  split
  · next d' hr' =>
    obtain rfl : d' = d := by
      have h := hr'.symm.trans hr
      injection h with h; injection h with h; injection h
    split
    · simp only [dif_neg hT]
    · rfl
  · rfl

/-- The operand of `unwrap` is not a user-defined value type. -/
theorem unwrapStep_notUdvt {σ : STy} (dx : TypedV2 Γ x σ) (hσ : ∀ T', σ ≠ .udvt T') :
    unwrapStep Γ T x (Option.some ⟨σ, dx⟩) = Option.none := by
  unfold unwrapStep
  split
  · split
    · split
      · next h => cases h; exact absurd rfl (hσ _)
      · rfl
    · rfl
  · rfl

end

/-! ## The inferer on conversions -/

section
variable {T : String} {x : Syn .expr} {d : Decl} {el : Elem}

theorem infer_wrap {σ : STy} {dx : TypedV2 Γ x σ} (hv : Typed.infer Γ (wrapE T x) = Option.none)
    (hr : Γ.resolve T = Option.some (.decls [d])) (hl : d.underlying? = Option.some el)
    (hx : TypedV2.infer Γ x = Option.some ⟨σ, dx⟩)
    (hi : σ.implicit Γ.isBase Γ.mapFree (el.ty .memory) = true) :
    TypedV2.infer Γ (wrapE T x) = Option.some ⟨.udvt ⟨d.scope, d.name⟩, .wrap hr hl dx hi⟩ := by
  rw [infer_wrapE, v1OrElse_none hv, hx, wrapStep_some hr hl dx hi]

theorem infer_wrap_refused {σ : STy} {dx : TypedV2 Γ x σ}
    (hv : Typed.infer Γ (wrapE T x) = Option.none)
    (hr : Γ.resolve T = Option.some (.decls [d])) (hl : d.underlying? = Option.some el)
    (hx : TypedV2.infer Γ x = Option.some ⟨σ, dx⟩)
    (hi : σ.implicit Γ.isBase Γ.mapFree (el.ty .memory) = false) :
    TypedV2.infer Γ (wrapE T x) = Option.none := by
  rw [infer_wrapE, v1OrElse_none hv, hx, wrapStep_refused hr hl dx hi]

theorem infer_unwrap {dx : TypedV2 Γ x (.udvt ⟨d.scope, d.name⟩)}
    (hv : Typed.infer Γ (unwrapE T x) = Option.none)
    (hr : Γ.resolve T = Option.some (.decls [d])) (hl : d.underlying? = Option.some el)
    (hx : TypedV2.infer Γ x = Option.some ⟨.udvt ⟨d.scope, d.name⟩, dx⟩) :
    TypedV2.infer Γ (unwrapE T x) = Option.some ⟨el.ty .memory, .unwrap hr hl dx⟩ := by
  rw [infer_unwrapE, v1OrElse_none hv, hx, unwrapStep_some hr hl dx]

theorem infer_unwrap_mismatch {T' : DeclName} {dx : TypedV2 Γ x (.udvt T')}
    (hv : Typed.infer Γ (unwrapE T x) = Option.none)
    (hr : Γ.resolve T = Option.some (.decls [d]))
    (hx : TypedV2.infer Γ x = Option.some ⟨.udvt T', dx⟩) (hT : T' ≠ ⟨d.scope, d.name⟩) :
    TypedV2.infer Γ (unwrapE T x) = Option.none := by
  rw [infer_unwrapE, v1OrElse_none hv, hx, unwrapStep_mismatch hr dx hT]

end

/-! ## Soundness against the v1 rules -/

/-- The derivation is a v1 derivation, up to parentheses. -/
def TypedV2.IsV1 : {e : Syn .expr} → {τ : STy} → TypedV2 Γ e τ → Prop
  | _, _, .v1 _ => True
  | _, _, .paren a => a.IsV1
  | _, _, .wrap _ _ _ _ => False
  | _, _, .unwrap _ _ _ => False

theorem TypedV2.hasType : {e : Syn .expr} → {τ : STy} → (t : TypedV2 Γ e τ) → t.IsV1 → HasType Γ e τ
  | _, _, .v1 d, _ => ⟨d⟩
  | _, _, .paren a, h => (a.hasType h).elim fun d => ⟨.paren d⟩
  | _, _, .wrap _ _ _ _, h => h.elim
  | _, _, .unwrap _ _ _, h => h.elim

/-- The child premise of the v1 rules applies: the conversion's operand is v1-typed. -/
def TypedV2.Flat : {e : Syn .expr} → {τ : STy} → TypedV2 Γ e τ → Prop
  | _, _, .v1 _ => True
  | _, _, .paren a => a.IsV1
  | _, _, .wrap _ _ x _ => x.IsV1
  | _, _, .unwrap _ _ x => x.IsV1

/-- **Soundness**: a v2 derivation whose conversion operand is v1-typed is a v1
typing or an instance of `UdvtTyped.wrap` / `UdvtTyped.unwrap`. -/
theorem TypedV2.sound (u : Syn .unit) :
    {e : Syn .expr} → {τ : STy} → (t : TypedV2 Γ e τ) → t.Flat → HasType Γ e τ ∨ UdvtTyped Γ u e τ
  | _, _, .v1 d, _ => .inl ⟨d⟩
  | _, _, .paren a, h => .inl ((TypedV2.paren a).hasType h)
  | _, _, .wrap hr hl x hi, h => .inr (.wrap hr hl (x.hasType h) hi)
  | _, _, .unwrap hr hl x, h => .inr (.unwrap hr hl (x.hasType h))

/-- The rule `UdvtTyped.wrap` is a v2 typing. -/
theorem HasTypeV2.of_udvt_wrap {u : Syn .unit} {T : String} {x : Syn .expr} {τ : STy}
    (h : UdvtTyped Γ u (wrapE T x) τ) : HasTypeV2 Γ (wrapE T x) τ := by
  generalize he : wrapE T x = e at h
  cases h with
  | binOp hk _ _ _ _ => subst he; cases hk
  | unOp hk _ _ _ _ => subst he; cases hk
  | wrap hr hl hx hi =>
    injection he with hf ha; injection hf with hf; injection hf with hf
    injection ha with ha; injection ha with _ ha
    subst ha
    exact .wrap hr hl (.of_v1 hx) hi
  | unwrap _ _ _ =>
    injection he with hf; injection hf with _ hm
    exact absurd hm (by decide)

/-- The rule `UdvtTyped.unwrap` is a v2 typing. -/
theorem HasTypeV2.of_udvt_unwrap {u : Syn .unit} {T : String} {x : Syn .expr} {τ : STy}
    (h : UdvtTyped Γ u (unwrapE T x) τ) : HasTypeV2 Γ (unwrapE T x) τ := by
  generalize he : unwrapE T x = e at h
  cases h with
  | binOp hk _ _ _ _ => subst he; cases hk
  | unOp hk _ _ _ _ => subst he; cases hk
  | wrap _ _ _ _ =>
    injection he with hf; injection hf with _ hm
    exact absurd hm (by decide)
  | unwrap hr hl hx =>
    injection he with hf ha; injection hf with hf; injection hf with hf
    injection ha with ha; injection ha with _ ha
    subst ha
    exact .unwrap hr hl (.of_v1 hx)

end Solidity.Source.InferV2
