import Solidity.Source.Eval

/-! Laws of `convRV`, stated once. A proof that splits or simplifies the match of `convRV`
makes Lean store that matcher's equations and splitter (about 30 MB) in the proof's own module.
These proofs only reduce the match at known constructors, so neither this module nor a module
that rewrites with these laws stores them. -/
namespace Solidity.Source.ConvRVLaws
open EM
variable {E : Env} {Γ : RCtx}

/-- Conversion to the same type returns the value. -/
theorem of_eq (F : Fr) (n : Nat) {σ τ : STy} (h : σ = τ) (v : RVal E.layout σ) :
    convRV F n τ v = (pure (h ▸ v) : EM E Γ (RVal E.layout τ)) := by
  unfold convRV
  rw [dif_pos h]

/-- A rational constant converts by `constVal`. -/
theorem rational (F : Fr) (n : Nat) {q : Q} {τ : STy} (h : STy.rational q ≠ τ)
    (v : RVal E.layout (.rational q)) :
    convRV F n τ v =
      (do return .val (← lift (constVal q τ)) : EM E Γ (RVal E.layout τ)) := by
  unfold convRV
  rw [dif_neg h]
  cases v with
  | const => rfl
  | val x => cases x <;> contradiction

/-- A hex constant converts by `constVal`, except to fixed bytes. -/
theorem hexConst (F : Fr) (n : Nat) {q : Q} {len : Nat} {τ : STy} (h : STy.hexConst q len ≠ τ)
    (bytes : ∀ k hk, τ ≠ .fixedBytes k hk) (v : RVal E.layout (.hexConst q len)) :
    convRV F n τ v =
      (do return .val (← lift (constVal q τ)) : EM E Γ (RVal E.layout τ)) := by
  unfold convRV
  rw [dif_neg h]
  cases v with
  | hex => cases τ <;> first | rfl | exact absurd rfl (bytes _ _)
  | val x => cases x <;> contradiction

/-- A hex constant converts to fixed bytes without touching the state. -/
theorem hexConst_fixedBytes (F : Fr) (n : Nat) {q : Q} {len : Nat} (k : Nat)
    (hk : 1 ≤ k ∧ k ≤ 32) (v : RVal E.layout (.hexConst q len)) :
    convRV F n (.fixedBytes k hk) v =
      (pure (.val (mkBytes (n := k) (h := hk) (natBytes k q.toInt.toNat))) : EM E Γ _) := by
  cases v with
  | hex => rfl
  | val x => cases x <;> contradiction

/-- An integer converts to another type by `convVal`. -/
theorem int (F : Fr) (n : Nat) {t : IntTy} {τ : STy} (h : STy.int t ≠ τ)
    (v : Int) (range : t.lo ≤ v ∧ v ≤ t.hi) :
    convRV F n τ (.val (.int v range)) =
      (do return .val (← lift (convVal τ (.int v range))) : EM E Γ (RVal E.layout τ)) := by
  unfold convRV
  rw [dif_neg h]
  rfl

/-- A string literal converts to fixed bytes without touching the state. -/
theorem stringLit_fixedBytes (F : Fr) (n : Nat) {bs : List UInt8} (k : Nat)
    (hk : 1 ≤ k ∧ k ≤ 32) (v : RVal E.layout (.stringLit bs)) :
    convRV F n (.fixedBytes k hk) v =
      (pure (.val (mkBytes (n := k) (h := hk) bs)) : EM E Γ _) := by
  cases v with
  | strLit => rfl
  | val x => cases x <;> contradiction

/-- A string literal converts to `bytes memory` by one allocation. -/
theorem stringLit_bytes (F : Fr) (n : Nat) {bs : List UInt8} (v : RVal E.layout (.stringLit bs)) :
    convRV F n (.bytes .memory) v =
      (do return .val (← allocRef (Data.bytes (l := .memory) bs)) : EM E Γ _) := by
  cases v with
  | strLit => rfl
  | val x => cases x <;> contradiction

/-- A string literal converts to `string memory` by one allocation. -/
theorem stringLit_string (F : Fr) (n : Nat) {bs : List UInt8} (v : RVal E.layout (.stringLit bs)) :
    convRV F n (.string .memory) v =
      (do return .val (← allocRef (Data.string (l := .memory) bs)) : EM E Γ _) := by
  cases v with
  | strLit => rfl
  | val x => cases x <;> contradiction

/-- Case analysis on `convRV`: a property of all its branches holds of the conversion. Use it
in place of `split`; each branch carries what is known about the source type. -/
theorem cases {σ τ : STy} (P : EM E Γ (RVal E.layout τ) → Prop) (F : Fr) (n : Nat)
    (v : RVal E.layout σ)
    (value : ∀ w : RVal E.layout τ, P (pure w))
    (rational : ∀ q, σ = .rational q → σ ≠ τ → P (do return RVal.val (← lift (constVal q τ))))
    (hexConst : ∀ q len, σ = .hexConst q len → σ ≠ τ → (∀ k hk, τ ≠ .fixedBytes k hk) →
      P (do return RVal.val (← lift (constVal q τ))))
    (convert : ∀ x : Val E.layout σ, σ ≠ τ → σ.loc? = none →
      P (do return RVal.val (← lift (convVal τ x))))
    (literal : (∃ bs, σ = .stringLit bs) → ∀ x : Data E.layout τ,
      P (do return RVal.val (← allocRef x)))
    (load : σ.loc? = some .storage → ∀ p, P (do return RVal.val (← allocRef (← loadMem F n τ p))))
    (storage : σ.loc? = some .storage → ∀ p, P (do return RVal.val (← storRef τ p)))
    (calldata : σ.loc? = some .calldata → ∀ off len, P (cdToMem F τ off len))
    (stuck : ((∃ bs, σ = .stringLit bs) ∨ (∃ ts, σ = .tuple ts) ∨ σ.loc? = some .memory) →
      ∀ why, P (halt (.stuck why))) :
    P (convRV (Γ := Γ) F n τ v) := by
  by_cases same : σ = τ
  · rw [of_eq F n same]
    exact value _
  · unfold convRV
    rw [dif_neg same]
    cases v with
    | const q => exact rational q rfl same
    | hex q len =>
      cases τ with
      | fixedBytes k hk => exact value _
      | _ => exact hexConst q len rfl same (fun _ _ h => by cases h)
    | strLit bs =>
      cases τ with
      | bytes l => cases l <;> first | exact literal ⟨bs, rfl⟩ _ | exact stuck (.inl ⟨bs, rfl⟩) "implicit conversion"
      | string l => cases l <;> first | exact literal ⟨bs, rfl⟩ _ | exact stuck (.inl ⟨bs, rfl⟩) "implicit conversion"
      | fixedBytes k hk => exact value _
      | _ => exact stuck (.inl ⟨bs, rfl⟩) "implicit conversion"
    | tuple vs => exact stuck (.inr (.inl ⟨_, rfl⟩)) "implicit conversion"
    | val x =>
      cases x with
      | memRef h a =>
        have pointer : P (if h' : τ.loc? = some .memory then pure (.val (.memRef h' a))
            else halt (.stuck "memory to non-memory") : EM E Γ (RVal E.layout τ)) := by
          split
          · exact value _
          · exact stuck (.inr (.inr h)) _
        cases σ <;> first | exact pointer | cases h
      | storRef h p =>
        have pointer : P (if τ.loc? = some .memory
            then (do return .val (← allocRef (← loadMem F n τ p)))
            else (do return .val (← storRef τ p)) : EM E Γ (RVal E.layout τ)) := by
          split
          · exact load h p
          · exact storage h p
        cases σ <;> first | exact pointer | cases h
      | cdRef h off len => cases σ <;> first | exact calldata h off len | cases h
      | _ => exact convert _ same rfl

end Solidity.Source.ConvRVLaws
