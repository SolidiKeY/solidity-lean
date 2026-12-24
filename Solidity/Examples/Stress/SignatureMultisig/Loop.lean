import Solidity.Examples.Stress.SignatureMultisig.Turn

/-!
# The signature loop
-/

namespace Solidity.SignatureMultisig
noncomputable section
set_option maxRecDepth 20000

theorem loop_shape : ∃ (Γ₁ : Ctx) (A : Prog Port (U :: B :: B :: B :: U :: []) Γ₁), ends A = true ∧
    checkBody = .cons (.declLocal .uint (.fresh "se" 470) (some (.mlen (.var v2 rfl) rfl)))
    (.cons (.ite (.binop .or rfl rfl (.binop .or rfl rfl
        (.binop (p := .uint) .lt rfl rfl (.simple (.local .here)) (.read (.root "threshold" rfl)))
        (.binop (p := .uint) .neB rfl rfl (.mlen (.var v2 rfl) rfl) (.simple (.local .here))))
        (.binop (p := .uint) .neB rfl rfl (.mlen (.var (.there .here) rfl) rfl) (.simple (.local .here)))) A .nil)
    (.cons (.declLocal .uint (.fresh "se" 471) (some (.simple (.lit 0 (by decide)))))
    (.cons (.declLocal .uint (.fresh "se" 472) (some (.simple (.lit 0 (by decide)))))
    (.cons (.loop .auto (.binop (p := .uint) .lt rfl rfl (.simple (.local .here)) (.simple (.local v2))) turn)
      .nil)))) := ⟨_, _, rfl, rfl⟩
end
end Solidity.SignatureMultisig

namespace Solidity.SignatureMultisig
noncomputable section
set_option maxRecDepth 20000

/-- `signers[j]` signed `digest` with `(v[j], r[j], s[j])`, `s`-low; the signers are owners and strictly
ascend above the zero address. -/
structure SignedBy (st : Storage Port) (digest : Int) (v r s : List Int)
    (signers : List PrimTy.uint.Denote) : Prop where
  signed : ∀ (j : Nat) a, signers[j]? = some a → ∃ vj rj sj : Int, v[j]? = some vj ∧ r[j]? = some rj ∧
    s[j]? = some sj ∧ sj ≤ halfOrder ∧ ecrecoverBytes (sigInput digest vj rj sj) = a
  owners : ∀ a ∈ signers, 0 < a.val ∧ IsOwner st a
  ascending : signers.Pairwise fun a b => a.val < b.val

theorem SignedBy.snoc {st : Storage Port} {d : Int} {v r s : List Int} {l : List PrimTy.uint.Denote}
    (h : SignedBy st d v r s l) {a : PrimTy.uint.Denote}
    (hs : ∃ vj rj sj : Int, v[l.length]? = some vj ∧ r[l.length]? = some rj ∧ s[l.length]? = some sj ∧
      sj ≤ halfOrder ∧ ecrecoverBytes (sigInput d vj rj sj) = a)
    (ho : IsOwner st a) (hp : 0 < a.val) (hl : ∀ b ∈ l, b.val < a.val) :
    SignedBy st d v r s (l ++ [a]) := by
  refine ⟨fun j b hj => ?_, fun b hb => ?_, ?_⟩
  · rcases Nat.lt_trichotomy j l.length with hlt | rfl | hgt
    · rw [List.getElem?_append_left hlt] at hj; exact h.signed j b hj
    · rw [List.getElem?_concat_length] at hj; cases hj; exact hs
    · rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
  · rcases List.mem_append.1 hb with hb | hb
    · exact h.owners b hb
    · cases List.mem_singleton.1 hb; exact ⟨hp, ho⟩
  · exact List.pairwise_append.2 ⟨h.ascending, List.pairwise_singleton _ _,
      fun b hb c hc => by cases List.mem_singleton.1 hc; exact hl b hb⟩

theorem uint_bounds (x : PrimTy.uint.Denote) : 0 ≤ x.val ∧ x.val < 2 ^ 256 := by
  have h := of_decide_eq_true x.2
  exact ⟨h.1, h.2⟩

theorem lt_eval {C : Contract} {Γ : Ctx} {σ : State C Γ} {i j : Idx Γ U} :
    Val.evalT σ (.binop (p := .uint) .lt rfl rfl (.simple (.local i)) (.simple (.local j))) =
      .ok (decide ((TEnv.get i σ.env : PrimTy.uint.Denote).val < (TEnv.get j σ.env : PrimTy.uint.Denote).val)) := rfl

/-- What holds at the head of each turn. -/
def LoopInv (σ : State Port Γturn) (vs rs ss : List Int) (τ : State Port Γturn) : Prop :=
  Kept σ (fun i => i) τ (fun i => i) ∧ ∃ l, SignedBy σ.storage (TEnv.get (.there v5) σ.env : PrimTy.uint.Denote).val vs rs ss l ∧
    (l.length : Int) = (TEnv.get .here τ.env : PrimTy.uint.Denote).val ∧
    (TEnv.get .here τ.env : PrimTy.uint.Denote).val ≤ (TEnv.get v2 σ.env : PrimTy.uint.Denote).val ∧
    ∀ a ∈ l, a.val ≤ (TEnv.get (.there .here) τ.env : PrimTy.uint.Denote).val

theorem LoopInv.turn {σ τ υ : State Port Γturn} {vs rs ss : List Int} (h : LoopInv σ vs rs ss τ)
    (hlt : (TEnv.get .here τ.env : PrimTy.uint.Denote).val < (TEnv.get v2 τ.env : PrimTy.uint.Denote).val)
    (ht : Turned τ υ (fun i => i) vs rs ss) : LoopInv σ vs rs ss υ := by
  obtain ⟨hk, l, hs, hi, hc, hp⟩ := h
  obtain ⟨hk', hn, ho, ha, hsig⟩ := ht
  have e₂ : TEnv.get v2 τ.env = TEnv.get v2 σ.env := hk.vals v2 (by decide)
  have e₆ : TEnv.get (.there v5) τ.env = TEnv.get (.there v5) σ.env := hk.vals (.there v5) (by decide)
  rw [e₂] at hlt
  rw [e₆, ← hi, Int.toNat_natCast] at hsig
  rw [hk.storage] at ho
  have hb := uint_bounds (TEnv.get v2 σ.env)
  have hb' := uint_bounds (TEnv.get .here τ.env)
  have hb'' := uint_bounds (TEnv.get (.there .here) τ.env)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hn
  refine ⟨hk.trans hk', l ++ [TEnv.get (.there .here) υ.env],
    hs.snoc hsig ho (Int.lt_of_le_of_lt hb''.1 ha) (fun b hb => Int.lt_of_le_of_lt (hp b hb) ha), ?_, ?_, ?_⟩
  · rw [List.length_append, hn, ← hi]; rfl
  · rw [hn]; omega
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact Int.le_of_lt (Int.lt_of_le_of_lt (hp b hb) ha)
    · cases List.mem_singleton.1 hb; exact Int.le_refl _

theorem loop_ok {σ : State Port Γturn} {o : Out Port σ.H Γturn}
    (h : Stmt.run σ (.loop .auto (.binop (p := .uint) .lt rfl rfl (.simple (.local .here)) (.simple (.local v2))) turn) = .ok o)
    {vs rs ss : List Int} (hv : Arr σ v5 vs)
    (hr : Arr σ (.there (.there (.there (.there .here)))) rs) (hs : Arr σ (.there v2) ss)
    (h0 : (TEnv.get .here σ.env : PrimTy.uint.Denote).val = 0) :
    o.st.storage = σ.storage ∧ ∃ l, SignedBy σ.storage (TEnv.get (.there v5) σ.env : PrimTy.uint.Denote).val vs rs ss l ∧
      (l.length : Int) = (TEnv.get v2 σ.env : PrimTy.uint.Denote).val := by
  rw [Stmt.run_loop] at h
  revert h
  refine TLoop.run_induct (P := fun o : Out Port σ.H Γturn => LoopInv σ vs rs ss o.st)
    (Q := fun r => r = .ok o → _) ?_ ?_ (fun h => nomatch h)
  · refine ⟨⟨rfl, fun _ _ => rfl, fun _ _ h => h⟩, [], ⟨fun j a h => (by simp at h), fun a h => (nomatch h), .nil⟩, ?_, ?_, fun a h => nomatch h⟩
    · exact h0.symm
    · rw [h0]; exact (uint_bounds _).1
  · intro τ hτ
    unfold TLoop.step
    dsimp only
    rw [lt_eval]
    by_cases hlt : (TEnv.get .here τ.st.env : PrimTy.uint.Denote).val < (TEnv.get v2 τ.st.env : PrimTy.uint.Denote).val
    · rw [decide_eq_true hlt]
      cases hb : Prog.run τ.st turn with
      | error e => intro h; cases h
      | ok o' =>
        exact hτ.turn hlt (turn_ok hb (hτ.1.arrs v5 _ hv) (hτ.1.arrs _ _ hr) (hτ.1.arrs _ _ hs))
    · rw [decide_eq_false hlt]
      intro h
      cases h
      obtain ⟨hk, l, hs, hi, hc, -⟩ := hτ
      have e₂ : TEnv.get v2 o.st.env = TEnv.get v2 σ.env := hk.vals v2 (by decide)
      rw [e₂] at hlt
      exact ⟨hk.storage, l, hs, by omega⟩
end
end Solidity.SignatureMultisig
