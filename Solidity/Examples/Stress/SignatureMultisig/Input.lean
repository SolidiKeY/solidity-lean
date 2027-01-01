import Solidity.Examples.Stress.SignatureMultisig.Writes

/-!
# What `ecrecover` hashes, and the head of a loop turn
-/

namespace Solidity.SignatureMultisig

noncomputable section

/-- The words of the array a memory reference names. -/
abbrev elems {H : HTy} (hp : Heap H) (r : HRef H bytesR) : List Int := MObj.words bytesR (hp.get r)

/-- The 128 bytes `ecrecover` hashes: digest, `v` as a `uint8`, `r` and `s`, each a big-endian word. -/
def sigInput (d v r s : Int) : List Int :=
  (List.range 128).map fun j => [d, v % 256, r, s].getD (j / 32) 0 / 2 ^ (248 - 8 * (j % 32)) % 256

/-- A byte value has no higher byte. -/
theorem emod_div_zero (v : Int) (n : Nat) (h : 8 ≤ n) : v % 256 / 2 ^ n % 256 = 0 := by
  have h2 : (256 : Int) ≤ 2 ^ n := by
    have h3 := Int.ofNat_le.2 (Nat.pow_le_pow_right (n := 2) (by decide) h)
    rw [Int.natCast_pow] at h3; simpa using h3
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]; rfl

/-- A buffer with the 97 written bytes holds the ABI words of `(d, v, r, s)`. -/
theorem sigInput_eq (l : List Int) (w : Nat → Int) (d v r s : Int) (hl : l.length = 128)
    (hw : w 0 = d ∧ w 1 = v ∧ w 2 = r ∧ w 3 = s)
    (h : ∀ j, j < 128 → l[j]? = if j ∈ ks then some (w (j / 32) / 2 ^ (248 - 8 * (j % 32)) % 256)
      else some 0) : l = sigInput d v r s := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 128
  · rw [h j hj, sigInput, List.getElem?_map, List.getElem?_range hj, Option.map_some]
    have hk : j ∈ ks ↔ (j < 32 ∨ 63 ≤ j) := by
      revert hj; revert j; decide
    have hc : j / 32 = 0 ∨ j / 32 = 1 ∨ j / 32 = 2 ∨ j / 32 = 3 := by omega
    rcases hc with hc | hc | hc | hc <;> rw [hc]
    · rw [if_pos (hk.2 (by omega))]; rfl
    · by_cases h63 : j = 63
      · subst h63; rw [if_pos (hk.2 (by omega))]
        show some (w 1 / 2 ^ 0 % 256) = some (w 1 % 256 / 2 ^ 0 % 256)
        simp
      · rw [if_neg (by rw [hk]; omega)]
        exact congrArg some (emod_div_zero _ _ (by omega)).symm
    · rw [if_pos (hk.2 (by omega))]; rfl
    · rw [if_pos (hk.2 (by omega))]; rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [sigInput]; omega)]

/-- `p x = y;` pushes the value of `y`. -/
theorem copy_inv {C : Contract} {Γ : Ctx} {σ : State C Γ} {p : PrimTy} {x : Var} {s : Simple C Γ p}
    {o : Out C σ.H (.val p :: Γ)} (h : Stmt.run σ (.declLocal p x (some (.simple s))) = .ok o) :
    o = ⟨σ.push (t := .val p) (s.evalT σ), List.prefix_refl _⟩ := by
  obtain ⟨v, hv, rfl⟩ := decl_inv h
  cases hv; rfl

/-- The state in which the inlined `ecrecover` starts: the turn's five locals pushed. -/
abbrev pushed (σ : State Port Γturn) (vi ri si : PrimTy.uint.Denote) :
    State Port (U :: U :: U :: U :: U :: Γturn) :=
  ((((σ.push (t := U) vi).push (t := U) ri).push (t := U) si).push (t := U)
    (PrimTy.ofLit .uint halfOrder (by decide))).push (t := U) si

/-- `x > y` is false: `x <= y`. -/
theorem gt_inv {x y : PrimTy.uint.Denote}
    (h : TRes.ofOpt (BinOp.evalT (p := .uint) .gt rfl x y) = .ok false) : x.val ≤ y.val := by
  have h := TRes.ofOpt_ok h
  have h : (some (decide (x.val > y.val)) : Option Bool) = some false := h
  simpa using h

/-- `x <= y` is false: `y < x`. -/
theorem le_inv {x y : PrimTy.uint.Denote}
    (h : TRes.ofOpt (BinOp.evalT (p := .uint) .le rfl x y) = .ok false) : y.val < x.val := by
  have h := TRes.ofOpt_ok h
  have h : (some (decide (x.val ≤ y.val)) : Option Bool) = some false := h
  simpa using h

/-- The head of a turn returns with `v[i]`, `r[i]` and a low `s[i]` read. -/
theorem head_ok {σ : State Port Γturn} {o : Out Port σ.H (inner (after 4 checkBody).2).2.1}
    (h : Prog.run σ turn = .ok o) {rv rr rs : HRef σ.H bytesR}
    (hv : TEnv.get v5 σ.env = some rv) (hr : TEnv.get (.there (.there (.there (.there .here)))) σ.env = some rr)
    (hs : TEnv.get (.there v2) σ.env = some rs) :
    ∃ (vi ri si : PrimTy.uint.Denote),
      let i := (TEnv.get .here σ.env : PrimTy.uint.Denote).val
      (elems σ.heap rv)[i.toNat]? = some vi.val ∧ (elems σ.heap rr)[i.toNat]? = some ri.val ∧
      (elems σ.heap rs)[i.toNat]? = some si.val ∧ si.val ≤ halfOrder ∧
      ∃ o' : Out Port σ.H _, Prog.run (pushed σ vi ri si) (after 6 turn).2 = .ok o' ∧ o.st = o'.st := by
  obtain ⟨_, A, hA, e⟩ := turn_head
  revert e
  generalize (after 6 turn).2 = P
  intro e
  rw [e] at h
  obtain ⟨o₁, h₁, p₁, h, q₁⟩ := run_cons_inv h
  obtain ⟨vi, hvi, rfl⟩ := decl_inv h₁
  obtain ⟨o₂, h₂, p₂, h, q₂⟩ := run_cons_inv h
  obtain ⟨ri, hri, rfl⟩ := decl_inv h₂
  obtain ⟨o₃, h₃, p₃, h, q₃⟩ := run_cons_inv h
  obtain ⟨si, hsi, rfl⟩ := decl_inv h₃
  obtain ⟨o₄, h₄, p₄, h, q₄⟩ := run_cons_inv h
  obtain rfl := copy_inv h₄
  obtain ⟨o₅, h₅, p₅, h, q₅⟩ := run_cons_inv h
  obtain rfl := copy_inv h₅
  obtain ⟨o₆, h₆, p₆, h, q₆⟩ := run_cons_inv h
  obtain ⟨hg, rfl⟩ := guard_inv hA h₆
  exact ⟨vi, ri, si, elem_inv hv hvi, elem_inv (σ := σ.push (t := U) vi) hr hri,
    elem_inv (σ := (σ.push (t := U) vi).push (t := U) ri) hs hsi, gt_inv hg, p₆, h,
    q₁.trans (q₂.trans (q₃.trans (q₄.trans (q₅.trans q₆))))⟩
end

end Solidity.SignatureMultisig

/-- info: 'Solidity.SignatureMultisig.sigInput_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SignatureMultisig.sigInput_eq

/-- info: 'Solidity.SignatureMultisig.head_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.SignatureMultisig.head_ok
