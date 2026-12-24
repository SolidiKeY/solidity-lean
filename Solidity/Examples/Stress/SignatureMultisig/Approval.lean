import Solidity.Examples.Stress.SignatureMultisig.Frame
import Solidity.Calculus.TermLaws.Storage

/-!
# `_checkSignatures` approves only distinct owners' signatures
-/

namespace Solidity.SignatureMultisig
noncomputable section
set_option maxRecDepth 20000
abbrev digestBody := (inner (after 10 execBody).2).2.2
theorem digest_fresh : (freshP [] digestBody).isSome = true := by rfl

/-- The value `n` of the root variable `x`. -/
def Reads {C : Contract} (st : Storage C) {p : PrimTy} (r : SRef C (.prim p)) (n : p.Denote) : Prop :=
  ∃ v, st.find r = some v ∧ SVal.view v = n

theorem or_inv {C : Contract} {Γ : Ctx} {σ : State C Γ} {a b : Val C Γ .bool}
    (h : Val.evalT σ (.binop .or rfl rfl a b) = .ok false) : a.evalT σ = .ok false ∧ b.evalT σ = .ok false := by
  obtain ⟨x, hx, h⟩ := tbind_ok_inv h
  cases x with
  | true => cases h
  | false =>
    obtain ⟨y, hy, h⟩ := tbind_ok_inv h
    cases y with
    | true => cases h
    | false => exact ⟨hx, hy⟩

theorem cmp_inv {C : Contract} {Γ : Ctx} {σ : State C Γ} {op : BinOp} {hop hq} {a b : Val C Γ .uint} {c : Bool}
    (h : Val.evalT σ (.binop (p := .uint) (q := .bool) op hop hq a b) = .ok c)
    (hs : ∀ x : PrimTy.uint.Denote, op.shortT x = none) :
    ∃ x y, a.evalT σ = .ok x ∧ b.evalT σ = .ok y ∧ hq ▸ TRes.ofOpt (op.evalT hop x y) = (Except.ok c : TRes PrimTy.bool.Denote) := by
  obtain ⟨x, hx, h⟩ := tbind_ok_inv h
  rw [hs x] at h
  obtain ⟨y, hy, h⟩ := tbind_ok_inv h
  exact ⟨x, y, hx, hy, h⟩

theorem root_inv {C : Contract} {Γ : Ctx} {σ : State C Γ} {p : PrimTy} {x : Name} {hx} {n : p.Denote}
    (h : Val.evalT σ (.read (.root x hx)) = .ok n) : Reads σ.storage (SRef.ofRoot x hx) n := by
  obtain ⟨r, hr, h⟩ := tbind_ok_inv h
  cases hr
  obtain ⟨v, hv, h⟩ := tbind_ok_inv h
  exact ⟨v, TRes.ofOpt_ok hv, Except.ok.inj h⟩

theorem mlen_inv {C : Contract} {Γ : Ctx} {σ : State C Γ} {i : Idx Γ B} {hm} {n : PrimTy.uint.Denote}
    {l : List Int} (hl : Arr σ i l) (h : Val.evalT σ (.mlen (.var i hm) rfl) = .ok n) : n.val = l.length := by
  obtain ⟨r, hr, rfl⟩ := hl
  simp only [Val.evalT, MPath.mvalT, hr, bind, Except.bind, pure, Except.pure] at h
  cases h
  simp only [elems, MObj.words, List.length_map]
  show ((MObj.elems .dyn (σ.heap.get r)).length : Int) = _
  rw [MObj.elems_dyn]

end
end Solidity.SignatureMultisig

namespace Solidity.SignatureMultisig
noncomputable section
set_option maxRecDepth 20000

theorem run_val {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {p : PrimTy} {x : Var} {e : Val C Γ p}
    {P : Prog C (.val p :: Γ) Δ} {o : Out C σ.H Δ} (h : Prog.run σ (.cons (.declLocal p x (some e)) P) = .ok o) :
    ∃ v, e.evalT σ = .ok v ∧ ∃ o' : Out C (σ.push (t := .val p) v).H Δ,
      Prog.run (σ.push (t := .val p) v) P = .ok o' ∧ o.st = o'.st := by
  obtain ⟨o₁, h₁, p₁, h, q⟩ := run_cons_inv h
  obtain ⟨v, hv, rfl⟩ := decl_inv h₁
  exact ⟨v, hv, p₁, h, q⟩

/-- `count < threshold || r.length != count || s.length != count`. -/
abbrev countGuard : Val Port [U, B, B, B, U] .bool := .binop .or rfl rfl (.binop .or rfl rfl
  (.binop (p := .uint) .lt rfl rfl (.simple (.local .here)) (.read (.root "threshold" rfl)))
  (.binop (p := .uint) .neB rfl rfl (.mlen (.var v2 rfl) rfl) (.simple (.local .here))))
  (.binop (p := .uint) .neB rfl rfl (.mlen (.var (.there .here) rfl) rfl) (.simple (.local .here)))

theorem count_ok {σ : State Port [U, B, B, B, U]} (h : countGuard.evalT σ = .ok false) {rs ss : List Int}
    (hr : Arr σ v2 rs) (hs : Arr σ (.there .here) ss) :
    ∃ t, Reads σ.storage (SRef.ofRoot "threshold" rfl) t ∧
      t.val ≤ (TEnv.get .here σ.env : PrimTy.uint.Denote).val ∧
      (rs.length : Int) = (TEnv.get .here σ.env : PrimTy.uint.Denote).val ∧
      (ss.length : Int) = (TEnv.get .here σ.env : PrimTy.uint.Denote).val := by
  obtain ⟨h, h₃⟩ := or_inv h
  obtain ⟨h₁, h₂⟩ := or_inv h
  obtain ⟨x, t, hx, ht, h₁⟩ := cmp_inv h₁ fun _ => rfl
  obtain ⟨a, b, ha, hb, h₂⟩ := cmp_inv h₂ fun _ => rfl
  obtain ⟨c, d, hc, hd, h₃⟩ := cmp_inv h₃ fun _ => rfl
  cases hx; cases hb; cases hd
  have h₁ : (some (decide ((TEnv.get .here σ.env : PrimTy.uint.Denote).val < t.val)) : Option Bool) = some false := TRes.ofOpt_ok h₁
  have h₂ : (some (!decide (a.val = (TEnv.get .here σ.env : PrimTy.uint.Denote).val)) : Option Bool) = some false := TRes.ofOpt_ok h₂
  have h₃ : (some (!decide (c.val = (TEnv.get .here σ.env : PrimTy.uint.Denote).val)) : Option Bool) = some false := TRes.ofOpt_ok h₃
  rw [mlen_inv hr ha] at h₂
  rw [mlen_inv hs hc] at h₃
  exact ⟨t, root_inv ht, by simpa using h₁, by simpa using h₂, by simpa using h₃⟩

/-- At least `threshold` signers, one per entry of `v`, `r` and `s`, signed `digest`. -/
def Approved (st : Storage Port) (digest : Int) (v r s : List Int) (signers : List PrimTy.uint.Denote) : Prop :=
  (∃ t, Reads st (SRef.ofRoot "threshold" rfl) t ∧ t.val ≤ signers.length) ∧ v.length = signers.length ∧
  r.length = signers.length ∧ s.length = signers.length ∧ SignedBy st digest v r s signers

/-- **`_checkSignatures` returned**: at least `threshold` owners signed the digest. -/
theorem check_ok {σ : State Port [B, B, B, U]} {o : Out Port σ.H Γturn} (h : Prog.run σ checkBody = .ok o)
    {vs rs ss : List Int} (hv : Arr σ v2 vs) (hr : Arr σ (.there .here) rs) (hs : Arr σ .here ss) :
    o.st.storage = σ.storage ∧
      ∃ l, Approved σ.storage (TEnv.get (.there v2) σ.env : PrimTy.uint.Denote).val vs rs ss l := by
  obtain ⟨Γ₁, A, hA, e⟩ := loop_shape
  rw [e] at h
  obtain ⟨n, hn, p₁, h, q₁⟩ := run_val h
  obtain ⟨g, p₂, h, q₂⟩ := run_guard hA h
  obtain ⟨p₃, h, q₃⟩ := run_copy h
  obtain ⟨p₄, h, q₄⟩ := run_copy h
  obtain ⟨p₅, h₅, p₆, h₆, q₅⟩ := run_cons_inv h
  cases h₆
  obtain ⟨t, ht, h₁, h₂, h₃⟩ := count_ok g hr hs
  obtain ⟨hst, l, hl, hlen⟩ := loop_ok h₅ hv hr hs rfl
  have hlv := mlen_inv hv hn
  rw [q₁.trans (q₂.trans (q₃.trans (q₄.trans q₅)))]
  change t.val ≤ n.val at h₁
  change _ = n.val at h₂ h₃ hlen
  exact ⟨hst, l, ⟨t, ht, by omega⟩, by omega, by omega, by omega, hl⟩
end
end Solidity.SignatureMultisig
