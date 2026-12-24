import Solidity.Examples.Benchmark.Tokens.ERC20Capped
import Solidity.Examples.TotalSpecs.Support

/-! # OpenZeppelin 4.9.6 `ERC20Capped`: total specifications of `cap` and `_mint`

For the port `Examples/Benchmark/Tokens/ERC20Capped.lean`, whose `_mint` row stays as it is.

* `wrapped_credit`: an unchecked credit `old +% amt` is the port's two word cases.
* `cap_total`: `cap()` always returns `_cap` and changes no state variable.
* `mint_total`: `_mint` returns exactly where the account is not `0` and the supply plus the
  amount is a word at most the cap, and reverts elsewhere.
* `mint_obligation_valid`: the port's `mint_obligation`, its `assignable` clause included, is
  valid (`⊨ᶠ`). A derivation (`⊢`) is not given here.
* `two_mints`: two mints whose amounts fit under the cap together both return.
* `not_total_without_cap`: without the cap condition the specification is false.

No premise relates a balance to the supply, so the credit keeps both word cases. -/

namespace Solidity.Examples.TotalSpecs.ERC20Capped

open Solidity.Examples.Benchmark.Tokens.ERC20Capped
open scoped Scoped
local instance : InContract := ⟨ERC20Capped⟩

/-! ## The unchecked credit -/
section Credit

/-- `b +% a` on words: the sum where it fits, else what is left past the largest word. -/
theorem addW_cases (b a v : PrimTy.uint.Denote) :
    BinOp.addW.evalT (p := .uint) rfl b a = some v ↔
      (b.val ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935 - a.val →
        v.val = b.val + a.val) ∧
      (b.val > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - a.val →
        v.val = b.val -
          (115792089237316195423570985008687907853269984665640564039457584007913129639935 - a.val) - 1) := by
  have hb := of_decide_eq_true b.2
  have ha := of_decide_eq_true a.2
  have hv := of_decide_eq_true v.2
  have hr : PrimTy.uint.inRange ((b.val + a.val) % Semantics.uintBound) = true :=
    Decide.wrap_inRange _
  have e : BinOp.addW.evalT (p := .uint) rfl b a = some ⟨_, hr⟩ := dif_pos hr
  rw [e, Option.some.injEq, Subtype.ext_iff]
  simp only [CloseS.uintBound_eq] at *
  omega

variable {C : Contract} {Γ : Ctx}

/-- `a op b` on words, as a term. -/
abbrev wordOp (op : BinOp) (a b : Tm C Γ (.val .uint)) (h : op.accepts .uint = true := by rfl) :
    Tm C Γ (.val (op.ret .uint)) := .app2 (.binop op h) a b

/-- The two word cases of the port's `ensures` for `new`, `old` credited by `amt`. -/
abbrev creditCases (new old amt : Tm C Γ (.val .uint)) (max one : PrimTy.uint.Denote) : Fml C Γ :=
  let room := wordOp .sub (.app0 (.lit max)) amt
  .and (.imp (.eq (p := .bool) (wordOp .le old room) (.app0 (.lit true)))
      (.eq new (wordOp .add old amt)))
    (.imp (.eq (p := .bool) (wordOp .gt old room) (.app0 (.lit true)))
      (.eq new (wordOp .sub (wordOp .sub old room) (.app0 (.lit one)))))

/-- **The wrapped credit is the two word cases**, for terms that always return. -/
theorem wrapped_credit {new old amt : Tm C Γ (.val .uint)} {max one : PrimTy.uint.Denote}
    (σ : State C Γ) (hn : (new.agreeB && new.totB) = true) (ho : (old.agreeB && old.totB) = true)
    (ha : (amt.agreeB && amt.totB) = true)
    (hm : max.val = 115792089237316195423570985008687907853269984665640564039457584007913129639935)
    (h1 : one.val = 1) :
    holds σ (.eq new (wordOp .addW old amt)) ↔ holds σ (creditCases new old amt max one) := by
  simp only [Bool.and_eq_true] at hn ho ha
  obtain ⟨v, hv⟩ := Tm.totB_total hn.2 σ
  obtain ⟨b, hb⟩ := Tm.totB_total ho.2 σ
  obtain ⟨a, ha'⟩ := Tm.totB_total ha.2 σ
  simp only [creditCases, CloseS.holds_and, CloseS.holds_imp]
  rw [holds_eq_of_agree hn.1 (by simp [Tm.agreeB, Op2.agreesB, ho, ha]),
    holds_eq_of_agree (by simp [Tm.agreeB, Op2.agreesB, Op0.agreesB, ho, ha]) (by rfl),
    holds_eq_of_agree hn.1 (by simp [Tm.agreeB, Op2.agreesB, ho, ha]),
    holds_eq_of_agree (by simp [Tm.agreeB, Op2.agreesB, Op0.agreesB, ho, ha]) (by rfl),
    holds_eq_of_agree hn.1 (by simp [Tm.agreeB, Op2.agreesB, Op0.agreesB, ho, ha])]
  have ev {op : BinOp} {h : op.accepts .uint = true} {s t : Tm C Γ (.val .uint)} {x : PrimTy.uint.Denote}
      (hs : s.eval σ = some x) (hop : op.shortT x = none) :
      (wordOp op s t h).eval σ = (t.eval σ).bind (op.evalT h x) := by
    show Option.bind (s.eval σ) (fun a => binopT op h a (t.eval σ)) = _
    rw [hs]; show binopT op h x _ = _; unfold binopT; rw [hop]
  have fits {n : Int} (hn : 0 ≤ n ∧ n < Semantics.uintBound) :
      PrimTy.uint.ofInt? n = some ⟨n, decide_eq_true hn⟩ := dif_pos _
  have hb' := of_decide_eq_true b.2
  have ha'' := of_decide_eq_true a.2
  simp only [Semantics.uintBound] at hb' ha'' fits
  have room : (wordOp .sub (.app0 (.lit max)) amt).eval σ = some ⟨max.val - a.val, decide_eq_true (by omega)⟩ := by
    rw [ev (x := max) rfl rfl, ha']; exact fits (by omega)
  rw [ev hb rfl, ev hb rfl, ev hb rfl, ev hb rfl, room, ha', hv, eq_comm]
  have val {n : Int} (hn) : some v = some (⟨n, hn⟩ : PrimTy.uint.Denote) ↔ v.val = n := by
    rw [Option.some.injEq, Subtype.ext_iff]
  refine (addW_cases b a v).trans (and_congr (imp_congr_ctx ?_ fun h => ?_) (imp_congr_ctx ?_ fun h => ?_))
  · show _ ↔ some (decide (b.val ≤ max.val - a.val)) = some true
    rw [hm, Option.some.injEq, decide_eq_true_eq]
  · replace h : b.val ≤ max.val - a.val := of_decide_eq_true (Option.some.inj h)
    show _ ↔ some v = PrimTy.uint.ofInt? (b.val + a.val)
    rw [fits (by omega), val]
  · show _ ↔ some (decide (max.val - a.val < b.val)) = some true
    rw [hm, Option.some.injEq, decide_eq_true_eq]
  · replace h : max.val - a.val < b.val := of_decide_eq_true (Option.some.inj h)
    have hd : 0 ≤ b.val - (max.val - a.val) ∧ b.val - (max.val - a.val) < ((2 ^ 256 : Nat) : Int) := by omega
    have rest : (wordOp .sub old (wordOp .sub (.app0 (.lit max)) amt)).eval σ =
        some ⟨b.val - (max.val - a.val), decide_eq_true hd⟩ := by
      rw [ev hb rfl, room]; exact fits hd
    rw [ev rest rfl]
    show _ ↔ some v = PrimTy.uint.ofInt? (b.val - (max.val - a.val) - one.val)
    rw [fits (by omega), val, hm, h1]

end Credit

/-! ## The specifications -/

def capCall : Fml ERC20Capped [] := dl!{ [ c = cap(); ] true }
def mintCall : Fml ERC20Capped [] := dl!{ [ _mint(account, amount); ] true }

/-- `requires true; ensures \result == _cap; assignable \nothing;` of `cap()`. -/
theorem cap_total :
    TotalSpec (call_part% 1 capCall) (call_part% 2 capCall) cdlIn![]{ true }
      cdlIn![old, oldNet, uint r]{ r = find(storage, _cap) }
      cdlIn![old, oldNet, uint r]{
        find(storage, _cap) = find(old, _cap) ∧ find(storage, _totalSupply) = find(old, _totalSupply) ∧
          (∀ uint k; find(storage, _balances[k]) = find(old, _balances[k])) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 capCall) ?_ ?_ <;> (sol_symex; sol_close)

section RevertOnly
variable {C : Contract} {Γ Γ₁ Γ' : Ctx}

/-- A call of a body that halts only by a revert halts only by a revert. -/
theorem call_revertOnly {rs ps Γf : Ctx} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} (h : ∀ τ, (Prog.run τ body).RevertOnly) (σ : State C Γ) :
    (Stmt.run σ (.call f args ret body)).RevertOnly :=
  (Args.evalT_revertOnly σ args).bind fun _ => TRes.RevertOnly.bind (h _) fun _ => .ok _

theorem cons_revertOnly {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ'} (hs : ∀ σ, (s.run σ).RevertOnly)
    (hP : ∀ σ, (Prog.run σ P).RevertOnly) (σ : State C Γ) : (Prog.run σ (.cons s P)).RevertOnly := by
  show (TRun.seq s.runR P.runR σ).RevertOnly
  have hs : (s.runR σ).RevertOnly := hs σ
  unfold TRun.seq
  revert hs
  cases s.runR σ with
  | ok o => exact fun _ => TRes.RevertOnly.map' (hP o.st) _
  | error e => intro hs _ he; cases he; exact hs _ rfl
end RevertOnly

/-- `_mint`'s body halts only by a revert (`Prog.revOnly` admits no call or declaration). -/
theorem mint_revertOnly : ∀ σ, (Prog.run σ (call_part% 2 mintCall)).RevertOnly := by
  refine cons_revertOnly (fun _ => .ok _) (cons_revertOnly (call_revertOnly (Prog.run_revertOnly _ rfl))
    (cons_revertOnly (fun σ => Stmt.run_revertOnly _ rfl σ) (cons_revertOnly
      (fun σ => Stmt.run_revertOnly _ rfl σ) (cons_revertOnly (fun σ => Stmt.run_revertOnly _ rfl σ)
        (cons_revertOnly (fun σ => ?_) fun _ => .ok _)))))
  exact (Src.valueT_revertOnly σ _).bind fun _ => (Loc.resolveT_revertOnly σ _).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => .ok _

/-- `_mint` where `requires` holds, its credit wrapped. -/
theorem mint_normal :
    FunContract (call_part% 1 mintCall) (call_part% 2 mintCall)
      cdlIn![uint se1, uint se2]{
        se1 != 0 ∧ se2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - _totalSupply ∧
          _totalSupply + se2 <= _cap }
      (.and cdlIn![uint se1, uint se2, old, oldNet]{
        (se1 != 0 ∧ find(storage, _totalSupply) = find(old, _totalSupply) + se2 ∧
          find(storage, _totalSupply) <= find(storage, _cap)) ∧
        find(storage, _balances[se1]) = find(old, _balances[se1]) +% se2 }
        cdlIn![uint se1, uint se2, old, oldNet]{
        find(storage, _cap) = find(old, _cap) ∧
          (∀ uint k; (k != se1 → find(storage, _balances[k]) = find(old, _balances[k]))) }) .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 mintCall) ?_
  sol_symex; sol_merge; sol_close

/-- `_mint` where `requires` fails: no run returns. -/
theorem mint_fails :
    FunContract (call_part% 1 mintCall) (call_part% 2 mintCall)
      (.not cdlIn![uint se1, uint se2]{
        se1 != 0 ∧ se2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - _totalSupply ∧
          _totalSupply + se2 <= _cap })
      .ff .box := by
  refine FunContract.ofValid' (args := call_part% 0 mintCall) ?_
  sol_symex; sol_merge; sol_close

/-- **`_mint(account, amount)`**: `requires` the account is not `0` and `_totalSupply + amount`
is a word at most `_cap`; `ensures` is the port's; `assignable _totalSupply, _balances[account]`. -/
theorem mint_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 mintCall)
      cdlIn![uint se1, uint se2]{
        se1 != 0 ∧ se2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - _totalSupply ∧
          _totalSupply + se2 <= _cap }
      cdlIn![uint se1, uint se2, old, oldNet]{
        (se1 != 0 ∧ find(storage, _totalSupply) = find(old, _totalSupply) + se2 ∧
          find(storage, _totalSupply) <= find(storage, _cap)) ∧
        (find(old, _balances[se1]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
          find(storage, _balances[se1]) = find(old, _balances[se1]) + se2) ∧
        (find(old, _balances[se1]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
          find(storage, _balances[se1]) = find(old, _balances[se1]) -
            (115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2) - 1) }
      cdlIn![uint se1, uint se2, old, oldNet]{
        find(storage, _cap) = find(old, _cap) ∧
          (∀ uint k; (k != se1 → find(storage, _balances[k]) = find(old, _balances[k]))) } := by
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
  · have h := mint_normal σ hσ
    exact Modality.afterRunTR_imp h fun _ h =>
      ⟨⟨h.1.1, (wrapped_credit _ rfl rfl rfl rfl rfl).1 h.1.2⟩, h.2⟩
  · have h := mint_fails σ hσ
    have hr := mint_revertOnly ((call_part% 1 mintCall).enterT σ).st
    show ∃ e, Prog.run ((call_part% 1 mintCall).enterT σ).st (call_part% 2 mintCall) = .error e ∧ _
    revert h hr
    cases Prog.run _ (call_part% 2 mintCall) with
    | ok o => exact fun h _ => absurd trivial h.1
    | error e => exact fun _ hr => ⟨e, rfl, .inl (hr e rfl)⟩

/-! ## The port's obligation -/

/-- `{ old := storage }` lands on the state with the storage pushed. -/
theorem lands_old {C : Contract} {Γ : Ctx} {x : Var} {σ : State C Γ} {φ : Fml C (.old :: Γ)}
    (h : holds (σ.push (t := .old) σ.storage) φ) :
    holds σ (.upd .box (Upd.nil.decl x (.store (.app0 .storage))) φ) :=
  Upd.afterT_introX (fun h => nomatch h) fun _ _ hL => by
    rwa [Upd.Lands.eq hL (g' := σ.globG) (σ'' := σ.push (t := .old) σ.storage)
      ⟨rfl, rfl, fun i => by cases i <;> rfl⟩]

/-- The same for the snapshots a call takes; the converse of `holds_snapOld`. -/
theorem lands_snapOld {C : Contract} {Γ : Ctx} {σ : State C Γ} {φ : Fml C (Olds ++ Γ)}
    (h : holds σ.snap φ) : holds σ (.upd .box snapOld φ) :=
  Upd.afterT_introX (fun h => nomatch h) fun _ _ hL => by
    rwa [Upd.Lands.eq hL (g' := σ.globG) (σ'' := σ.snap)
      ⟨rfl, rfl, fun i => by cases i with | here => rfl | there i => cases i <;> rfl⟩]

/-- The converse of `holds_wkD`, where the formula weakens. -/
theorem holds_of_wkD {C : Contract} {Γ Δ : Ctx} {h : Thin Γ Δ} {φ : Fml C Γ} {σ : State C Δ}
    (hs : (φ.wkFO h).isSome = true) (hφ : holds σ (φ.wkD h)) : holds (σ.thin h) φ := by
  obtain ⟨φ', e⟩ := Option.isSome_iff_exists.1 hs
  rw [Fml.wkD, e] at hφ
  exact (holds_wkFO h φ e σ).1 hφ

/-- **The port's `mint_obligation`**, its `assignable` clause included, is valid: from `mint_total`
at the box. The two `ensures` are the same formulas of the callee's end state. -/
theorem mint_obligation_valid : ⊨ᶠ mint_obligation := by
  unfold mint_obligation
  have h := mint_total (Γ := [.old, .val .uint, .val .uint])
  total_contract .nonpayable (show TotalSpec (CallRet.rets .nil) _ _ _ _ from ⟨h.normal, h.revert⟩)
  · sol_symex; sol_merge; sol_close
  · intro σ a m _
    refine lands_old ⟨lands_snapOld fun st nt sb hens => ⟨?_, nofun⟩, nofun⟩
    have h' := holds_of_wkD rfl hens
    clear h hens
    show holds ((((σ.push (t := .val .uint) a).push (t := .val .uint) m).push (t := .old) σ.storage).havoc st nt sb) _
    change holds ((((σ.push (t := .val .uint) a).push (t := .val .uint) m).snap).havoc st nt sb) _ at h'
    exact ⟨⟨⟨h'.1.1.1, h'.1.1.2.1⟩, h'.1.1.2.2⟩, h'.1.2.1, h'.1.2.2, h'.2.1, h'.2.2⟩

/-! ## Two mints -/

/-- The part of `mint_total` a caller of several mints reads: the supply and the cap. -/
theorem mint_supply {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 mintCall)
      cdlIn![uint se1, uint se2]{
        se1 != 0 ∧ se2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - _totalSupply ∧
          _totalSupply + se2 <= _cap }
      cdlIn![uint se1, uint se2, old, oldNet]{
        find(storage, _totalSupply) = find(old, _totalSupply) + se2 }
      cdlIn![uint se1, uint se2, old, oldNet]{ find(storage, _cap) = find(old, _cap) } :=
  ⟨fun σ hσ => Modality.afterRunTR_imp (mint_total.normal σ hσ) fun _ h => ⟨h.1.1.2.1, h.2.1⟩,
    mint_total.revert⟩

/-- Two mints to nonzero accounts whose amounts fit under the cap together both return. -/
theorem two_mints : ⊨ᶠ dl!{ (a != 0 ∧ b != 0 ∧
    x <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - _totalSupply ∧
    y <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - _totalSupply - x ∧
    _totalSupply + x + y <= _cap) → ⟨ _mint(a, x); _mint(b, y); ⟩ true } := by
  total_contract .nonpayable mint_supply
  · sol_symex; sol_merge; sol_close
  · iterate 5 sol_step
    total_contract .nonpayable mint_supply
    all_goals (sol_symex; sol_merge; sol_close)

/-! ## Control: the cap condition is needed -/

/-- `_cap = _totalSupply = 5`. -/
def capped : Storage ERC20Capped :=
  (((Storage.init ERC20Capped).save (.ofRoot "_cap" rfl) (.prim ⟨5, by decide⟩)).bind
    (·.save (.ofRoot "_totalSupply" rfl) (.prim ⟨5, by decide⟩))).getD (Storage.init _)

/-- `_mint(1, 1)` at the cap. -/
def atCap : State ERC20Capped [.val .uint, .val .uint] :=
  { storage := capped, H := [], heap := Heap.empty, env := (⟨1, by decide⟩, ⟨1, by decide⟩, ()) }

theorem atCap_reverts :
    Prog.run ((call_part% 1 mintCall).enterT atCap).st (call_part% 2 mintCall) = .error .revert := by
  have h : (match Prog.run ((call_part% 1 mintCall).enterT atCap).st (call_part% 2 mintCall) with
    | .error .revert => true | _ => false) = true := by decide +kernel
  split at h
  · assumption
  · cases h

/-- `mint_total` without `_totalSupply + amount <= _cap` is false: `atCap` meets the rest of
`requires`, and the body reverts there. -/
theorem not_total_without_cap :
    ¬ TotalSpec (call_part% 1 mintCall) (call_part% 2 mintCall)
      cdlIn![uint se1, uint se2]{
        se1 != 0 ∧ se2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - _totalSupply }
      cdlIn![uint se1, uint se2, old, oldNet]{
        (se1 != 0 ∧ find(storage, _totalSupply) = find(old, _totalSupply) + se2 ∧
          find(storage, _totalSupply) <= find(storage, _cap)) ∧
        (find(old, _balances[se1]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
          find(storage, _balances[se1]) = find(old, _balances[se1]) + se2) ∧
        (find(old, _balances[se1]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
          find(storage, _balances[se1]) = find(old, _balances[se1]) -
            (115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2) - 1) }
      cdlIn![uint se1, uint se2, old, oldNet]{
        find(storage, _cap) = find(old, _cap) ∧
          (∀ uint k; (k != se1 → find(storage, _balances[k]) = find(old, _balances[k]))) } := by
  refine TotalSpec.not_of_reverts atCap ⟨fun h => ?_, ?_⟩ ⟨_, atCap_reverts, .inl rfl⟩
  · exact absurd (Option.some.inj h) (by decide)
  · show Tm.denote _ _ = Tm.denote _ _
    decide +kernel

/-- info: 'Solidity.Examples.TotalSpecs.ERC20Capped.wrapped_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms wrapped_credit
/-- info: 'Solidity.Examples.TotalSpecs.ERC20Capped.cap_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cap_total
/-- info: 'Solidity.Examples.TotalSpecs.ERC20Capped.mint_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mint_total
/-- info: 'Solidity.Examples.TotalSpecs.ERC20Capped.mint_obligation_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mint_obligation_valid
/-- info: 'Solidity.Examples.TotalSpecs.ERC20Capped.two_mints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms two_mints
/-- info: 'Solidity.Examples.TotalSpecs.ERC20Capped.not_total_without_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_total_without_cap

end Solidity.Examples.TotalSpecs.ERC20Capped
