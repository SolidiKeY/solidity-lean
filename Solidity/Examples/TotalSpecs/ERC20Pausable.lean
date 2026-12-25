import Solidity.Calculus.ReadRealization
import Solidity.Examples.Benchmark.Tokens.ERC20Pausable
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the pausable token

`_pause`, `_unpause` and `transfer` of `Examples/Benchmark/Tokens/ERC20Pausable.lean`: where
`requires` holds the call returns with `ensures` and the frame (exhaustion aside), otherwise it reverts.  The credit
of `transfer` is unchecked.  Its wrap is a case of `ensures`, not a cause of revert, and nothing
here says it cannot happen: that needs a bound on the supply.

`sol_symex; sol_close` closes `_pause`, `_unpause` and the uses.  It does not close `transfer`
(recursion depth, then heartbeats, in `sol_close`'s evaluation of the leaf), so its run is
computed statement by statement (`Returns`, `Reverts`), and the one leaf `sol_derive` leaves of
each port obligation, `_transfer`'s and `transfer`'s, is walked update by update (`walk`).
-/
namespace Solidity.Examples.TotalSpecs.ERC20Pausable

open Solidity.Examples.Benchmark.Tokens.ERC20Pausable
open Solidity.ReadRealization (Ref)
open scoped Scoped

/-! ## Storage and words -/

private abbrev Word := PrimTy.uint.Denote

/-- `_paused`. -/
private def flag : Ref ERC20Pausable := ⟨.bool, SRef.ofRoot "_paused" rfl, .nil⟩

private def balS (k : Word) : SRef ERC20Pausable (.prim .uint) :=
  SRef.index (R := .mapping .uint (.prim .uint)) (SRef.ofRoot "_balances" rfl) .map k

/-- `_balances[k]`. -/
private def bal (k : Word) : Ref ERC20Pausable := ⟨.uint, balS k, by
  show (Path.append .nil (Path.index .map k)).Declared
  rw [Path.index_map]; exact .append .nil (.key k .nil)⟩

private theorem flag_ne (k : Word) : bal k ≠ flag := fun e =>
  absurd (show "_balances" = "_paused" from congrArg (fun r => r.ref.root) e) (by decide)
private theorem bal_ne {h t : Word} (n : h ≠ t) : bal h ≠ bal t := by
  intro e
  have e : balS h = balS t := by injection e
  simp only [balS, SRef.index, SRef.append, Path.index_map, SRef.ofRoot, Path.append_nil] at e
  cases e
  exact n rfl

/-- `n` modulo `2^256`, the word `unchecked` arithmetic leaves. -/
private def wrap (n : Int) : Word := ⟨n % Semantics.uintBound, by
  simp only [PrimTy.inRange, decide_eq_true_eq]
  exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩⟩
private theorem ofInt_wrap (n : Int) :
    PrimTy.uint.ofInt? (n % Semantics.uintBound) = some (wrap n) := dif_pos (wrap n).2
private theorem range (w : Word) : 0 ≤ w.val ∧ w.val < Semantics.uintBound :=
  of_decide_eq_true w.2
private theorem wrap_val {n : Int} (h : 0 ≤ n ∧ n < Semantics.uintBound) : (wrap n).val = n :=
  Int.emod_eq_of_lt h.1 h.2
private theorem ofInt_some {n : Int} (h : 0 ≤ n ∧ n < Semantics.uintBound) :
    PrimTy.uint.ofInt? n = some (wrap n) := by
  rw [← ofInt_wrap, Int.emod_eq_of_lt h.1 h.2]

/-- The storage after `_balances[h] -%= a; _balances[t] +%= a;`. -/
private def moved (st : Storage ERC20Pausable) (h t a : Word) : Storage ERC20Pausable :=
  let st' := (bal h).write (wrap (((bal h).read st).val - a.val)) st
  (bal t).write (wrap (((bal t).read st').val + a.val)) st'

/-- The word `_balances[k]` as a formula reads it. -/
private abbrev obsB (st : Storage ERC20Pausable) (k : Word) : Word := st.obs.word (.ref (bal k).ref)
private abbrev obsF (st : Storage ERC20Pausable) : Bool := st.obs.word (.ref flag.ref)
private abbrev maxW : Word := PrimTy.ofLit .uint
  115792089237316195423570985008687907853269984665640564039457584007913129639935 rfl

/-- The effect clauses of the port, as formulas read them: the debit, the
credit in range and past it, a self-transfer, the flag and the other
balances. -/
private def Effect (st st' : Storage ERC20Pausable) (h t a : Word) : Prop :=
  (¬ some h = some t → some (obsB st' h) = binopT .sub rfl (obsB st h) (some a)) ∧
  (¬ some h = some t ∧ binopT .le rfl (obsB st t) (binopT .sub rfl maxW (some a)) = some true →
    some (obsB st' t) = binopT .add rfl (obsB st t) (some a)) ∧
  (¬ some h = some t ∧ binopT .gt rfl (obsB st t) (binopT .sub rfl maxW (some a)) = some true →
    some (obsB st' t) = (binopT .sub rfl (obsB st t) (binopT .sub rfl maxW (some a))).bind
      fun x => binopT .sub rfl x (some (PrimTy.ofLit .uint 1 rfl))) ∧
  (some h = some t → some (obsB st' t) = some (obsB st t)) ∧
  some (st'.obs.word (.ref flag.ref)) = some (st.obs.word (.ref flag.ref)) ∧
  ∀ k : Word, ¬ some k = some h → ¬ some k = some t → some (obsB st' k) = some (obsB st k)
private theorem effect_moved (st : Storage ERC20Pausable) (h t a : Word)
    (hf : a.val ≤ ((bal h).read st).val) : Effect st (moved st h t a) h t a := by
  have ra := range a; have rh := range ((bal h).read st); have rt := range ((bal t).read st)
  have hB : Semantics.uintBound = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := rfl
  have hM : maxW.val = 115792089237316195423570985008687907853269984665640564039457584007913129639935 := rfl
  have hsub : ∀ x y : Word, binopT .sub rfl x (some y) = PrimTy.uint.ofInt? (x.val - y.val) := fun _ _ => rfl
  have hadd : ∀ x y : Word, binopT .add rfl x (some y) = PrimTy.uint.ofInt? (x.val + y.val) := fun _ _ => rfl
  have hr : ∀ (s : Storage ERC20Pausable) k, obsB s k = (bal k).read s := fun s k => (bal k).obs_read s
  have hd : (wrap (((bal h).read st).val - a.val)).val = ((bal h).read st).val - a.val := wrap_val ⟨by omega, by omega⟩
  have hc : binopT .sub rfl maxW (some a) = some (wrap (maxW.val - a.val)) := by rw [hsub]; exact ofInt_some ⟨by omega, by omega⟩
  have hcv : (wrap (maxW.val - a.val)).val = maxW.val - a.val := wrap_val ⟨by omega, by omega⟩
  have hto : h ≠ t → (bal t).read (moved st h t a) = wrap (((bal t).read st).val + a.val) := fun n => by
    unfold moved; rw [Ref.read_write, Ref.read_write_ne (bal_ne n)]
  simp only [Effect, hr, hc, Option.some.injEq]
  refine ⟨fun n => ?_, fun ⟨n, hl⟩ => ?_, fun ⟨n, hl⟩ => ?_, ?_, ?_, fun k n₁ n₂ => ?_⟩
  · rw [hsub, ofInt_some ⟨by omega, by omega⟩]; unfold moved
    rw [Ref.read_write_ne (bal_ne (Ne.symm n)), Ref.read_write]
  · have hl : _ ≤ (wrap _).val := of_decide_eq_true (Option.some.inj hl)
    rw [hcv] at hl; rw [hadd, ofInt_some ⟨by omega, by omega⟩, hto n]
  · have hl : (wrap _).val < _ := of_decide_eq_true (Option.some.inj hl)
    rw [hcv] at hl
    rw [hsub, ofInt_some ⟨by omega, by omega⟩, Option.bind_some, hsub, wrap_val ⟨by omega, by omega⟩, hcv,
      show (PrimTy.ofLit .uint 1 rfl : Word).val = 1 from rfl, ofInt_some ⟨by omega, by omega⟩, hto n]
    refine congrArg some (Subtype.ext (show _ % Semantics.uintBound = _ % Semantics.uintBound from ?_))
    rw [hB]; omega
  · rintro rfl; unfold moved; rw [Ref.read_write, Ref.read_write]
    exact Subtype.ext ((wrap_val ⟨by omega, by omega⟩).trans (by omega))
  · refine (flag.obs_read _).trans (Eq.trans ?_ (flag.obs_read _).symm)
    unfold moved; rw [Ref.read_write_ne (flag_ne t), Ref.read_write_ne (flag_ne h)]
  · unfold moved
    rw [Ref.read_write_ne (bal_ne (Ne.symm n₂)), Ref.read_write_ne (bal_ne (Ne.symm n₁))]

/-! ## Runs, one statement at a time -/
section Runs
variable {C : Contract} {H : HTy} {Γ Γ₁ Γ₂ Γf ps rs : Ctx} {σ : State C Γ}
  {τ : State C Γ₁} {υ : State C Γ₂} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Γ₁}
  {body : Prog C (rs ++ ps) Γf} {a : TEnv C σ.H ps} {p : PrimTy}

/-- The run returns in `τ`. -/
private def Returns (r : TRes (Out C H Γ)) (τ : State C Γ) : Prop := ∃ e, r = .ok ⟨τ, e⟩
private theorem Returns.nil : Returns ((Prog.nil : Prog C Γ Γ).runR σ) σ := ⟨_, rfl⟩
private theorem Returns.cons (hs : Returns (s.runR σ) τ) (hP : Returns (P.runR τ) υ) :
    Returns ((Prog.cons s P).runR σ) υ := by
  obtain ⟨⟨e, he⟩, e', he'⟩ := And.intro hs hP
  exact ⟨e.trans e', by show TRun.seq s.runR P.runR σ = _; simp only [TRun.seq, he, he', Except.map]⟩
private theorem Returns.require {c : Val C Γ .bool} (h : c.evalT σ = .ok true) :
    Returns ((Stmt.require c).runR σ) σ :=
  ⟨List.prefix_refl _, by show TRun.require c σ = _; simp only [TRun.require, h]; rfl⟩
private theorem Returns.declVal {x} {v : Val C Γ p} {w} (h : v.evalT σ = .ok w) :
    Returns ((Stmt.declLocal p x (some v)).runR σ) (σ.push (t := .val p) w) :=
  ⟨List.prefix_refl _, by show TRun.declLocal p (some v) σ = _; simp only [TRun.declLocal, h]; rfl⟩
private theorem Returns.assignLocal {i : Idx Γ (.val p)} {v : Val C Γ p} {w} (h : v.evalT σ = .ok w) :
    Returns ((Stmt.assignLocal i v).runR σ) (σ.setLocal i w) :=
  ⟨List.prefix_refl _, by show TRun.assignLocal i v σ = _; simp only [TRun.assignLocal, h]; rfl⟩
private theorem run_call (ha : args.evalT σ = .ok a) : (Stmt.call f args ret body).runR σ =
    TRun.callFrom ret body.ext body.runR σ (ret.enterT (σ.withEnv a)) := by
  show TRun.call args ret body.ext body.runR σ = _
  rw [TRun.call_eq, ha]; rfl
private theorem Returns.call {υ} (ha : args.evalT σ = .ok a)
    (hb : Returns (body.runR (ret.enterT (σ.withEnv a)).st) υ)
    (hτ : ∀ e, υ.withEnv (ret.leaveT (TEnv.wk e Γ σ.env) (TEnv.take rs (TEnv.drop body.ext υ.env))) = τ) :
    Returns ((Stmt.call f args ret body).runR σ) τ := by
  obtain ⟨e, he⟩ := hb
  rw [run_call ha, TRun.callFrom, he, ← hτ ((ret.enterT (σ.withEnv a)).ext.trans e)]
  exact ⟨_, rfl⟩
private theorem Reverts.here (h : s.runR σ = .error .revert) : (Prog.cons s P).runR σ = .error .revert := by
  show TRun.seq s.runR P.runR σ = _; simp only [TRun.seq, h]
private theorem Reverts.after (hs : Returns (s.runR σ) τ) (hP : P.runR τ = .error .revert) :
    (Prog.cons s P).runR σ = .error .revert := by
  obtain ⟨e, he⟩ := hs
  show TRun.seq s.runR P.runR σ = _; simp only [TRun.seq, he, hP]; rfl
private theorem Reverts.require {P : Prog C Γ Γ₂} {c : Val C Γ .bool} {b} (h : c.evalT σ = .ok b)
    (hP : b = true → P.runR σ = .error .revert) : (Prog.cons (.require c) P).runR σ = .error .revert := by
  cases b with
  | true => exact Reverts.after (.require h) (hP rfl)
  | false => exact Reverts.here (by show TRun.require c σ = _; simp only [TRun.require, h]; rfl)
private theorem Reverts.call (ha : args.evalT σ = .ok a)
    (hb : body.runR (ret.enterT (σ.withEnv a)).st = .error .revert) :
    (Stmt.call f args ret body).runR σ = .error .revert := by
  rw [run_call ha, TRun.callFrom, hb]; rfl

end Runs

section Token

variable {Γ Γ₂ : Ctx} (σ : State ERC20Pausable Γ)
private theorem find_ref (r : Ref ERC20Pausable) (st : Storage ERC20Pausable) :
    (do let v ← st.find r.ref; some v.view) = some (r.read st) := by rw [r.read_spec]; rfl
private theorem eval_flag (h) :
    (Val.read (p := .bool) (.root "_paused" h)).evalT σ = .ok (flag.read σ.storage) := by
  show (do let v ← TRes.ofOpt (σ.storage.find flag.ref); pure v.view) = _
  rw [flag.read_spec]; rfl
private theorem eval_bal (h) (i : Simple ERC20Pausable Γ .uint) :
    (Val.read (p := .uint) (.index .map (.loc (.root "_balances" h)) (.simple i))).evalT σ =
      .ok ((bal (i.evalT σ)).read σ.storage) := by
  show (do let v ← TRes.ofOpt (σ.storage.find (bal (i.evalT σ)).ref); pure v.view) = _
  rw [(bal _).read_spec]; rfl
private theorem returns_bal (h) (i : Simple ERC20Pausable Γ .uint) (v : Val ERC20Pausable Γ .uint) (x)
    (hv : v.evalT σ = .ok x) :
    Returns ((Stmt.assign (.index .map (.loc (.root "_balances" h)) (.simple i)) (.val v)).runR σ)
      (σ.withStorage ((bal (i.evalT σ)).write x σ.storage)) := by
  refine ⟨List.prefix_refl _, ?_⟩
  show (do
    let sv ← (do pure (SVal.prim (← v.evalT σ)))
    let st ← TRes.ofOpt (σ.storage.write (bal (i.evalT σ)).ref sv)
    pure (⟨σ.withStorage st, List.prefix_refl _⟩ : Out ERC20Pausable σ.H Γ)) = _
  rw [hv]
  show (do
    let st ← TRes.ofOpt (σ.storage.save (bal (i.evalT σ)).ref (.prim x))
    pure (⟨σ.withStorage st, List.prefix_refl _⟩ : Out ERC20Pausable σ.H Γ)) = _
  rw [(bal _).write_spec]; rfl

variable {σ} {x r : Var} {P : Prog ERC20Pausable (.val .bool :: Γ) Γ₂}
private theorem eval_subW (h hq) {a b : Val ERC20Pausable Γ .uint} {x y : Word} (ha : a.evalT σ = .ok x)
    (hb : b.evalT σ = .ok y) : (Val.binop (p := .uint) .subW h hq a b).evalT σ = .ok (wrap (x.val - y.val)) := by
  simp only [Val.evalT, ha, hb]; exact congrArg TRes.ofOpt (ofInt_wrap _)
private theorem eval_addW (h hq) {a b : Val ERC20Pausable Γ .uint} {x y : Word} (ha : a.evalT σ = .ok x)
    (hb : b.evalT σ = .ok y) : (Val.binop (p := .uint) .addW h hq a b).evalT σ = .ok (wrap (x.val + y.val)) := by
  simp only [Val.evalT, ha, hb]; exact congrArg TRes.ofOpt (ofInt_wrap _)

/-- `x = paused();` leaves the flag in `x`. -/
private theorem returns_paused {b} (h) :
    Returns ((Stmt.call "paused" .nil (.val .bool r (some .here))
      (.cons (.assignLocal .here (.read (.root "_paused" h))) .nil)).runR (σ.push (t := .val .bool) b))
      (σ.push (t := .val .bool) (flag.read σ.storage)) := by
  refine .call rfl (.cons (.assignLocal (eval_flag _ _)) .nil) fun e => ?_
  exact congrArg (fun x => ({ σ with env := (flag.read σ.storage, x) } : State ERC20Pausable (.val .bool :: Γ)))
    (TEnv.wk_self e Γ σ.env)

/-- `bool x; x = paused(); P` reverts where `P` does. -/
private theorem reverts_guard {h} (hP : P.runR (σ.push (t := .val .bool) (flag.read σ.storage)) = .error .revert) :
    (Prog.cons (.declLocal .bool x none) (.cons (.call "paused" .nil (.val .bool r (some .here))
      (.cons (.assignLocal .here (.read (.root "_paused" h))) .nil)) P)).runR σ = .error .revert :=
  Reverts.after (τ := σ.push (t := .val .bool) false) ⟨List.prefix_refl _, rfl⟩ (Reverts.after (returns_paused _) hP)

end Token

section Specs
local instance : InContract := ⟨ERC20Pausable⟩

def pauseCall : Fml ERC20Pausable [] := dl!{ [ _pause(); ] true }
def unpauseCall : Fml ERC20Pausable [] := dl!{ [ _unpause(); ] true }
def transferCall : Fml ERC20Pausable [] := dl!{ [ bool ok = transfer(r, amount); ] true }

private abbrev Args2 : Ctx := [.val .uint, .val .uint]
private abbrev Args3 : Ctx := [.val .uint, .val .uint, .val .uint]
private def tBody := call_part% 2 transferCall

variable (st : Storage ERC20Pausable) {H : HTy} (hp : Heap H) (net : Ledger) (sb : Word) (tx : TTx)
/-- The state with locals `env`. -/
private abbrev fr (Γ : Ctx) (env : TEnv ERC20Pausable H Γ) : State ERC20Pausable Γ :=
  ⟨st, H, hp, env, net, sb, tx⟩

/-- `_beforeTokenTransfer` returns, changing nothing, while the flag is unset. -/
private theorem returns_hook {Γ : Ctx} {σ : State ERC20Pausable Γ} {x r : Var} {h hq hr}
    (h3 : flag.read σ.storage = false) :
    Returns ((Prog.cons (.declLocal .bool x none) (.cons (.call "paused" .nil (.val .bool r (some .here))
      (.cons (.assignLocal .here (.read (.root "_paused" h))) .nil))
      (.cons (.require (.unop .not hq hr (.simple (.local .here)))) .nil))).runR σ)
      (σ.push (t := .val .bool) (flag.read σ.storage)) :=
  .cons (τ := σ.push (t := .val .bool) false) ⟨List.prefix_refl _, rfl⟩ (.cons (returns_paused _)
    (.cons (.require (congrArg (fun b => Except.ok (!b)) h3)) .nil))

private theorem transfer_returns (a t : Word) (h1 : (!decide (tx.msgSender.val = 0)) = true)
    (h2 : (!decide (t.val = 0)) = true) (h3 : flag.read st = false)
    (h4 : decide (a.val ≤ ((bal tx.msgSender).read st).val) = true) :
    Returns (tBody.runR (fr st hp net sb tx (.val .bool :: Args2) (false, a, t, ())))
      (fr (moved st tx.msgSender t a) hp net sb tx (.val .uint :: .val .bool :: Args2)
        (tx.msgSender, true, a, t, ())) := by
  refine .cons (.declVal (w := tx.msgSender) rfl) ?_
  refine .cons (.call (υ := fr (moved st tx.msgSender t a) hp net sb tx (.val .uint :: Args3)
      ((bal tx.msgSender).read st, a, t, tx.msgSender, ()))
    (τ := fr (moved st tx.msgSender t a) hp net sb tx (.val .uint :: .val .bool :: Args2)
      (tx.msgSender, false, a, t, ())) rfl ?_ (fun _ => rfl)) (.cons (.assignLocal rfl) .nil)
  refine .cons (.require (congrArg Except.ok h1)) ?_
  refine .cons (.require (congrArg Except.ok h2)) ?_
  refine .cons (.call (τ := fr st hp net sb tx Args3 (a, t, tx.msgSender, ())) rfl
    (returns_hook h3) (fun _ => rfl)) ?_
  refine .cons (.declVal (eval_bal _ _ _)) ?_
  refine .cons (.require (congrArg Except.ok h4)) ?_
  refine .cons (returns_bal _ _ _ _ _ (eval_subW _ _ rfl rfl)) ?_
  exact .cons (returns_bal _ _ _ _ _ (eval_addW _ _ (eval_bal _ _ _) rfl)) .nil

private theorem transfer_reverts (a t : Word)
    (hn : ¬ (flag.read st = false ∧ (!decide (tx.msgSender.val = 0)) = true ∧
      (!decide (t.val = 0)) = true ∧ decide (a.val ≤ ((bal tx.msgSender).read st).val) = true)) :
    tBody.runR (fr st hp net sb tx (.val .bool :: Args2) (false, a, t, ())) = .error .revert := by
  refine Reverts.after (.declVal (w := tx.msgSender) rfl) (Reverts.here (Reverts.call rfl ?_))
  refine Reverts.require (b := !decide (tx.msgSender.val = 0)) rfl fun h1 => ?_
  refine Reverts.require (b := !decide (t.val = 0)) rfl fun h2 => ?_
  cases h3 : (flag.read st : Bool) with
  | true => exact Reverts.here (Reverts.call rfl (reverts_guard
      (Reverts.require (congrArg (fun b => Except.ok (!b)) h3) nofun)))
  | false =>
    refine Reverts.after (.call (τ := fr st hp net sb tx Args3 (a, t, tx.msgSender, ())) rfl
      (returns_hook h3) (fun _ => rfl)) (Reverts.after (.declVal (eval_bal _ _ _)) ?_)
    exact Reverts.require (b := decide (a.val ≤ ((bal tx.msgSender).read st).val)) rfl
      fun h4 => absurd ⟨h3, h1, h2, h4⟩ hn

private theorem ne_zero (w : Word) :
    (¬ some w = some (PrimTy.ofLit .uint 0 rfl)) ↔ (!decide (w.val = 0)) = true := by
  rw [Option.some.injEq, Bool.not_eq_true', decide_eq_false_iff_not]
  exact not_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

private theorem holds_req (a t : Word) : holds (fr st hp net sb tx Args2 (a, t, ()))
      cdlIn![uint se1, uint se2]{ _paused == false ∧ msg.sender != 0 ∧ se1 != 0 ∧
        _balances[msg.sender] >= se2 } ↔
    (flag.read st = false ∧ (!decide (tx.msgSender.val = 0)) = true ∧
      (!decide (t.val = 0)) = true ∧ decide (a.val ≤ ((bal tx.msgSender).read st).val) = true) := by
  rw [← flag.obs_read, ← (bal _).obs_read, ← ne_zero, ← ne_zero]
  show (some _ = some _ ∧ _ ∧ _ ∧ some _ = some _) ↔ _
  rw [Option.some.injEq, Option.some.injEq]; exact Iff.rfl

/-- `transfer(to, amount)`, `requires !_paused && msg.sender != address(0) &&
to != address(0) && _balances[msg.sender] >= amount;`
A return keeps the facts of `requires` in the old state.  Of the receiver's balance: the sum in range, `2^256`
less past it, no change where the sender is the receiver. -/
theorem transfer_total :
    TotalSpec (call_part% 1 transferCall) (call_part% 2 transferCall)
      cdlIn![uint se1, uint se2]{ _paused == false ∧ msg.sender != 0 ∧ se1 != 0 ∧
        _balances[msg.sender] >= se2 }
      cdlIn![uint se1, uint se2, old, oldNet, bool ret]{
        (ret == true ∧ find(old, _paused) = false ∧ msg.sender != 0 ∧ se1 != 0 ∧
          find(old, _balances[msg.sender]) >= se2) ∧
        (msg.sender != se1 → find(storage, _balances[msg.sender]) = find(old, _balances[msg.sender]) - se2) ∧
        (msg.sender != se1 ∧ find(old, _balances[se1]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
          find(storage, _balances[se1]) = find(old, _balances[se1]) + se2) ∧
        (msg.sender != se1 ∧ find(old, _balances[se1]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
          find(storage, _balances[se1]) = find(old, _balances[se1]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2) - 1) ∧
        (msg.sender == se1 → find(storage, _balances[se1]) = find(old, _balances[se1])) }
      cdlIn![uint se1, uint se2, old, oldNet, bool ret]{
        find(storage, _paused) = find(old, _paused) ∧
        (∀ uint k; (k != msg.sender → k != se1 → find(storage, _balances[k]) = find(old, _balances[k]))) } := by
  constructor
  · intro ⟨st, H, hp, ⟨a, t, ⟨⟩⟩, net, sb, tx⟩ hq
    obtain ⟨h1, h2, h3, h4⟩ := (holds_req st hp net sb tx a t).1 hq
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := effect_moved st tx.msgSender t a (of_decide_eq_true h4)
    obtain ⟨e, he⟩ := transfer_returns st hp net sb tx a t h2 h3 h1 h4
    show Modality.diamond.afterRunTR _ ((tBody.runR (fr st hp net sb tx (.val .bool :: Args2) (false, a, t, ()))).map _)
    rw [he]; exact ⟨⟨⟨⟨rfl, hq⟩, e1, e2, e3, e4⟩, e5, e6⟩, nofun⟩
  · intro ⟨st, H, hp, ⟨a, t, ⟨⟩⟩, net, sb, tx⟩ hq
    exact ⟨_, transfer_reverts st hp net sb tx a t fun h => hq ((holds_req st hp net sb tx a t).2 h), .inl rfl⟩

/-- `requires !_paused; ensures _paused; assignable _paused;` -/
theorem pause_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 pauseCall)
      cdlIn![]{ _paused == false }
      cdlIn![old, oldNet]{ find(old, _paused) = false ∧ find(storage, _paused) = true }
      cdlIn![old, oldNet]{ ∀ uint k; find(storage, _balances[k]) = find(old, _balances[k]) } := by
  refine ⟨FunContract.ofValid' (args := Args.nil (Γ := Γ)) (by sol_symex; sol_close),
    fun σ hq => ⟨_, ?_, .inl rfl⟩⟩
  have hf : flag.read σ.storage = true := by
    rw [← flag.obs_read]; exact (Bool.eq_false_or_eq_true _).resolve_right fun h => hq (congrArg some h)
  exact Reverts.here (Reverts.call rfl (reverts_guard
    (Reverts.require (congrArg (fun b => Except.ok (!b)) hf) nofun)))

/-- `requires _paused; ensures !_paused; assignable _paused;` -/
theorem unpause_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 unpauseCall)
      cdlIn![]{ _paused == true }
      cdlIn![old, oldNet]{ find(old, _paused) = true ∧ find(storage, _paused) = false }
      cdlIn![old, oldNet]{ ∀ uint k; find(storage, _balances[k]) = find(old, _balances[k]) } := by
  refine ⟨FunContract.ofValid' (args := Args.nil (Γ := Γ)) (by sol_symex; sol_close),
    fun σ hq => ⟨_, ?_, .inl rfl⟩⟩
  have hf : flag.read σ.storage = false := by
    rw [← flag.obs_read]; exact (Bool.eq_false_or_eq_true _).resolve_left fun h => hq (congrArg some h)
  exact Reverts.here (Reverts.call rfl (reverts_guard (Reverts.require (congrArg Except.ok hf) nofun)))

/-- A funded transfer returns while the token is not paused. -/
theorem funded_returns : ⊨ᶠ dl!{ (_paused == false ∧ msg.sender != 0 ∧ r != 0 ∧
    _balances[msg.sender] >= amount) → ⟨ bool ok = transfer(r, amount); ⟩ ok == true } := by
  sol_step; total_contract .nonpayable transfer_total
  all_goals (sol_symex; sol_close)

/-- `_pause` returns from the unpaused state, and no transfer returns after it.  At this call `transfer`'s body
differs from `transferCall`'s in generated names only, which no run reads. -/
theorem no_return_after_pause : ⊨ᶠ dl!{ _paused == false →
    ⟨ _pause(); ⟩ [ bool ok = transfer(r, amount); ] false } := by
  total_contract .nonpayable pause_total
  · sol_symex; sol_close
  · sol_step; sol_step; sol_step
    total_contract .nonpayable (by exact ⟨transfer_total.normal, transfer_total.revert⟩)
    all_goals (sol_symex; sol_close)

/-- In a paused state, as `_pause` leaves it (`pause_total`), a call of `transfer` reverts. -/
theorem paused_reverts (τ : State ERC20Pausable (.val .bool :: Args2))
    (hp : holds τ cdlIn![uint amount, uint r, bool ok]{ _paused == true }) :
    ∃ e, Stmt.run τ (.call "transfer" (call_part% 0 transferCall) (call_part% 1 transferCall)
      (call_part% 2 transferCall)) = .error e ∧ (e = .revert ∨ ∃ d, e = .revertWith d) :=
  transfer_total.revert.call_reverts _ rfl fun h => nomatch Eq.trans (Eq.symm hp) h.1

/-- Control: without the flag's condition no `ensures` and no frame make a total specification.
A paused token reverts where the rest of `requires` holds. -/
theorem not_total_without_flag {ens frame} :
    ¬ TotalSpec (call_part% 1 transferCall) (call_part% 2 transferCall)
      cdlIn![uint se1, uint se2]{ msg.sender != 0 ∧ se1 != 0 ∧ _balances[msg.sender] >= se2 } ens frame := by
  let one : Word := PrimTy.ofLit .uint 1 rfl
  let zero : Word := PrimTy.ofLit .uint 0 rfl
  let s0 := flag.write true (Storage.init ERC20Pausable)
  have hz : some (decide (zero.val ≤ (obsB s0 one).val)) = some true :=
    congrArg some (decide_eq_true (range _).1)
  refine TotalSpec.not_of_reverts (fr s0 Heap.empty [] zero { msgSender := one } Args2 (zero, one, ()))
    ⟨(ne_zero one).2 rfl, (ne_zero one).2 rfl, hz⟩ ⟨_, transfer_reverts _ _ _ _ _ _ _ fun h => ?_, .inl rfl⟩
  rw [Ref.read_write] at h
  exact nomatch h.1

/-! ## The port's obligations -/

/-- `{U} φ` from `φ` where `U` lands. -/
private theorem stepU {Γ Δ : Ctx} {m : Modality} {σ : State ERC20Pausable Γ} {τ : State ERC20Pausable Δ}
    {g} {U : Upd ERC20Pausable Γ Δ} {φ : Fml ERC20Pausable Δ} (hL : U.Lands σ g τ) (h : holds τ φ) :
    holds σ (.upd m U φ) :=
  Upd.afterT_introX (fun hn => nomatch hn.symm.trans hL.1) fun _ _ hL' => hL'.eq hL ▸ h

/-- `T x; { x := v } φ`, from the value `v` whatever `x` held. -/
private theorem stepB {Γ : Ctx} {m : Modality} {σ : State ERC20Pausable Γ} {x : Var} {p : PrimTy}
    {r : Rhs ERC20Pausable (.val p :: Γ) (.val p)} (v : p.Denote) {φ : Fml ERC20Pausable (.val p :: Γ)}
    (hr : ∀ w : p.Denote, r.eval (σ.push (t := .val p) w) = some v) (h : holds (σ.push (t := .val p) v) φ) :
    holds σ (.bind m x (.val p) (.upd m (Upd.nil.snoc (.local .here r)) φ)) := fun w =>
  stepU (Upd.lands_snoc_local (Upd.lands_nil (σ.push (t := .val p) w)) .here (hr w)) h

/-! One update each: a declaration, an assignment to a declared local or to a
fresh one, a storage write, the end of a scope. -/
local macro "sD " v:term:max : tactic =>
  `(tactic| (refine stepU (Upd.lands_decl (Upd.lands_nil _) _ (v := ?_) ?_) ?_; exact $v; rfl))
local macro "sL " v:term:max p:term:max : tactic =>
  `(tactic| (refine stepU (Upd.lands_snoc_local (Upd.lands_nil _) _ (v := ?_) ?_) ?_; exact $v; exact $p))
local macro "sB " v:term:max p:term:max : tactic =>
  `(tactic| (refine stepB ?_ (fun _ => ?_) ?_; exact $v; exact $p))
local macro "sS " v:term:max p:term:max : tactic =>
  `(tactic| (refine stepU (Upd.lands_snoc_storage (Upd.lands_nil _) (st := $v) $p) ?_))
local macro "sP" : tactic => `(tactic| repeat refine stepU (Upd.lands_pop_nil _ _) ?_)

/-- The updates of `_transfer`'s derivation, one at a time, from its three
parameters to the credit; `e : Γ` are the locals below the parameters. -/
local macro "walk " st:ident hp:ident net:ident sb:ident tx:ident Γ:term:max e:term:max
    h:term:max t:term:max a:term:max h1:ident h2:ident h3:ident h4:ident : tactic => `(tactic| (
  sB (!decide (($h).val = 0)) rfl; intro $h1:ident; sP
  show holds (fr $st $hp $net $sb $tx (Args3 ++ $Γ) ($a, $t, $h, $e)) _
  sB (!decide (($t).val = 0)) rfl; intro $h2:ident; sP
  show holds (fr $st $hp $net $sb $tx (Args3 ++ $Γ) ($a, $t, $h, $e)) _
  sB $h rfl; sB $t rfl; sB $a rfl; sD false; sD false
  sL (flag.read $st) (find_ref flag $st); sP; sL (flag.read $st) rfl; sP
  sB (!flag.read $st) rfl; intro $h3:ident; sP
  show holds (fr $st $hp $net $sb $tx (Args3 ++ $Γ) ($a, $t, $h, $e)) _
  sB ((bal $h).read $st) (find_ref (bal $h) $st)
  sB (decide (($a).val ≤ ((bal $h).read $st).val)) rfl; intro $h4:ident; sP
  sB (wrap (((bal $h).read $st).val - ($a).val)) (ofInt_wrap _)
  sS ((bal $h).write (wrap (((bal $h).read $st).val - ($a).val)) $st) ((bal $h).write_spec _ $st); sP
  show holds (fr ((bal $h).write (wrap (((bal $h).read $st).val - ($a).val)) $st) $hp $net $sb $tx
    (.val .uint :: Args3 ++ $Γ) ((bal $h).read $st, $a, $t, $h, $e)) _
  intro w
  sB ((bal $t).read ((bal $h).write (wrap (((bal $h).read $st).val - ($a).val)) $st)) (find_ref (bal $t) _)
  sL (wrap (((bal $t).read ((bal $h).write (wrap (((bal $h).read $st).val - ($a).val)) $st)).val + ($a).val))
    (ofInt_wrap _)
  sP; sS (moved $st $h $t $a) ((bal $t).write_spec _ _); sP))

/-- A paused flag contradicts the clause `_paused == false`. -/
private theorem unpaused {st st' : Storage ERC20Pausable} (h3 : some (!flag.read st) = some true)
    (e5 : some (obsF st') = some (obsF st)) : some (obsF st') = some true → False := fun e => by
  have := Option.some.inj h3
  rw [← flag.obs_read, show st.obs.word (.ref flag.ref) = true from Option.some.inj (e5.symm.trans e)] at this
  exact nomatch this

private theorem covered {st : Storage ERC20Pausable} {h a : Word}
    (h4 : some (decide (a.val ≤ ((bal h).read st).val)) = some true) :
    some (decide (a.val ≤ (obsB st h).val)) = some true := by
  rw [show obsB st h = _ from (bal h).obs_read st]; exact h4

/-- The port's `transferCore_obligation`. -/
theorem transferCore_proved : ⊢ transferCore_obligation := by
  unfold transferCore_obligation
  sol_derive
  refine Proves.closeValid ?_ rfl
  intro ⟨st, H, hp, ⟨⟩, net, sb, tx⟩ h t a _
  sD st; sB h rfl; sB t rfl; sB a rfl
  walk st hp net sb tx (.old :: Args3) (st, a, t, h, ()) h t a h1 h2 h3 h4
  refine stepU (Upd.lands_drop_nil _ _) ?_
  show holds (fr (moved st h t a) hp net sb tx (.old :: Args3) (st, a, t, h, ())) _
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := effect_moved st h t a (of_decide_eq_true (Option.some.inj h4))
  exact ⟨⟨⟨⟨⟨fun e _ => unpaused h3 e5 e, fun f => (f trivial).elim⟩, (ne_zero h).2 (Option.some.inj h1)⟩,
    (ne_zero t).2 (Option.some.inj h2)⟩, covered h4⟩, e1, e2, e3, e4, e5, e6⟩

private abbrev Below : Ctx :=
  [.val .uint, .val .bool, .val .uint, .val .uint, .val .bool, .old, .val .uint, .val .uint]

/-- The port's `transfer_obligation`. -/
theorem transfer_proved : ⊢ transfer_obligation := by
  unfold transfer_obligation
  sol_derive
  refine Proves.closeValid ?_ rfl
  intro ⟨st, H, hp, ⟨⟩, net, sb, tx⟩ t a _
  sD st; sD false; sB t rfl; sB a rfl; sD false
  sB tx.msgSender rfl; sB tx.msgSender rfl; sB t rfl; sB a rfl
  walk st hp net sb tx Below (tx.msgSender, false, a, t, false, st, a, t, ()) tx.msgSender t a h1 h2 h3 h4
  sL true rfl; sP; refine stepU (Upd.lands_drop_nil _ _) ?_; sL true rfl; sP
  show holds (fr (moved st tx.msgSender t a) hp net sb tx
    (.val .bool :: .val .bool :: .old :: [.val .uint, .val .uint]) (true, true, st, a, t, ())) _
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := effect_moved st tx.msgSender t a (of_decide_eq_true (Option.some.inj h4))
  exact ⟨⟨⟨⟨⟨rfl, fun e _ => unpaused h3 e5 e, fun f => (f trivial).elim⟩, (ne_zero _).2 (Option.some.inj h1)⟩,
    (ne_zero t).2 (Option.some.inj h2)⟩, covered h4⟩, e1, e2, e3, e4, e5, e6⟩

end Specs

open Lean Elab Command in run_elab do
  for decl in [``pause_total, ``unpause_total, ``transfer_total, ``funded_returns, ``no_return_after_pause,
      ``paused_reverts, ``not_total_without_flag, ``transferCore_proved, ``transfer_proved] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.ERC20Pausable
