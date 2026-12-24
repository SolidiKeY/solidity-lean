import Solidity.Calculus.Sum.Syntax
import Solidity.Examples.SumInvariants.Operations
import Solidity.Examples.SumInvariants.Accounting
import Solidity.Examples.Stress.VaultVirtualShares.Contract

/-!
# Deposit then redeem, and the donation bound, on runs of the vault

The calculus reads each token call's result as an arbitrary word, so no formula
can say that `redeem` sees the balance `deposit` left (`VaultVirtualShares.lean`,
blocker 2). A run can: its transaction records what the token answers
(`Reports`). About every committed run of the imported bodies, whatever the
stored state:

* `deposit_tx`, `redeem_tx`: the shares and assets are the two rounded-down
  prices at the balance the token reports; `deposit` adds its shares to the supply.
* `deposit_redeem`: if the token reports `h` to the deposit of `a` and `h + a`
  to the redemption of its shares, with no other change of supply, at most `a`
  comes back, and the loss `a - out` has `(a - out - 1) * (supply + 1000) ≤ h`.
* `donation_loss`: into the empty vault holding a donation `d`, the first
  depositor loses at most `d / 1000 + 1`.

What the theorems assume of the token is `Reports` in the two transactions and,
in `deposit`, `Foreign` (the class invariant `asset != address(this)`): that the
token moves exactly `a` is the premise `h + a`, not a consequence. `Prog.run`
keeps this contract's storage across a call to another contract. The last `#guard`s run
one donation end to end, so the premises are not empty.
-/

namespace Solidity.Examples.Stress.VaultVirtualShares.Runs
open MappingSum
open Semantics (lookupBy)
open SumInvariants.Operations (rootOp)

/-! ## Any contract: rules that keep values

`Calculus/Sum/Rules.lean` forgets the values of locals; these keep them. -/
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ}

/-- `uint x = e;` keeps what `e` evaluates to. -/
theorem declV {p : PrimTy} {e : Val C Γ p} {Q : State C (.val p :: Γ) → Prop}
    (h : ∀ v : p.Denote, e.evalT σ = .ok v → Q (σ.push (t := .val p) v)) :
    After σ (TRun.declLocal p (some e)) Q := by
  intro o hr; obtain ⟨v, hv, he⟩ := tbind_ok_inv hr; cases he; exact h v hv
/-- `uint x;` binds the default. -/
theorem declN {p : PrimTy} {Q : State C (.val p :: Γ) → Prop}
    (h : Q (σ.push (t := .val p) (PrimTy.dflt p))) : After σ (TRun.declLocal p none) Q := by
  intro o hr; cases hr; exact h
/-- `x = e;` on a local keeps what `e` evaluates to. -/
theorem setV {p : PrimTy} {i : Idx Γ (.val p)} {e : Val C Γ p} {R : State C Γ → Prop}
    (h : ∀ v : p.Denote, e.evalT σ = .ok v → R (σ.setLocal i v)) : After σ (TRun.assignLocal i e) R := by
  intro o hr; obtain ⟨v, hv, he⟩ := tbind_ok_inv hr; cases he; exact h v hv
/-- An internal call `f(args)`: the caller's value locals read as before it. -/
theorem callV {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {ext : Ext (rs ++ ps) Γf} {body : TStep C (rs ++ ps) Γf} {Q : State C Δ → Prop}
    (h : ∀ a, args.evalT σ = .ok a → After (ret.enterT (σ.withEnv a)).st body fun u =>
      ∀ e : TEnv C u.H Γ, (∀ (p : PrimTy) (i : Idx Γ (.val p)), TEnv.get i e = TEnv.get i σ.env) →
        Q (u.withEnv (ret.leaveT e (TEnv.take rs (TEnv.drop ext u.env))))) :
    After σ (TRun.call args ret ext body) Q := by
  intro o hr; obtain ⟨a, ha, hr⟩ := tbind_ok_inv hr
  obtain ⟨x, hx, he⟩ := tbind_ok_inv hr; cases he
  refine h a ha x hx _ ?_
  intro p i; exact TEnv.get_wk _ i σ.env

/-- The integer a `uint` local holds. -/
abbrev wd (σ : State C Γ) (i : Idx Γ (.val .uint)) : Int := (show Word from TEnv.get i σ.env).val

/-- `try I(a).g(…) returns (…) { ok } catch { … }` to another contract, no clause but
the success one completing: the transaction answers with words, and `ok` runs on them. -/
theorem tryV {ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} {call : ExtCall C Γ} {rets : Binders ρ}
    {h₁ : Ext (ρ ++ Γ) Γ₁} {ok : TStep C (ρ ++ Γ) Γ₁} {h₂ : Ext Γ Γ₂} {err : TStep C Γ Γ₂}
    {code : CodeBinder κ} {h₃ : Ext (κ ++ Γ) Γ₃} {pnc : TStep C (κ ++ Γ) Γ₃}
    {h₄ : Ext Γ Γ₄} {other : TStep C Γ Γ₄} {sargs : Args C Γ ps} {hs : Ext (ρ ++ ps) Γf}
    {sbody : TStep C (ρ ++ ps) Γf} {self : Bool} {R : State C Γ → Prop}
    (hself : self = true → (call.addr.evalT σ).1 ≠ σ.tx.selfAddress.1)
    (he : ∀ τ o, err τ ≠ .ok o) (hp : ∀ τ o, pnc τ ≠ .ok o) (ho : ∀ τ o, other τ ≠ .ok o)
    (h : ∀ vs r rest, lookupBy (call.keyT σ) σ.tx.ext = some (.ok vs) →
      rets.decodeT (H := σ.H) vs = .ok (r, rest) →
      After (σ.withEnv (TEnv.append ρ r σ.env)) ok (fun t => R (t.drop ((Ext.append Γ ρ).trans h₁)))) :
    After σ (TRun.tryCall call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self) R := by
  intro o hr
  unfold TRun.tryCall at hr
  split at hr
  · cases hr
  rw [if_neg (by simpa only [Bool.and_eq_true, decide_eq_true_eq, not_and] using hself)] at hr
  split at hr
  · cases hr
  · rename_i vs hv
    obtain ⟨⟨r, rest⟩, hd, hr⟩ := tbind_ok_inv hr
    obtain ⟨x, hx, rfl⟩ := tmap_ok_inv hr
    exact h vs r rest hv hd x hx
  all_goals (obtain ⟨x, hx, _⟩ := tmap_ok_inv hr; first | exact (he _ _ hx).elim | exact (hp _ _ hx).elim | exact (ho _ _ hx).elim)

/-- A checked `a + b`, `a * b` or `a / b` that returned holds the integer result. -/
theorem arith {op : BinOp} {ha : op.accepts .uint = true} {hq : op.ret .uint = .uint}
    {a b : Val C Γ .uint} {v : Word} (hop : op = .add ∨ op = .mul ∨ op = .div)
    (h : (Val.binop op ha hq a b).evalT σ = .ok v) :
    ∃ x y : Word, a.evalT σ = .ok x ∧ b.evalT σ = .ok y ∧ op.arithInt x.val y.val = some v.val := by
  have key : ∃ x y : Word, a.evalT σ = .ok x ∧ b.evalT σ = .ok y ∧
      (op.arithInt x.val y.val).bind PrimTy.uint.ofInt? = some v := by
    rcases hop with rfl | rfl | rfl <;>
    · obtain ⟨x, hx, h⟩ := tbind_ok_inv h
      obtain ⟨y, hy, h⟩ := tbind_ok_inv h
      exact ⟨x, y, hx, hy, TRes.ofOpt_ok (show TRes.ofOpt _ = _ from h)⟩
  · obtain ⟨x, y, hx, hy, h⟩ := key
    refine ⟨x, y, hx, hy, ?_⟩
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    rw [hz, SumInvariants.Accounting.checked h]

/-! ## The vault -/
/-- The vault the runs are of. -/
abbrev V := VaultVirtualSharesTry
/-- `totalSupply`. -/
def supply : SRef V (.prim .uint) := .ofRoot "totalSupply" rfl
/-- The token answers `balanceOf(address(this))` with `h` in the transaction `tx`. -/
def Reports (st : Storage V) (tx : TTx) (h : Word) : Prop :=
  ∀ a : Word, st.find (.ofRoot "asset" rfl) = some (.prim a) →
    lookupBy ⟨a, "balanceOf", [.ofTyped (p := .uint) tx.selfAddress]⟩ tx.ext = some (.ok [h])
/-- Reading a `uint` state variable. -/
theorem readV {n : Name} {hn : C.rootType n = some (.prim .uint)} {v : Word}
    (h : (Val.read (.root n hn)).evalT σ = .ok v) : σ.storage.find (.ofRoot n hn) = some (.prim v) := by
  obtain ⟨_, hl, h⟩ := tbind_ok_inv h; cases hl
  obtain ⟨w, hw, h⟩ := tbind_ok_inv h; cases h
  cases w; exact TRes.ofOpt_ok hw
/-- One returned `uint` decodes to the word sent. -/
theorem word1 {rest : List Semantics.Word} {H : HTy} {r : TEnv C H [.val .uint]} {h : Word} {n : Var}
    (hd : (Binders.nil.snoc .uint n).decodeT (C := C) (H := H) [h] = .ok (r, rest)) : r.1 = h := by
  cases hd; rfl
/-- `a * (b + c) / (d + e)`, checked, is the integer expression rounded down. -/
theorem divs {a b c d : Val C Γ .uint} {h1 h2 h3 h4 h5 h6 h7 h8} {v x y z w u : Word}
    (h : (Val.binop (p := .uint) .div h1 h2 (.binop (p := .uint) .mul h3 h4 a (.binop .add h5 h6 b c)) (.binop .add h7 h8 d e)).evalT σ = .ok v)
    (ha : a.evalT σ = .ok x) (hb : b.evalT σ = .ok y) (hc : c.evalT σ = .ok z) (hd : d.evalT σ = .ok w) (he : e.evalT σ = .ok u) :
    v.val = x.val * (y.val + z.val) / (w.val + u.val) := by
  obtain ⟨n, m, hn, hm, h⟩ := arith (by simp) h
  obtain ⟨x', s, hx, hs, hn⟩ := arith (by simp) hn
  obtain ⟨y', z', hy, hz, hs⟩ := arith (by simp) hs
  obtain ⟨w', u', hw, hu, hm⟩ := arith (by simp) hm
  rw [ha] at hx; rw [hb] at hy; rw [hc] at hz; rw [hd] at hw; rw [he] at hu
  cases hx; cases hy; cases hz; cases hw; cases hu
  simp only [BinOp.arithInt, Option.some.injEq] at hs hn hm h
  split at h
  · cases h
  have := (word_bounds x).1; have := (word_bounds s).1
  rw [← Option.some.inj h, Int.tdiv_eq_ediv_of_nonneg (word_bounds n).1, ← hn, ← hs, ← hm]

open Lean Elab Term Meta in
/-- `bodyOf[P]{ g }`: the body of the call of `g` inlined in the program `P`. -/
elab "bodyOf[" p:term "]{ " g:ident " }" : term => do
  let e ← instantiateMVars (← elabTermAndSynthesize p none)
  let some c := e.find? fun x => x.isAppOf ``Stmt.call &&
      (x.getAppArgs.any fun a => a == toExpr g.getId.toString) | throwError "no call of {g}"
  return c.appArg!
/-- A weaker postcondition. -/
theorem mono {P : TStep C Γ Δ} {Q R : State C Δ → Prop} (h : After σ P Q) (i : ∀ t, Q t → R t) :
    After σ P R := fun o ho => i _ (h o ho)
/-- `u` has the storage and the transaction of `t`. -/
def Same (t : State C Γ) (u : State C Δ) : Prop := u.storage = t.storage ∧ u.tx = t.tx
/-- `readWord` of a stored word. -/
theorem read_of_find {st : Storage C} {p : SRef C (.prim .uint)} {v : Word}
    (h : st.find p = some (.prim v)) : readWord st p = v.val := by unfold readWord; rw [h]
/-- `totalAssets()` returns the balance the token reports. -/
theorem held_run (σ : State V _) (h : Word) (hr : Reports σ.storage σ.tx h) :
    After σ bodyOf[sumCall[V]{ deposit }]{ totalAssets }.runC fun u =>
      TEnv.get (.there .here) u.env = h ∧ Same σ u := by
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply declV; intro tok htok; have htok := readV htok
  apply seq; apply tryV
  · intro h; cases h
  · intro τ o h; cases h
  · intro τ o h; cases h
  · intro τ o h; cases h
  intro vs r rest hl hd
  have hl' := hl.symm.trans (hr _ htok)
  cases hl'
  have hd := word1 hd
  apply seq; apply setV; intro w hw; cases hw
  apply done; apply done
  exact ⟨hd, rfl, rfl⟩
/-- A rounded-down price `_sharesDown`/`_assetsDown`. -/
local macro "price" : tactic => `(tactic| (
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply declV; intro w hw; cases hw
  apply seq; apply declV; intro w hw; cases hw
  apply seq; apply setV; intro v hv; apply done
  exact ⟨divs hv rfl rfl rfl rfl rfl, rfl, rfl⟩))
/-- `_sharesDown(assets, supply, held)`. -/
theorem sharesDown_run (σ : State V _) :
    After σ bodyOf[sumCall[V]{ deposit }]{ _sharesDown }.runC fun u =>
      wd u (.there (.there .here)) = wd σ (.there (.there (.there .here))) *
        (wd σ (.there (.there .here)) + 1000) / (wd σ (.there .here) + 1) ∧ Same σ u := by price
/-- `_assetsDown(shares, supply, held)`. -/
theorem assetsDown_run (σ : State V _) :
    After σ bodyOf[sumCall[V]{ redeem }]{ _assetsDown }.runC fun u =>
      wd u (.there (.there .here)) = wd σ (.there (.there (.there .here))) *
        (wd σ (.there .here) + 1) / (wd σ (.there (.there .here)) + 1000) ∧ Same σ u := by price
/-- `return _price(x, totalSupply, totalAssets());`, the price by `$run`. -/
local macro "preview " run:ident hr:ident : tactic => `(tactic| (
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply declV; intro a ha; cases ha
  apply seq; apply declV; intro ts hts; have hts := read_of_find (readV hts)
  apply seq; apply declN; apply seq; apply callV; intro e he; cases he
  refine mono (held_run _ _ $hr) fun u ⟨hh, hs, ht⟩ => ?_
  intro e he
  apply seq; apply callV; intro b hb; cases hb
  refine mono ($run _) fun x ⟨hv, hs', ht'⟩ => ?_
  intro e' he'; apply done
  refine ⟨hv.trans ?_, hs'.trans hs, ht'.trans ht⟩
  have h1 := congrArg Subtype.val (he .uint (.there (.there .here)))
  have h2 := congrArg Subtype.val (he .uint (.there .here))
  subst hh
  exact congr (congrArg _ (congr (congrArg _ h1) (by first | exact congrArg (· + 1000) (h2.trans hts.symm) | rfl)))
    (by first | exact congrArg (· + 1000) (h2.trans hts.symm) | rfl)))
/-- `previewDeposit(assets)` at the reported balance. -/
theorem previewDeposit_run (σ : State V _) (h : Word) (hr : Reports σ.storage σ.tx h) :
    After σ bodyOf[sumCall[V]{ deposit }]{ previewDeposit }.runC fun u =>
      wd u (.there (.there (.there .here))) =
        wd σ (.there .here) * (readWord σ.storage supply + 1000) / (h.val + 1) ∧ Same σ u := by
  preview sharesDown_run hr
/-- `previewRedeem(shares)` at the reported balance. -/
theorem previewRedeem_run (σ : State V _) (h : Word) (hr : Reports σ.storage σ.tx h) :
    After σ bodyOf[sumCall[V]{ redeem }]{ previewRedeem }.runC fun u =>
      wd u (.there (.there (.there .here))) =
        wd σ (.there .here) * (h.val + 1) / (readWord σ.storage supply + 1000) ∧ Same σ u := by
  preview assetsDown_run hr
/-- `u` reads as `σ` but at the roots `L`: other `uint` state variables, the transaction, locals. -/
def Reads (L : List Name) (σ u : State C Γ) : Prop :=
  (∀ n (hn : C.rootType n = some (.prim .uint)), n ∉ L →
    u.storage.find (.ofRoot n hn) = σ.storage.find (.ofRoot n hn)) ∧ u.tx = σ.tx ∧
  ∀ (p : PrimTy) (i : Idx Γ (.val p)), TEnv.get i u.env = TEnv.get i σ.env
/-- A statement the proof does not follow, like `entered = true;`: it writes no local and
stores at the roots `L`. -/
theorem skip {s : Stmt C Γ Γ} {P : Prog C Γ Δ} {Q : State C Δ → Prop} (L : List Name)
    (hL : s.storeAt = some L) (hw : s.within .nonpayable = true) (hx : s.ext = .refl)
    (hn : s.writesAt 0 = []) (h : ∀ t : State C Γ, Reads L σ t → After t P.runC Q) :
    After σ (Prog.runC (.cons s P)) Q := by
  apply seq; intro o ho
  have ho : s.run σ = .ok o := by rw [← ho, ← Stmt.runR_eq]
  have hf := Stmt.run_frame s hw 0 ho
  have hk := Stmt.run_keeps s ho
  rw [hL] at hk; rw [hx, hn] at hf
  exact h _ ⟨fun n _ hm => hk.1.find_eq hm, hf.1.tx,
    fun p i => eq_of_heq (hf.2 _ i (Nat.zero_le _) List.not_mem_nil)⟩
/-- The modifiers `nonReentrant whenNotPaused` ahead of a body. -/
theorem guards {s₁ s₂ s₃ : Stmt C Γ Γ} {P : Prog C Γ Δ} {Q : State C Δ → Prop} {L : List Name}
    (h1 : s₁.storeAt = some []) (h2 : s₂.storeAt = some L) (h3 : s₃.storeAt = some [])
    (w : (s₁.within .nonpayable && s₂.within .nonpayable && s₃.within .nonpayable) = true)
    (e1 : s₁.ext = .refl) (e2 : s₂.ext = .refl) (e3 : s₃.ext = .refl)
    (n1 : s₁.writesAt 0 = []) (n2 : s₂.writesAt 0 = []) (n3 : s₃.writesAt 0 = [])
    (h : ∀ t : State C Γ, Reads L σ t → After t P.runC Q) :
    After σ (Prog.runC (.cons s₁ (.cons s₂ (.cons s₃ P)))) Q := by
  simp only [Bool.and_eq_true] at w
  refine skip _ h1 w.1.1 e1 n1 fun a ra => skip _ h2 w.1.2 e2 n2 fun b rb => skip _ h3 w.2 e3 n3 fun c rc => ?_
  exact h c ⟨fun n hn hm => (rc.1 n hn List.not_mem_nil).trans ((rb.1 n hn hm).trans (ra.1 n hn List.not_mem_nil)),
    rc.2.1.trans (rb.2.1.trans ra.2.1), fun p i => (rc.2.2 p i).trans ((rb.2.2 p i).trans (ra.2.2 p i))⟩
/-- The rest of a body, like `_burn(…); _push(…);`: a local it does not write is kept. -/
theorem keepLocal {P : Prog C Γ Δ} {Q : State C Δ → Prop} (i : Idx Γ (.val .uint))
    (hw : P.within .nonpayable = true) (hi : (LTy.val .uint, i.toNat) ∉ P.writesAt 0)
    (h : ∀ t : State C Δ, TEnv.get i (TEnv.drop P.ext t.env) = TEnv.get i σ.env → Q t) :
    After σ P.runC Q := by
  intro o ho
  have ho : P.run σ = .ok o := by rw [← ho, ← Prog.runR_eq]
  exact h _ (eq_of_heq ((Prog.run_frame P hw 0 ho).2 _ i (Nat.zero_le _) hi))
/-- `Reports` only reads `asset` and the transaction. -/
theorem Reports.keep {s t : Storage V} {x y : TTx} {h : Word} (hr : Reports s x h)
    (hs : t.find (.ofRoot (T := .prim .uint) "asset" rfl) = s.find (.ofRoot "asset" rfl)) (hx : y = x) :
    Reports t y h := by subst hx; intro a ha; exact hr a (hs ▸ ha)
/-- `readWord` only reads its cell. -/
theorem read_congr {s t : Storage C} {p : SRef C (.prim .uint)} (h : t.find p = s.find p) :
    readWord t p = readWord s p := by unfold readWord; rw [h]
/-- The asset is not the vault itself: the class invariant the constructor establishes. -/
def Foreign (s : Storage V) (x : TTx) : Prop :=
  ∀ a : Word, s.find (.ofRoot "asset" rfl) = some (.prim a) → a.val ≠ x.selfAddress.val
/-- `_pull(from, value)` leaves `totalSupply`. -/
theorem pull_run (σ : State V _) (ha : Foreign σ.storage σ.tx) :
    After σ bodyOf[sumCall[V]{ deposit }]{ _pull }.runC fun u =>
      readWord u.storage supply = readWord σ.storage supply := by
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply declV; intro tok htok; have htok := readV htok
  apply seq; apply tryV
  · intro _; exact ha _ htok
  · intro τ o h; cases h
  · intro τ o h; cases h
  · intro τ o h; cases h
  intro vs r rest hl hd
  apply seq; apply branch
  · intro o h; cases h
  apply done; apply done; apply done; rfl
/-- The body of `deposit(assets, receiver)`. -/
theorem deposit_run (σ : State V _) (h : Word) (hr : Reports σ.storage σ.tx h) (ha : Foreign σ.storage σ.tx) :
    After σ bodyOf[sumCall[V]{ deposit }]{ deposit }.runC fun u =>
      wd u (.there .here) = wd σ (.there (.there .here)) * (readWord σ.storage supply + 1000) / (h.val + 1) ∧
      readWord u.storage supply = readWord σ.storage supply + wd u (.there .here) := by
  refine guards rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl fun s3 ⟨f3, t3, l3⟩ => ?_
  apply seq; simp only [Stmt.runC]; apply callV; intro e he; cases he
  refine mono (previewDeposit_run _ h (hr.keep (f3 _ _ (by decide)) t3)) fun u ⟨hv, hs, ht⟩ => ?_
  intro e he
  refine skip [] rfl rfl rfl rfl fun s4 ⟨f4, t4, l4⟩ => ?_
  apply seq; simp only [Stmt.runC]; apply declV; intro sd hsd; cases hsd
  apply seq; simp only [Stmt.runC]; apply callV; intro b hb; cases hb
  have ga : u.storage.find (.ofRoot (T := .prim .uint) "asset" rfl) = _ :=
    (congrArg (fun st => Storage.find st (.ofRoot "asset" rfl)) hs).trans (f3 _ rfl (by decide))
  have ha4 : Foreign s4.storage s4.tx := fun x hx => by
    have q := ha x (ga ▸ f4 "asset" rfl (by simp) ▸ hx)
    rw [t4]; change x.val ≠ u.tx.selfAddress.val; rw [ht]
    change x.val ≠ s3.tx.selfAddress.val; rw [t3]; exact q
  refine mono (pull_run _ ha4) fun s5 f5 => ?_
  intro e5 l5
  apply seq; simp only [Stmt.runC]; apply callV; intro b hb; cases hb
  refine skip [] rfl rfl rfl rfl fun s6 ⟨f6, _, l6⟩ => ?_
  apply seq; simp only [Stmt.runC]; apply rootOp; intro v t hc hsv
  refine skip ["balanceOf"] rfl rfl rfl rfl fun s7 ⟨f7, _, _⟩ => ?_
  apply done; intro e' he'
  refine skip ["entered"] rfl rfl rfl rfl fun s8 ⟨f8, _, l8⟩ => ?_
  apply done
  have shares : wd s8 (.there .here) = wd u (.there (.there (.there .here))) := congrArg Subtype.val
    ((l8 .uint (.there .here)).trans ((he' .uint (.there .here)).trans ((l5 .uint (.there .here)).trans (l4 .uint .here))))
  have minted : wd s6 .here = wd u (.there (.there (.there .here))) :=
    congrArg Subtype.val ((l6 .uint .here).trans ((l5 .uint (.there .here)).trans (l4 .uint .here)))
  have price : wd u (.there (.there (.there .here))) = wd s3 (.there (.there .here)) *
    (readWord s3.storage supply + 1000) / (h.val + 1) := hv
  have r3 : readWord s3.storage supply = readWord σ.storage supply := read_congr (f3 "totalSupply" rfl (by decide))
  refine ⟨by rw [shares, price, r3, wd, l3], ?_⟩
  have r6 : readWord s6.storage supply = readWord σ.storage supply :=
    (read_congr (f6 "totalSupply" rfl (by simp))).trans (f5.trans
      ((read_congr (f4 "totalSupply" rfl (by simp))).trans ((congrArg (readWord · supply) hs).trans r3)))
  have added : v.val = readWord s6.storage supply + wd s6 .here := SumInvariants.Accounting.checked hc
  rw [shares, ← minted, ← r6, ← added]
  exact (read_congr (f8 "totalSupply" rfl (by simp))).trans
    ((read_congr (f7 "totalSupply" rfl (by simp))).trans (read_save hsv))
/-- The body of `redeem(shares, receiver, owner)`. -/
theorem redeem_run (σ : State V _) (h : Word) (hr : Reports σ.storage σ.tx h) :
    After σ bodyOf[sumCall[V]{ redeem }]{ redeem }.runC fun u =>
      wd u .here = wd σ (.there (.there (.there .here))) * (h.val + 1) / (readWord σ.storage supply + 1000) := by
  refine guards rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl fun s3 ⟨f3, t3, l3⟩ => ?_
  apply seq; simp only [Stmt.runC]; apply callV; intro e he; cases he
  refine mono (previewRedeem_run _ h (hr.keep (f3 _ _ (by decide)) t3)) fun u ⟨hv, _, _⟩ => ?_
  intro e he
  refine keepLocal .here rfl (by decide) fun t lt => ?_
  have price : wd u (.there (.there (.there .here))) = wd s3 (.there (.there (.there .here))) *
    (h.val + 1) / (readWord s3.storage supply + 1000) := hv
  have paid : wd t .here = wd u (.there (.there (.there .here))) := congrArg Subtype.val lt
  have r3 : readWord s3.storage supply = readWord σ.storage supply := read_congr (f3 "totalSupply" rfl (by decide))
  rw [paid, price, r3, wd, l3]
/-- A whole `deposit` transaction: its result and the new supply. -/
theorem deposit_tx (σ : State V _) (h : Word) (hr : Reports σ.storage σ.tx h) (ha : Foreign σ.storage σ.tx) :
    After σ sumCall[V]{ deposit }.runC fun u =>
      wd u (.there .here) = wd σ (.there (.there .here)) * (readWord σ.storage supply + 1000) / (h.val + 1) ∧
      readWord u.storage supply = readWord σ.storage supply + wd u (.there .here) := by
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply declN; apply seq; apply callV; intro a ha'; cases ha'
  refine mono (deposit_run _ h hr ha) fun u hu => ?_
  intro e he
  apply seq; apply setV; intro w hw; cases hw; apply done
  exact hu
/-- A whole `redeem(shares, receiver, owner)` transaction: its result. -/
theorem redeem_tx (σ : State V _) (h : Word) (hr : Reports σ.storage σ.tx h) :
    After σ sumCall[V]{ redeem }.runC fun u =>
      wd u (.there .here) = wd σ (.there (.there (.there .here))) * (h.val + 1) / (readWord σ.storage supply + 1000) := by
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply declN; apply seq; apply callV; intro a ha'; cases ha'
  refine mono (redeem_run _ h hr) fun u hu => ?_
  intro e he
  apply seq; apply setV; intro w hw; cases hw; apply done
  exact hu

/-! ## The contract-wide property -/
/-- `S` = supply + 1000, `H` = held + 1: buying then selling at rounded-down prices. -/
private theorem roundTrip {a S H s b : Int} (hS : 0 < S) (hH : 0 < H) (ha : 0 ≤ a)
    (hs : s = a * S / H) (hb : b = s * (H + a) / (S + s)) : b ≤ a := by
  have h0 : 0 ≤ s := hs ▸ Int.ediv_nonneg (Int.mul_nonneg ha (by omega)) (by omega)
  have h1 : s * H ≤ a * S := hs ▸ Int.ediv_mul_le _ (by omega)
  have h2 : b * (S + s) ≤ s * (H + a) := hb ▸ Int.ediv_mul_le _ (by omega)
  refine Int.le_of_mul_le_mul_right (a := S + s) ?_ (by omega)
  have := Int.mul_comm s a
  simp only [Int.mul_add] at *; omega
/-- … and what the two roundings can cost. -/
private theorem loss {a S H s b : Int} (hS : 0 < S) (hH : 0 < H) (ha : 0 ≤ a)
    (hs : s = a * S / H) (hb : b = s * (H + a) / (S + s)) : (a - b - 1) * (S + s) < H := by
  have h0 : 0 ≤ s := hs ▸ Int.ediv_nonneg (Int.mul_nonneg ha (by omega)) (by omega)
  have h1 : a * S < (s + 1) * H := hs ▸ Int.lt_ediv_add_one_mul_self _ hH
  have h2 : s * (H + a) < (b + 1) * (S + s) := hb ▸ Int.lt_ediv_add_one_mul_self _ (by omega)
  have := Int.mul_comm s a
  have e : (a - b - 1) * (S + s) = a * S + a * s - (b + 1) * (S + s) := by
    rw [show a - b - 1 = a - (b + 1) by omega, Int.sub_mul, Int.mul_add]
  simp only [Int.mul_add, Int.add_mul, Int.one_mul] at *; omega
/-- `s = deposit(a, …)` in one transaction, then `out = redeem(s, …)` in another with
the supply `deposit` left, the token reporting `h` and then `h + a`: `out <= a`, and
`(a - out - 1) * (totalSupply + 1000) <= h` at the first supply. -/
theorem deposit_redeem (σ₁ σ₂ : State V _) (h h' : Word) {o₁ o₂}
    (first : Prog.run σ₁ sumCall[V]{ deposit } = .ok o₁)
    (second : Prog.run σ₂ sumCall[V]{ redeem } = .ok o₂)
    (foreign : Foreign σ₁.storage σ₁.tx)
    (before : Reports σ₁.storage σ₁.tx h) (after : Reports σ₂.storage σ₂.tx h')
    (paid : h'.val = h.val + wd σ₁ (.there (.there .here)))
    (same : readWord σ₂.storage supply = readWord o₁.st.storage supply)
    (all : wd σ₂ (.there (.there (.there .here))) = wd o₁.st (.there .here)) :
    wd o₂.st (.there .here) ≤ wd σ₁ (.there (.there .here)) ∧
    (wd σ₁ (.there (.there .here)) - wd o₂.st (.there .here) - 1) *
      (readWord σ₁.storage supply + 1000) ≤ h.val := by
  unfold Prog.run at first second; rw [Prog.runR_eq] at first second
  obtain ⟨hs, ht⟩ := deposit_tx σ₁ h before foreign _ first
  have hb := redeem_tx σ₂ h' after _ second
  rw [same, all, ht, paid] at hb
  have hS := (bounds σ₁.storage supply).1
  have hH := (word_bounds h).1
  have ha : 0 ≤ wd σ₁ (.there (.there .here)) := (word_bounds _).1
  generalize readWord σ₁.storage supply = S at *
  generalize wd σ₁ (.there (.there .here)) = a at *
  generalize wd o₁.st (.there .here) = s at *
  generalize wd o₂.st (.there .here) = b at *
  rw [show S + s + 1000 = S + 1000 + s by omega, show h.val + a + 1 = h.val + 1 + a by omega] at hb
  have le := roundTrip (S := S + 1000) (H := h.val + 1) (by omega) (by omega) ha hs hb
  have lt := loss (S := S + 1000) (H := h.val + 1) (by omega) (by omega) ha hs hb
  refine ⟨le, ?_⟩
  have s0 : 0 ≤ s := hs ▸ Int.ediv_nonneg (Int.mul_nonneg ha (by omega)) (by omega)
  rcases Int.lt_or_le (a - b - 1) 0 with neg | pos
  · have := Int.mul_nonneg (Int.le_of_lt (Int.neg_pos_of_neg neg)) (show 0 ≤ S + 1000 by omega)
    rw [Int.neg_mul] at this; omega
  · have := Int.mul_nonneg pos s0
    rw [Int.mul_add] at lt; omega
/-- The first depositor of a vault to which `d` was donated (no shares, the token
reporting `d`) gets back all but `d / 1000 + 1`: the donation costs about a
thousand times what it can take. -/
theorem donation_loss (σ₁ σ₂ : State V _) (d h' : Word) {o₁ o₂}
    (first : Prog.run σ₁ sumCall[V]{ deposit } = .ok o₁)
    (second : Prog.run σ₂ sumCall[V]{ redeem } = .ok o₂)
    (foreign : Foreign σ₁.storage σ₁.tx) (empty : readWord σ₁.storage supply = 0)
    (before : Reports σ₁.storage σ₁.tx d) (after : Reports σ₂.storage σ₂.tx h')
    (paid : h'.val = d.val + wd σ₁ (.there (.there .here)))
    (same : readWord σ₂.storage supply = readWord o₁.st.storage supply)
    (all : wd σ₂ (.there (.there (.there .here))) = wd o₁.st (.there .here)) :
    wd σ₁ (.there (.there .here)) - wd o₂.st (.there .here) ≤ d.val / 1000 + 1 := by
  have := (deposit_redeem σ₁ σ₂ d h' first second foreign before after paid same all).2
  rw [empty] at this; omega

/-! ## One donation, run -/
/-- A word. -/
private def w (n : Nat) : Word := PrimTy.ofIntD .uint n
/-- The transaction of account 5 at the vault 9, the token 3 reporting `h` and
accepting `transferFrom(5, 9, a)` or `transfer(5, a)`. -/
private def tx (h a : Nat) : TTx :=
  { msgSender := w 5, selfAddress := w 9
    ext := [(⟨w 3, "balanceOf", [.ofTyped (p := .uint) (w 9)]⟩, .ok [w h]),
      (⟨w 3, "transferFrom", [.ofTyped (p := .uint) (w 5), .ofTyped (p := .uint) (w 9), .ofTyped (p := .uint) (w a)]⟩, .ok [w 1]),
      (⟨w 3, "transfer", [.ofTyped (p := .uint) (w 5), .ofTyped (p := .uint) (w a)]⟩, .ok [w 1])] }
/-- The empty vault over the token 3. -/
private def fresh : Storage V :=
  ((Storage.init V).save (.ofRoot (T := .prim .uint) "asset" rfl) (.prim (w 3))).getD (Storage.init V)
/-- `deposit(a, 5)` from `st`: the shares and the storage left. -/
private def dep (st : Storage V) (h a : Nat) : Option (Int × Storage V) :=
  let σ : State V [.old, .val .uint, .val .uint] :=
    { storage := st, H := [], heap := Heap.empty, env := (st, w 5, w a, ()), tx := tx h a }
  match Prog.run σ sumCall[V]{ deposit } with
  | .ok o => some (wd o.st (.there .here), o.st.storage)
  | .error _ => none
/-- `redeem(s, 5, 5)` from `st`, paying `a`: the assets. -/
private def red (st : Storage V) (h a s : Nat) : Option Int :=
  let σ : State V [.old, .val .uint, .val .uint, .val .uint] :=
    { storage := st, H := [], heap := Heap.empty, env := (st, w 5, w 5, w s, ()), tx := tx h a }
  match Prog.run σ sumCall[V]{ redeem } with
  | .ok o => some (wd o.st (.there .here))
  | .error _ => none

/-! 10000 donated to the empty vault, then `deposit(1000)` gives 99 shares, worth 990:
the loss 10 is within `10000 / 1000 + 1`. A deposit worth no share reverts. -/
#guard (dep fresh 10000 1000).map (·.1) == some 99
#guard ((dep fresh 10000 1000).bind fun r => red r.2 11000 990 99) == some 990
#guard (dep fresh 10000 10).isNone

/-! Kernel-only axioms (`donation_loss` uses `deposit_redeem`). -/
/-- info: 'Solidity.Examples.Stress.VaultVirtualShares.Runs.donation_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms donation_loss

end Solidity.Examples.Stress.VaultVirtualShares.Runs
