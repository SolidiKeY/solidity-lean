import Solidity.Examples.SumInvariants.Burnable
import Solidity.Examples.Benchmark.TokenExtensions.RoleMint

/-!
# Role-gated mint: under `sum(_balances) == _totalSupply` the unchecked credit does not wrap

`mintCore_run` and `mint_run` give the storage effect of every successful run from an arbitrary typed
store (`Minted`): the checked supply addition, the credit modulo the word size, and the frame of the
other roots. Under the sum invariant `inv`, always a visible hypothesis, `Minted.fits` bounds the
credit and `Minted.exact` removes the modulus. The six functions of the contract keep `inv`.
`mint_minter` gives the caller's role in the pre-state, from the calculus proof `mint_gated`. Reverted
runs are not covered: `Keeps` and the theorems here speak of `.ok` runs only.

These are not proofs of `mintCore_obligation` and `mint_obligation` in
`Benchmark/TokenExtensions/RoleMint.lean`, which have no invariant hypothesis and stay unknown;
`mintCore_wraps` and `mint_wraps` show that the credit does wrap without it.
-/

namespace Solidity.Examples.SumInvariants.RoleMint
open Operations Accounting MappingSum Burnable Solidity.Examples.Benchmark.TokenExtensions.RoleMint
attribute [local semireducible] Path.append Path.index

section General
variable {C : Contract} {Γ : Ctx} {σ : State C Γ} {m : MapSlot C} {p : SRef C (.prim .uint)}
  {s t u : Storage C} {k a v w : Word}

/-- What a mint does to `m` and `p`: a checked addition of `a` to `p`, then an addition of `a` to
`m[k]` modulo the word size. No relation between the sum of `m` and `p` is assumed. -/
structure Minted (m : MapSlot C) (p : SRef C (.prim .uint)) (s t : Storage C) (k a : Word) :
    Prop where
  supply : readWord t p = readWord s p + a.val
  credited : readWord t (m.cell k) = (readWord s (m.cell k) + a.val) % Semantics.uintBound
  sum : m.sum t = m.sum s - readWord s (m.cell k) + readWord t (m.cell k)
  frame : ∀ {T : Ty} (r : SRef C T), r.root ≠ p.root → r.root ≠ m.name → t.find r = s.find r

/-- A write leaves the reads at another root alone. -/
theorem find_frame {T U : Ty} {r : SRef C T} {q : SRef C U} {x : SVal T} (ne : q.root ≠ r.root)
    (hs : s.save r x = some t) : t.find q = s.find q := by
  apply Storage.find_save_frame _ hs
  rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact Ne.symm ne

/-- The checked supply write, then the unchecked credit. -/
theorem Minted.of_writes (ne : m.name ≠ p.root) (hv : v.val = readWord s p + a.val)
    (hs : s.save p (.prim v) = some t)
    (hw : w.val = (readWord t (m.cell k) + a.val) % Semantics.uintBound)
    (hu : t.save (m.cell k) (.prim w) = some u) : Minted m p s u k a := by
  have hb : readWord t (m.cell k) = readWord s (m.cell k) := root_frame (Ne.symm ne) hs
  refine ⟨?_, ?_, ?_, fun r h₁ h₂ => (find_frame h₂ hu).trans (find_frame h₁ hs)⟩
  · rw [root_frame (p := p) ne hu, read_save hs, hv]
  · rw [read_save hu, hw, hb]
  · rw [MapSlot.sum_save _ _ _ _ _ hu, read_save hu, MapSlot.frame _ (Ne.symm ne) hs, hb]

/-- Under the sum invariant the unchecked credit does not wrap: the old entry is at most the old
sum, which is the old word at `p`, and the checked addition to that word succeeded. -/
theorem Minted.fits (h : Minted m p s t k a) (hi : equals m p s) :
    readWord s (m.cell k) + a.val < Semantics.uintBound := by
  have := m.le_sum s k; have := bounds t p; have := h.supply; unfold equals at hi; omega

/-- Under the sum invariant the credit is exact. -/
theorem Minted.exact (h : Minted m p s t k a) (hi : equals m p s) :
    readWord t (m.cell k) = readWord s (m.cell k) + a.val := by
  have := bounds s (m.cell k); have := PrimTy.uint_nonneg a
  rw [h.credited, Int.emod_eq_of_lt (by omega) (h.fits hi)]

/-- A mint keeps the sum invariant. -/
theorem Minted.keeps (h : Minted m p s t k a) (hi : equals m p s) : equals m p t := by
  have := h.sum; have := h.exact hi; have := h.supply; unfold equals at hi ⊢; omega

variable {R : State C Γ → Prop}

/-- Storage assignment, with the resolved reference and the write kept. -/
theorem assignAt {q : PrimTy} {l : Loc C Γ (.prim q)} {e : Src C Γ (.prim q)}
    (h : ∀ r x t, l.resolveT σ = .ok r → σ.storage.save r x = some t → R (σ.withStorage t)) :
    After σ (TRun.assign l e) R := by
  intro o hr; obtain ⟨x, _, hr⟩ := tbind_ok_inv hr; obtain ⟨r, hl, hr⟩ := tbind_ok_inv hr
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he; exact h r x t hl (TRes.ofOpt_ok ht)

/-- `Operations.nested` for a nested mapping with any value type. -/
theorem nested_root {n : Name} {T : Ty} {i j : Simple C Γ .uint} {r : SRef C T}
    {ha : C.rootType n = some (.ref (.mapping .uint (.ref (.mapping .uint T))))}
    (h : (Loc.index .map (.loc (.index .map (.loc (.root n ha)) (.simple i)))
      (.simple j)).resolveT σ = .ok r) : r.root = n := by
  obtain ⟨r, hr, h⟩ := tbind_ok_inv h; obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h; cases h; cases hr; rfl

/-- What a box says of a call holds, up to the locals, after the same call with the same argument
values from other caller locals. -/
theorem recall {Γ' ps Γf : Ctx} (env : TEnv C σ.H Γ') {f g : Name}
    {args : Args C Γ ps} {args' : Args C Γ' ps} {body : Prog C ps Γf}
    {Q : State C Γ' → Prop} {o e}
    (hr : Prog.run σ (.cons (.call f args (.rets .nil) body) .nil) = .ok o)
    (hq : Modality.box.afterRunTR Q
      (Prog.runFrames (σ.withEnv env) (.cons (.call g args' .none body) .nil) .nil))
    (he : args.evalT σ = .ok e) (he' : args'.evalT (σ.withEnv env) = .ok e) :
    ∃ t, Q t ∧ t.glob = o.st.glob := by
  unfold Prog.run at hr; rw [Prog.runR_eq] at hr
  simp only [Prog.runC, Stmt.runC] at hr
  unfold TRun.seq at hr; split at hr
  · rename_i b hb; cases hr
    obtain ⟨e₁, h₁, hb⟩ := tbind_ok_inv hb; rw [he] at h₁; cases h₁
    obtain ⟨x, hx, hb⟩ := tbind_ok_inv hb; cases hb
    have hr' : Prog.run (σ.withEnv env) (.cons (.call g args' .none body) .nil) =
        .ok ⟨x.st.withEnv (TEnv.wk x.ext Γ' env), x.ext⟩ := by
      unfold Prog.run; rw [Prog.runR_eq]; simp only [Prog.runC, Stmt.runC]
      unfold TRun.seq TRun.call; rw [he']
      have hx : body.runC (CallRet.none.enterT (Γ := Γ') ((σ.withEnv env).withEnv e)).st =
        .ok x := hx
      simp only [bind, Except.bind]; rw [hx]; rfl
    rw [Prog.runFrames_ok _ hr'] at hq
    exact ⟨_, hq.1, rfl⟩
  · cases hr

/-- The calculus reads a storage word where `Storage.find` finds it. -/
theorem denote_find {τ : State C Γ} {q : PrimTy} {l : Tm C Γ (.path (.prim q))}
    {r : SRef C (.prim q)} (h : l.eval τ = some r) :
    (Tm.app2 .find (.app0 .storage) l).denote τ = some (SVal.wordOf (τ.storage.find r)) := by
  have hl : l.denote τ = .ref r := Tm.denote_eval τ l r h
  change some (τ.storage.obs.word (l.denote τ)) = _
  rw [hl, Storage.obs_word_ref, SVal.obs_word, Storage.find, SVal.find_eq_findM]

end General

/-- `_balances`. -/
abbrev bal : MapSlot RoleMint := ⟨"_balances", rfl⟩
/-- `_totalSupply`. -/
abbrev sup : SRef RoleMint (.prim .uint) := .ofRoot "_totalSupply" rfl
/-- The sum of `_balances` is `_totalSupply`: `MappingSum.conserved`, whose names are fixed to
`balanceOf` and `totalSupply`, at this contract's names. -/
abbrev inv : Storage RoleMint → Prop := equals bal sup

/-- The second parameter of `_mint` and `mint`, read from the caller's locals: the pre-state name
`old`, then the parameters, last one first. -/
abbrev amount (σ : State RoleMint [.old, .val .uint, .val .uint]) : Word :=
  TEnv.get (.there .here) σ.env
/-- The first parameter of `_mint` and `mint`. -/
abbrev receiver (σ : State RoleMint [.old, .val .uint, .val .uint]) : Word :=
  TEnv.get (.there (.there .here)) σ.env

/-- The body of `_mint`. -/
local macro "mintBody " h:ident : tactic => `(tactic|
  (apply seq; apply MappingSum.require
   apply seq; apply rootOp; intro v t hc hs
   apply seq; refine wrapping (op := .addW) resolve (Or.inl rfl) fun w u hw hu => ?_
   apply MappingSum.done
   have $h := Minted.of_writes (m := bal) (p := sup)
     (by exact (by decide : "_balances" ≠ "_totalSupply")) (checked hc) hs (checked hw) hu))

/-- Every successful `_mint(account, amount)` has the effect `Minted`. -/
theorem mintCore_run {σ : State RoleMint [.old, .val .uint, .val .uint]} {o}
    (hr : Prog.run σ sumCall[RoleMint]{ _mint } = .ok o) :
    Minted bal sup σ.storage o.st.storage (receiver σ) (amount σ) := by
  refine steps (Q := fun u => Minted bal sup σ.storage u.storage _ _) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine enter fun e he τ hτ => ?_; cases he; mintBody h
  intro g; apply MappingSum.done; subst hτ; exact h

/-- Every successful `mint(to, amount)` has the effect `Minted`. -/
theorem mint_run {σ : State RoleMint [.old, .val .uint, .val .uint]} {o}
    (hr : Prog.run σ sumCall[RoleMint]{ mint } = .ok o) :
    Minted bal sup σ.storage o.st.storage (receiver σ) (amount σ) ∧ o.st.tx = σ.tx := by
  refine steps (Q := fun u => Minted bal sup σ.storage u.storage _ _ ∧ u.tx = σ.tx) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  apply seq; apply decl; intro b
  apply seq; refine enter fun e _ ρ hρ => ?_
  apply seq; apply localWrite; intro c; apply MappingSum.done; intro g
  apply seq; apply MappingSum.require
  apply seq; refine enter fun e he π hπ => ?_; cases he; mintBody h
  intro g; apply MappingSum.done; intro g; apply MappingSum.done
  subst hπ hρ hτ; exact ⟨h, rfl⟩

/-! ## The sum invariant -/

/-- The initial storage. -/
theorem initial : inv (Storage.init RoleMint) := equals_init bal rfl
/-- The internal mint. -/
theorem mintCore_keeps : Keeps inv sumCall[RoleMint]{ _mint } :=
  fun _ _ hi hr => (mintCore_run hr).keeps hi
/-- The role-gated mint. -/
theorem mint_keeps : Keeps inv sumCall[RoleMint]{ mint } :=
  fun _ _ hi hr => (mint_run hr).1.keeps hi

/-- A call that only reads storage, into a local. -/
local macro "readCall " h:ident : tactic => `(tactic|
  (refine invoke (I := inv) $h (fun s hs => ?_) ?_
   · apply seq; apply localWrite; intro _; apply MappingSum.done; exact hs))
/-- Enter a function. -/
local macro "entry " h:ident : tactic => `(tactic|
  (apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]
   apply seq; refine invoke (I := inv) hi ?_ fun s hs => MappingSum.done hs
   intro s $h))
/-- The body of `_grantRole`: one write of `_members`, or none. -/
local macro "grantBody " h:ident : tactic => `(tactic|
  (apply seq; apply decl; intro _
   apply seq; readCall $h; intro s hs
   apply seq; refine branch ?_ (MappingSum.done (MappingSum.done hs))
   apply seq; refine assignAt fun r x t hl ht => ?_
   apply MappingSum.done; apply MappingSum.done
   exact (Same.save (m := bal) (p := sup)
     (by rw [nested_root hl]; exact (by decide : "_members" ≠ "_balances"))
     (by rw [nested_root hl]; exact (by decide : "_members" ≠ "_totalSupply")) ht).keeps hs))

/-- The role test. -/
theorem hasRole_keeps : Keeps inv sumCall[RoleMint]{ hasRole } := by
  apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]
  apply seq; apply decl; intro _; apply seq; readCall hi; intro s hs
  apply seq; apply localWrite; intro _; apply MappingSum.done; exact hs
/-- The admin role of a role. -/
theorem getRoleAdmin_keeps : Keeps inv sumCall[RoleMint]{ getRoleAdmin } := by
  apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]
  apply seq; apply decl; intro _; apply seq; readCall hi; intro s hs
  apply seq; apply localWrite; intro _; apply MappingSum.done; exact hs
/-- The internal grant, for a new and for an existing member. -/
theorem grantRoleCore_keeps : Keeps inv sumCall[RoleMint]{ _grantRole } := by
  entry h; grantBody h
/-- The grant by an admin. -/
theorem grantRole_keeps : Keeps inv sumCall[RoleMint]{ grantRole } := by
  entry h; apply seq; apply decl; intro _; apply seq; readCall h; intro s h
  apply seq; apply decl; intro _; apply seq; readCall h; intro s h
  apply seq; apply MappingSum.require
  apply seq; refine invoke (I := inv) h ?_ fun s hs => MappingSum.done hs
  intro s h; grantBody h

/-! ## The credit does not wrap under the invariant -/

/-- What the invariant adds to a mint of `a` to `k`: the old balance is at most the old supply, the
credit stays below the word bound, the balance rises by exactly `a`, and the antecedent of the
port's wrap clause, `\old(_balances[k]) > 2^256 - 1 - a`, is false. -/
def Exact (s t : Storage RoleMint) (k a : Word) : Prop :=
  readWord s (bal.cell k) ≤ readWord s sup ∧
    readWord s (bal.cell k) + a.val < Semantics.uintBound ∧
    readWord t (bal.cell k) = readWord s (bal.cell k) + a.val ∧
    ¬ readWord s (bal.cell k) > Semantics.uintBound - 1 - a.val

/-- The literal of the port's specification. -/
example : Semantics.uintBound - 1 =
    115792089237316195423570985008687907853269984665640564039457584007913129639935 := by decide

/-- A mint from a store with the invariant. -/
theorem Exact.of {s t : Storage RoleMint} {k a : Word} (h : Minted bal sup s t k a)
    (hi : inv s) : Exact s t k a :=
  ⟨hi ▸ bal.le_sum s k, h.fits hi, h.exact hi, by have := h.fits hi; omega⟩

/-- `_mint(account, amount)`. -/
theorem mintCore_exact {σ : State RoleMint [.old, .val .uint, .val .uint]} {o}
    (hi : inv σ.storage) (hr : Prog.run σ sumCall[RoleMint]{ _mint } = .ok o) :
    Exact σ.storage o.st.storage (receiver σ) (amount σ) := .of (mintCore_run hr) hi
/-- `mint(to, amount)`. -/
theorem mint_exact {σ : State RoleMint [.old, .val .uint, .val .uint]} {o}
    (hi : inv σ.storage) (hr : Prog.run σ sumCall[RoleMint]{ mint } = .ok o) :
    Exact σ.storage o.st.storage (receiver σ) (amount σ) := .of (mint_run hr).1 hi

/-! ## The caller's role

No invariant is needed. `mint_gated` states the role in the state after the call, for a call from its
own locals; `recall` carries it to the calls of `sumCall`, and `Minted.frame` back to the pre-state. -/

/-- `_members[r][x]`. -/
abbrev member (r x : Word) : SRef RoleMint (.prim .bool) :=
  ⟨"_members", rfl, .key r (.key x .nil)⟩
/-- `_minterRole`. -/
abbrev minterRole : SRef RoleMint (.prim .uint) := .ofRoot "_minterRole" rfl

/-- The index step from `_members[r]` to `_members[r][x]`. -/
theorem member_at (s : Storage RoleMint) (r x : Word) :
    s.atT (.map (k := .uint) (V := .prim .bool)) ⟨"_members", rfl, .key r .nil⟩ x =
      some (member r x) := by
  have h : ∃ v, s.find (⟨"_members", rfl, .key r .nil⟩ : SRef RoleMint
      (.ref (.mapping .uint (.prim .bool)))) = some v := by
    change ∃ v, (s.get (f := "_members") _).find (.key r .nil) = some v
    cases s.get (f := "_members") (T := .ref (.mapping .uint (.ref (.mapping .uint (.prim .bool)))))
      rfl with
    | map entries d => rw [SVal.find_key]; split <;> exact ⟨_, rfl⟩
  obtain ⟨v, h⟩ := h
  unfold Storage.atT Storage.checkIndex SRef.index SRef.append; rw [h]
  rw [show Path.index (.map (k := .uint) (V := .prim .bool)) x = .key x .nil from rfl,
    Path.append_key, Path.append_nil]
  cases v; rfl

/-- `x` has the minter role in `s`. -/
def Minter (s : Storage RoleMint) (x : Word) : Prop :=
  ∃ r, s.find minterRole = some (.prim r) ∧ s.find (member r x) = some (.prim true)

/-- A successful `mint(to, amount)` had a caller with the minter role in the pre-state. -/
theorem mint_minter {σ : State RoleMint [.old, .val .uint, .val .uint]} {o}
    (hr : Prog.run σ sumCall[RoleMint]{ mint } = .ok o) :
    Minter σ.storage σ.tx.msgSender := by
  obtain ⟨h, ht⟩ := mint_run hr
  obtain ⟨a, ha⟩ : ∃ a : Word, a ≠ receiver σ := by
    by_cases e : (⟨0, by decide⟩ : Word) = receiver σ
    · exact ⟨⟨1, by decide⟩, fun e' => by rw [← e] at e'; cases e'⟩
    · exact ⟨_, e⟩
  have g := Proves.fmlValid mint_gated σ.glob
  simp only [holds] at g
  obtain ⟨a₀, h₀⟩ : ∃ v, v = SVal.wordOf (σ.storage.find (bal.cell a)) := ⟨_, rfl⟩
  obtain ⟨t₀, h₁⟩ : ∃ v, v = SVal.wordOf (σ.storage.find sup) := ⟨_, rfl⟩
  have g := g (amount σ) (receiver σ) a a₀ t₀ ⟨(congrArg some h₁).trans
      (by symm; exact denote_find (r := sup) rfl), (congrArg some h₀).trans
      (by symm; exact denote_find (r := bal.cell a) rfl), fun e => ha (Option.some.inj e)⟩
  obtain ⟨t, ⟨g, -⟩, hg⟩ := recall
    (Γ' := [.val .uint, .val .uint, .val .uint, .val .uint, .val .uint]) (σ := σ)
    (t₀, a₀, a, receiver σ, amount σ, ()) hr g rfl rfl
  have hs : t.storage = o.st.storage := congrArg State.storage hg
  have hx : t.tx = σ.tx := (congrArg State.tx hg).trans ht
  obtain ⟨r, hm⟩ : ∃ r, t.storage.find minterRole = some (.prim r) := by
    cases e : t.storage.find minterRole with
    | none => cases e
    | some v => cases v; exact ⟨_, rfl⟩
  have hw : Tm.eval t (.app2 .find (.app0 .storage) (.app0 (.root "_minterRole" rfl))) = some r := by
    have h : (t.storage.find minterRole).bind (fun v => some v.view) = some r := by rw [hm]; rfl
    exact h
  replace g := (denote_find (r := member r t.tx.msgSender) (by
    change Op2.eval _ (.at .map) (Op2.eval _ (.at .map) _ (Tm.eval t
      (.app2 .find (.app0 .storage) (.app0 (.root "_minterRole" rfl))))) _ = _
    rw [hw]; exact member_at t.storage r _)).symm.trans g
  have g : SVal.wordOf (t.storage.find (member r t.tx.msgSender)) = true := Option.some.inj g
  rw [hx, hs, h.frame _ (by exact (by decide : "_members" ≠ "_totalSupply"))
    (by exact (by decide : "_members" ≠ "_balances"))] at g
  rw [hs, h.frame _ (by exact (by decide : "_minterRole" ≠ "_totalSupply"))
    (by exact (by decide : "_minterRole" ≠ "_balances"))] at hm
  refine ⟨r, hm, ?_⟩
  cases e : σ.storage.find (member r σ.tx.msgSender) with
  | none => rw [e] at g; cases g
  | some v => rw [e] at g; cases v; cases g; rfl

/-! ## Control: the invariant is needed -/

private def one : Word := ⟨1, by decide⟩
private def zero : Word := ⟨0, by decide⟩
private def top : Word := ⟨Semantics.uintBound - 1, by decide⟩
/-- `_balances[1] == 2^256 - 1` and `_totalSupply == 0`; the caller `0` is a minter. -/
private def unbalanced : Storage RoleMint :=
  (((Storage.init RoleMint).save (bal.cell one) (.prim top)).bind
    (·.save (member zero zero) (.prim true))).getD (Storage.init RoleMint)
private def start : State RoleMint [.old, .val .uint, .val .uint] :=
  { State.init RoleMint with storage := unbalanced, env := (unbalanced, one, one, ()) }

/-- `¬ inv`, and a call whose unchecked credit of `1` wraps the receiver's balance to zero. -/
def Wraps (P : Prog RoleMint [.old, .val .uint, .val .uint] [.old, .val .uint, .val .uint]) :
    Prop := ∃ σ o, ¬ inv σ.storage ∧ Prog.run σ P = .ok o ∧ (amount σ).val = 1 ∧
  readWord σ.storage (bal.cell (receiver σ)) = Semantics.uintBound - 1 ∧
  readWord o.st.storage (bal.cell (receiver σ)) = 0

/-- The control from its run. -/
private theorem Wraps.of {P} (ok : (Prog.run start P).toBool = true)
    (h : ∀ {o}, Prog.run start P = .ok o →
      Minted bal sup start.storage o.st.storage (receiver start) (amount start)) : Wraps P := by
  have hb : readWord start.storage (bal.cell one) = Semantics.uintBound - 1 := by decide +kernel
  have hp : readWord start.storage sup = 0 := by decide +kernel
  cases hr : Prog.run start P with
  | error e => rw [hr] at ok; cases ok
  | ok o =>
    refine ⟨start, o, fun hi => ?_, hr, rfl, hb, ?_⟩
    · have := bal.le_sum start.storage one; unfold inv equals at hi
      unfold Semantics.uintBound at hb; omega
    · have := (h hr).credited; rw [show receiver start = one from rfl, hb] at this
      exact this.trans rfl

/-- From a typed store without the invariant a successful `_mint(1, 1)` wraps the credit, so the
hypothesis of `mintCore_exact` is needed. -/
theorem mintCore_wraps : Wraps sumCall[RoleMint]{ _mint } := .of (by decide +kernel) mintCore_run
/-- The same for `mint(1, 1)`, called by a minter, and `mint_exact`. -/
theorem mint_wraps : Wraps sumCall[RoleMint]{ mint } :=
  .of (by decide +kernel) fun hr => (mint_run hr).1

/-- info: 'Solidity.Examples.SumInvariants.RoleMint.initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms initial
/-- info: 'Solidity.Examples.SumInvariants.RoleMint.mintCore_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mintCore_keeps
/-- info: 'Solidity.Examples.SumInvariants.RoleMint.mint_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mint_keeps
/-- info: 'Solidity.Examples.SumInvariants.RoleMint.hasRole_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasRole_keeps
/-- info: 'Solidity.Examples.SumInvariants.RoleMint.getRoleAdmin_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms getRoleAdmin_keeps
/-- info: 'Solidity.Examples.SumInvariants.RoleMint.grantRoleCore_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grantRoleCore_keeps
/-- info: 'Solidity.Examples.SumInvariants.RoleMint.grantRole_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grantRole_keeps
/-- info: 'Solidity.Examples.SumInvariants.RoleMint.mintCore_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mintCore_exact
/-- info: 'Solidity.Examples.SumInvariants.RoleMint.mint_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mint_exact
/-- info: 'Solidity.Examples.SumInvariants.RoleMint.mint_minter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mint_minter
/-- info: 'Solidity.Examples.SumInvariants.RoleMint.mintCore_wraps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mintCore_wraps
/-- info: 'Solidity.Examples.SumInvariants.RoleMint.mint_wraps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mint_wraps
end Solidity.Examples.SumInvariants.RoleMint
