import Solidity.Examples.Benchmark.Defi.ERC4626.Shares
import Solidity.Examples.Benchmark.Tokens.ERC20Burnable

/-!
# ERC20Burnable: burns keep `sum(_balances) == _totalSupply`

`burnCore_run`, `burn_run` and `burnFrom_run` give the storage effect of every successful run
from an arbitrary typed store (`Burned`): the debit, the frame of the other balances, and the
supply modulo the word size. Under the sum invariant `inv`, always a visible hypothesis,
`Burned.exact` removes the modulus. Reverted runs are not covered: `Keeps` and the theorems here
speak of `.ok` runs only.

These are not proofs of the four obligations in `Benchmark/Tokens/ERC20Burnable.lean`, which have
no invariant hypothesis; `unchecked_wraps` shows that the unchecked supply subtraction does wrap
without it. `MappingSum.conserved` and the debit and burn steps of `Accounting.lean` are fixed to
the names `balanceOf` and `totalSupply`, so the section `General` states the burn for any mapping
and any supply reference at another root.
-/
namespace Solidity.Examples.SumInvariants.Burnable
open Operations Accounting MappingSum Solidity.Examples.Benchmark.Tokens.ERC20Burnable

section General
variable {C : Contract} {Γ : Ctx} {σ : State C Γ} {m : MapSlot C} {p : SRef C (.prim .uint)}
  {s t u : Storage C} {k a v w : Word}

/-- What a burn does to `m` and `p`: it debits `m[k]` by `a` and subtracts `a` from `p` modulo the
word size. No relation between the sum of `m` and `p` is assumed, and other roots are not described. -/
structure Burned (m : MapSlot C) (p : SRef C (.prim .uint)) (s t : Storage C) (k a : Word) :
    Prop where
  covered : a.val ≤ readWord s (m.cell k)
  debited : readWord t (m.cell k) = readWord s (m.cell k) - a.val
  others : ∀ j, j ≠ k → readWord t (m.cell j) = readWord s (m.cell j)
  sum : m.sum t = m.sum s - a.val
  supply : readWord t p = (readWord s p - a.val) % Semantics.uintBound

/-- References at different roots are independent. -/
theorem root_frame {T : Ty} {r : SRef C T} {x : SVal T} (ne : r.root ≠ p.root)
    (hs : s.save r x = some t) : readWord t p = readWord s p := by
  apply read_frame _ hs
  rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact ne

/-- The debit of a balance that was read into a local, followed by the wrapping supply write. -/
theorem Burned.of_writes (ne : m.name ≠ p.root) (hc : a.val ≤ readWord s (m.cell k))
    (hv : v.val = (readWord s (m.cell k) - a.val) % Semantics.uintBound)
    (hs : s.save (m.cell k) (.prim v) = some t)
    (hw : w.val = (readWord t p - a.val) % Semantics.uintBound)
    (hu : t.save p (.prim w) = some u) : Burned m p s u k a := by
  have hf (j) : readWord u (m.cell j) = readWord t (m.cell j) := root_frame (Ne.symm ne) hu
  have hv : v.val = readWord s (m.cell k) - a.val := by
    have := bounds s (m.cell k); have := PrimTy.uint_nonneg a
    rw [hv, Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨hc, ?_, fun j hj => (hf j).trans
    ((Moved.entry (p := p) (d := -a.val) rfl (Ne.symm ne) (by omega) hs).others j hj), ?_, ?_⟩
  · rw [hf, read_save hs, hv]
  · rw [MapSlot.frame _ (Ne.symm ne) hu, MapSlot.sum_save _ _ _ _ _ hs, hv]; omega
  · rw [read_save hu, hw, root_frame (p := p) ne hs]

/-- Under the sum invariant the burned amount is at most the supply. -/
theorem Burned.le_supply (h : Burned m p s t k a) (hi : equals m p s) : a.val ≤ readWord s p :=
  Int.le_trans h.covered (hi ▸ m.le_sum s k)

/-- Under the sum invariant the wrapping supply subtraction is exact. -/
theorem Burned.exact (h : Burned m p s t k a) (hi : equals m p s) :
    readWord t p = readWord s p - a.val := by
  have := h.le_supply hi; have := bounds s p; have := PrimTy.uint_nonneg a
  rw [h.supply, Int.emod_eq_of_lt (by omega) (by omega)]

/-- A burn keeps the sum invariant. -/
theorem Burned.keeps (h : Burned m p s t k a) (hi : equals m p s) : equals m p t := by
  unfold equals at hi ⊢; rw [h.sum, h.exact hi, hi]

/-- The cells and the sum of `m`, and the word at `p`, are the same in two stores. -/
def Same (m : MapSlot C) (p : SRef C (.prim .uint)) (s t : Storage C) : Prop :=
  (∀ k, readWord t (m.cell k) = readWord s (m.cell k)) ∧ m.sum t = m.sum s ∧
    readWord t p = readWord s p

/-- A write at a third root. -/
theorem Same.save {T : Ty} {r : SRef C T} {x : SVal T} (hm : r.root ≠ m.name)
    (hp : r.root ≠ p.root) (hs : s.save r x = some t) : Same m p s t :=
  ⟨fun _ => root_frame hm hs, MapSlot.frame _ hm hs, root_frame hp hs⟩

/-- Such a write keeps the sum invariant. -/
theorem Same.keeps (h : Same m p s t) (hi : equals m p s) : equals m p t := by
  unfold equals at hi ⊢; rw [h.2.1, h.2.2, hi]

/-- A burn after a write elsewhere is a burn from the first store. -/
theorem Burned.after (h : Burned m p t u k a) (hs : Same m p s t) : Burned m p s u k a := by
  obtain ⟨hb, hm, hp⟩ := hs; obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  rw [hb] at h₁ h₂; rw [hm] at h₄; rw [hp] at h₅
  exact ⟨h₁, h₂, fun j hj => (h₃ j hj).trans (hb j), h₄, h₅⟩

/-- In the initial storage the sum and the root word are both zero. -/
theorem equals_init (m : MapSlot C) {n : Name} (hp : C.rootType n = some (.prim .uint)) :
    equals m (.ofRoot n hp) (Storage.init C) := by
  unfold equals; rw [MapSlot.initial]; unfold readWord Storage.find Storage.init
  dsimp only [SRef.ofRoot]; rw [SFields.dflt_get hp]; rfl

variable {R : State C Γ → Prop}

/-- `require(x >= a)` on two simple operands, with the comparison kept. -/
theorem requireGe {x a : Simple C Γ .uint} {ha : BinOp.ge.accepts .uint = true}
    {hq : BinOp.ge.ret .uint = .bool} (h : (a.evalT σ).val ≤ (x.evalT σ).val → R σ) :
    After σ (TRun.require (.binop .ge ha hq (.simple x) (.simple a))) R := by
  intro o hr; obtain ⟨v, hv, hr⟩ := tbind_ok_inv hr
  split at hr
  · rename_i e; cases hr; apply h; cases hv; exact of_decide_eq_true e
  · cases hr

/-- Bind a local and keep the equation for its initial value. -/
theorem declValue {q : PrimTy} {e : Val C Γ q} {Q : State C (.val q :: Γ) → Prop}
    (h : ∀ v, e.evalT σ = .ok v → Q (σ.push (t := .val q) v)) :
    After σ (TRun.declLocal q (some e)) Q := by
  intro o hr; obtain ⟨v, hv, he⟩ := tbind_ok_inv hr; cases he; exact h v hv

/-- The value that a local initialized from a word reference holds. -/
theorem read_value {l : Loc C Γ (.prim .uint)} (hl : l.resolveT σ = .ok p)
    (h : (Val.read l).evalT σ = .ok v) : v.val = readWord σ.storage p := by
  obtain ⟨r, hr, h⟩ := tbind_ok_inv h; rw [hl] at hr; cases hr
  obtain ⟨x, hx, h⟩ := tbind_ok_inv h; cases h
  unfold readWord; rw [TRes.ofOpt_ok hx]; cases x; rfl

/-- `l = x - a` in an unchecked block, with both operands simple: the shape in which the balance
was read into a local before the debit. -/
theorem assignSubW {l : Loc C Γ (.prim .uint)} {x a : Simple C Γ .uint}
    {ha : BinOp.subW.accepts .uint = true} {hq : BinOp.subW.ret .uint = .uint}
    (hl : l.resolveT σ = .ok p)
    (h : ∀ (v : Word) t, v.val = ((x.evalT σ).val - (a.evalT σ).val) % Semantics.uintBound →
      σ.storage.save p (.prim v) = some t → R (σ.withStorage t)) :
    After σ (TRun.assign l (.val (.binop .subW ha hq (.simple x) (.simple a)))) R := by
  intro o hr; obtain ⟨y, hy, hr⟩ := tbind_ok_inv hr
  obtain ⟨r, hr', hr⟩ := tbind_ok_inv hr; rw [hl] at hr'; cases hr'
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
  obtain ⟨v, hv, he⟩ := tbind_ok_inv hy; cases he
  exact h v t (checked (TRes.ofOpt_ok hv)) (TRes.ofOpt_ok ht)

/-- Enter a call with its evaluated arguments, and return to the caller's locals. The rule
`MappingSum.invoke` keeps only a predicate of the storage; this one keeps the frame. -/
theorem enter {ps rs Γf Δ : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {ext : Ext (rs ++ ps) Γf} {body : TStep C (rs ++ ps) Γf} {Q : State C Δ → Prop}
    (h : ∀ e, args.evalT σ = .ok e → ∀ τ, τ = (ret.enterT (σ.withEnv e)).st →
      After τ body (fun u => ∀ g : σ.H <+: u.H, Q (u.withEnv (ret.leaveT (TEnv.wk g Γ σ.env)
        (TEnv.take rs (TEnv.drop ext u.env)))))) :
    After σ (TRun.call args ret ext body) Q := by
  intro o hr; obtain ⟨e, he, hr⟩ := tbind_ok_inv hr
  obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr; cases hr; exact h e he _ rfl x hx _

/-- Read one program run as a run of its steps. -/
theorem steps {Δ : Ctx} {P : Prog C Γ Δ} {Q : State C Δ → Prop}
    (h : After σ P.runC Q) {o : Out C σ.H Δ} (hr : Prog.run σ P = .ok o) : Q o.st := by
  unfold Prog.run at hr; rw [Prog.runR_eq] at hr; exact h o hr

end General

/-- `_balances`. -/
abbrev bal : MapSlot ERC20Burnable := ⟨"_balances", rfl⟩
/-- `_totalSupply`. -/
abbrev sup : SRef ERC20Burnable (.prim .uint) := .ofRoot "_totalSupply" rfl
/-- The sum of `_balances` is `_totalSupply`: `MappingSum.conserved`, whose names are fixed to
`balanceOf` and `totalSupply`, at this contract's names. -/
abbrev inv : Storage ERC20Burnable → Prop := equals bal sup

/-- The second parameter, or the only one of `burn`. The compiled call reads its arguments from
the caller's locals: the pre-state name `old`, then the parameters, last one first. -/
abbrev amount {Γ : Ctx} (σ : State ERC20Burnable (.old :: .val .uint :: Γ)) : Word :=
  TEnv.get (.there .here) σ.env
/-- The first parameter of `_burn` and `burnFrom`. -/
abbrev account {Γ : Ctx} (σ : State ERC20Burnable (.old :: .val .uint :: .val .uint :: Γ)) : Word :=
  TEnv.get (.there (.there .here)) σ.env

/-- The body of `_burn`. -/
local macro "burnBody " h:ident : tactic => `(tactic|
  (apply seq; apply MappingSum.require; apply seq; refine declValue fun b hb => ?_
   have hb := read_value resolve hb
   apply seq; refine requireGe fun hc => ?_
   apply seq; refine assignSubW resolve fun v t hv hs => ?_
   apply seq; refine wrapping (op := .subW) (p := sup) rfl (Or.inr rfl) fun w u hw hu => ?_
   apply MappingSum.done
   have $h := Burned.of_writes (m := bal) (p := sup)
     (by exact (by decide : "_balances" ≠ "_totalSupply")) (hb ▸ hc) (hb ▸ hv) hs (checked hw) hu))

/-- Every successful `_burn(account, amount)` has the effect `Burned`. -/
theorem burnCore_run {σ : State ERC20Burnable [.old, .val .uint, .val .uint]} {o}
    (hr : Prog.run σ sumCall[ERC20Burnable]{ _burn } = .ok o) :
    Burned bal sup σ.storage o.st.storage (account σ) (amount σ) := by
  refine steps (Q := fun u => Burned bal sup σ.storage u.storage _ _) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine enter fun e he τ hτ => ?_; cases he; burnBody h
  intro g; apply MappingSum.done; subst hτ; exact h

/-- Every successful `burn(amount)` burns from `msg.sender`. -/
theorem burn_run {σ : State ERC20Burnable [.old, .val .uint]} {o}
    (hr : Prog.run σ sumCall[ERC20Burnable]{ burn } = .ok o) :
    Burned bal sup σ.storage o.st.storage σ.tx.msgSender (amount σ) := by
  refine steps (Q := fun u => Burned bal sup σ.storage u.storage _ _) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  apply seq; refine declValue fun c hc => ?_; cases hc
  apply seq; refine enter fun e he ρ hρ => ?_; cases he; burnBody h
  intro g; apply MappingSum.done; intro g; apply MappingSum.done; subst hρ hτ; exact h

/-- The two branches of the allowance test: a finite allowance is written, an infinite one kept. -/
local macro "spendBody " τ:ident h:ident " => " t:tacticSeq : tactic => `(tactic|
  (apply seq; refine declValue fun _ _ => ?_
   apply seq; refine branch ?_ ?_
   · apply seq; apply MappingSum.require; apply seq; apply MappingSum.require
     apply seq; apply MappingSum.require
     apply seq; refine allowanceAssign fun p x t e hs => ?_
     have $h := Same.save (m := bal) (p := sup)
       (by rw [e]; exact (by decide : "_allowances" ≠ "_balances"))
       (by rw [e]; exact (by decide : "_allowances" ≠ "_totalSupply")) hs
     apply MappingSum.done; apply MappingSum.done; ($t)
   · have $h : Same bal sup ($τ).storage ($τ).storage := ⟨fun _ => rfl, rfl, rfl⟩
     apply MappingSum.done; apply MappingSum.done; ($t)))

/-- Every successful `_spendAllowance` leaves the balances and the supply alone. -/
theorem spend_run {σ : State ERC20Burnable [.old, .val .uint, .val .uint, .val .uint]} {o}
    (hr : Prog.run σ sumCall[ERC20Burnable]{ _spendAllowance } = .ok o) :
    Same bal sup σ.storage o.st.storage := by
  refine steps (Q := fun u => Same bal sup σ.storage u.storage) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine enter fun e he τ hτ => ?_; cases he; spendBody τ h =>
    (intro g; apply MappingSum.done; subst hτ; exact h)

/-- Every successful `burnFrom(account, amount)` burns from `account`; the allowance spent first
leaves the balances and the supply alone. -/
theorem burnFrom_run {σ : State ERC20Burnable [.old, .val .uint, .val .uint]} {o}
    (hr : Prog.run σ sumCall[ERC20Burnable]{ burnFrom } = .ok o) :
    Burned bal sup σ.storage o.st.storage (account σ) (amount σ) := by
  refine steps (Q := fun u => Burned bal sup σ.storage u.storage _ _) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  apply seq; refine enter fun e he τ hτ => ?_; cases he
  apply seq; refine declValue fun c hc => ?_; cases hc
  apply seq; refine enter fun e he ρ hρ => ?_; cases he; spendBody ρ hs =>
    (intro g; apply seq; refine enter fun e he π hπ => ?_; cases he; burnBody h
     intro g; apply MappingSum.done; intro g; apply MappingSum.done
     subst hπ hρ hτ; exact h.after hs)

/-! ## The sum invariant -/

/-- The initial storage. -/
theorem initial : inv (Storage.init ERC20Burnable) := equals_init bal rfl
/-- Finite and infinite allowances. -/
theorem spend_keeps : Keeps inv sumCall[ERC20Burnable]{ _spendAllowance } :=
  fun _ _ hi hr => (spend_run hr).keeps hi
/-- The internal burn. -/
theorem burnCore_keeps : Keeps inv sumCall[ERC20Burnable]{ _burn } :=
  fun _ _ hi hr => (burnCore_run hr).keeps hi
/-- The caller's burn. -/
theorem burn_keeps : Keeps inv sumCall[ERC20Burnable]{ burn } :=
  fun _ _ hi hr => (burn_run hr).keeps hi
/-- The delegated burn. -/
theorem burnFrom_keeps : Keeps inv sumCall[ERC20Burnable]{ burnFrom } :=
  fun _ _ hi hr => (burnFrom_run hr).keeps hi

/-! ## The supply does not wrap under the invariant -/

/-- What the invariant adds to a burn of `a` from `k`: `a` is at most the balance, the balance is
at most the supply, the supply falls by exactly `a`, and it was not below `a`. -/
def Exact (s t : Storage ERC20Burnable) (k a : Word) : Prop :=
  a.val ≤ readWord s (bal.cell k) ∧ readWord s (bal.cell k) ≤ readWord s sup ∧
    readWord t sup = readWord s sup - a.val ∧ ¬ readWord s sup < a.val

/-- A burn from a store with the invariant. -/
theorem Exact.of {s t : Storage ERC20Burnable} {k a : Word} (h : Burned bal sup s t k a)
    (hi : inv s) : Exact s t k a :=
  ⟨h.covered, hi ▸ bal.le_sum s k, h.exact hi, Int.not_lt.mpr (h.le_supply hi)⟩

/-- `_burn(account, amount)`. -/
theorem burnCore_exact {σ : State ERC20Burnable [.old, .val .uint, .val .uint]} {o}
    (hi : inv σ.storage) (hr : Prog.run σ sumCall[ERC20Burnable]{ _burn } = .ok o) :
    Exact σ.storage o.st.storage (account σ) (amount σ) := .of (burnCore_run hr) hi
/-- `burn(amount)`. -/
theorem burn_exact {σ : State ERC20Burnable [.old, .val .uint]} {o}
    (hi : inv σ.storage) (hr : Prog.run σ sumCall[ERC20Burnable]{ burn } = .ok o) :
    Exact σ.storage o.st.storage σ.tx.msgSender (amount σ) := .of (burn_run hr) hi
/-- `burnFrom(account, amount)`. -/
theorem burnFrom_exact {σ : State ERC20Burnable [.old, .val .uint, .val .uint]} {o}
    (hi : inv σ.storage) (hr : Prog.run σ sumCall[ERC20Burnable]{ burnFrom } = .ok o) :
    Exact σ.storage o.st.storage (account σ) (amount σ) := .of (burnFrom_run hr) hi

/-! ## The other balances, with no invariant -/

/-- `_burn(account, amount)`. -/
theorem burnCore_others {σ : State ERC20Burnable [.old, .val .uint, .val .uint]} {o}
    (hr : Prog.run σ sumCall[ERC20Burnable]{ _burn } = .ok o) (j : Word) (hj : j ≠ account σ) :
    readWord o.st.storage (bal.cell j) = readWord σ.storage (bal.cell j) :=
  (burnCore_run hr).others j hj
/-- `burn(amount)`. -/
theorem burn_others {σ : State ERC20Burnable [.old, .val .uint]} {o}
    (hr : Prog.run σ sumCall[ERC20Burnable]{ burn } = .ok o) (j : Word) (hj : j ≠ σ.tx.msgSender) :
    readWord o.st.storage (bal.cell j) = readWord σ.storage (bal.cell j) :=
  (burn_run hr).others j hj
/-- `burnFrom(account, amount)`. -/
theorem burnFrom_others {σ : State ERC20Burnable [.old, .val .uint, .val .uint]} {o}
    (hr : Prog.run σ sumCall[ERC20Burnable]{ burnFrom } = .ok o) (j : Word) (hj : j ≠ account σ) :
    readWord o.st.storage (bal.cell j) = readWord σ.storage (bal.cell j) :=
  (burnFrom_run hr).others j hj

/-! ## Control: the invariant is needed -/

private def one : Word := ⟨1, by decide⟩
/-- `_balances[1] == 1` and `_totalSupply == 0`. -/
private def unbalanced : Storage ERC20Burnable :=
  ((Storage.init ERC20Burnable).save (bal.cell one) (.prim one)).getD (Storage.init ERC20Burnable)
private def start : State ERC20Burnable [.old, .val .uint, .val .uint] :=
  { State.init ERC20Burnable with storage := unbalanced, env := (unbalanced, one, one, ()) }

/-- From a typed store without the invariant, `_burn(1, 1)` succeeds and wraps the supply from
zero to the largest word. -/
theorem unchecked_wraps : ∃ (σ : State ERC20Burnable [.old, .val .uint, .val .uint]) (o : _),
    ¬ inv σ.storage ∧ Prog.run σ sumCall[ERC20Burnable]{ _burn } = .ok o ∧
      readWord σ.storage sup = 0 ∧ (account σ).val = 1 ∧ (amount σ).val = 1 ∧
      readWord o.st.storage sup = Semantics.uintBound - 1 := by
  have hb : readWord start.storage (bal.cell one) = 1 := by decide +kernel
  have hp : readWord start.storage sup = 0 := by decide +kernel
  have ok : (Prog.run start sumCall[ERC20Burnable]{ _burn }).toBool = true := by decide +kernel
  cases hr : Prog.run start sumCall[ERC20Burnable]{ _burn } with
  | error e => rw [hr] at ok; cases ok
  | ok o =>
    refine ⟨start, o, fun hi => ?_, hr, hp, rfl, rfl, ?_⟩
    · have := bal.le_sum start.storage one; unfold inv equals at hi; omega
    · rw [(burnCore_run hr).supply, hp]; rfl

/-- info: 'Solidity.Examples.SumInvariants.Burnable.initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms initial
/-- info: 'Solidity.Examples.SumInvariants.Burnable.spend_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spend_keeps
/-- info: 'Solidity.Examples.SumInvariants.Burnable.burnCore_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms burnCore_keeps
/-- info: 'Solidity.Examples.SumInvariants.Burnable.burn_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms burn_keeps
/-- info: 'Solidity.Examples.SumInvariants.Burnable.burnFrom_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms burnFrom_keeps
/-- info: 'Solidity.Examples.SumInvariants.Burnable.burnCore_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms burnCore_exact
/-- info: 'Solidity.Examples.SumInvariants.Burnable.burn_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms burn_exact
/-- info: 'Solidity.Examples.SumInvariants.Burnable.burnFrom_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms burnFrom_exact
/-- info: 'Solidity.Examples.SumInvariants.Burnable.burnCore_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms burnCore_others
/-- info: 'Solidity.Examples.SumInvariants.Burnable.burn_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms burn_others
/-- info: 'Solidity.Examples.SumInvariants.Burnable.burnFrom_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms burnFrom_others
/-- info: 'Solidity.Examples.SumInvariants.Burnable.unchecked_wraps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unchecked_wraps
end Solidity.Examples.SumInvariants.Burnable
