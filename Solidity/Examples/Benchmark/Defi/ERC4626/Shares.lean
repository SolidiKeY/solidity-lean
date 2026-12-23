import Solidity.Calculus.Sum.Syntax
import Solidity.Examples.Benchmark.Defi.ERC4626
import Solidity.Examples.SumInvariants.Accounting

/-!
# ERC4626: other holders' shares, and `sum(balanceOf) == totalSupply`

Facts about `deposit` and `redeem` of `Benchmark/Defi/ERC4626.lean`, unchanged.

**The storage across the token call.** Two readings of the `try`:
* `Prog.run`, which `⊢` is about: the callee does not touch this contract's
  storage. `deposit_others`/`redeem_others`, `deposit_sum`/`redeem_sum` need no premise.
* `ExecP J` (`Semantics/Callback.lean`): control leaves only where `J` holds, and
  comes back in *any* storage satisfying `J`. What the callee keeps is the
  hypothesis `callee : CalleeKeeps J K` of the `_callback` theorems (`J` is exactly
  `K`; for a stronger `J` use `deposit_keeps`/`redeem_keeps`). It is used at the
  call only, for the exit and for the return: `deposit` calls before its share
  writes, `redeem` after both, so there `K` is owed with the shares burned.

In this reading each premise is needed: a callee that keeps the sum may be a
holder's own deposit, which changes that holder's entry (`others_need_premise`);
`sum_needs_premise` lets the callee leave any storage, not one shown reachable.

The first section is not about this contract: callback runs (`AfterC`, `Reaches`)
and the storage step of a mint or burn (`Moved`).
-/

namespace Solidity.MappingSum
open CallPatterns
variable {C : Contract} {Γ Δ Ξ : Ctx}

/-! ## Any contract -/
/-- `Q` of the state an outcome ends in; nothing of a halt; never `violated`. -/
def Commits {H : HTy} (Q : State C Δ → Prop) : COut C H Δ → Prop
  | .ok o => Q o.st
  | .halt _ => True
  | .violated => False
/-- Every callback run of `P` that commits ends in `Q`, and none leaves with `J` broken. -/
def AfterC (J : StateInv C) (σ : State C Γ) (P : Prog C Γ Δ) (Q : State C Δ → Prop) : Prop :=
  ∀ o, ExecP J σ P o → Commits Q o
theorem enterT_tx {ps : Ctx} : {ρ : Ctx} → (bs : RetBinders ρ) → (τ : State C ps) →
    (bs.enterT τ).st.tx = τ.tx
  | _, .nil, _ => rfl
  | _, .snoc bs _ _, τ => enterT_tx bs τ
  | _, .snocMem bs _ _ _ _, τ => enterT_tx bs τ
/-- The SafeERC20 pattern (`SafeCall.stmt`) with any call and any name for its return word:
the spec compiler renames `ok`. -/
abbrev safeTry (call : ExtCall C Γ) (x : Var) : Stmt C Γ Γ :=
  .tryCall call (Binders.nil.snoc .bool x) SafeCall.requireOk SafeCall.revertProg .none
    SafeCall.revertProg SafeCall.revertProg .nil .nil false

namespace AfterC
variable {J : StateInv C} {σ : State C Γ} {Q : State C Δ → Prop}
/-- The run without callbacks is one of the callback runs. -/
theorem run {P : Prog C Γ Δ} (h : AfterC J σ P Q) : ∀ o, Prog.run σ P = .ok o → Q o.st := by
  intro o hr
  rcases Prog.exec_run J P σ with he | he
  · rw [hr] at he; exact h _ he
  · exact (h _ he).elim
theorem nil {Q : State C Γ → Prop} (h : Q σ) : AfterC J σ .nil Q := by
  intro o he; cases he; exact h
theorem cons {s : Stmt C Γ Ξ} {P : Prog C Ξ Δ}
    (h : ∀ o, ExecS J σ s o → Commits (fun t => AfterC J t P Q) o) : AfterC J σ (.cons s P) Q := by
  intro o he
  cases he with
  | cons hs hp =>
    rename_i o₁ o
    have := h _ hs _ hp
    cases o <;> exact this
  | halt => trivial
  | violated hs => exact h _ hs
/-- A statement that calls nobody back, by its `After` rule. -/
theorem det {s : Stmt C Γ Ξ} {P : Prog C Ξ Δ} (hf : s.forksIn J.pay = false)
    (h : After σ s.runC (fun t => AfterC J t P Q)) : AfterC J σ (.cons s P) Q := by
  apply cons; intro o he
  rw [he.eq_run_of_forksIn hf]
  cases hr : s.run σ with
  | error => trivial
  | ok o => exact h o (by rw [← hr, ← Stmt.runR_eq])
/-- An internal call; the caller's locals are forgotten. -/
theorem inline {ps rs Γf : Ctx} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Ξ}
    {body : Prog C (rs ++ ps) Γf} {P : Prog C Ξ Δ}
    (h : ∀ t : State C (rs ++ ps), t.storage = σ.storage → t.tx = σ.tx →
      AfterC J t body fun u => ∀ v : State C Ξ, v.storage = u.storage → v.tx = u.tx → AfterC J v P Q) :
    AfterC J σ (.cons (.call f args ret body) P) Q := by
  apply cons; intro o he
  rcases he.call_cases with ⟨_, _, rfl⟩ | ⟨a, o', _, hb, rfl⟩
  · trivial
  have hs := CallRet.enterT_storage ret (σ.withEnv a)
  have ht : (ret.enterT (σ.withEnv a)).st.tx = σ.tx := by
    cases ret <;> first | rfl | exact enterT_tx _ _
  have := h _ hs ht _ hb
  cases o' with
  | ok o => exact this _ rfl rfl
  | halt => trivial
  | violated => exact this
/-- The token call: `J` is owed at the exit and is all that is known after it. -/
theorem tokenCall {call : ExtCall C Γ} {x : Var} {P : Prog C Γ Δ} (exit : J.at σ)
    (h : ∀ st nt sb, J.at (σ.havoc st nt sb) → AfterC J (σ.havoc st nt sb) P Q) :
    AfterC J σ (.cons (safeTry call x) P) Q := by
  refine cons fun o he => ?_
  generalize hs : safeTry call x = s at he
  unfold safeTry at hs
  cases he <;> (try cases hs) <;> (try (rename_i hf; simp [Stmt.forksIn] at hf; done))
  case tryRevert => trivial
  case tryDecode => trivial
  case tryViolated hJ => exact hJ exit
  case tryOk =>
    rename_i st nt sb _ _ _ resumed _ _ _ hp _
    rcases SafeCall.execP_requireOk hp with rfl | rfl
    · trivial
    · exact h st nt sb resumed
  case tryError hp _ => rw [SafeCall.execP_revert hp]; trivial
  case tryPanic hp _ => rw [SafeCall.execP_revert hp]; trivial
  case tryOther hp _ => rw [SafeCall.execP_revert hp]; trivial
end AfterC
/-- A `require` that passes changes nothing. -/
theorem require {σ : State C Γ} {R : State C Γ → Prop} {c : Val C Γ .bool} (h : R σ) :
    After σ (TRun.require c) R := by
  intro o hr; obtain ⟨v, _, hr⟩ := tbind_ok_inv hr
  cases v <;> cases hr; exact h
/-- The value of a run that succeeds. -/
def okVal {ε α : Type} : (x : Except ε α) → x.isOk = true → α
  | .ok a, _ => a
/-- Some callback run of `P` commits in `Q`: the dual of `AfterC`, for counterexamples. -/
def Reaches (J : StateInv C) (σ : State C Γ) (P : Prog C Γ Δ) (Q : State C Δ → Prop) : Prop :=
  ∃ o, ExecP J σ P (.ok o) ∧ Q o.st

namespace Reaches
variable {J : StateInv C} {σ : State C Γ} {Q : State C Δ → Prop}
theorem nil {Q : State C Γ → Prop} (h : Q σ) : Reaches J σ .nil Q := ⟨_, .nil, h⟩
theorem cons {s : Stmt C Γ Ξ} {P : Prog C Ξ Δ} {o : Out C σ.H Ξ} (hs : ExecS J σ s (.ok o))
    (h : Reaches J o.st P Q) : Reaches J σ (.cons s P) Q :=
  let ⟨_, hp, hq⟩ := h; ⟨_, .cons hs hp, hq⟩
theorem det {s : Stmt C Γ Ξ} {P : Prog C Ξ Δ} {o : Out C σ.H Ξ} (hf : s.forksIn J.pay = false)
    (hr : s.run σ = .ok o) (h : Reaches J o.st P Q) : Reaches J σ (.cons s P) Q :=
  cons (by have := ExecS.det (J := J) (σ := σ) hf; rw [hr] at this; exact this) h
theorem inline {ps rs Γf : Ctx} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Ξ}
    {body : Prog C (rs ++ ps) Γf} {P : Prog C Ξ Δ} {a : TEnv C σ.H ps} (ha : args.evalT σ = .ok a)
    (h : Reaches J (ret.enterT (σ.withEnv a)).st body fun u =>
      ∀ v : State C Ξ, v.storage = u.storage → Reaches J v P Q) :
    Reaches J σ (.cons (.call f args ret body) P) Q :=
  let ⟨_, hb, hq⟩ := h; cons (.callBody ha hb) (hq _ rfl)
theorem tokenCall {call : ExtCall C Γ} {x : Var} {P : Prog C Γ Δ} (st : Storage C)
    (exit : J.at σ) (resume : J.at (σ.havoc st σ.net))
    (h : Reaches J (σ.havoc st σ.net) P Q) : Reaches J σ (.cons (safeTry call x) P) Q :=
  cons (.tryOk (vs := [⟨1, by decide⟩]) (r := show TEnv C σ.H [.val .bool] from (true, ()))
    (rest := []) exit resume rfl (.cons (.det rfl) .nil) nofun) h
/-- A statement run by the kernel, `R` known of the state it ends in by an `After` rule. -/
theorem after {s : Stmt C Γ Ξ} {P : Prog C Ξ Δ} {R : State C Ξ → Prop}
    (hf : s.forksIn J.pay = false) (hs : After σ s.runC R) (hr : (s.run σ).isOk = true)
    (h : R (okVal (s.run σ) hr).st → Reaches J (okVal (s.run σ) hr).st P Q) :
    Reaches J σ (.cons s P) Q := by
  have e : s.run σ = .ok (okVal (s.run σ) hr) := by
    clear h; revert hr; cases s.run σ <;> intro hr <;> first | rfl | cases hr
  exact det hf e (h (hs _ (by rw [← Stmt.runR_eq]; exact e)))
/-- A rest that calls nobody back, run by the kernel: `D` is checked of the state it ends in. -/
theorem rest {P : Prog C Γ Δ} {D : State C Δ → Prop} [DecidablePred D]
    (hf : Prog.callsBack J.pay P = false)
    (hd : (match Prog.run σ P with | .ok o => decide (D o.st) | .error _ => false) = true)
    (h : ∀ t, D t → Q t) : Reaches J σ P Q := by
  have he := ExecP.of_run (J := J) (τ := σ) hf
  cases hr : Prog.run σ P with
  | error => rw [hr] at hd; cases hd
  | ok o => rw [hr] at hd he; exact ⟨o, he, h _ (of_decide_eq_true hd)⟩
theorem refutes {P : Prog C Γ Δ} {R : State C Δ → Prop} (h : Reaches J σ P Q)
    (no : ∀ t, Q t → ¬ R t) : ¬ AfterC J σ P R :=
  let ⟨_, he, hq⟩ := h; fun ha => no _ hq (ha _ he)
end Reaches
/-- From `s` to `t` no entry but `m[k]` changed, and the sum gained `d` on the supply `p`. -/
structure Moved (m : MapSlot C) (p : SRef C (.prim .uint)) (k : Word) (d : Int)
    (s t : Storage C) : Prop where
  others : ∀ j, j ≠ k → readWord t (m.cell j) = readWord s (m.cell j)
  gap : m.sum t - readWord t p = m.sum s - readWord s p + d

namespace Moved
variable {m : MapSlot C} {p : SRef C (.prim .uint)} {k v : Word} {d e : Int} {s t u : Storage C}
theorem refl : Moved m p k 0 s s := ⟨fun _ _ => rfl, by omega⟩
theorem trans (h : Moved m p k d s t) (g : Moved m p k e t u) (z : d + e = 0) :
    Moved m p k 0 s u :=
  ⟨fun j hj => (g.others j hj).trans (h.others j hj), by have := h.gap; have := g.gap; omega⟩
/-- **A mint or burn keeps the sum**: reusable by any contract with a supply. -/
theorem keeps (h : Moved m p k 0 s t) (hi : equals m p s) : equals m p t := by
  have := h.gap; unfold equals at *; omega
/-- A write at a third state variable. -/
theorem off {T : Ty} {r : SRef C T} {x : SVal T} (hm : r.root ≠ m.name) (hp : r.root ≠ p.root)
    (hs : s.save r x = some t) : Moved m p k 0 s t := by
  have off {q : SRef C (.prim .uint)} (hq : r.root ≠ q.root) : readWord t q = readWord s q := by
    apply read_frame _ hs; rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
    simp only [Semantics.Selector.root.injEq]; exact hq
  exact ⟨fun j _ => off hm, by rw [m.frame hm hs, off hp]; omega⟩
/-- A write of the supply. -/
theorem supply (hm : p.root ≠ m.name) (hv : v.val = readWord s p + d)
    (hs : s.save p (.prim v) = some t) : Moved m p k (-d) s t := by
  refine ⟨fun j _ => ?_, by rw [m.frame hm hs, read_save hs, hv]; omega⟩
  apply read_frame _ hs; rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact hm
/-- A write of `m[k]`. -/
theorem entry {i : Word} (hi : i = k) (hm : p.root ≠ m.name)
    (hv : v.val = readWord s (m.cell i) + d) (hs : s.save (m.cell i) (.prim v) = some t) :
    Moved m p k d s t := by
  subst hi
  refine ⟨fun j hj => ?_, ?_⟩
  · apply read_frame _ hs; unfold SRef.labels
    change Theory.diverges [.root m.name, .key ⟨.uint, i⟩] [.root m.name, .key ⟨.uint, j⟩] = true
    simp [Theory.diverges, Ne.symm hj]
  · have : readWord t p = readWord s p := by
      apply read_frame _ hs; rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
      simp only [Semantics.Selector.root.injEq]; exact Ne.symm hm
    rw [m.sum_save _ _ _ _ hs, this, hv]; omega
end Moved
/-- **The premise on the callback**: `J` says exactly `K` of the storage. `→` is what the
callee guarantees when it returns; `←` makes `K` owed where control leaves. -/
def CalleeKeeps (J : StateInv C) (K : Storage C → Prop) : Prop := ∀ g, J.holds g ↔ K g.storage

end Solidity.MappingSum

namespace Solidity.Examples.Benchmark.Defi.ERC4626.Shares
open MappingSum SumInvariants.Operations CallPatterns
open SumInvariants.Accounting (checked)
local instance : InContract := ⟨ERC4626⟩
open scoped Scoped
attribute [local irreducible] bsum
/-- `balanceOf`. -/ abbrev shares : MapSlot ERC4626 := ⟨"balanceOf", rfl⟩
/-- `sum(balanceOf) == totalSupply`. -/ abbrev backed : Storage ERC4626 → Prop := conserved rfl rfl
/-- `totalSupply`. -/ abbrev total : SRef ERC4626 (.prim .uint) := .ofRoot "totalSupply" rfl

/-! ## Without callbacks, and the general callback theorem -/
/-- A successful `deposit` leaves every holder's shares but the caller's. -/
theorem deposit_others : ⊢ dl!{ holder != msg.sender && before == balanceOf[holder] →
    [ uint256 s = deposit(a); ] balanceOf[holder] == before } := by sol_prove
/-- A successful `redeem` leaves every holder's shares but the caller's. -/
theorem redeem_others : ⊢ dl!{ holder != msg.sender && before == balanceOf[holder] →
    [ uint256 s = redeem(a); ] balanceOf[holder] == before } := by sol_prove
/-- One statement that calls nobody back, by its `After` rule. -/
local macro "step " rule:ident : tactic =>
  `(tactic| (refine AfterC.det rfl ?_; simp only [Stmt.runC]; apply $rule))

section
variable {J : StateInv ERC4626} {K : Storage ERC4626 → Prop}
/-- `deposit` keeps any `K` that a share move by the caller keeps, if the callee keeps it. -/
theorem deposit_keeps (callee : CalleeKeeps J K) {σ : State ERC4626 _}
    (closed : ∀ s t, Moved shares total σ.tx.msgSender 0 s t → K s → K t) (h : K σ.storage) :
    AfterC J σ sumCall[ERC4626]{ deposit } fun t => K t.storage := by
  step decl; intro _
  apply AfterC.inline; intro t hs ht
  replace h : K t.storage := hs ▸ h
  step decl; intro _
  apply AfterC.inline; intro u hu hut
  step localWrite; intro _
  apply AfterC.nil; intro w hw hwt
  replace h : K w.storage := by rw [hw]; exact hu ▸ h
  have hk : w.tx.msgSender = σ.tx.msgSender := congrArg _ ((hwt.trans hut).trans ht)
  step decl; intro _
  refine AfterC.tokenCall ?_ ?_
  · exact (callee _).2 h
  intro st nt sb hst
  replace h : K st := (callee _).1 hst
  step rootOp; intro _ s₁ _ h₁
  replace h := closed _ _ (.off (by decide) (by decide) h₁) h
  step rootOp; intro _ s₂ c₂ h₂
  have m₂ := Moved.supply (m := shares) (k := σ.tx.msgSender) (by decide) (checked c₂) h₂
  step mapOp; intro _ s₃ c₃ h₃
  have m₃ := Moved.entry (m := shares) (p := total) hk (by decide) (checked c₃) h₃
  replace h := closed _ _ (m₂.trans m₃ (Int.add_left_neg _)) h
  step localWrite; intro _
  apply AfterC.nil; intro x hx _
  step localWrite; intro _
  apply AfterC.nil; exact hx ▸ h
/-- `redeem` too; its share writes come first, so `K` is owed after them, at the call. -/
theorem redeem_keeps (callee : CalleeKeeps J K) {σ : State ERC4626 _}
    (closed : ∀ s t, Moved shares total σ.tx.msgSender 0 s t → K s → K t) (h : K σ.storage) :
    AfterC J σ sumCall[ERC4626]{ redeem } fun t => K t.storage := by
  step decl; intro _
  apply AfterC.inline; intro t hs ht
  replace h : K t.storage := hs ▸ h
  step require
  step decl; intro _
  apply AfterC.inline; intro u hu hut
  step localWrite; intro _
  apply AfterC.nil; intro w hw hwt
  replace h : K w.storage := by rw [hw]; exact hu ▸ h
  have hk : w.tx.msgSender = σ.tx.msgSender := congrArg _ ((hwt.trans hut).trans ht)
  step mapOp; intro _ s₁ c₁ h₁
  have m₁ := Moved.entry (m := shares) (p := total) hk (by decide)
    ((checked c₁).trans Int.sub_eq_add_neg) h₁
  step rootOp; intro _ s₂ c₂ h₂
  have m₂ := Moved.supply (m := shares) (k := σ.tx.msgSender) (by decide)
    ((checked c₂).trans Int.sub_eq_add_neg) h₂
  replace h := closed _ _ (m₁.trans m₂ (Int.add_right_neg _)) h
  step decl; intro _
  refine AfterC.tokenCall ?_ ?_
  · exact (callee _).2 h
  intro st nt sb hst
  replace h : K st := (callee _).1 hst
  step rootOp; intro _ s₃ _ h₃
  replace h := closed _ _ (.off (by decide) (by decide) h₃) h
  step localWrite; intro _
  apply AfterC.nil; intro x hx _
  step localWrite; intro _
  apply AfterC.nil; exact hx ▸ h
end
/-- No shares and no supply at deployment (the contract has no constructor). -/
theorem initial : backed (Storage.init ERC4626) := SumInvariants.Accounting.initial
/-- Both facts of a successful `deposit` at once: others unchanged, sum and supply moved alike. -/
theorem deposit_moves (σ : State ERC4626 _) (o) (h : Prog.run σ sumCall[ERC4626]{ deposit } = .ok o) :
    Moved shares total σ.tx.msgSender 0 σ.storage o.st.storage :=
  (deposit_keeps (J := ⟨(Moved shares total σ.tx.msgSender 0 σ.storage ·.storage), true⟩)
    (fun _ => .rfl) (fun _ _ m h => h.trans m rfl) .refl).run o h
/-- Both facts of a successful `redeem` at once: others unchanged, sum and supply moved alike. -/
theorem redeem_moves (σ : State ERC4626 _) (o) (h : Prog.run σ sumCall[ERC4626]{ redeem } = .ok o) :
    Moved shares total σ.tx.msgSender 0 σ.storage o.st.storage :=
  (redeem_keeps (J := ⟨(Moved shares total σ.tx.msgSender 0 σ.storage ·.storage), true⟩)
    (fun _ => .rfl) (fun _ _ m h => h.trans m rfl) .refl).run o h
/-- A successful `deposit` keeps `sum(balanceOf) == totalSupply`. -/
theorem deposit_sum : Keeps backed sumCall[ERC4626]{ deposit } := fun σ o h hr =>
  (deposit_moves σ o hr).keeps h
/-- A successful `redeem` keeps `sum(balanceOf) == totalSupply`. -/
theorem redeem_sum : Keeps backed sumCall[ERC4626]{ redeem } := fun σ o h hr =>
  (redeem_moves σ o hr).keeps h

/-! ## With callbacks -/

section
variable {J : StateInv ERC4626} {holder v : Word}
/-- `deposit` keeps the sum if the callee does (`callee`: used at the call, before its share writes). -/
theorem deposit_sum_callback (callee : CalleeKeeps J backed) {σ : State ERC4626 _}
    (h : backed σ.storage) :
    AfterC J σ sumCall[ERC4626]{ deposit } (backed ·.storage) :=
  deposit_keeps callee (fun _ _ m => m.keeps) h
/-- `redeem` keeps the sum if the callee does (`callee`: used at the call, after both share writes). -/
theorem redeem_sum_callback (callee : CalleeKeeps J backed) {σ : State ERC4626 _}
    (h : backed σ.storage) :
    AfterC J σ sumCall[ERC4626]{ redeem } (backed ·.storage) :=
  redeem_keeps callee (fun _ _ m => m.keeps) h
/-- `deposit` leaves `holder`'s shares if the callee does (`callee`: used at the call). -/
theorem deposit_others_callback
    (callee : CalleeKeeps J fun s => readWord s (shares.cell holder) = v.val)
    {σ : State ERC4626 _} (ne : holder ≠ σ.tx.msgSender)
    (h : readWord σ.storage (shares.cell holder) = v.val) :
    AfterC J σ sumCall[ERC4626]{ deposit } fun t =>
      readWord t.storage (shares.cell holder) = v.val :=
  deposit_keeps callee (fun _ _ m => (m.others _ ne).trans) h
/-- `redeem` leaves `holder`'s shares if the callee does (`callee`: used at the call). -/
theorem redeem_others_callback
    (callee : CalleeKeeps J fun s => readWord s (shares.cell holder) = v.val)
    {σ : State ERC4626 _} (ne : holder ≠ σ.tx.msgSender)
    (h : readWord σ.storage (shares.cell holder) = v.val) :
    AfterC J σ sumCall[ERC4626]{ redeem } fun t =>
      readWord t.storage (shares.cell holder) = v.val :=
  redeem_keeps callee (fun _ _ m => (m.others _ ne).trans) h
end

/-! ## The premises are needed -/
/-- The initial storage, the token at address `1`. -/
def base : Storage ERC4626 :=
  ((Storage.init ERC4626).save (.ofRoot "asset" rfl) (.prim ⟨1, rfl⟩)).getD (Storage.init ERC4626)
theorem base_sum : backed base := by
  unfold base
  cases h : (Storage.init ERC4626).save (.ofRoot "asset" rfl) (.prim ⟨1, rfl⟩) with
  | none => exact initial
  | some t => exact (Moved.off (k := ⟨0, rfl⟩) (by decide) (by decide) h).keeps initial
/-- `sender` enters with `amount`; the token pays in `7`'s deposit of `1`. -/
def entering (sender amount : Word) : State ERC4626 [.old, .val .uint] :=
  { storage := base, H := [], heap := Heap.empty, env := (base, (amount, ())),
    tx := { msgSender := sender, selfAddress := ⟨9, rfl⟩,
            ext := [(⟨⟨1, rfl⟩, "transferFrom", [.uint ⟨7, rfl⟩, .uint ⟨9, rfl⟩, .uint ⟨1, rfl⟩]⟩,
              .ok [⟨1, by decide⟩])] } }
/-- What `7`'s deposit of `1` leaves, from `base`: a real `deposit` run. -/
def reentered : Storage ERC4626 :=
  match Prog.run (entering ⟨7, rfl⟩ ⟨1, rfl⟩) sumCall[ERC4626]{ deposit } with
  | .ok o => o.st.storage
  | .error _ => base
theorem reentered_sum : backed reentered := by
  unfold reentered; split
  · rename_i o h; exact deposit_sum _ o base_sum h
  · exact base_sum
/-- A share for `7` that the supply does not count: any storage, not a reachable one. -/
def forged : Storage ERC4626 := (base.save (shares.cell ⟨7, rfl⟩) (.prim ⟨1, rfl⟩)).getD base
attribute [local irreducible] base reentered forged
/-- `7` holds one share and the supply is `n`. -/
abbrev Holds (n : Int) (s : Storage ERC4626) : Prop :=
  readWord s (shares.cell ⟨7, rfl⟩) = 1 ∧ readWord s total = n
/-- The callee may leave `st`: `J` holds of what it leaves, and of every sound storage. -/
def Leaves (J : StateInv ERC4626) (st : Storage ERC4626) : Prop :=
  ∀ g, backed g.storage ∨ g.storage = st → J.holds g
theorem Leaves.exit {J : StateInv ERC4626} {st s : Storage ERC4626} (h : Leaves J st) {Γ : Ctx}
    {σ : State ERC4626 Γ} (e : σ.storage = s) (hs : backed s) : J.at σ :=
  h _ (.inl (show backed σ.storage from e ▸ hs))
/-- A conversion call or a declaration leaves the storage alone. -/
local macro "sameStorage" : tactic => `(tactic| (
  simp only [Stmt.runC, Prog.runC]
  first
    | (apply require; rfl)
    | (apply decl; intro _; rfl)
    | (refine invoke (I := (· = _)) rfl (fun t ht => ?_) fun t ht => ht
       apply seq; apply localWrite; intro _; exact MappingSum.done ht)))

local macro "deposit_leaving " leaves:ident st:ident n:num : tactic => `(tactic| (
  refine .det rfl rfl (.inline rfl (.det rfl rfl
    (.after (R := (·.storage = base)) rfl (by sameStorage) (by decide +kernel) fun h =>
    .after (R := (·.storage = _)) rfl (by sameStorage) (by decide +kernel) fun h' =>
    .tokenCall $st ($(leaves).exit (h'.trans h) base_sum) ($leaves _ (.inr rfl))
      (.rest (D := (Holds $n ·.storage)) rfl (by decide +kernel) fun u hu v hv =>
        .det rfl rfl (.nil (show Holds $n v.storage from hv.symm ▸ hu))))))))

section
variable {Γ : Ctx} {σ : State ERC4626 Γ} {i : Idx Γ (.val .uint)}
/-- Between `redeem`'s two share writes: the entry burned, the supply not yet. -/
def Burning (i : Idx Γ (.val .uint)) (t : State ERC4626 Γ) : Prop :=
  ∃ k x : Word, (Simple.local i).evalT t = x ∧ Moved shares total k (-x.val) base t.storage
theorem burnEntry (h : σ.storage = base) :
    After σ (TRun.opAssign .sub (.index .map (.loc (.root "balanceOf" rfl)) (.env .msgSender rfl))
      (.simple (.local i))) (Burning i) := by
  apply mapOp; intro v s c hs
  exact ⟨_, _, rfl, h ▸ Moved.entry (m := shares) (p := total) rfl (by decide)
    ((checked c).trans Int.sub_eq_add_neg) hs⟩
theorem burnSupply (h : Burning i σ) :
    After σ (TRun.opAssign .sub (.root "totalSupply" rfl) (.simple (.local i)))
      (backed ·.storage) := by
  obtain ⟨k, x, hx, m⟩ := h
  apply rootOp; intro v s c hs; rw [hx] at c
  exact (m.trans (Moved.supply (m := shares) (p := total) (by decide)
    ((checked c).trans Int.sub_eq_add_neg) hs)
    (Int.add_right_neg _)).keeps base_sum
end

local macro "redeem_leaving " leaves:ident st:ident n:num : tactic => `(tactic| (
  refine .det rfl rfl (.inline rfl ?_)
  refine .after (R := (·.storage = base)) rfl (by sameStorage) (by decide +kernel) fun h₀ => ?_
  refine .det rfl rfl ?_
  refine .after (R := (·.storage = _)) rfl (by sameStorage) (by decide +kernel) fun h₁ => ?_
  refine .after (R := Burning _) rfl (burnEntry (h₁.trans h₀)) (by decide +kernel) fun h₂ => ?_
  refine .after (R := (backed ·.storage)) rfl (burnSupply h₂) (by decide +kernel) fun h₃ => ?_
  refine .after (R := (·.storage = _)) rfl (by sameStorage) (by decide +kernel) fun h₄ => ?_
  refine .tokenCall $st ($(leaves).exit h₄ h₃) ($leaves _ (.inr rfl)) ?_
  refine .rest (D := (Holds $n ·.storage)) rfl (by decide +kernel) fun u hu v hv => ?_
  exact .det rfl rfl (.nil (show Holds $n v.storage from hv.symm ▸ hu))))
/-- The sum is at least `7`'s entry. -/
theorem Holds.unbacked {s : Storage ERC4626} (h : Holds 0 s) : ¬ backed s := fun hb => by
  have := shares.le_sum s ⟨7, rfl⟩
  have hb : shares.sum s = readWord s total := hb
  have := h.1; have := h.2; omega
/-- Keeping the sum is not enough for (1): `5` moves nothing, and `7`'s shares change
because `7` deposits during the token call (`reentered`). -/
theorem others_need_premise :
    ∃ (J : StateInv ERC4626) (σ : State ERC4626 _) (holder : Word),
      CalleeKeeps J backed ∧ backed σ.storage ∧ holder ≠ σ.tx.msgSender ∧
      (¬ AfterC J σ sumCall[ERC4626]{ deposit } fun t =>
        readWord t.storage (shares.cell holder) = readWord σ.storage (shares.cell holder)) ∧
      ¬ AfterC J σ sumCall[ERC4626]{ redeem } fun t =>
        readWord t.storage (shares.cell holder) = readWord σ.storage (shares.cell holder) := by
  have leaves : Leaves ⟨(backed ·.storage), true⟩ reentered := fun _ h =>
    h.elim id fun h => show backed _ from h ▸ reentered_sum
  have none : readWord base (shares.cell ⟨7, rfl⟩) = 0 := by decide +kernel
  have no (t : Storage ERC4626) (h : Holds 1 t) :
      readWord t (shares.cell ⟨7, rfl⟩) ≠ readWord base (shares.cell ⟨7, rfl⟩) := by
    rw [h.1, none]; decide
  exact ⟨⟨(backed ·.storage), true⟩, entering ⟨5, rfl⟩ ⟨0, rfl⟩, ⟨7, rfl⟩, fun _ => .rfl, base_sum,
    show (⟨7, rfl⟩ : Word) ≠ ⟨5, rfl⟩ by decide,
    Reaches.refutes (by deposit_leaving leaves reentered 1) fun _ => no _,
    Reaches.refutes (by redeem_leaving leaves reentered 1) fun _ => no _⟩
/-- Against a callee that may leave any storage, neither function keeps the sum. -/
theorem sum_needs_premise :
    ∃ (J : StateInv ERC4626) (σ : State ERC4626 _), CalleeKeeps J (fun _ => True) ∧
      backed σ.storage ∧ (¬ AfterC J σ sumCall[ERC4626]{ deposit } (backed ·.storage)) ∧
      ¬ AfterC J σ sumCall[ERC4626]{ redeem } (backed ·.storage) := by
  have leaves : Leaves ⟨fun _ => True, true⟩ forged := fun _ _ => trivial
  exact ⟨⟨fun _ => True, true⟩, entering ⟨5, rfl⟩ ⟨0, rfl⟩, fun _ => .rfl, base_sum,
    Reaches.refutes (by deposit_leaving leaves forged 0) fun _ => Holds.unbacked,
    Reaches.refutes (by redeem_leaving leaves forged 0) fun _ => Holds.unbacked⟩

/-- info: 'Solidity.Examples.Benchmark.Defi.ERC4626.Shares.deposit_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_others
/-- info: 'Solidity.Examples.Benchmark.Defi.ERC4626.Shares.redeem_others' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms redeem_others
/-- info: 'Solidity.Examples.Benchmark.Defi.ERC4626.Shares.initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms initial
/-- info: 'Solidity.Examples.Benchmark.Defi.ERC4626.Shares.deposit_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_sum
/-- info: 'Solidity.Examples.Benchmark.Defi.ERC4626.Shares.redeem_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms redeem_sum
/-- info: 'Solidity.Examples.Benchmark.Defi.ERC4626.Shares.deposit_sum_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_sum_callback
/-- info: 'Solidity.Examples.Benchmark.Defi.ERC4626.Shares.redeem_sum_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms redeem_sum_callback
/-- info: 'Solidity.Examples.Benchmark.Defi.ERC4626.Shares.deposit_others_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_others_callback
/-- info: 'Solidity.Examples.Benchmark.Defi.ERC4626.Shares.redeem_others_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms redeem_others_callback
/-- info: 'Solidity.Examples.Benchmark.Defi.ERC4626.Shares.others_need_premise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms others_need_premise
/-- info: 'Solidity.Examples.Benchmark.Defi.ERC4626.Shares.sum_needs_premise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sum_needs_premise

end Solidity.Examples.Benchmark.Defi.ERC4626.Shares
