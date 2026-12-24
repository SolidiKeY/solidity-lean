import Solidity.Examples.SumInvariants.Accounting
import Solidity.Examples.Benchmark.Defi.PaymentSplitter
import Solidity.Calculus.Sum.Syntax
import Solidity.Semantics.Callback

namespace Solidity.Examples.SumInvariants.PaymentSplitter
open MappingSum Operations
attribute [local semireducible] Path.append Path.index

/-! ## Accounting for any mapping and total -/
section General
variable {C : Contract} {m : MapSlot C} {name : Name} {hp : C.rootType name = some (.prim .uint)}
  {s t u : Storage C} {k v w a : Word}
attribute [local irreducible] bsum

/-- A write below a third root keeps the sum equal to the total. -/
theorem equals_frame {T : Ty} {r : SRef C T} {x : SVal T} (hm : r.root ≠ m.name) (hn : r.root ≠ name)
    (hs : s.save r x = some t) (hi : equals m (.ofRoot name hp) s) : equals m (.ofRoot name hp) t := by
  unfold equals; rw [MapSlot.frame _ hm hs, read_frame _ hs]
  · exact hi
  · rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
    simp only [Semantics.Selector.root.injEq]; exact hn

/-- The default storage satisfies the equality, whatever the two names. -/
theorem equals_initial : equals m (.ofRoot name hp) (Storage.init C) := by
  unfold equals; rw [MapSlot.initial]; unfold readWord Storage.find Storage.init
  dsimp only [SRef.ofRoot]; rw [SFields.dflt_get hp]; rfl

/-- A write to the total leaves every entry. -/
theorem cell_frame {T : Ty} {r : SRef C T} {x : SVal T} (hm : r.root ≠ m.name)
    (hs : s.save r x = some t) : readWord t (m.cell k) = readWord s (m.cell k) := by
  apply read_frame _ hs; rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact hm

/-- A write to one entry leaves every other entry. -/
theorem cell_other {j : Word} (hj : j ≠ k) (hs : s.save (m.cell k) (.prim v) = some t) :
    readWord t (m.cell j) = readWord s (m.cell j) := by
  apply read_frame _ hs; unfold SRef.labels
  change Theory.diverges [.root m.name, .key ⟨.uint, k⟩] [.root m.name, .key ⟨.uint, j⟩] = true
  simp [Theory.diverges, Ne.symm hj]

/-- A write to an entry leaves the total. -/
theorem total_frame (hn : m.name ≠ name) (hs : s.save (m.cell k) (.prim v) = some t) :
    readWord t (.ofRoot name hp) = readWord s (.ofRoot name hp) := by
  apply read_frame _ hs; rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
  simp only [Semantics.Selector.root.injEq]; exact hn

/-- An unchecked credit is exact when its integer result is a word. -/
theorem addW_exact {x : Int} (h : compoundT .addW .uint x a.val = some v)
    (h0 : 0 ≤ x) (hb : x + a.val < Semantics.uintBound) : v.val = x + a.val := by
  have h := Accounting.checked (x := (x + a.val) % Semantics.uintBound) h
  have := PrimTy.uint_nonneg a
  rw [h, Int.emod_eq_of_lt (by omega) hb]

/-- Under the equality, a checked increase of the total leaves room for the same
increase of any one entry: the entry is at most the sum. -/
theorem room_of_equals (hi : equals m (.ofRoot name hp) s)
    (hc : compoundT .add .uint (readWord s (.ofRoot name hp)) a.val = some v) (k : Word) :
    readWord s (m.cell k) + a.val < Semantics.uintBound := by
  have hv := Accounting.checked (x := readWord s (.ofRoot name hp) + a.val) hc
  have := m.le_sum s k; have := (word_bounds v).2; unfold equals at hi; omega

/-- Total first, then an entry that has room: both grow by the same word. -/
theorem equals_credit (hn : name ≠ m.name) (hi : equals m (.ofRoot name hp) s)
    (hc : compoundT .add .uint (readWord s (.ofRoot name hp)) a.val = some v)
    (hs : s.save (.ofRoot name hp) (.prim v) = some t)
    (hw : w.val = readWord s (m.cell k) + a.val)
    (hu : t.save (m.cell k) (.prim w) = some u) : equals m (.ofRoot name hp) u := by
  have hv := Accounting.checked (x := readWord s (.ofRoot name hp) + a.val) hc
  unfold equals at hi ⊢
  rw [m.sum_save _ _ _ _ hu, total_frame (Ne.symm hn) hu, m.frame hn hs, cell_frame hn hs, read_save hs]
  omega

/-- Entry first, over a zero, then the total: the overwritten entry counted for nothing. -/
theorem equals_insert (hn : name ≠ m.name) (hi : equals m (.ofRoot name hp) s)
    (h0 : readWord s (m.cell k) = 0) (hs : s.save (m.cell k) (.prim a) = some t)
    (hc : compoundT .add .uint (readWord t (.ofRoot name hp)) a.val = some v)
    (hu : t.save (.ofRoot name hp) (.prim v) = some u) : equals m (.ofRoot name hp) u := by
  have hv := Accounting.checked (x := readWord t (.ofRoot name hp) + a.val) hc
  rw [total_frame (Ne.symm hn) hs] at hv; unfold equals at hi ⊢
  rw [m.frame hn hu, m.sum_save _ _ _ _ hs, read_save hu]; omega
end General

/-! ## Continuation rules for guards, reads, pushes, calls and loops -/
section Rules
variable {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {R : State C Γ → Prop}

/-- Weaken what holds after a step. -/
theorem _root_.Solidity.MappingSum.After.mono {P : TStep C Γ Δ} {Q S : State C Δ → Prop} (h : After σ P Q)
    (w : ∀ t, Q t → S t) : After σ P S := fun o hr => w _ (h o hr)

/-- Keep what a guard tested. -/
theorem guarded {c : Val C Γ .bool} (h : c.evalT σ = .ok true → R σ) : After σ (TRun.require c) R := by
  intro o hr; obtain ⟨v, hv, hr⟩ := tbind_ok_inv hr
  cases v with
  | true => cases hr; exact h hv
  | false => cases hr

/-- Keep the value a local assignment evaluated. -/
theorem assignLocal {p : PrimTy} {i : Idx Γ (.val p)} {e : Val C Γ p}
    (h : ∀ v, e.evalT σ = .ok v → R (σ.setLocal i v)) : After σ (TRun.assignLocal i e) R := by
  intro o hr; obtain ⟨v, hv, he⟩ := tbind_ok_inv hr; cases he; exact h v hv

/-- Keep the value a declaration evaluated. -/
theorem declValue {p : PrimTy} {e : Val C Γ p} {Q : State C (.val p :: Γ) → Prop}
    (h : ∀ v, e.evalT σ = .ok v → Q (σ.push (t := .val p) v)) : After σ (TRun.declLocal p (some e)) Q := by
  intro o hr; obtain ⟨v, hv, he⟩ := tbind_ok_inv hr; cases he; exact h v hv

/-- Keep the value a storage assignment evaluated. -/
theorem assignValue {p : PrimTy} {l : Loc C Γ (.prim p)} {r : SRef C (.prim p)} {e : Val C Γ p}
    (hl : l.resolveT σ = .ok r)
    (h : ∀ v t, e.evalT σ = .ok v → σ.storage.save r (.prim v) = some t → R (σ.withStorage t)) :
    After σ (TRun.assign l (.val e)) R := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr; obtain ⟨v, hv, he⟩ := tbind_ok_inv hx; cases he
  obtain ⟨r', hr', hr⟩ := tbind_ok_inv hr; rw [hl] at hr'; cases hr'
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he; exact h v t hv (TRes.ofOpt_ok ht)

/-- A push is one save at the array. -/
theorem pushed {E : Ty} {b : SPath C Γ (.array E)} {e : Option (Src C Γ E)} {r : SRef C (.array E)}
    (hb : b.resolveT σ = .ok r) (h : ∀ x t, σ.storage.save r x = some t → R (σ.withStorage t)) :
    After σ (TRun.push b e) R := by
  intro o hr; obtain ⟨r', hr', hr⟩ := tbind_ok_inv hr; rw [hb] at hr'; cases hr'
  have key : ∀ x : Option (SVal E), (if σ.storage.full r then .error .exhausted else do
      let st ← TRes.ofOpt (σ.storage.push r fun slot => some (x.getD slot))
      pure ⟨σ.withStorage st, List.prefix_refl _⟩ : TRes (Out C σ.H Γ)) = .ok o → R o.st := by
    intro x hr; split at hr
    · cases hr
    · obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
      obtain ⟨y, hy⟩ := Storage.push_save (TRes.ofOpt_ok ht); exact h y t hy
  cases e with
  | none => exact key none hr
  | some e => obtain ⟨x, _, hr⟩ := tbind_ok_inv hr; exact key (some x.strip) hr

/-- Enter a call and keep what its frame leaves the caller. -/
theorem called {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ} {ext : Ext (rs ++ ps) Γf}
    {body : TStep C (rs ++ ps) Γf} {Q : State C Δ → Prop}
    (h : ∀ a, args.evalT σ = .ok a → After (ret.enterT (σ.withEnv a)).st body fun u =>
      ∀ x : σ.H <+: u.H, Q (u.withEnv (ret.leaveT (TEnv.wk x Γ σ.env) (TEnv.take rs (TEnv.drop ext u.env))))) :
    After σ (TRun.call args ret ext body) Q := by
  intro o hr; obtain ⟨a, ha, hr⟩ := tbind_ok_inv hr
  obtain ⟨x, hx, he⟩ := tbind_ok_inv hr; cases he; exact h a ha x hx _

/-- A loop keeps what its body keeps (`TLoop.run_induct`, through `RunInv.tkeeps_loop`). -/
theorem looped {Γ₁ : Ctx} {I : Storage C → Prop} {c : Val C Γ .bool} {ext : Ext Γ Γ₁} {body : TStep C Γ Γ₁}
    (hi : I σ.storage) (h : ∀ t, I t.storage → After t body fun u => I u.storage) :
    After σ (TRun.loop c ext body) fun u => I u.storage := by
  intro o hr
  let J : RunInv C := ⟨I, fun _ _ => True, by intros; trivial⟩
  have all : ∀ {H : HTy} {Γ : Ctx} (e : TEnv C H Γ), TEnv.All J.loc e := by
    intro H Γ e; induction Γ with
    | nil => trivial
    | cons _ _ ih => exact ⟨trivial, ih e.2⟩
  exact (RunInv.tkeeps_loop (I := J) c ext (fun t o ht hr => ⟨h t ht.1 o hr, all _⟩) σ o ⟨hi, all _⟩ hr).1

/-- The word read at a resolved place. -/
theorem read_ok {l : Loc C Γ (.prim .uint)} {r : SRef C (.prim .uint)} {v : Word}
    (hl : l.resolveT σ = .ok r) (h : (Val.read l).evalT σ = .ok v) : v.val = readWord σ.storage r := by
  obtain ⟨r', hr', h⟩ := tbind_ok_inv h; rw [hl] at hr'; cases hr'
  obtain ⟨x, hx, h⟩ := tbind_ok_inv h; cases h
  unfold readWord; rw [TRes.ofOpt_ok hx]; cases x; rfl

/-- A checked sum or difference with a simple right operand. -/
theorem binop_ok {op : BinOp} {ha : op.accepts .uint = true} {hq : op.ret .uint = .uint} {x : Val C Γ .uint}
    {y : Simple C Γ .uint} {v : Word} (hop : op = .add ∨ op = .sub)
    (h : (Val.binop op ha hq x (.simple y)).evalT σ = .ok v) :
    ∃ n : Word, x.evalT σ = .ok n ∧ compoundT op .uint n.val (y.evalT σ).val = some v := by
  obtain ⟨n, hn, h⟩ := tbind_ok_inv h
  refine ⟨n, hn, ?_⟩
  rcases hop with rfl | rfl <;> exact TRes.ofOpt_ok h

/-- An entry a guard found zero reads as zero. -/
theorem zero_ok {l : Loc C Γ (.prim .uint)} {r : SRef C (.prim .uint)} {ha : BinOp.eqB.accepts .uint = true}
    {hq : BinOp.eqB.ret .uint = .bool} {h0 : PrimTy.uint.inRange 0 = true} (hl : l.resolveT σ = .ok r)
    (h : (Val.binop .eqB ha hq (.read l) (.simple (.lit 0 h0))).evalT σ = .ok true) :
    readWord σ.storage r = 0 := by
  obtain ⟨n, hn, h⟩ := tbind_ok_inv h
  rw [← read_ok hl hn]
  exact of_decide_eq_true (Except.ok.inj h)
end Rules

/-! ## The contract -/
open Solidity.Examples.Benchmark.Defi.PaymentSplitter

/-- `_shares`, `_released` and their totals. -/
abbrev shares : MapSlot PaymentSplitter := ⟨"_shares", rfl⟩
abbrev released : MapSlot PaymentSplitter := ⟨"_released", rfl⟩
abbrev totalShares : SRef PaymentSplitter (.prim .uint) := .ofRoot "_totalShares" rfl
abbrev totalReleased : SRef PaymentSplitter (.prim .uint) := .ofRoot "_totalReleased" rfl

/-- All shares sum to `_totalShares` and all released payments to `_totalReleased`. -/
def Balanced (s : Storage PaymentSplitter) : Prop :=
  equals shares totalShares s ∧ equals released totalReleased s

theorem initial : Balanced (Storage.init PaymentSplitter) := ⟨equals_initial, equals_initial⟩

local macro "addPayeeBody " h:ident : tactic => `(tactic|
  (apply seq; apply guarded; intro _; apply seq; apply guarded; intro _
   apply seq; apply guarded; intro hz
   apply seq; refine pushed (r := .ofRoot "_payees" rfl) rfl ?_; intro x t hs
   have hb : Balanced t := ⟨equals_frame (by decide) (by decide) hs ($h).1, equals_frame (by decide) (by decide) hs ($h).2⟩
   have hf := fun k => cell_frame (m := shares) (k := k) (by decide) hs
   apply seq; refine assignValue rfl ?_; intro v u hv hu; cases hv
   apply seq; refine assignValue rfl ?_; intro w y hw hy
   apply MappingSum.done
   obtain ⟨n, hn, hw⟩ := binop_ok (Or.inl rfl) hw
   rw [read_ok rfl hn] at hw
   refine ⟨equals_insert (by decide) hb.1 ((hf _).trans (zero_ok rfl hz)) hu hw hy, ?_⟩
   exact equals_frame (by decide) (by decide) hy (equals_frame (r := shares.cell _)
     (by exact (by decide : "_shares" ≠ "_released")) (by exact (by decide : "_shares" ≠ "_totalReleased")) hu hb.2)))

/-- `_addPayee` -/
theorem addPayee : Keeps Balanced sumCall[PaymentSplitter]{ _addPayee } := by
  apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]
  apply seq; refine invoke hi ?_ fun _ h => MappingSum.done h
  intro s h; addPayeeBody h

/-! ## Callback runs -/
section Callbacks
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ} {J : StateInv C} {V : Prop}

/-- Every callback run of `P` that commits ends in `Q`; one that leaves the contract
with `J` broken needs `V`. -/
def AfterCb (J : StateInv C) (V : Prop) (σ : State C Γ) (P : Prog C Γ Δ) (Q : State C Δ → Prop) : Prop :=
  ∀ o, ExecP J σ P o → match o with
    | .ok o => Q o.st
    | .halt _ => True
    | .violated => V

/-- A statement that hands control to nobody runs as it does without callbacks. -/
theorem cbStep {s : Stmt C Γ Δ} {P : Prog C Δ Ξ} {Q : State C Ξ → Prop} (hs : s.callsBack J.pay = false)
    (h : After σ s.runC fun t => AfterCb J V t P Q) : AfterCb J V σ (.cons s P) Q := by
  have run : ∀ {o}, ExecS J σ s o → o = .ofRes (s.runC σ) := fun he => by
    rw [he.eq_run hs]; unfold Stmt.run; rw [Stmt.runR_eq]
  intro o he
  cases he with
  | @cons _ _ _ _ _ _ o₁ o h₁ h₂ =>
    have e := run h₁
    have := h o₁ (by cases hr : s.runC σ <;> rw [hr] at e <;> cases e; rfl) o h₂
    cases o <;> exact this
  | halt => trivial
  | violated h₁ => have e := run h₁; cases hr : s.runC σ <;> rw [hr] at e <;> cases e

/-- Enter a last call, keeping what its body does to the storage. -/
theorem cbCall {ps rs Γf : Ctx} {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {body : Prog C (rs ++ ps) Γf} {R : Storage C → Prop}
    (h : ∀ a, args.evalT σ = .ok a → AfterCb J V (ret.enterT (σ.withEnv a)).st body fun u => R u.storage) :
    AfterCb J V σ (.cons (.call f args ret body) .nil) fun u => R u.storage := by
  intro o he
  cases he with
  | cons h₁ h₂ =>
    cases h₂
    rcases h₁.call_cases with ⟨_, _, e⟩ | ⟨a, o', ha, hb, e⟩
    · cases e
    · have := h a ha o' hb; cases o' <;> cases e; exact this
  | halt => trivial
  | violated h₁ =>
    rcases h₁.call_cases with ⟨_, _, e⟩ | ⟨a, o', ha, hb, e⟩
    · cases e
    · have := h a ha o' hb; cases o' <;> cases e; exact this

/-- A last transfer. Without callbacks it leaves the storage; with them the callee
leaves any storage in which `J` holds. -/
theorem cbTransfer {r a : Val C Γ .uint} {R : Storage C → Prop} (quiet : J.pay = false → R σ.storage)
    (exit : J.pay = true → ∀ τ : State C [], τ.storage = σ.storage → ¬ J.holds τ → V)
    (resume : J.pay = true → ∀ τ υ : State C [], τ.storage = σ.storage → J.holds τ → J.holds υ → R υ.storage) :
    AfterCb J V σ (.cons (.transfer r a) .nil) fun u => R u.storage := by
  have paid : ∀ {o}, TRun.transfer r a σ = .ok o → o.st.storage = σ.storage := by
    intro o hr; obtain ⟨x, _, hr⟩ := tbind_ok_inv hr; obtain ⟨y, _, hr⟩ := tbind_ok_inv hr
    split at hr <;> cases hr; rfl
  intro o he
  cases he with
  | cons h₁ h₂ =>
    cases h₂
    generalize ho : COut.ok _ = o at h₁
    cases h₁ with
    | det hf => cases hr : TRun.transfer r a σ with
      | error => rw [show Stmt.run σ (.transfer r a) = _ from hr] at ho; cases ho
      | ok x =>
        rw [show Stmt.run σ (.transfer r a) = _ from hr] at ho; cases ho
        exact (congrArg R (paid hr)).mpr (quiet hf)
    | transferHalt => cases ho
    | transferViolated => cases ho
    | transferResume hp hr hj hk => cases ho; exact resume hp _ _ (paid hr) hj hk
  | halt => trivial
  | violated h₁ =>
    generalize ho : COut.violated = o at h₁
    cases h₁ with
    | det hf => cases hr : Stmt.run σ (.transfer r a) <;> rw [hr] at ho <;> cases ho
    | transferHalt => cases ho
    | transferViolated hp hr hj => exact exit hp _ (paid hr) hj
    | transferResume => cases ho
end Callbacks

/-! ## `release` -/

/-- The two writes of `release`: `p` is added to `_totalReleased` with a check, then to
`_released[k]` unchecked. `guard` is what the checked subtraction in `_pendingPayment` left. -/
structure Booked (s : Storage PaymentSplitter) (k p : Word) (s' : Storage PaymentSplitter) : Prop where
  guard : readWord s (released.cell k) + p.val < Semantics.uintBound
  writes : ∃ v w t, compoundT .add .uint (readWord s totalReleased) p.val = some v ∧
    s.save totalReleased (.prim v) = some t ∧
    compoundT .addW .uint (readWord t (released.cell k)) p.val = some w ∧
    t.save (released.cell k) (.prim w) = some s'

/-- The program of `release(account)`, called from its specification's context. -/
abbrev release := sumCall[PaymentSplitter]{ release }
/-- The account `release` is called with. -/
abbrev account (σ : State PaymentSplitter [.oldNet, .old, .val .uint]) : Word := σ.env.2.2.1

theorem release_runs {J : StateInv PaymentSplitter} {V : Prop} {R : Storage PaymentSplitter → Prop}
    (σ : State PaymentSplitter [.oldNet, .old, .val .uint])
    (quiet : J.pay = false → ∀ p s, Booked σ.storage (account σ) p s → R s)
    (exit : J.pay = true → ∀ p (τ : State PaymentSplitter []), Booked σ.storage (account σ) p τ.storage →
      ¬ J.holds τ → V)
    (resume : J.pay = true → ∀ p (τ υ : State PaymentSplitter []), Booked σ.storage (account σ) p τ.storage →
      J.holds τ → J.holds υ → R υ.storage) :
    AfterCb J V σ release fun u => R u.storage := by
  apply cbCall; intro a ha; cases ha
  apply cbStep rfl; simp only [Stmt.runC]; apply guarded; intro _
  apply cbStep rfl; simp only [Stmt.runC]; apply decl; intro _
  generalize hu : State.push _ _ = u
  have hs : u.storage = σ.storage := by rw [← hu]; rfl
  have hk : TEnv.get (.there .here) u.env = account σ := by rw [← hu]; rfl
  clear hu
  apply cbStep rfl
  refine After.mono (Q := fun t => t.storage = σ.storage ∧ TEnv.get (.there .here) t.env = account σ ∧
    ∃ q : Word, q.val = readWord σ.storage (released.cell (account σ)) + (TEnv.get .here t.env : Word).val) ?_ ?_
  · simp only [Prog.runC, Stmt.runC]
    apply called; intro a ha; cases ha
    apply seq; apply decl; intro _
    apply seq; apply called; intro a ha; cases ha
    apply seq; apply assignLocal; intro x _; apply MappingSum.done; intro _
    generalize hw : State.withEnv _ _ = w
    have hs' : w.storage = σ.storage := by rw [← hw]; exact hs
    have hk' : TEnv.get (.there (.there .here)) w.env = account σ := by rw [← hw]; exact hk
    clear hw
    apply seq; apply decl; intro y
    apply seq; apply declValue; intro b hb; cases hb
    apply seq; apply decl; intro z
    apply seq; apply decl; intro _
    apply seq; apply called; intro a ha; cases ha
    apply seq; apply assignLocal; intro r hr; apply MappingSum.done; intro _
    have hr := read_ok (r := released.cell (account σ)) (by rw [← hk']; rfl) hr
    generalize hw : State.withEnv _ _ = w'
    have hs₁ : w'.storage = σ.storage := by rw [← hw]; exact hs'
    have hr₁ : TEnv.get .here w'.env = r := by rw [← hw]; rfl
    clear hw
    apply seq; apply called; intro a ha; cases ha
    apply seq; apply assignLocal; intro p hp; apply MappingSum.done; intro _
    apply MappingSum.done; intro _
    obtain ⟨q, _, hq⟩ := binop_ok (Or.inr rfl) hp
    have hq : compoundT .sub .uint q.val r.val = some p := by rw [← hr₁]; exact hq
    have hq := Accounting.checked (x := q.val - r.val) hq
    have hr : r.val = readWord σ.storage (released.cell (account σ)) := by rw [← hs']; exact hr
    refine ⟨hs₁, hk, q, ?_⟩
    change q.val = _ + p.val
    omega
  · rintro t ⟨ht, hk, q, hq⟩
    generalize hp : (TEnv.get .here t.env : Word) = p at hq
    apply cbStep rfl; simp only [Stmt.runC]; apply guarded; intro _
    apply cbStep rfl; simp only [Stmt.runC]; apply rootOp; intro v t₁ hv h₁
    apply cbStep rfl; simp only [Stmt.runC]
    refine wrapping (op := .addW) (p := released.cell (account σ)) (by rw [← hk]; rfl) (Or.inl rfl) ?_
    intro w t₂ hw h₂
    have hb : Booked σ.storage (account σ) p t₂ :=
      ⟨hq ▸ (word_bounds q).2, v, w, t₁, by rw [← ht, ← hp]; exact hv, by rw [← ht]; exact h₁,
        by rw [← hp]; exact hw, h₂⟩
    exact cbTransfer (fun h => quiet h p _ hb) (fun h τ e => exit h p τ (e ▸ hb))
      (fun h τ υ e => resume h p τ υ (e ▸ hb))

variable {σ : State PaymentSplitter [.oldNet, .old, .val .uint]} {o : Out PaymentSplitter σ.H [.oldNet, .old, .val .uint]}

theorem release_booked (hr : Prog.run σ release = .ok o) : ∃ p, Booked σ.storage (account σ) p o.st.storage :=
  release_runs (J := ⟨fun _ => True, false⟩) (V := True) (R := fun s => ∃ p, Booked σ.storage (account σ) p s) σ
    (fun _ p _ h => ⟨p, h⟩) nofun nofun (.ok o) (by
      have h : ExecP ⟨fun _ => True, false⟩ σ release (.ofRes (Prog.run σ release)) := .of_run rfl
      rw [hr] at h; exact h)

/-- Both writes keep both equalities. -/
theorem Booked.balanced {s s' : Storage PaymentSplitter} {k p : Word} (h : Booked s k p s') (hi : Balanced s) :
    Balanced s' := by
  obtain ⟨-, v, w, t, hv, hs, hw, hu⟩ := h
  have hf := cell_frame (m := released) (k := k) (by exact (by decide : "_totalReleased" ≠ "_released")) hs
  rw [hf] at hw
  have hw := addW_exact hw (bounds _ _).1 (room_of_equals hi.2 hv k)
  exact ⟨equals_frame (r := released.cell k) (by exact (by decide : "_released" ≠ "_shares"))
      (by exact (by decide : "_released" ≠ "_totalShares")) hu
      (equals_frame (by exact (by decide : "_totalReleased" ≠ "_shares"))
        (by exact (by decide : "_totalReleased" ≠ "_totalShares")) hs hi.1),
    equals_credit (by decide) hi.2 hv hs hw hu⟩

/-- No entry of `_shares`, and no entry of `_released` but `k`'s, changed. -/
def OnlyEntry (k : Word) (s s' : Storage PaymentSplitter) : Prop :=
  (∀ j, j ≠ k → readWord s' (released.cell j) = readWord s (released.cell j)) ∧
  ∀ j, readWord s' (shares.cell j) = readWord s (shares.cell j)

theorem Booked.onlyEntry {s s' : Storage PaymentSplitter} {k p : Word} (h : Booked s k p s') : OnlyEntry k s s' := by
  obtain ⟨-, v, w, t, -, hs, -, hu⟩ := h
  exact ⟨fun j hj => (cell_other hj hu).trans
      (cell_frame (m := released) (by exact (by decide : "_totalReleased" ≠ "_released")) hs),
    fun j => (cell_frame (m := shares) (r := released.cell k) (by exact (by decide : "_released" ≠ "_shares")) hu).trans
      (cell_frame (m := shares) (by exact (by decide : "_totalReleased" ≠ "_shares")) hs)⟩

/-- The integer effect of `release`, given that the credited entry has room. -/
theorem Booked.exact {s s' : Storage PaymentSplitter} {k p : Word} (h : Booked s k p s')
    (room : readWord s (released.cell k) + p.val < Semantics.uintBound) :
    readWord s' totalReleased = readWord s totalReleased + p.val ∧
    readWord s' (released.cell k) = readWord s (released.cell k) + p.val := by
  obtain ⟨-, v, w, t, hv, hs, hw, hu⟩ := h
  have hf := cell_frame (m := released) (k := k) (by exact (by decide : "_totalReleased" ≠ "_released")) hs
  rw [hf] at hw
  refine ⟨?_, (read_save hu).trans (addW_exact hw (bounds _ _).1 room)⟩
  rw [total_frame (by decide) hu, read_save hs]
  exact Accounting.checked (x := readWord s totalReleased + p.val) hv

theorem release_keeps : Keeps Balanced release := fun _ _ hi hr =>
  let ⟨_, h⟩ := release_booked hr; h.balanced hi

theorem release_credit (hi : equals released totalReleased σ.storage) (hr : Prog.run σ release = .ok o) :
    ∃ p : Word, readWord σ.storage (released.cell (account σ)) ≤ readWord σ.storage totalReleased ∧
      readWord σ.storage totalReleased + p.val < Semantics.uintBound ∧
      readWord o.st.storage totalReleased = readWord σ.storage totalReleased + p.val ∧
      readWord o.st.storage (released.cell (account σ)) = readWord σ.storage (released.cell (account σ)) + p.val := by
  obtain ⟨p, h⟩ := release_booked hr
  obtain ⟨v, w, t, hv, -⟩ := h.writes
  have e := h.exact (room_of_equals hi hv _)
  exact ⟨p, hi ▸ released.le_sum σ.storage (account σ), e.1 ▸ (bounds _ _).2, e⟩

theorem release_credit_always (hr : Prog.run σ release = .ok o) :
    ∃ p : Word, readWord o.st.storage totalReleased = readWord σ.storage totalReleased + p.val ∧
      readWord o.st.storage (released.cell (account σ)) = readWord σ.storage (released.cell (account σ)) + p.val :=
  let ⟨p, h⟩ := release_booked hr; ⟨p, h.exact h.guard⟩

theorem release_frame (hr : Prog.run σ release = .ok o) : OnlyEntry (account σ) σ.storage o.st.storage :=
  let ⟨_, h⟩ := release_booked hr; h.onlyEntry

theorem release_keeps_callbacks (hi : Balanced σ.storage) :
    AfterCb ⟨fun τ => Balanced τ.storage, true⟩ False σ release fun u => Balanced u.storage :=
  release_runs σ nofun (fun _ _ _ h hn => hn (h.balanced hi)) (fun _ _ _ _ _ _ h => h)

/-- The callee premise -/
def CalleeFrames (J : StateInv PaymentSplitter) : Prop :=
  ∀ τ υ : State PaymentSplitter [], J.holds τ → J.holds υ → ∀ j,
    readWord υ.storage (released.cell j) = readWord τ.storage (released.cell j) ∧
    readWord υ.storage (shares.cell j) = readWord τ.storage (shares.cell j)

theorem release_frame_callbacks {J : StateInv PaymentSplitter} (callee : J.pay = true → CalleeFrames J) :
    AfterCb J True σ release fun u => OnlyEntry (account σ) σ.storage u.storage :=
  release_runs σ (fun _ _ _ h => h.onlyEntry) (fun _ _ _ _ _ => trivial) fun hp _ τ υ h hτ hυ =>
    ⟨fun j hj => (callee hp τ υ hτ hυ j).1.trans (h.onlyEntry.1 j hj),
      fun j => (callee hp τ υ hτ hυ j).2.trans (h.onlyEntry.2 j)⟩
end Solidity.Examples.SumInvariants.PaymentSplitter
