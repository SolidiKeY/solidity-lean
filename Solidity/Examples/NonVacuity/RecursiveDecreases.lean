import Solidity.Examples.TotalRecursion.Walk

/-!
# `recursiveDecreases` is not vacuous, and its hypotheses are needed

Instances that exist: `add` (`TotalRecursion/Sum.lean`), `walk` (`Walk.lean`) and `down`/`step`
(`Mutual.lean`) meet the goal's hypotheses, and `stay` (`Refused.lean`) is refused at every
measure.  All of them are pure, none states the value its strict run ends with, and `stay`
returns at 0.  This module adds:

* `tick`, which writes storage: `tick_hypotheses`, `tick_returning`, and the value of
  `tick(3);`, `tick_value` and `tick_other_value`; it calls itself three times (`tick_frames`);
* `spin`, which returns from no state (`spin_never`): no contract some state meets and no measure
  gives it an obligation (`spin_no_measure`), and the goal's conclusion is false of every call
  (`spin_not_returning`);
* for each hypothesis an instance where it fails, the others hold and the conclusion fails:
  `obligation_needed`, `args_needed`, `requires_needed`, `depth_needed`; for the goal's second
  half `refusal_requires_needed` and `refusal_never_needed`; for the parts of `Measured`,
  `defined_needed`, `spin_defined_unbounded` (`frame`) and `unbounded_needed`.

The parts of the other obligation, `Decreases`, are not treated one by one.  `[DecidableEq ι]`
has no such instance (`decidableEq_always`), and `RecGroup.complete` is a field of the group:
no group without it can be stated.
-/

namespace Solidity.Examples.NonVacuity.RecursiveDecreases

open Solidity.TotalRecursion
open Solidity.Examples.TotalRecursion (Decreasing)

/-- `tick(n)` adds `n` to `total`, one per call; `spin` calls itself with what it was given. -/
def Ticker : Contract := contract!{
  uint total;
  function tick(uint n) { if (n > 0) { total = total + 1; tick(n - 1); } }
  function spin(uint n) { total = n; spin(n); }
}

local instance : InContract := ⟨Ticker⟩

open scoped Scoped

/-- The parameter `n`, as a component of a measure. -/
abbrev param : Val Ticker [.val .uint] .uint := .simple (.local .here)

def tickCall := sol{ tick(3); }

/-- `tick`, `measured_by n`. -/
def Tick : RecGroup Ticker Unit 1 where
  ps _ := [.val .uint]
  rs _ := []
  body _ := rec_frame% tickCall "tick" ["tick" ↦ ()]
  requires _ := cdlIn![uint n]{ n <= 1000 && total <= 2000 - n }
  ensures _ := cdlIn![uint n, old, oldNet]{
    find(storage, total) = find(old, total) + n }
  measure _ := .cons param .nil
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

/-- A goal of `tick`'s recursive call after `sol_symex`: evaluated, with `total` a `uint`. -/
local macro "tick_close" : tactic => `(tactic|
  (at_literals sol_symex
   sol_close_unwrap
   intro σ
   have ht := PrimTy.uint_nonneg
     ((σ.storage.find (SRef.ofRoot "total" rfl)).getD (SVal.prim PrimTy.uint.dflt)).view
   sol_close_eval
   all_goals try sol_close_landed
   all_goals try (intros; sol_close_reads_all)
   all_goals (repeat' (first | intro _ | apply And.intro))
   all_goals omega))

/-- `tick(n - 1)` is at a smaller `n`, and `tick` adds `n` to `total`. -/
theorem tick_measured : Tick.Measured fun _ => .nonpayable where
  defined _ σ _ := ⟨_, rfl, inBox_words σ (.cons param .nil) rfl⟩
  frame _ d t r ih := by
    replace ih := ih ()
    dsimp only [Tick] at ih ⊢
    refine ⟨FunContract.forall_none ?_, ?_, rfl⟩
    · apply FunContract.ofValidCtx [.user "n"]
      at_literals sol_symex_rec
      rotate_left
      · sol_close
      rec_contract ih
      case pre => tick_close
      case post => tick_close
    · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
      rfl
  unbounded _ d s t h := by
    dsimp only [Tick] at h ⊢
    unbounded h

/-! ## The goal's conclusion -/

/-- What the goal's first half concludes of one call (the `example` below: word for word). -/
def Returning {C : Contract} {ι : Type} [DecidableEq ι] {n : Nat} (F : RecGroup C ι n) (i : ι)
    (D : Nat) {Γ Γ' : Ctx} (f : Name) (args : Args C Γ (F.ps i)) (ret : CallRet Γ (F.rs i) Γ')
    (σ : State C Γ) (a : TEnv C σ.H (F.ps i)) : Prop :=
  ∃ b : Out C (ret.enterT (σ.withEnv a)).st.H (F.rs i ++ F.ps i),
    Prog.run (ret.enterT (σ.withEnv a)).st (F.callBody D i ()) = .ok b ∧
    holds ((b.st.drop (F.callBody D i ()).ext).withOlds (F.rs i) σ.net σ.storage)
      (F.ensures i) ∧
    Stmt.run σ (.callRec f D args ret (F.callBody D i)) = .ok
      ⟨b.st.withEnv (ret.leaveT
        (TEnv.wk ((ret.enterT (σ.withEnv a)).ext.trans b.ext) Γ σ.env)
        (TEnv.take (F.rs i) (TEnv.drop (F.callBody D i ()).ext b.st.env))),
        (ret.enterT (σ.withEnv a)).ext.trans b.ext⟩

example : Solidity.Goals.recursiveDecreases ↔
    ∀ (C : Contract) (ι : Type) [DecidableEq ι] (n : Nat) (F : RecGroup C ι n),
      (F.Decreases ∨ (∃ μ, F.Measured μ) →
        ∀ (i : ι) (D : Nat) (Γ Γ' : Ctx) (f : Name) (args : Args C Γ (F.ps i))
          (ret : CallRet Γ (F.rs i) Γ') (σ : State C Γ) (a : TEnv C σ.H (F.ps i)),
          args.evalT σ = .ok a → holds (σ.withEnv a) (F.requires i) →
          weight F.bound (F.rank i (σ.withEnv a)) < D → Returning F i D f args ret σ a) ∧
      ((∃ i σ, holds σ (F.requires i) ∧ ∀ D, ¬ F.Returns i (F.callBody D i ()) σ) →
        ¬ F.Decreases ∧ ∀ μ, ¬ F.Measured μ) := Iff.rfl

/-- A call that does not run to `.ok` refutes the conclusion. -/
theorem not_returning {C : Contract} {ι : Type} [DecidableEq ι] {n : Nat} {F : RecGroup C ι n}
    {i : ι} {D : Nat} {Γ Γ' : Ctx} {f : Name} {args : Args C Γ (F.ps i)}
    {ret : CallRet Γ (F.rs i) Γ'} {σ : State C Γ} {a : TEnv C σ.H (F.ps i)}
    (h : (Stmt.run σ (.callRec f D args ret (F.callBody D i))).isOk = false) :
    ¬ Returning F i D f args ret σ a := by
  rintro ⟨_, _, _, hr⟩
  rw [hr] at h
  cases h

/-! ## `tick(3)` -/

/-- The state `Ticker` is deployed in: `total` is 0. -/
def start : State Ticker [] := State.init Ticker

/-- `total`'s value. -/
def totalOf {Γ : Ctx} (σ : State Ticker Γ) : Int :=
  ((σ.storage.find (SRef.ofRoot "total" rfl)).getD (SVal.prim PrimTy.uint.dflt)).view.1

/-- The argument `n` of a call. -/
def argsOf (n : Val Ticker [] .uint) : Args Ticker [] [.val .uint] :=
  Args.nil.snoc .uint (.fresh "se" 1) n

/-- The call `tick(n);`, unrolled to `D` frames. -/
abbrev tickAt (D : Nat) (n : Val Ticker [] .uint) : Stmt Ticker [] [] :=
  .callRec "tick" D (argsOf n) .none (Tick.callBody D ())

abbrev three : Val Ticker [] .uint := .simple (.lit 3 rfl)

/-- The parameter `n`, at `v`. -/
abbrev entry (σ : State Ticker []) (v : PrimTy.uint.Denote) : TEnv Ticker σ.H [.val .uint] :=
  (v, ())

theorem tick_callBody (D : Nat) : Tick.callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => Tick.body () (fun _ => n) (fun _ => t)) D := rfl

/-- The source's call is the group's, `recDepth` frames deep. -/
example : tickCall = .cons (tickAt recDepth three) .nil := by
  simp only [tickAt, tick_callBody]; rfl

/-- **(1) Every hypothesis of the goal, at `tick(3);`.** -/
theorem tick_hypotheses :
    (∃ μ, Tick.Measured μ) ∧ (argsOf three).evalT start = .ok (entry start ⟨3, rfl⟩) ∧
    holds (start.withEnv (entry start ⟨3, rfl⟩)) (Tick.requires ()) ∧
    weight Tick.bound (Tick.rank () (start.withEnv (entry start ⟨3, rfl⟩))) < recDepth :=
  ⟨⟨_, tick_measured⟩, rfl, ⟨rfl, rfl⟩, show 3 * 1 + 0 < 1024 by decide⟩

/-- **(1) The goal's conclusion there**, by the goal's proof. -/
theorem tick_returning :
    Returning Tick () recDepth "tick" (argsOf three) .none start (entry start ⟨3, rfl⟩) :=
  have ⟨h, ha, hr, hw⟩ := tick_hypotheses
  (recursive_decreases _ _ _ Tick).1 (.inr h) () recDepth _ _ "tick" _ .none start _ ha hr hw

/-- `tick(3);` makes three recursive calls: three frames are exhausted, four are not. -/
theorem tick_frames :
    Stmt.run start (tickAt 3 three) = .error .exhausted ∧
      (Stmt.run start (tickAt 4 three)).isOk = true := by
  exact ⟨rfl, by decide +kernel⟩

/-- **(2) The value**: `tick(3);` returns with `total` 3. -/
theorem tick_value : ∃ o, Stmt.run start (tickAt recDepth three) = .ok o ∧ totalOf o.st = 3 := by
  have h : (match Stmt.run start (tickAt recDepth three) with
      | .ok o => some (totalOf o.st)
      | .error _ => none) = some 3 := by decide +kernel
  cases hr : Stmt.run start (tickAt recDepth three) with
  | error e => rw [hr] at h; cases h
  | ok o => rw [hr] at h; exact ⟨o, rfl, Option.some.inj h⟩

/-- **(2) Another value is false.** -/
theorem tick_other_value :
    ¬ ∃ o, Stmt.run start (tickAt recDepth three) = .ok o ∧ totalOf o.st = 4 := by
  rintro ⟨o, ho, h⟩
  obtain ⟨o', ho', h'⟩ := tick_value
  cases ho.symm.trans ho'
  omega

/-! ## (3) `spin` -/

def spinCall := sol{ spin(3); }

/-- `spin`, at any contract, measure and bound. -/
def Spin {k : Nat} (req : Fml Ticker [.val .uint]) (ens : Fml Ticker (Olds ++ [.val .uint]))
    (m : LoopMetrics Ticker [.val .uint] k) (b : LoopMetrics.NatTuple k) :
    RecGroup Ticker Unit k where
  ps _ := [.val .uint]
  rs _ := []
  body _ := rec_frame% spinCall "spin" ["spin" ↦ ()]
  requires _ := req
  ensures _ := ens
  measure _ := m
  bound := b
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

section Spin

variable {k : Nat} (req : Fml Ticker [.val .uint]) (ens : Fml Ticker (Olds ++ [.val .uint]))
  (m : LoopMetrics Ticker [.val .uint] k) (b : LoopMetrics.NatTuple k)

theorem spin_callBody (D : Nat) : (Spin req ens m b).callBody D () = fun _ =>
    recUnroll Prog.recBase
      (fun n t => (Spin req ens m b).body () (fun _ => n) (fun _ => t)) D := rfl

/-- By its partial contract `spin` ends nowhere, at any depth. -/
theorem spin_box (D : Nat) :
    RecContract (ps := [.val .uint]) (rs := []) .nonpayable ((Spin req ens m b).callBody D () ())
      cdlIn![uint n]{ true } (.not .tt) .box := by
  change RecContract (ps := [.val .uint]) (rs := []) .nonpayable (recUnroll Prog.recBase
    (fun n (t : Unit → Prog Ticker [.val .uint] [.val .uint]) =>
      (Spin req ens m b).body () (fun _ => n) (fun _ => t)) D) _ _ .box
  apply RecContract.unroll
  intro n t ih
  dsimp only [Spin]
  refine ⟨FunContract.forall_none ?_, ?_, rfl⟩
  · apply FunContract.ofValidCtx [.user "n"]
    sol_symex_rec
    rec_contract ih
    case pre => sol_symex; sol_close
    case post => sol_symex; sol_close
  · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
    rfl

/-- **`spin` never returns**: from no state, at no depth. -/
theorem spin_never (D : Nat) {Γ Γ' : Ctx} (ret : CallRet Γ [] Γ') (σ : State Ticker [.val .uint])
    (o : Out Ticker (ret.enterT σ).st.H [.val .uint]) :
    Prog.run (ret.enterT σ).st ((Spin req ens m b).callBody D () ()) ≠ .ok o := by
  intro ho
  have := ((spin_box req ens m b D).1 ret σ trivial).1
  rw [ho] at this
  exact this trivial

/-- **(3) No measure**: where `requires` holds somewhere, `spin` has neither obligation. -/
theorem spin_no_measure (h : ∃ σ, holds σ req) :
    ¬ (Spin req ens m b).Decreases ∧ ∀ μ, ¬ (Spin req ens m b).Measured μ :=
  have ⟨σ, hσ⟩ := h
  (Spin req ens m b).refused (Γ := []) .none (req := cdlIn![uint n]{ true }) σ hσ trivial
    (spin_box req ens m b)

/-- **(3) The total conclusion is false** of every call of `spin`. -/
theorem spin_not_returning (D : Nat) {Γ Γ' : Ctx} (f : Name) (args : Args Ticker Γ [.val .uint])
    (ret : CallRet Γ [] Γ') (σ : State Ticker Γ) (a : TEnv Ticker σ.H [.val .uint]) :
    ¬ Returning (Spin req ens m b) () D f args ret σ a :=
  fun ⟨o, ho, _⟩ => spin_never req ens m b D ret (σ.withEnv a) o ho

end Spin

/-- `spin` with no contract, `measured_by n`. -/
abbrev SpinN : RecGroup Ticker Unit 1 := Spin .tt .tt (.cons param .nil) (words 1)

/-- **The measure premise is needed**: at `spin(3);` the other hypotheses hold. -/
theorem obligation_needed :
    ¬ (SpinN.Decreases ∨ ∃ μ, SpinN.Measured μ) ∧
    (argsOf three).evalT start = .ok (entry start ⟨3, rfl⟩) ∧
    holds (start.withEnv (entry start ⟨3, rfl⟩)) (SpinN.requires ()) ∧
    weight SpinN.bound (SpinN.rank () (start.withEnv (entry start ⟨3, rfl⟩))) < recDepth ∧
    ¬ Returning SpinN () recDepth "spin" (argsOf three) .none start (entry start ⟨3, rfl⟩) :=
  have ⟨h, h'⟩ := spin_no_measure .tt .tt (.cons param .nil) (words 1) ⟨start.withEnv
    (entry start ⟨3, rfl⟩), trivial⟩
  ⟨fun | .inl d => h d | .inr ⟨μ, d⟩ => h' μ d, rfl, trivial,
    show 3 * 1 + 0 < 1024 by decide, spin_not_returning _ _ _ _ _ _ _ _ _ _⟩

/-- The parts of `Measured` but `frame` hold of `spin`: by `spin_no_measure`, `frame` fails. -/
theorem spin_defined_unbounded : SpinN.Defined ∧ ∀ i d (s t : (j : Unit) → Unit → SpinN.Body j),
    (∀ j, Unbounded (s j ()) (t j ())) → Unbounded (SpinN.body i d s) (SpinN.body i d t) :=
  ⟨fun _ σ _ => ⟨_, rfl, inBox_words σ (.cons param .nil) rfl⟩, fun _ d s t h => by unbounded h⟩

/-! ## (4) The other hypotheses -/

/-- `total - 1`, which reverts where `total` is 0. -/
def belowZero : Val Ticker [] .uint :=
  .binop .sub rfl rfl (.read (.root "total" rfl)) (.simple (.lit 1 rfl))

/-- **The arguments must evaluate**: `tick(total - 1);` reverts at `total` 0. -/
theorem args_needed :
    (∃ μ, Tick.Measured μ) ∧ (argsOf belowZero).evalT start = .error .revert ∧
    holds (start.withEnv (entry start ⟨3, rfl⟩)) (Tick.requires ()) ∧
    weight Tick.bound (Tick.rank () (start.withEnv (entry start ⟨3, rfl⟩))) < recDepth ∧
    ∀ a, ¬ Returning Tick () recDepth "tick" (argsOf belowZero) .none start a :=
  ⟨⟨_, tick_measured⟩, rfl, ⟨rfl, rfl⟩, show 3 * 1 + 0 < 1024 by decide,
    fun _ => not_returning (by decide +kernel)⟩

/-- `total` at the largest `uint`. -/
def full : State Ticker [] := start.withStorage
  (.cons (.prim (⟨2 ^ 256 - 1, by decide +kernel⟩ : PrimTy.uint.Denote)) .nil)

abbrev one : Val Ticker [] .uint := .simple (.lit 1 rfl)

/-- `total` is above `2000 - 1`. -/
theorem full_not_requires :
    ¬ holds (full.withEnv (entry full ⟨1, rfl⟩)) (Tick.requires ()) := fun h =>
  absurd (of_decide_eq_true (Option.some.inj h.2)) (by decide +kernel)

/-- **`requires` is needed**: with `total` full, `tick(1);` reverts. -/
theorem requires_needed :
    (∃ μ, Tick.Measured μ) ∧ (argsOf one).evalT full = .ok (entry full ⟨1, rfl⟩) ∧
    ¬ holds (full.withEnv (entry full ⟨1, rfl⟩)) (Tick.requires ()) ∧
    weight Tick.bound (Tick.rank () (full.withEnv (entry full ⟨1, rfl⟩))) < recDepth ∧
    ¬ Returning Tick () recDepth "tick" (argsOf one) .none full (entry full ⟨1, rfl⟩) :=
  ⟨⟨_, tick_measured⟩, rfl, full_not_requires, show 1 * 1 + 0 < 1024 by decide,
    not_returning (by decide +kernel)⟩

/-- **The depth is needed**: `tick(3);` unrolled to three frames is exhausted. -/
theorem depth_needed :
    (∃ μ, Tick.Measured μ) ∧ (argsOf three).evalT start = .ok (entry start ⟨3, rfl⟩) ∧
    holds (start.withEnv (entry start ⟨3, rfl⟩)) (Tick.requires ()) ∧
    ¬ weight Tick.bound (Tick.rank () (start.withEnv (entry start ⟨3, rfl⟩))) < 3 ∧
    ¬ Returning Tick () 3 "tick" (argsOf three) .none start (entry start ⟨3, rfl⟩) :=
  ⟨⟨_, tick_measured⟩, rfl, ⟨rfl, rfl⟩, show ¬ 3 * 1 + 0 < 3 by decide,
    not_returning (by rw [tick_frames.1]; rfl)⟩

/-! ### The refusal's hypotheses -/

/-- **`requires` is needed to refuse**: `tick` returns at no depth from `full` at 1, where
`requires` fails, and has the obligation. -/
theorem refusal_requires_needed :
    ¬ holds (full.withEnv (entry full ⟨1, rfl⟩)) (Tick.requires ()) ∧
    (∀ D, ¬ Tick.Returns () (Tick.callBody D () ()) (full.withEnv (entry full ⟨1, rfl⟩))) ∧
    ¬ (¬ Tick.Decreases ∧ ∀ μ, ¬ Tick.Measured μ) := by
  refine ⟨full_not_requires, fun D h => ?_, fun h => h.2 _ tick_measured⟩
  obtain ⟨o, ho, _⟩ := h (Γ := []) .none
  cases D with
  | zero => cases ho
  | succ D =>
    have hp : Prog.run ((CallRet.none (Γ := [])).enterT (full.withEnv (entry full ⟨1, rfl⟩))).st
        (Tick.callBody (D + 1) () ()) = .error .revert := by
      set_option maxRecDepth 100000 in rfl
    rw [hp] at ho
    cases ho

/-- **Returning at no depth is needed to refuse**: `tick` at 3 meets `requires`, returns, and
has the obligation. -/
theorem refusal_never_needed :
    (∃ i σ, holds σ (Tick.requires i)) ∧
    ¬ (∃ i σ, holds σ (Tick.requires i) ∧ ∀ D, ¬ Tick.Returns i (Tick.callBody D i ()) σ) ∧
    ¬ (¬ Tick.Decreases ∧ ∀ μ, ¬ Tick.Measured μ) :=
  ⟨⟨(), _, tick_hypotheses.2.2.1⟩,
    fun ⟨i, _, hr, hn⟩ => hn _ (tick_measured.returns i _ _ hr (Nat.lt_succ_self _)),
    fun h => h.2 _ tick_measured⟩

/-- Of `[DecidableEq ι]` there is no such instance: every type has one. -/
theorem decidableEq_always (ι : Type) : Nonempty (DecidableEq ι) :=
  ⟨fun _ _ => Classical.propDecidable _⟩

/-! ### The obligation's other parts -/

/-- `walk` with a bound its second component is not in: the weight of `(1, 0)` is then 0. -/
def Loose : RecGroup Decreasing Unit 2 := { TotalRecursion.Walk.Walk with bound := (101, 0, ()) }

abbrev walkArgs : Args Decreasing [] [.val .uint, .val .uint] :=
  (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 1 rfl))).snoc .uint (.fresh "se" 2)
    (.simple (.lit 0 rfl))

abbrev walkAt : TEnv Decreasing (State.init Decreasing).H [.val .uint, .val .uint] :=
  ((⟨0, rfl⟩ : PrimTy.uint.Denote), (⟨1, rfl⟩ : PrimTy.uint.Denote), ())

/-- **`Defined` is needed in `Measured`**: `Loose` has the other two parts, and a call
`walk(1, 0)` whose weight is below its one frame is exhausted. -/
theorem defined_needed :
    ¬ Loose.Defined ∧
    (∀ i d (t : (j : Unit) → Unit → Loose.Body j) (r : LoopLex.UIntTuple 2),
      (∀ j, RecContract .pure (t j ()) (.and (Loose.requires j) (below (Loose.measure j) r))
        (Loose.ensures j) .diamond) →
      RecContract .pure (Loose.body i d t) (.and (Loose.requires i) (equals (Loose.measure i) r))
        (Loose.ensures i) .diamond) ∧
    (∀ i d (s t : (j : Unit) → Unit → Loose.Body j), (∀ j, Unbounded (s j ()) (t j ())) →
      Unbounded (Loose.body i d s) (Loose.body i d t)) ∧
    walkArgs.evalT (State.init Decreasing) = .ok walkAt ∧
    holds ((State.init Decreasing).withEnv walkAt) (Loose.requires ()) ∧
    weight Loose.bound (Loose.rank () ((State.init Decreasing).withEnv walkAt)) < 1 ∧
    ¬ Returning Loose () 1 "walk" walkArgs (.val .uint (.user "z") none)
      (State.init Decreasing) walkAt := by
  refine ⟨fun h => ?_, TotalRecursion.Walk.walk_measured.frame,
    TotalRecursion.Walk.walk_measured.unbounded, rfl, ⟨rfl, rfl⟩,
    show 1 * 0 + (0 * 1 + 0) < 1 by decide, not_returning (by decide +kernel)⟩
  obtain ⟨_, _, _, hb, _⟩ := h () ((State.init Decreasing).withEnv walkAt) ⟨rfl, rfl⟩
  exact absurd hb (Nat.not_lt_zero _)

/-- A function whose frame is `assume(false);`: every run is exhausted. -/
def Halt : RecGroup Ticker Unit 0 where
  ps _ := []
  rs _ := []
  body _ _ _ := Prog.recBase
  requires _ := .tt
  ensures _ := .tt
  measure _ := .nil
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

/-- **`unbounded` is needed in `Measured`**: `Halt` has the other two parts, as a diamond accepts
exhaustion. -/
theorem unbounded_needed :
    Halt.Defined ∧
    (∀ i d (t : (j : Unit) → Unit → Halt.Body j) (r : LoopLex.UIntTuple 0),
      RecContract .pure (Halt.body i d t) (.and (Halt.requires i) (equals (Halt.measure i) r))
        (Halt.ensures i) .diamond) ∧
    ¬ (∀ i d (s t : (j : Unit) → Unit → Halt.Body j), (∀ j, Unbounded (s j ()) (t j ())) →
      Unbounded (Halt.body i d s) (Halt.body i d t)) ∧
    (Args.nil : Args Ticker [] []).evalT start = .ok () ∧
    holds (start.withEnv (Δ := []) ()) (Halt.requires ()) ∧
    weight Halt.bound (Halt.rank () (start.withEnv (Δ := []) ())) < recDepth ∧
    ¬ Returning Halt () recDepth "halt" .nil .none start () := by
  refine ⟨fun _ _ _ => ⟨_, rfl, trivial⟩, fun _ _ _ _ => RecContract.base _ _ _ _, fun h => ?_,
    rfl, trivial, show 0 < 1024 by decide, not_returning (by decide +kernel)⟩
  have hu := h () (fun _ => 0) (fun _ _ => .nil) (fun _ _ => .nil) (fun _ => .nil)
  exact hu.quiet start rfl

/-! ## Axioms -/

/-- info: 'Solidity.Examples.NonVacuity.RecursiveDecreases.tick_returning' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tick_returning
/-- info: 'Solidity.Examples.NonVacuity.RecursiveDecreases.tick_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tick_value
/-- info: 'Solidity.Examples.NonVacuity.RecursiveDecreases.tick_other_value' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tick_other_value
/-- info: 'Solidity.Examples.NonVacuity.RecursiveDecreases.spin_no_measure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spin_no_measure
/-- info: 'Solidity.Examples.NonVacuity.RecursiveDecreases.spin_not_returning' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spin_not_returning
/-- info: 'Solidity.Examples.NonVacuity.RecursiveDecreases.obligation_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms obligation_needed
/-- info: 'Solidity.Examples.NonVacuity.RecursiveDecreases.args_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms args_needed
/-- info: 'Solidity.Examples.NonVacuity.RecursiveDecreases.requires_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms requires_needed
/-- info: 'Solidity.Examples.NonVacuity.RecursiveDecreases.depth_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms depth_needed
/-- info: 'Solidity.Examples.NonVacuity.RecursiveDecreases.refusal_requires_needed' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms refusal_requires_needed
/-- info: 'Solidity.Examples.NonVacuity.RecursiveDecreases.refusal_never_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms refusal_never_needed
/-- info: 'Solidity.Examples.NonVacuity.RecursiveDecreases.defined_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms defined_needed
/-- info: 'Solidity.Examples.NonVacuity.RecursiveDecreases.unbounded_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unbounded_needed

end Solidity.Examples.NonVacuity.RecursiveDecreases
