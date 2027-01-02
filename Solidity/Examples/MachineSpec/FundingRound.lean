import Solidity.MachineSpec.Exact
import Solidity.MachineSpec.Lifetime
import Solidity.Calculus.LifetimeMachine
import Solidity.Calculus.Deploy
import Solidity.Tools.Counterexample
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.Closers
import Solidity.Calculus.SolSpec

/-!
# A funding round that succeeds or fails by the amount raised

`close()` has two target states, and the data chooses between them: `Succeeded` when
`raised` is at least `target`, `Failed` otherwise. `give` and `claim` stay in the phase they
start from. The machine is accepted (`round_accepted`), each generated obligation is proved
(`constructor_spec`, `give_spec`, `close_spec`, `claim_spec`), and no run reaches both
closed phases (`never_both`), although each is reached by some run (`each_reached`).

`never_both` is about `model`, whose calls are the contract's three external functions with
every argument, in the deterministic run without callbacks. Its steps are read off the
proved obligations (`relates`). It does not use the open goal
`Solidity.Goals.machineLifetime`: the premises of that goal ask for equations about the
specification compiler that the kernel cannot evaluate
(`Examples/MachineSpec/PiggyBankProofs.lean`).

Controls: with `raised > target` in `close`, and with `give` allowed in `Failed` too, the
machine is still accepted (`strict_accepted`, `late_accepted`), but the obligation of `close`
(`strict_close_refuted`), respectively of `give` (`late_give_refuted`), is false.
-/

namespace Solidity.Examples.MachineSpec.FundingRound

open Semantics Solidity.MachineSpec
open Solidity.Lifetime (World System Trace Step AG)
open scoped Scoped

/-- The round; `claim` keeps the new total in a local, so that it adds once. -/
def Round : Contract := contract!{
  enum Phase { Funding, Succeeded, Failed }
  Phase phase;
  uint raised;
  uint target;
  uint claimed;
  constructor(uint _target) { phase = Phase.Funding; target = _target; raised = 0; claimed = 0; }
  function give(uint v) public {
    require(phase == Phase.Funding);
    raised = raised + v;
  }
  function close() public {
    require(phase == Phase.Funding);
    if (raised >= target) { phase = Phase.Succeeded; } else { phase = Phase.Failed; }
  }
  function claim(uint v) public {
    require(phase == Phase.Succeeded);
    uint next = claimed + v;
    require(next <= raised);
    claimed = next;
  }
}

/-- Its machine: `close` has a line to each of its targets. -/
def round : Machine where
  var := "phase"
  enum := "Phase"
  external := ["give", "close", "claim"]
  initial := ["Funding"]
  facts := [⟨["Succeeded"], spec!(raised >= target)⟩, ⟨["Failed"], spec!(raised < target)⟩,
    ⟨["Funding", "Succeeded", "Failed"], spec!(claimed <= raised)⟩,
    ⟨["Funding", "Failed"], spec!(claimed == 0)⟩]
  lines := [("give", ⟨["Funding"], "Funding"⟩), ("close", ⟨["Funding"], "Succeeded"⟩),
    ("close", ⟨["Funding"], "Failed"⟩), ("claim", ⟨["Succeeded"], "Succeeded"⟩)]

/-! ## Accepted -/

theorem round_accepted : round.Accepted Round := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- The translated contract. -/
def Specified : Contract := round.annotate Round

/-- `Failed` is the only state without a transition: `claim` stays in `Succeeded`. -/
example : (round.states Round).filter round.final = ["Failed"] := by decide

/-! ## The clauses -/

private abbrev E (S : Name) : SpecExpr := .field (.name "Phase") S

/-- `\old(phase) \in(S) && phase == T`. -/
private abbrev step (S T : Name) : SpecExpr :=
  .binop .and (.member .uint (.old (.name "phase")) [E S]) (.binop .eqB (.name "phase") (E T))

/-- The range of `phase` and the four facts, as invariants. -/
example : Specified.inv =
    [.member .uint (.name "phase") [E "Funding", E "Succeeded", E "Failed"],
      .imp (.member .uint (.name "phase") [E "Succeeded"]) spec!(raised >= target),
      .imp (.member .uint (.name "phase") [E "Failed"]) spec!(raised < target),
      .imp (.member .uint (.name "phase") [E "Funding", E "Succeeded", E "Failed"])
        spec!(claimed <= raised),
      .imp (.member .uint (.name "phase") [E "Funding", E "Failed"]) spec!(claimed == 0)] := rfl

/-- The two targets of `close` are one clause, a disjunction. It does not say which data leads
where: the facts of `Succeeded` and `Failed` do. -/
example : round.callClause "close" =
    .binop .or (step "Funding" "Succeeded") (step "Funding" "Failed") := rfl

/-- `give` and `claim` stay in their phase: source and target are the same state. -/
example : round.callClause "give" = step "Funding" "Funding" ∧
    round.callClause "claim" = step "Succeeded" "Succeeded" := ⟨rfl, rfl⟩

/-- These clauses are all that the functions and the constructor ensure. -/
example : Specified.funs.map (fun p => (p.1, p.2.spec.ensures)) =
      ["give", "close", "claim"].map (fun f => (f, [round.callClause f])) ∧
    Specified.ctor.map (·.spec.ensures) =
      some [.member .uint (.name "phase") [E "Funding"]] := ⟨rfl, rfl⟩

/-! ## The obligations -/

/-- Deployment ends in `Funding`, with nothing claimed. -/
theorem constructor_spec : ⊢ spec[Specified]{constructor} := by sol_prove

/-- `give(v)`: `Funding -> Funding`. -/
theorem give_spec : ⊢ spec[Specified]{give} := by sol_auto

/-- `close()`: `Funding -> Succeeded` or `Funding -> Failed`, with the fact of the state reached. -/
theorem close_spec : ⊢ spec[Specified]{close} := by sol_auto

/-- `claim(v)`: `Succeeded -> Succeeded`, at most `raised` claimed. -/
theorem claim_spec : ⊢ spec[Specified]{claim} := by
  sol_prove
  sol_leaf
  sol_close

/-! ## The lifetime -/

/-- `f(0);` with the word `v` as its argument. -/
def withArg (v : PrimTy.uint.Denote) : Prog Specified [] [] → Prog Specified [] []
  | .cons (.call f (.snoc .nil .uint x (.simple (.lit _ _))) r b) P =>
    .cons (.call f (.snoc .nil .uint x (.simple (.lit v.1 v.2))) r b) P
  | P => P

/-- The external functions with their arguments. -/
inductive Action where
  | give (v : PrimTy.uint.Denote) | close | claim (v : PrimTy.uint.Denote)

/-- The contract deployed with any target, and its external functions called with any argument. -/
def model : System Specified PrimTy.uint.Denote Action where
  deploy t := withArg t sol[Specified]{ constructor(0); }
  call
    | .give v => withArg v sol[Specified]{ give(0); }
    | .close => sol[Specified]{ close(); }
    | .claim v => withArg v sol[Specified]{ claim(0); }

/-- The range of `phase` and the four facts, as one formula. -/
abbrev inv : Fml Specified [] := cinv[Specified]

/-- The word at `phase`, as a clause reads it. -/
def phase (st : Storage Specified) : Int :=
  (st.obs.word (.ref (.ofRoot "phase" rfl)) : PrimTy.uint.Denote).1

/-- A call that returns nothing, once its arguments are `a`. -/
private theorem call_run {Γ Δ ps Γf : Ctx} {args : Args Specified Γ ps} {ret : CallRet Γ [] Δ}
    {body : Prog Specified ps Γf} {f : Name} {σ : State Specified Γ}
    {a : TEnv Specified σ.H ps} (arg : args.evalT σ = .ok a) :
    (Prog.cons (.call f args ret body) .nil).run σ =
      TRun.callFrom ret body.ext body.runC σ (ret.enterT (σ.withEnv a)) := by
  show Prog.runR _ σ = _
  rw [Prog.runR_eq]
  show TRun.seq (TRun.call args ret body.ext body.runC) TRun.nil σ = _
  unfold TRun.seq
  rw [TRun.call_eq, arg, ok_bind]
  cases TRun.callFrom ret body.ext body.runC σ (ret.enterT (σ.withEnv a)) <;> rfl

/-- **What an obligation says of a call**: `pre → {old := storage} [ () = f(x̄); ] post`, closed
over the parameters, of a successful run of `f(ā);` whose arguments meet `pre`. -/
private theorem post_of_spec {Γ : NCtx} {ps Γf : Ctx} {args : Args Specified [] ps}
    {params : Args Specified (.old :: Γ.ctx) ps} {body : Prog Specified ps Γf} {f f' : Name}
    {pre : Fml Specified Γ.ctx} {post : Fml Specified (.old :: Γ.ctx)} {x : Var}
    {σ : State Specified []} {o : Out Specified σ.H []}
    (valid : holds σ (Fml.closeN false Γ (.imp pre
      (.upd .box (.decl .nil x (.store (.app0 .storage)))
        (.modal .box (.cons (.call f' params (.rets .nil) body) .nil) .nil post)))))
    (ran : (Prog.cons (.call f args .none body) .nil).run σ = .ok o)
    (e : TEnv Specified σ.H Γ.ctx) (a : TEnv Specified σ.H ps) (ha : args.evalT σ = .ok a)
    (hp : params.evalT (σ.withEnv (Δ := .old :: Γ.ctx) (σ.storage, e)) = .ok a)
    (entry : holds (σ.withEnv e) pre) :
    holds (o.st.withEnv (Δ := .old :: Γ.ctx) (σ.storage, TEnv.wk o.ext Γ.ctx e)) post := by
  have h := Upd.afterT.of_lands (holds_closeN Γ valid e entry)
    (Upd.lands_decl (Upd.lands_nil _) x (t := .old) (v := σ.storage) rfl)
  change Modality.afterRunTR .box (holds · post) (Prog.runFrames
    (σ.withEnv (Δ := .old :: Γ.ctx) (σ.storage, e)) _ .nil) at h
  unfold Prog.runFrames at h
  rw [call_run hp] at h
  rw [call_run ha] at ran
  unfold TRun.callFrom at ran h
  change (body.runC (σ.withEnv a) >>= _) = _ at ran
  change Modality.afterRunTR .box _ ((body.runC (σ.withEnv a) >>= _) >>= _) at h
  cases hb : body.runC (σ.withEnv a) with
  | error => rw [hb] at ran; cases ran
  | ok b => rw [hb] at ran h; cases ran; exact h.1

/-- The same for a deployment; `e'` are the parameters again. -/
private theorem post_of_deploy {Γ : NCtx} {ps Γf : Ctx} {args : Args Specified [] ps}
    {params : Args Specified Γ.ctx ps} {body : Prog Specified ps Γf} {f f' : Name}
    {pre post : Fml Specified Γ.ctx} {tx : TTx} {σ : State Specified []}
    (valid : holds (State.deploy Specified tx) (Fml.closeN false Γ (.imp pre
      (.upd .box (Problem.deployUpd Specified)
        (.modal .box (.cons (.call f' params (.rets .nil) body) .nil) .nil post)))))
    (run : Specified.deployT (.cons (.call f args (.rets .nil) body) .nil) tx = .ok σ)
    (e : TEnv Specified [] Γ.ctx) (a : TEnv Specified [] ps)
    (ha : args.evalT (State.deploy Specified tx) = .ok a)
    (hp : params.evalT ((State.deploy Specified tx).withEnv e) = .ok a)
    (entry : holds ((State.deploy Specified tx).withEnv e) pre) :
    ∃ e', holds (σ.withEnv (Δ := Γ.ctx) e') post := by
  have h := Upd.afterT.of_lands (holds_closeN Γ valid e entry)
    (Problem.deployUpd_lands Specified tx e)
  change Modality.afterRunTR .box (holds · post) (Prog.runFrames _ _ .nil) at h
  unfold Prog.runFrames at h
  unfold Contract.deployT at run
  split at run
  · cases run
  rw [call_run hp] at h
  rw [call_run ha] at run
  unfold TRun.callFrom at run h
  change (body.runC ((State.deploy Specified tx).withEnv a) >>= _) >>= _ = _ at run
  change Modality.afterRunTR .box _
    ((body.runC ((State.deploy Specified tx).withEnv a) >>= _) >>= _) at h
  cases hb : body.runC ((State.deploy Specified tx).withEnv a) with
  | error => rw [hb] at run; cases run
  | ok b => rw [hb] at run h; cases run; exact ⟨_, h.1⟩

/-- The moves of the machine, by the numbers of the states. -/
def Allowed : Action → Int → Int → Prop
  | .give _, x, y => x = 0 ∧ y = 0
  | .close, x, y => x = 0 ∧ (y = 1 ∨ y = 2)
  | .claim _, x, y => x = 1 ∧ y = 1

/-- The stored words are in range. -/
private theorem ranges : ⊨ᶠ dl[Specified]{
    (0 <= phase ∧ phase <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧
    (0 <= raised ∧ raised <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧
    (0 <= target ∧ target <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧
    (0 <= claimed ∧ claimed <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) } := by
  sol_prove

/-- A word is in range. -/
private theorem word (v : PrimTy.uint.Denote) : 0 ≤ v.1 ∧
    v.1 ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935 := by
  have h := uint_bounds v
  omega

/-- What an equation of two evaluated words says of them. -/
private theorem num {n m : PrimTy.uint.Denote} (h : some n = some m) : n.1 = m.1 :=
  congrArg Subtype.val (Option.some.inj h)

/-- `x ∨ false`, as a membership in one state compiles. -/
private theorem one {p : Prop} (h : ¬ (¬ p ∧ ¬ ¬ True)) : p :=
  Classical.byContradiction fun n => h ⟨n, fun k => k trivial⟩

/-- Entering a call keeps the facts. -/
private theorem inv_enter {s : World Specified} {tx : TTx} {σ : State Specified []}
    (enter : s.enter tx = .ok σ) (h : holds s.observe inv) : holds σ inv := by
  obtain ⟨b, -, rfl⟩ := World.enter_ok enter
  exact h

/-- **Each function moves as its lines say and keeps the facts**, by its obligation. -/
theorem relates (a : Action) : model.Relates a (fun w => holds w.observe inv) fun s t =>
    Allowed a (phase s.storage) (phase t.storage) ∧ holds t.observe inv := by
  intro s tx t accepted allowed here run
  obtain ⟨σ, o, en, ran, rfl⟩ := System.run_enters accepted allowed run
  have hi := inv_enter en.entered here
  obtain ⟨r1, r2, r3, r4⟩ := ranges σ
  have paid : some σ.tx.msgValue = some (⟨0, rfl⟩ : PrimTy.uint.Denote) := by
    obtain ⟨b, -, rfl⟩ := World.enter_ok en.entered
    exact congrArg some (Subtype.ext (en.unpaid rfl))
  have hs : phase σ.storage = phase s.storage := by
    rw [World.enter_storage en.entered, Storage.resetTransient_none _ rfl]
  rw [← hs]
  cases a with
  | give v =>
    obtain ⟨i0, i1, i2, i3, i4, was, is⟩ := post_of_spec (Γ := [(.user "v", .val .uint)])
      (give_spec.fmlValid σ) ran (v, ()) (v, ()) rfl rfl
      ⟨⟨congrArg some (decide_eq_true (word v).1), congrArg some (decide_eq_true (word v).2)⟩,
        r1, r2, r3, r4, paid, hi⟩
    exact ⟨⟨num (one was), num is⟩, i0, i1, i2, i3, i4⟩
  | close =>
    obtain ⟨i0, i1, i2, i3, i4, line⟩ := post_of_spec (Γ := []) (close_spec.fmlValid σ) ran
      () () rfl rfl ⟨r1, r2, r3, r4, paid, hi⟩
    refine ⟨?_, i0, i1, i2, i3, i4⟩
    rcases Classical.not_and_iff_not_or_not.1 line with h | h <;>
      obtain ⟨was, is⟩ := Classical.not_not.1 h
    · exact ⟨num (one was), .inl (num is)⟩
    · exact ⟨num (one was), .inr (num is)⟩
  | claim v =>
    obtain ⟨i0, i1, i2, i3, i4, was, is⟩ := post_of_spec (Γ := [(.user "v", .val .uint)])
      (claim_spec.fmlValid σ) ran (v, ()) (v, ()) rfl rfl
      ⟨⟨congrArg some (decide_eq_true (word v).1), congrArg some (decide_eq_true (word v).2)⟩,
        r1, r2, r3, r4, paid, hi⟩
    exact ⟨⟨num (one was), num is⟩, i0, i1, i2, i3, i4⟩

/-- Every deployment, whatever its target, establishes the invariant. -/
theorem deployed (d : PrimTy.uint.Denote) (tx : TTx) (σ : State Specified [])
    (_ : model.allowDeploy d tx) (run : Specified.deployT (model.deploy d) tx = .ok σ) :
    holds (World.ofState σ).observe inv := by
  have paid : some tx.msgValue = some (⟨0, rfl⟩ : PrimTy.uint.Denote) := by
    refine congrArg some (Subtype.ext (Classical.byContradiction fun h => ?_))
    unfold Contract.deployT at run
    rw [if_pos (show (!(Specified.ctor.map (·.payable)).getD false && tx.msgValue.1 != 0) = true
      from Bool.and_eq_true_iff.2 ⟨rfl, bne_iff_ne.2 h⟩)] at run
    cases run
  obtain ⟨_, i0, i1, i2, i3, i4, _⟩ := post_of_deploy (Γ := [(.user "_target", .val .uint)])
    (constructor_spec.fmlValid _) run (d, ()) (d, ()) rfl rfl
    ⟨⟨congrArg some (decide_eq_true (word d).1), congrArg some (decide_eq_true (word d).2)⟩,
      paid⟩
  exact ⟨i0, i1, i2, i3, i4⟩

/-- Deployment establishes the facts and every step keeps them. -/
theorem invariant : Lifetime.Invariant model fun w => holds w.observe inv :=
  .ofFacts (abs := fun w => phase w.storage) (fact := fun _ w => holds w.observe inv) deployed
    (fun a s tx t ok ad here run => (relates a s tx t ok ad here run).2) (fun _ _ => rfl)
    fun _ _ _ _ h => h

/-- A closed phase stays: no call leads from `Succeeded` or from `Failed` to another. -/
theorem closed_final {k : Int} (hk : k = 1 ∨ k = 2) {s t : World Specified}
    {as : List (Lifetime.Event Action)} (reached : Lifetime.Reachable model s)
    (path : Trace model s as t) (h : phase s.storage = k) : phase t.storage = k :=
  path.absorbing (abs := fun w => phase w.storage) (fact := fun _ w => holds w.observe inv)
    (allowed := Allowed) invariant
    (fun a s tx t ok ad here run => (relates a s tx t ok ad here run).1) (fun _ _ => rfl)
    (fun a y m => by cases a <;> simp only [Allowed] at m <;> omega) (invariant.always s reached) h

/-- What `VAR == E.S` compiles to. -/
local macro "compile_state" : tactic => `(tactic|
  (simp only [stateFml, Machine.here, Machine.state, SpecExpr.fml, SpecExpr.termPair,
    SpecExpr.term, SpecExpr.read, SpecExpr.path, SpecExpr.memPath]; rfl))

theorem at_succeeded {s : World Specified} : round.At s "Succeeded" ↔ phase s.storage = 1 := by
  have e : stateFml Specified (.binop .eqB round.here (round.state "Succeeded")) =
      .ok dl[Specified]{ phase = 1 } := by compile_state
  exact ⟨fun ⟨_, h, hs⟩ => by cases e.symm.trans h; exact num hs,
    fun h => ⟨_, e, congrArg some (Subtype.ext h)⟩⟩

theorem at_failed {s : World Specified} : round.At s "Failed" ↔ phase s.storage = 2 := by
  have e : stateFml Specified (.binop .eqB round.here (round.state "Failed")) =
      .ok dl[Specified]{ phase = 2 } := by compile_state
  exact ⟨fun ⟨_, h, hs⟩ => by cases e.symm.trans h; exact num hs,
    fun h => ⟨_, e, congrArg some (Subtype.ext h)⟩⟩

/-- **No run reaches both `Succeeded` and `Failed`**, in either order. -/
theorem never_both {s t : World Specified} {as : List (Lifetime.Event Action)}
    (reached : Lifetime.Reachable model s) (path : Trace model s as t) :
    ¬ (round.At s "Succeeded" ∧ round.At t "Failed") ∧
      ¬ (round.At s "Failed" ∧ round.At t "Succeeded") := by
  simp only [at_succeeded, at_failed]
  constructor <;> rintro ⟨h, h'⟩
  · have := closed_final (.inl rfl) reached path h; omega
  · have := closed_final (.inr rfl) reached path h; omega

/-! ### Both closed phases are reached -/

private def tx : TTx := { selfAddress := ⟨9, rfl⟩, msgSender := ⟨1, rfl⟩ }

/-- `phase`, `raised`, `target` and `claimed`, with nothing paid. -/
private def world (p r t c : PrimTy.uint.Denote) : World Specified :=
  ⟨.cons (.prim p) (.cons (.prim r) (.cons (.prim t) (.cons (.prim c) .nil))),
    [(⟨1, rfl⟩, 0)], ⟨0, rfl⟩, ⟨9, rfl⟩, ⟨0, rfl⟩⟩

private theorem opened (t : PrimTy.uint.Denote) :
    model.Init (world ⟨0, rfl⟩ ⟨0, rfl⟩ t ⟨0, rfl⟩) :=
  ⟨t, tx, { (world ⟨0, rfl⟩ ⟨0, rfl⟩ t ⟨0, rfl⟩).observe with tx := tx },
    trivial, rfl, rfl⟩

private theorem commit {s t : World Specified} (a : Action) (accepted : s.accepts tx)
    (run : model.run s a tx = .ok t) : Step model s (.call a tx) t := .commit accepted trivial run

/-- Target 5: `give(7); close(); claim(3);` ends in `Succeeded` with 3 claimed. -/
theorem succeeds : Trace model (world ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨5, rfl⟩ ⟨0, rfl⟩)
    [.call (.give ⟨7, rfl⟩) tx, .call .close tx, .call (.claim ⟨3, rfl⟩) tx]
    (world ⟨1, rfl⟩ ⟨7, rfl⟩ ⟨5, rfl⟩ ⟨3, rfl⟩) :=
  .cons (t := world ⟨0, rfl⟩ ⟨7, rfl⟩ ⟨5, rfl⟩ ⟨0, rfl⟩)
    (commit _ ⟨rfl, Int.le_refl _, by decide⟩ rfl) <|
  .cons (t := world ⟨1, rfl⟩ ⟨7, rfl⟩ ⟨5, rfl⟩ ⟨0, rfl⟩)
    (commit _ ⟨rfl, Int.le_refl _, by decide⟩ rfl) <|
  .cons (commit _ ⟨rfl, Int.le_refl _, by decide⟩ rfl) (.nil _)

/-- Target 5: `give(2); close();` ends in `Failed`. -/
theorem fails : Trace model (world ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨5, rfl⟩ ⟨0, rfl⟩)
    [.call (.give ⟨2, rfl⟩) tx, .call .close tx]
    (world ⟨2, rfl⟩ ⟨2, rfl⟩ ⟨5, rfl⟩ ⟨0, rfl⟩) :=
  .cons (t := world ⟨0, rfl⟩ ⟨2, rfl⟩ ⟨5, rfl⟩ ⟨0, rfl⟩)
    (commit _ ⟨rfl, Int.le_refl _, by decide⟩ rfl) <|
  .cons (commit _ ⟨rfl, Int.le_refl _, by decide⟩ rfl) (.nil _)

/-- So `never_both` is about something: each phase is reached by some run. -/
theorem each_reached : Lifetime.EF model (round.At · "Succeeded") ∧
    Lifetime.EF model (round.At · "Failed") :=
  ⟨⟨_, opened _, _, _, succeeds, at_succeeded.2 rfl⟩,
    ⟨_, opened _, _, _, fails, at_failed.2 rfl⟩⟩

/-! ## Control: `close` compares strictly -/

/-- `Round` with `raised > target` in `close`. -/
def Strict : Contract := { Round with
  funs := Round.funs.map fun (f, d) => (f, if f != "close" then d else { d with body := sol_raw!{
    require(phase == Phase.Funding);
    if (raised > target) { phase = Phase.Succeeded; } else { phase = Phase.Failed; } } }) }

theorem strict_accepted : round.Accepted Strict := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

def StrictSpecified : Contract := round.annotate Strict

/-- With `raised` and `target` both `5`, `close` goes to `Failed`, whose fact is
`raised < target`. -/
theorem strict_close_refuted : ¬ (⊢ spec[StrictSpecified]{close}) :=
  Proves.not_of_not_valid (Fml.not_valid_of_eval3Peel (dom := Tools.poolDom []) []
    (.ofStorage (.cons (.prim (uintOfNat 0)) (.cons (.prim (uintOfNat 5))
      (.cons (.prim (uintOfNat 5))
      (.cons (.prim (uintOfNat 0)) .nil))))) (by decide +kernel))

/-! ## Control: `give` is also allowed in `Failed` -/

/-- `Round` with `give` open in `Failed` too. -/
def Late : Contract := { Round with
  funs := Round.funs.map fun (f, d) => (f, if f != "give" then d else { d with body := sol_raw!{
    require(phase == Phase.Funding || phase == Phase.Failed);
    raised = raised + v; } }) }

/-- `round` with the line `Failed -> Failed` of `give`. -/
def lateRound : Machine := { round with
  lines := ("give", ⟨["Failed"], "Failed"⟩) :: round.lines }

theorem late_accepted : lateRound.Accepted Late := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

def LateSpecified : Contract := lateRound.annotate Late

/-- From `Failed` with `raised = 4` and `target = 5`, `give(1)` stays in `Failed` and makes
`raised < target` false. -/
theorem late_give_refuted : ¬ (⊢ spec[LateSpecified]{give}) :=
  Proves.not_of_not_valid (Fml.not_valid_of_eval3Peel (dom := Tools.poolDom [])
    [(.user "v", .uint (uintOfNat 1))]
    (.ofStorage (.cons (.prim (uintOfNat 2)) (.cons (.prim (uintOfNat 4))
      (.cons (.prim (uintOfNat 5))
      (.cons (.prim (uintOfNat 0)) .nil))))) (by decide +kernel))

/-! ## Axioms -/

/-- info: 'Solidity.Examples.MachineSpec.FundingRound.round_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms round_accepted
/-- info: 'Solidity.Examples.MachineSpec.FundingRound.constructor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms constructor_spec
/-- info: 'Solidity.Examples.MachineSpec.FundingRound.give_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms give_spec
/-- info: 'Solidity.Examples.MachineSpec.FundingRound.close_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms close_spec
/-- info: 'Solidity.Examples.MachineSpec.FundingRound.claim_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms claim_spec
/-- info: 'Solidity.Examples.MachineSpec.FundingRound.relates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms relates
/-- info: 'Solidity.Examples.MachineSpec.FundingRound.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms invariant
/-- info: 'Solidity.Examples.MachineSpec.FundingRound.closed_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms closed_final
/-- info: 'Solidity.Examples.MachineSpec.FundingRound.never_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms never_both
/-- info: 'Solidity.Examples.MachineSpec.FundingRound.each_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms each_reached
/-- info: 'Solidity.Examples.MachineSpec.FundingRound.strict_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms strict_accepted
/-- info: 'Solidity.Examples.MachineSpec.FundingRound.strict_close_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms strict_close_refuted
/-- info: 'Solidity.Examples.MachineSpec.FundingRound.late_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms late_accepted
/-- info: 'Solidity.Examples.MachineSpec.FundingRound.late_give_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms late_give_refuted

end Solidity.Examples.MachineSpec.FundingRound
