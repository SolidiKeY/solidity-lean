import Solidity.MachineSpec.Exact
import Solidity.Calculus.Spec
import Solidity.Tools.Counterexample
import Solidity.Examples.Benchmark.Patterns.StateMachine

/-!
# The documentation's five stages as a state machine

`StateMachine` (`Examples/Benchmark/Patterns/StateMachine.lean`) with its stages as
clause data in place of its hand-written clauses about `stage`. `timedTransitions`
may advance the stage once or twice before `atStage` checks it, so `reveal` and `g`
have several source states. A call passes through `AnotherStage` and never ends there, which
the machine says as a state fact. The public getters of `stage` and `creationTime` are no
functions of the contract, and get no clause.
-/

namespace Solidity.Examples.MachineSpec.Stages

open Solidity.MachineSpec Semantics
open Benchmark.Patterns.StateMachine (StateMachine)

/-! ## The contract without its stage clauses -/

def conjuncts : SpecExpr → List SpecExpr
  | .binop .and a b => conjuncts a ++ conjuncts b
  | e => [e]

/-- The conjuncts of `f`'s hand-written `ensures`. -/
def handWritten (f : Name) : List SpecExpr :=
  (((lookupBy f StateMachine.funs).map (·.spec.ensures)).getD []).flatMap conjuncts

/-- The hand-written conjuncts that do not read `stage`. -/
def deadline : Name → List SpecExpr
  | "bid" => [spec!(block.timestamp < creationTime + 864000)]
  | "reveal" => [spec!(block.timestamp < creationTime + 1036800)]
  | _ => []

/-- `StateMachine` with each function's `ensures` cut to its deadline. -/
def Unstaged : Contract := { StateMachine with
  funs := StateMachine.funs.map fun (f, d) =>
    (f, { d with spec := { d.spec with ensures := deadline f } }) }

/-- Every conjunct cut reads `stage`. -/
example : StateMachine.funs.map (fun p => (p.1, handWritten p.1)) =
    [("nextStage", []),
      ("bid", [spec!(stage == 0), spec!(stage >= \old(stage))] ++ deadline "bid"),
      ("reveal", [spec!(stage == 1), spec!(stage >= \old(stage))] ++ deadline "reveal"),
      ("g", [spec!(stage == 3), spec!(stage >= \old(stage)), spec!(\old(stage) <= 2)]),
      ("h", [spec!(stage == 4), spec!(\old(stage) == 3)]),
      ("i", [spec!(stage == 4), spec!(\old(stage) == 4)])] := rfl

/-! ## The machine -/

/-- The front end asks for a line or the constructor to end in every state, and none
ends in `AnotherStage`. So `initial` names it, and its fact `in AnotherStage: false`
takes it out again: the constructor still owes `stage == 0` (`ctor0`). -/
def stages : Machine where
  var := "stage"
  enum := "Stages"
  external := ["bid", "reveal", "g", "h", "i"]
  initial := ["AcceptingBlindedBids", "AnotherStage"]
  facts := [⟨["AnotherStage"], .bool false⟩]
  lines := [
    ("bid", ⟨["AcceptingBlindedBids"], "AcceptingBlindedBids"⟩),
    ("reveal", ⟨["AcceptingBlindedBids", "RevealBids"], "RevealBids"⟩),
    ("g", ⟨["AcceptingBlindedBids", "RevealBids", "AnotherStage"], "AreWeDoneYet"⟩),
    ("h", ⟨["AreWeDoneYet"], "Finished"⟩),
    ("i", ⟨["Finished"], "Finished"⟩)]

/-- The front end accepts it. -/
theorem stages_accepted : stages.Accepted Unstaged :=
  Machine.errors_eq_nil_iff.1 (by decide +kernel)

/-- The one thing wrong without the fact. -/
example : { stages with initial := ["AcceptingBlindedBids"], facts := [] }.errors Unstaged =
    ["state AnotherStage is never reached: no transition or constructor ends in it"] := by
  decide +kernel

/-- The contract with the machine's clauses. -/
def Staged : Contract := stages.annotate Unstaged

example : stages.translate Unstaged = .ok Staged := by
  unfold Machine.translate
  rw [Machine.errors_eq_nil_iff.2 stages_accepted]
  rfl

private abbrev E (S : Name) : SpecExpr := .field (.name "Stages") S
private abbrev was (Ss : List Name) : SpecExpr := .member .uint (.old (.name "stage")) (Ss.map E)

/-- The generated clauses after the deadlines; the internal `nextStage` has none. -/
example : Staged.funs.map (fun p => (p.1, p.2.spec.ensures)) =
    [("nextStage", []),
      ("bid", deadline "bid" ++ [.binop .and (was ["AcceptingBlindedBids"])
        spec!(stage == Stages.AcceptingBlindedBids)]),
      ("reveal", deadline "reveal" ++ [.binop .and (was ["AcceptingBlindedBids", "RevealBids"])
        spec!(stage == Stages.RevealBids)]),
      ("g", [.binop .and (was ["AcceptingBlindedBids", "RevealBids", "AnotherStage"])
        spec!(stage == Stages.AreWeDoneYet)]),
      ("h", [.binop .and (was ["AreWeDoneYet"]) spec!(stage == Stages.Finished)]),
      ("i", [.binop .and (was ["Finished"]) spec!(stage == Stages.Finished)])] := rfl

example : Staged.ctor.map (·.spec.ensures) =
    some [.member .uint (.name "stage") [E "AcceptingBlindedBids", E "AnotherStage"]] := rfl

/-- The invariants, that `stage` is a declared state and the fact: owed by the constructor and
every function, and assumed by the functions. -/
example : Staged.inv = [.member .uint (.name "stage") ((stages.states Unstaged).map E),
    .imp (.member .uint (.name "stage") [E "AnotherStage"]) (.bool false)] := rfl

/-- `Finished` is the only state that no transition leaves for another state. -/
example : (stages.states Unstaged).filter (fun S =>
    stages.lines.all fun (_, l) => !l.sources.contains S || l.target == S) = ["Finished"] := by
  decide

/-- `Machine.final` counts `i`'s line from `Finished` to itself as leaving it. -/
example : (stages.states Unstaged).filter stages.final = [] := by decide

/-- info: Except.error "transition AcceptingBlindedBids -> RevealBids of nextStage: nextStage is not a public or external function" -/
#guard_msgs in
#eval (Machine.translate { stages with
  lines := stages.lines ++ [("nextStage", ⟨["AcceptingBlindedBids"], "RevealBids"⟩)] }
  Unstaged).map fun _ => ()

/-! ## Two steps the closer does not take

It leaves `bid`'s leaves, which stand below the payment `bid` books, and does not
conclude `t < b` from the program's `(t >= b && true) = false`. -/

/-- What holds after `{old := storage}` holds after it with a payment booked, where the
premise reads neither the ledger nor the balance. -/
theorem of_unbooked {pre : Fml Staged []} {φ : Fml Staged [.old]} {x : Var}
    {r a b : Tm Staged [] (.val .uint)} {o o' : IntOp}
    (hpre : ∀ (σ : State Staged []) nt sb, holds σ pre →
      holds { σ with net := nt, selfBalance := sb } pre)
    (hv : ∀ σ, holds σ (.imp pre (.upd .box (.decl .nil x (.store (.app0 .storage))) φ))) :
    ∀ σ, holds σ (.imp pre (.upd .box (((Upd.nil.decl x (.store (.app0 .storage))).snoc
      (.net r o a)).snoc (.selfBalance o' b)) φ)) := by
  intro σ hp
  refine (Upd.afterT_applyV _ _ _ _).2 ?_
  split
  · exact .inl trivial
  · rename_i q hq
    obtain ⟨p, hn, h⟩ := Option.bind_eq_some_iff.1 hq
    obtain ⟨p', hd, h'⟩ := Option.bind_eq_some_iff.1 hn
    obtain rfl := Option.some.inj hd
    obtain ⟨g', hn, h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨to, _, hn⟩ := Option.bind_eq_some_iff.1 hn
    obtain ⟨paid, _, hn⟩ := Option.bind_eq_some_iff.1 hn
    obtain rfl := Option.some.inj hn
    obtain rfl := Option.some.inj h'
    obtain ⟨g, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, hb⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨funds, _, hb⟩ := Option.bind_eq_some_iff.1 hb
    obtain rfl := Option.some.inj hb
    obtain rfl := Option.some.inj h
    exact (Upd.afterT_applyV _ _ _ _).1 (hv { σ with
      net := setBy to (o.apply ((lookupBy to σ.net).getD 0) paid.1) σ.net
      selfBalance := funds } (hpre σ _ _ hp))

/-- `(block.timestamp >= b && true) = false`, and `b` is a word. -/
def early {Γ : Ctx} (b : Tm Staged Γ (.val .uint)) : Fml Staged Γ :=
  .and (.eq (.app2 (.binop .and rfl) (.app2 (.binop .ge rfl) (.app0 (.env .timestamp)) b)
      (.app0 (.lit true))) (.app0 (.lit false)))
    (.eq (.app2 (.binop .le rfl) b (.app0 (.lit (PrimTy.uint.ofLit
      115792089237316195423570985008687907853269984665640564039457584007913129639935
      (by decide))))) (.app0 (.lit true)))

/-- `block.timestamp < b`. -/
abbrev before {Γ : Ctx} (b : Tm Staged Γ (.val .uint)) : Fml Staged Γ :=
  .eq (.app2 (.binop .lt rfl) (.app0 (.env .timestamp)) b) (.app0 (.lit true))

theorem before_of_early {Γ : Ctx} {σ : State Staged Γ} {b : Tm Staged Γ (.val .uint)}
    (h : holds σ (early b)) : holds σ (before b) := by
  obtain ⟨h, h'⟩ := h
  simp only [holds, Tm.denote, Op2.denote, Op0.denote] at *
  cases hb : Tm.denote σ b with
  | none => rw [hb] at h'; cases h'
  | some v =>
    rw [hb] at h
    refine congrArg some (decide_eq_true (Int.not_le.1 fun hv => ?_))
    have e : binopT .ge rfl (σ.glob.envVal .timestamp) (some v) = some true :=
      congrArg some (decide_eq_true hv)
    rw [Option.bind_some, e] at h
    cases h

/-- An obligation that owes `early b`, after the invariants `ι` and `ι'`, gives the one that owes
`before b`. -/
theorem of_early {Γ Δ Γ' Γ₀ : Ctx} {pre : Fml Staged Γ} {U : Upd Staged Γ Δ}
    {P : Prog Staged Δ Γ'} {κ : Frames Staged Γ' Γ₀} {b : Tm Staged Γ₀ (.val .uint)}
    {ι ι' φ : Fml Staged Γ₀}
    (hv : ∀ σ, holds σ (.imp pre (.upd .box U
      (.modal .box P κ (.and ι (.and ι' (.and (early b) φ))))))) :
    ∀ σ, holds σ (.imp pre (.upd .box U (.modal .box P κ (.and ι (.and ι' (.and (before b) φ)))))) :=
  fun σ hp =>
  Upd.afterT_imp (hv σ hp) fun _ h' =>
    Modality.afterRunTR_imp h' fun _ h => ⟨h.1, h.2.1, before_of_early h.2.2.1, h.2.2.2⟩

/-! ## The obligations, the kept deadlines included

Each `steps` is the walk's length as `sol_prove?` reports it, which saves the shorter tries. -/

open scoped Scoped

/-- Deployment sets `creationTime = block.timestamp` and leaves `stage` 0. -/
theorem spec_constructor : ⊨ᶠ spec[Staged]{constructor} := by sol_prove

/-- `bid() payable timedTransitions atStage(AcceptingBlindedBids) {}`: 0 -> 0, before the
first deadline. -/
theorem spec_bid : ⊨ᶠ spec[Staged]{bid} := by
  refine of_early (of_unbooked (fun _ _ _ h => h) ?_)
  show Fml.Valid _
  sol_prove (steps := 256)

/-- `reveal() timedTransitions atStage(RevealBids) {}`: 0, 1 -> 1, before the second deadline. -/
theorem spec_reveal : ⊨ᶠ spec[Staged]{reveal} := by
  refine of_early ?_
  show Fml.Valid _
  sol_prove (steps := 256)

/-- `g() timedTransitions atStage(AnotherStage) transitionNext {}`: 0, 1, 2 -> 3. -/
theorem spec_g : ⊨ᶠ spec[Staged]{g} := by sol_prove (steps := 512)
/-- `h() timedTransitions atStage(AreWeDoneYet) transitionNext {}`: 3 -> 4. -/
theorem spec_h : ⊨ᶠ spec[Staged]{h} := by sol_prove (steps := 512)
/-- `i() timedTransitions atStage(Finished) {}`: 4 -> 4. -/
theorem spec_i : ⊨ᶠ spec[Staged]{i} := by sol_prove (steps := 256)

/-! ## The generated clauses imply the hand-written ones

`fN` is the `N`-th conjunct of `f`'s hand-written clause. Its obligation: from any
stage, after `stage = s` for any `s`, `f`'s generated clause implies that conjunct.
`ctor0`: the constructor's clause and the fact give the stage it sets. -/

def Clauses : Contract := { Unstaged with
  funs := (("ctor0", .imp (.binop .and (stages.factClause ⟨["AnotherStage"], .bool false⟩)
        stages.initialClause) spec!(stage == 0)) ::
      stages.external.flatMap fun f => (handWritten f).zipIdx.map fun (e, n) =>
        (s!"{f}{n}", .imp (stages.callClause f) e)).map fun (f, e) =>
    (f, { params := [("s", .prim .uint)], body := [.assign (.name "stage") (.name "s")],
          spec := { ensures := [e] } }) }

/-- The conjuncts by name. -/
example : Clauses.funs.map (fun p => (p.1, p.2.spec.ensures)) =
    let bid := stages.callClause "bid"; let reveal := stages.callClause "reveal"
    let g := stages.callClause "g"; let h := stages.callClause "h"; let i := stages.callClause "i"
    [("ctor0", [.imp (.binop .and (stages.factClause ⟨["AnotherStage"], .bool false⟩)
        stages.initialClause) spec!(stage == 0)]),
      ("bid0", [.imp bid spec!(stage == 0)]), ("bid1", [.imp bid spec!(stage >= \old(stage))]),
      ("bid2", [.imp bid spec!(block.timestamp < creationTime + 864000)]),
      ("reveal0", [.imp reveal spec!(stage == 1)]),
      ("reveal1", [.imp reveal spec!(stage >= \old(stage))]),
      ("reveal2", [.imp reveal spec!(block.timestamp < creationTime + 1036800)]),
      ("g0", [.imp g spec!(stage == 3)]), ("g1", [.imp g spec!(stage >= \old(stage))]),
      ("g2", [.imp g spec!(\old(stage) <= 2)]),
      ("h0", [.imp h spec!(stage == 4)]), ("h1", [.imp h spec!(\old(stage) == 3)]),
      ("i0", [.imp i spec!(stage == 4)]), ("i1", [.imp i spec!(\old(stage) == 4)])] := rfl

theorem ctor0 : ⊨ᶠ spec[Clauses]{ctor0} := by sol_auto
theorem bid0 : ⊨ᶠ spec[Clauses]{bid0} := by sol_prove
theorem bid1 : ⊨ᶠ spec[Clauses]{bid1} := by sol_prove
theorem reveal0 : ⊨ᶠ spec[Clauses]{reveal0} := by sol_prove
theorem reveal1 : ⊨ᶠ spec[Clauses]{reveal1} := by sol_auto
theorem g0 : ⊨ᶠ spec[Clauses]{g0} := by sol_prove
theorem g1 : ⊨ᶠ spec[Clauses]{g1} := by sol_auto
theorem g2 : ⊨ᶠ spec[Clauses]{g2} := by sol_auto
theorem h0 : ⊨ᶠ spec[Clauses]{h0} := by sol_prove
theorem h1 : ⊨ᶠ spec[Clauses]{h1} := by sol_prove
theorem i0 : ⊨ᶠ spec[Clauses]{i0} := by sol_prove
theorem i1 : ⊨ᶠ spec[Clauses]{i1} := by sol_prove

/-- The deadlines are not implied: they stay ordinary clauses. -/
theorem bid2_refuted : ¬ (⊨ᶠ spec[Clauses]{bid2}) := by sol_refute
theorem reveal2_refuted : ¬ (⊨ᶠ spec[Clauses]{reveal2}) := by sol_refute

/-! ## Negative control -/

/-- `reveal` from `RevealBids` only. -/
def tooFew : Machine := { stages with lines := stages.lines.map fun (f, l) =>
  (f, if f == "reveal" then { l with sources := ["RevealBids"] } else l) }

def Late : Contract := tooFew.annotate Unstaged

/-- The front end does not see the wrong line; the obligation does. -/
example : tooFew.Accepted Unstaged := Machine.errors_eq_nil_iff.1 (by decide +kernel)

/-- `stage` and `creationTime` 0, ten days later: `reveal` itself leaves the first stage. -/
def tenDays : Tools.Cand Late where
  st := .cons (.prim ⟨0, rfl⟩) (.cons (.prim ⟨0, rfl⟩) .nil)
  args := []
  tx := { timestamp := ⟨864000, rfl⟩ }

theorem reveal_tooFew_refuted : ¬ (⊨ᶠ spec[Late]{reveal}) :=
  Fml.not_valid_of_eval3Peel (dom := Tools.poolDom []) [] tenDays.tstate (by decide +kernel)

/-- info: 'Solidity.Examples.MachineSpec.Stages.stages_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stages_accepted
/-- info: 'Solidity.Examples.MachineSpec.Stages.spec_constructor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_constructor
/-- info: 'Solidity.Examples.MachineSpec.Stages.spec_bid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_bid
/-- info: 'Solidity.Examples.MachineSpec.Stages.spec_reveal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_reveal
/-- info: 'Solidity.Examples.MachineSpec.Stages.spec_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_g
/-- info: 'Solidity.Examples.MachineSpec.Stages.spec_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_h
/-- info: 'Solidity.Examples.MachineSpec.Stages.spec_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_i
/-- info: 'Solidity.Examples.MachineSpec.Stages.ctor0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ctor0
/-- info: 'Solidity.Examples.MachineSpec.Stages.bid0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bid0
/-- info: 'Solidity.Examples.MachineSpec.Stages.bid1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bid1
/-- info: 'Solidity.Examples.MachineSpec.Stages.reveal0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reveal0
/-- info: 'Solidity.Examples.MachineSpec.Stages.reveal1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reveal1
/-- info: 'Solidity.Examples.MachineSpec.Stages.g0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms g0
/-- info: 'Solidity.Examples.MachineSpec.Stages.g1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms g1
/-- info: 'Solidity.Examples.MachineSpec.Stages.g2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms g2
/-- info: 'Solidity.Examples.MachineSpec.Stages.h0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms h0
/-- info: 'Solidity.Examples.MachineSpec.Stages.h1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms h1
/-- info: 'Solidity.Examples.MachineSpec.Stages.i0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms i0
/-- info: 'Solidity.Examples.MachineSpec.Stages.i1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms i1
/-- info: 'Solidity.Examples.MachineSpec.Stages.bid2_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bid2_refuted
/-- info: 'Solidity.Examples.MachineSpec.Stages.reveal2_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reveal2_refuted
/-- info: 'Solidity.Examples.MachineSpec.Stages.reveal_tooFew_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reveal_tooFew_refuted

end Solidity.Examples.MachineSpec.Stages
