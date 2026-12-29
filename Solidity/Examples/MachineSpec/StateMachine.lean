import Solidity.Goals.MachineSpecs
import Solidity.MachineSpec.Exact
import Solidity.Tools.Counterexample
import Solidity.Examples.Benchmark.Patterns.StateMachine

/-!
# The timed state-machine port, its hand-written clauses kept

`Stages.lean` replaces the stage clauses of `Examples/Benchmark/Patterns/StateMachine.lean`
by machine data. Here the machine is added to the port as it is, so the obligation of each
external function owes the port's own `ensures` and the generated clause together (`spec_bid`
to `spec_i`).

The lines are computed from two tables: `own`, the stage each body tests for and the one it
leaves, and `clock`, the two steps `timedTransitions` makes before that test. So a step of the
clock can be left out by itself: the front end accepts that machine (`untimed_accepted`), and
the obligation of `g` fails (`g_untimed_refuted`).

No external function lowers `stage`: `bid_forward` to `i_forward` for the bodies, and
`moves_forward` for the machine's transitions. `calls_forward` says it of the calls in a system
that is the contract's interface (`Interface`), on two more hypotheses, neither proved here: the
goal's open half `machineLifetime`, and that the compiler gives the formulas proved here
(`Compiled`).

The machine gives the internal `nextStage` no clause. With `stage >= \old(stage)` as its clause,
its obligation holds from a stage below 4 (`nextStage_forward`), and fails without that bound
(`nextStage_refuted`): from stage 4 the conversion to `Stages` fails.
-/

namespace Solidity.Examples.MachineSpec.StateMachine

open Solidity.MachineSpec Semantics
open Benchmark.Patterns.StateMachine renaming StateMachine → Port
open scoped Scoped

/-! ## The machine -/

/-- The steps of `timedTransitions`, in the order it tests them: after 10 and after 12 days. -/
def clock : List (Name × Name) :=
  [("AcceptingBlindedBids", "RevealBids"), ("RevealBids", "AnotherStage")]

/-- Each external function with the stage its body runs in and the one it ends in. -/
def own : List (Name × Name × Name) :=
  [("bid", "AcceptingBlindedBids", "AcceptingBlindedBids"), ("reveal", "RevealBids", "RevealBids"),
    ("g", "AnotherStage", "AreWeDoneYet"), ("h", "AreWeDoneYet", "Finished"),
    ("i", "Finished", "Finished")]

/-- The stages that `steps`, each taken or not, in order, can lead to `S`. -/
def sources (steps : List (Name × Name)) (S : Name) : List Name :=
  steps.foldr (fun (A, B) Ss => if Ss.contains B then A :: Ss else Ss) [S]

/-- The port's machine, for a given clock. No call ends in `AnotherStage`, but the front end
asks that something does, so `initial` names it too, and the constructor's clause allows it.
`Stages.lean` excludes it again by a state fact. -/
def machine (steps : List (Name × Name) := clock) : Machine where
  var := "stage"
  enum := "Stages"
  external := own.map (·.1)
  initial := ["AcceptingBlindedBids", "AnotherStage"]
  lines := own.map fun (f, S, T) => (f, ⟨sources steps S, T⟩)

/-- With the clock, `reveal` has two sources and `g` three. -/
example : machine.lines = [
    ("bid", ⟨["AcceptingBlindedBids"], "AcceptingBlindedBids"⟩),
    ("reveal", ⟨["AcceptingBlindedBids", "RevealBids"], "RevealBids"⟩),
    ("g", ⟨["AcceptingBlindedBids", "RevealBids", "AnotherStage"], "AreWeDoneYet"⟩),
    ("h", ⟨["AreWeDoneYet"], "Finished"⟩),
    ("i", ⟨["Finished"], "Finished"⟩)] := by decide

/-! ## Accepted -/

/-- The front end accepts the machine; in particular the port marks `stage` as an enum. -/
theorem accepted : machine.Accepted Port := Machine.errors_eq_nil_iff.1 (by decide +kernel)

/-- With `AcceptingBlindedBids` as the only initial state it does not. -/
theorem initial_refused : ¬ { machine with initial := ["AcceptingBlindedBids"] }.Accepted Port :=
  fun h => absurd (h.reached "AnotherStage" (by decide)) (by decide)

/-- The port with the machine's clauses. -/
def Specified : Contract := machine.annotate Port

theorem translated : machine.translate Port = .ok Specified := by
  unfold Machine.translate
  rw [Machine.errors_eq_nil_iff.2 accepted]
  rfl

/-! ## The clauses -/

private abbrev E (S : Name) : SpecExpr := .field (.name "Stages") S

/-- `\old(stage) \in(Ss) && stage == T`. -/
private abbrev step (Ss : List Name) (T : Name) : SpecExpr :=
  .binop .and (.member .uint (.old (.name "stage")) (Ss.map E)) (.binop .eqB (.name "stage") (E T))

/-- Each external function keeps its clause and gets one; `nextStage` is internal, and gets none. -/
example : Specified.funs.map (fun p => (p.1, p.2.spec.ensures)) =
    [("nextStage", []),
      ("bid", [spec!(stage == 0 && stage >= \old(stage) && block.timestamp < creationTime + 864000),
        step ["AcceptingBlindedBids"] "AcceptingBlindedBids"]),
      ("reveal", [spec!(stage == 1 && stage >= \old(stage) &&
          block.timestamp < creationTime + 1036800),
        step ["AcceptingBlindedBids", "RevealBids"] "RevealBids"]),
      ("g", [spec!(stage == 3 && stage >= \old(stage) && \old(stage) <= 2),
        step ["AcceptingBlindedBids", "RevealBids", "AnotherStage"] "AreWeDoneYet"]),
      ("h", [spec!(stage == 4 && \old(stage) == 3), step ["AreWeDoneYet"] "Finished"]),
      ("i", [spec!(stage == 4 && \old(stage) == 4), step ["Finished"] "Finished"])] := rfl

/-- The constructor's clause; there is no invariant. -/
example : Specified.inv = [] ∧ Specified.ctor.map (·.spec.ensures) =
    some [.member .uint (.name "stage") [E "AcceptingBlindedBids", E "AnotherStage"]] := ⟨rfl, rfl⟩

/-! ## Two steps the closer does not take

`Stages.lean` states these two for its own contract `Staged` only, so they are restated here for
any contract: the payment `bid` books (`of_saved`), and the deadline (`lt_of_untilTest`). -/

/-- What an obligation starts with: `old := storage`. -/
abbrev saved {C : Contract} (x : Var) : Upd C [] [.old] := .decl .nil x (.store (.app0 .storage))

/-- `saved`, and the payment a payable function's obligation books. -/
abbrev booked {C : Contract} (x : Var) : Upd C [] [.old] :=
  ((saved x).snoc (.net (.app0 (.env .msgSender)) .add (.app0 (.env .msgValue)))).snoc
    (.selfBalance .add (.app0 (.env .msgValue)))

/-- The payment can be dropped where the premise does not read the ledger or the balance: the
body is then proved from every ledger and balance. -/
theorem of_saved {C : Contract} {pre : Fml C []} {φ : Fml C [.old]} {x : Var}
    (hpre : ∀ (σ : State C []) n b, holds σ pre → holds { σ with net := n, selfBalance := b } pre)
    (hv : ∀ σ, holds σ (.imp pre (.upd .box (saved x) φ))) :
    ∀ σ, holds σ (.imp pre (.upd .box (booked x) φ)) := by
  intro σ hp
  let paid (b : PrimTy.uint.Denote) : State C [] := { σ with
    net := setBy σ.tx.msgSender ((lookupBy σ.tx.msgSender σ.net).getD 0 + σ.tx.msgValue.1) σ.net
    selfBalance := b }
  refine (Upd.afterT_applyV _ _ _ _).2 ?_
  cases hb : PrimTy.uint.ofInt? (σ.selfBalance.1 + σ.tx.msgValue.1) with
  | none =>
    rw [show (booked x).applyV σ = none by
      show ((PrimTy.uint.ofInt? (σ.selfBalance.1 + σ.tx.msgValue.1)).bind _).bind _ = _
      rw [hb]; rfl]
    exact .inl trivial
  | some b =>
    rw [show (booked x).applyV σ = (saved x).applyV (paid b) by
      show ((PrimTy.uint.ofInt? (σ.selfBalance.1 + σ.tx.msgValue.1)).bind _).bind _ = _
      rw [hb]; rfl]
    exact (Upd.afterT_applyV _ _ _ _).1 (hv (paid b) (hpre σ _ b hp))

/-- `(block.timestamp >= b && true) = false`: what the body's test leaves. -/
def untilTest {C : Contract} {Γ : Ctx} (b : Tm C Γ (.val .uint)) : Fml C Γ :=
  .eq (.app2 (.binop .and rfl) (.app2 (.binop .ge rfl) (.app0 (.env .timestamp)) b)
    (.app0 (.lit true))) (.app0 (.lit false))

/-- It says `block.timestamp < b`. -/
theorem lt_of_untilTest {C : Contract} {Γ : Ctx} {σ : State C Γ} {b : Tm C Γ (.val .uint)}
    (h : holds σ (untilTest b)) :
    holds σ (.eq (.app2 (.binop .lt rfl) (.app0 (.env .timestamp)) b) (.app0 (.lit true))) := by
  simp only [holds, untilTest, Tm.denote, Op2.denote, Op0.denote, Option.bind_some] at h ⊢
  cases hb : Tm.denote σ b with
  | none => rw [hb] at h; cases h
  | some v =>
    rw [hb] at h
    by_cases hv : v.1 ≤ (σ.glob.envVal .timestamp).1
    · rw [show binopT .ge rfl (σ.glob.envVal .timestamp) (some v) = some true from
        congrArg some (decide_eq_true hv)] at h
      cases h
    · exact congrArg some (decide_eq_true (Int.not_le.1 hv))

/-- An obligation stays valid with a weaker `ensures`: `ψ` for `φ`, where `φ` implies `ψ`. -/
theorem of_post {C : Contract} {Γ Δ Γ' Γ₀ : Ctx} {pre : Fml C Γ} {U : Upd C Γ Δ}
    {P : Prog C Δ Γ'} {κ : Frames C Γ' Γ₀} {φ ψ : Fml C Γ₀} (hφ : ∀ σ, holds σ φ → holds σ ψ)
    (hv : ∀ σ, holds σ (.imp pre (.upd .box U (.modal .box P κ φ)))) :
    ∀ σ, holds σ (.imp pre (.upd .box U (.modal .box P κ ψ))) :=
  fun σ hp => Upd.afterT_imp (hv σ hp) fun _ h' => Modality.afterRunTR_imp h' hφ

/-- `bid`'s and `reveal`'s `ensures`, the deadline read off the body's test. -/
theorem deadline {C : Contract} {Γ : Ctx} {a g : Fml C Γ} {b : Tm C Γ (.val .uint)} (σ : State C Γ)
    (h : holds σ (.and (.and a (untilTest b)) g)) :
    holds σ (.and (.and a (.eq (.app2 (.binop .lt rfl) (.app0 (.env .timestamp)) b)
      (.app0 (.lit true)))) g) :=
  ⟨⟨h.1.1, lt_of_untilTest h.1.2⟩, h.2⟩

/-! ## The obligations: the port's clause and the machine's -/

/-- The constructor meets the clause from `initial`: `stage` is 0 or 2. -/
theorem spec_constructor : ⊨ᶠ spec[Specified]{constructor} := by sol_prove

/-- `bid`: 0 -> 0, before the first deadline. -/
theorem spec_bid : ⊨ᶠ spec[Specified]{bid} := by
  refine of_post deadline (of_saved (fun _ _ _ h => h) ?_)
  show Fml.Valid _
  sol_prove

/-- `reveal`: 0, 1 -> 1, before the second deadline. -/
theorem spec_reveal : ⊨ᶠ spec[Specified]{reveal} := by
  refine of_post deadline ?_
  show Fml.Valid _
  sol_prove

/-- `g`: 0, 1, 2 -> 3. -/
theorem spec_g : ⊨ᶠ spec[Specified]{g} := by sol_prove
/-- `h`: 3 -> 4. -/
theorem spec_h : ⊨ᶠ spec[Specified]{h} := by sol_prove
/-- `i`: 4 -> 4. -/
theorem spec_i : ⊨ᶠ spec[Specified]{i} := by sol_prove

/-! ## No way back, for the bodies -/

/-- `φ`, an obligation, stays valid with `ψ` for its `ensures`: same premises, same body. -/
def Ensures {C : Contract} (φ : Fml C []) (ψ : Fml C [.old]) : Prop :=
  ∃ (Δ Γ' : Ctx) (pre : Fml C []) (U : Upd C [] Δ) (P : Prog C Δ Γ') (κ : Frames C Γ' [.old])
    (post : Fml C [.old]), φ = .imp pre (.upd .box U (.modal .box P κ post)) ∧
      Fml.Valid (.imp pre (.upd .box U (.modal .box P κ ψ)))

/-- `stage >= \old(stage)`, compiled: `bid_forward`, `reveal_forward` and `g_forward` take it from
the port's own `ensures`, where it is written so. -/
def notBack : Fml Specified [.old] :=
  .eq (.app2 (.binop .ge rfl) (.app2 .find (.app0 .storage) (.app0 (.root "stage" rfl)))
    (.app2 .find (.pvS .here) (.app0 (.root "stage" rfl)))) (.app0 (.lit true))

theorem bid_forward : Ensures spec[Specified]{bid} notBack :=
  ⟨_, _, _, _, _, _, _, rfl, of_post (by exact fun _ h => h.1.1.2) spec_bid⟩
theorem reveal_forward : Ensures spec[Specified]{reveal} notBack :=
  ⟨_, _, _, _, _, _, _, rfl, of_post (by exact fun _ h => h.1.1.2) spec_reveal⟩
theorem g_forward : Ensures spec[Specified]{g} notBack :=
  ⟨_, _, _, _, _, _, _, rfl, of_post (by exact fun _ h => h.1.1.2) spec_g⟩

/-- `stage == a && \old(stage) == b`, with `a >= b`, is enough. -/
theorem notBack_of {a b : PrimTy.uint.Denote} (hab : a.val ≥ b.val) (σ : State Specified [.old])
    (h : holds σ (.and (.eq (.app2 .find (.app0 .storage) (.app0 (.root "stage" rfl)))
      (.app0 (.lit a))) (.eq (.app2 .find (.pvS .here) (.app0 (.root "stage" rfl)))
      (.app0 (.lit b))))) : holds σ notBack := by
  simp only [holds, notBack, Tm.denote, Op2.denote, Op0.denote] at h ⊢
  refine congrArg some (decide_eq_true ?_)
  rw [Option.some.inj h.1, Option.some.inj h.2]
  exact hab

theorem h_forward : Ensures spec[Specified]{h} notBack :=
  ⟨_, _, _, _, _, _, _, rfl, of_post (by exact fun σ h => notBack_of (by decide) σ h.1) spec_h⟩
theorem i_forward : Ensures spec[Specified]{i} notBack :=
  ⟨_, _, _, _, _, _, _, rfl, of_post (by exact fun σ h => notBack_of (by decide) σ h.1) spec_i⟩

/-- The port with `stage >= \old(stage)` as each function's only clause. -/
def Forward : Contract := { Port with funs := Port.funs.map fun (f, d) =>
  (f, { d with spec := { ensures := [spec!(stage >= \old(stage))] } }) }

/-- `stage` 4. -/
def finished : Tools.Cand Forward where
  st := .cons (.prim ⟨4, rfl⟩) (.cons (.prim ⟨0, rfl⟩) .nil)
  args := []

/-- `nextStage`'s obligation is false, by the state `finished`: `Stages(uint(stage) + 1)` is no
stage there, and an obligation also owes that a conversion succeeds. -/
theorem nextStage_refuted : ¬ (⊨ᶠ spec[Forward]{nextStage}) :=
  Fml.not_valid_of_eval3Peel (dom := Tools.poolDom []) [] finished.tstate (by decide +kernel)

/-- `Forward` with `requires stage < 4` on `nextStage`. -/
def Unfinished : Contract := { Forward with funs := Forward.funs.map fun (f, d) =>
  (f, if f == "nextStage" then { d with spec.requires := [spec!(stage < 4)] } else d) }

/-- From a stage below 4, `nextStage` does not go back either. -/
theorem nextStage_forward : ⊨ᶠ spec[Unfinished]{nextStage} := by
  sol_prove
  all_goals (sol_leaf; sol_close)

/-! ## No way back, for the machine -/

/-- The number stored in `stage`. -/
noncomputable def number (s : Lifetime.World Specified) : Int :=
  let σ := s.observe
  ((Tm.denote σ (.app0 .storage)).word (P := .uint) (Tm.denote σ (.app0 (.root "stage" rfl)))).val

/-- A world in the state `S` stores `S`'s position. -/
theorem number_of_at {s : Lifetime.World Specified} {S : Name} (hS : S ∈ machine.states Port)
    (h : machine.At s S) : number s = (machine.states Port).idxOf S := by
  obtain ⟨φ, hc, h⟩ := h
  suffices ∃ ψ, stateFml Specified (.binop .eqB machine.here (machine.state S)) = .ok ψ ∧
      ∀ σ : State Specified [], holds σ ψ →
        ((Tm.denote σ (.app0 .storage)).word (P := .uint)
          (Tm.denote σ (.app0 (.root "stage" rfl)))).val = (machine.states Port).idxOf S by
    obtain ⟨ψ, e, k⟩ := this
    cases e.symm.trans hc
    exact k _ h
  have hS : S ∈ ["AcceptingBlindedBids", "RevealBids", "AnotherStage", "AreWeDoneYet",
    "Finished"] := hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl <;>
  · refine ⟨_, by
      simp only [stateFml, Machine.here, Machine.state, machine, SpecExpr.fml, SpecExpr.termPair,
        SpecExpr.term, SpecExpr.read, SpecExpr.path, SpecExpr.memPath]; rfl, fun σ hσ => ?_⟩
    have := congrArg Subtype.val (Option.some.inj hσ)
    refine this.trans ?_
    decide

/-- Every line ends no earlier than each of its sources. -/
theorem lines_forward : ∀ l ∈ machine.lines, l.2.target ∈ machine.states Port ∧
    ∀ S ∈ l.2.sources, S ∈ machine.states Port ∧
      (machine.states Port).idxOf S ≤ (machine.states Port).idxOf l.2.target := by decide

/-- **No transition leads back**: what the machine allows an external function never lowers
`stage`. -/
theorem moves_forward {f : Name} (hf : f ∈ machine.external) {s t : Lifetime.World Specified}
    (h : machine.Moves f s t) : number s ≤ number t := by
  rcases h with ⟨l, hl, S, hS, hs, ht⟩ | ⟨hn, -⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    obtain ⟨hT, k⟩ := lines_forward p (List.mem_filter.1 hp).1
    rw [number_of_at (k S hS).1 hs, number_of_at hT ht]
    exact Int.ofNat_le.2 (k S hS).2
  · exact absurd hn ((by decide : ∀ f ∈ machine.external, machine.linesOf f ≠ []) f hf)

/-- The compiler gives the formulas proved above. A hypothesis of `calls_forward`, not proved. -/
structure Compiled : Prop where
  constructor : specObligation Specified "constructor" = .ok spec[Specified]{constructor}
  bid : specObligation Specified "bid" = .ok spec[Specified]{bid}
  reveal : specObligation Specified "reveal" = .ok spec[Specified]{reveal}
  g : specObligation Specified "g" = .ok spec[Specified]{g}
  h : specObligation Specified "h" = .ok spec[Specified]{h}
  i : specObligation Specified "i" = .ok spec[Specified]{i}

/-- **No committed call leads back**, if the goal's open half `machineLifetime` holds and the
compiler gives the formulas proved here (`Compiled`): in every system that is the contract's
interface, from every reachable world. -/
theorem calls_forward (lifetime : Goals.machineLifetime) (compiled : Compiled) {D A : Type}
    {M : Lifetime.System Specified D A} {fn : A → Name} (hM : Interface M machine.external fn)
    {s t : Lifetime.World Specified} {a : A} {tx : _} (hs : Lifetime.Reachable M s)
    (ha : s.accepts tx) (hp : M.allowCall s a tx) (hr : M.run s a tx = .ok t) :
    number s ≤ number t := by
  have proved : ∀ f ∈ machine.external, Proved Specified f := by
    intro f hf
    have hf : f ∈ ["bid", "reveal", "g", "h", "i"] := hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, compiled.bid, spec_bid⟩
    · exact ⟨_, compiled.reveal, spec_reveal⟩
    · exact ⟨_, compiled.g, spec_g⟩
    · exact ⟨_, compiled.h, spec_h⟩
    · exact ⟨_, compiled.i, spec_i⟩
  exact moves_forward ((hM.lists _).2 ⟨a, rfl⟩)
    ((lifetime machine Port Specified D A M fn translated (fun _ h => nomatch h)
      ⟨_, compiled.constructor, spec_constructor⟩ proved hM).1 s a tx t hs ha hp hr)

/-! ## Control: the second step of the clock left out -/

/-- The machine without `RevealBids -> AnotherStage` after 12 days. -/
def untimed : Machine := machine [("AcceptingBlindedBids", "RevealBids")]

/-- Only `g`'s line differs: it keeps `AnotherStage` as its one source. -/
example : untimed.lines = machine.lines.map fun (f, l) =>
    (f, if f == "g" then { l with sources := ["AnotherStage"] } else l) := by decide

/-- The front end does not see it. -/
theorem untimed_accepted : untimed.Accepted Port := Machine.errors_eq_nil_iff.1 (by decide +kernel)

def Untimed : Contract := untimed.annotate Port

/-- `stage` 1 and `creationTime` 0, twelve days later. -/
def twelveDays : Tools.Cand Untimed where
  st := .cons (.prim ⟨1, rfl⟩) (.cons (.prim ⟨0, rfl⟩) .nil)
  args := []
  tx := { timestamp := ⟨1036800, rfl⟩ }

/-- `g`'s obligation fails: called in `RevealBids`, it ends in `AreWeDoneYet`. -/
theorem g_untimed_refuted : ¬ (⊨ᶠ spec[Untimed]{g}) :=
  Fml.not_valid_of_eval3Peel (dom := Tools.poolDom []) [] twelveDays.tstate (by decide +kernel)

/-! ## Axioms -/

/-- info: 'Solidity.Examples.MachineSpec.StateMachine.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accepted
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.initial_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms initial_refused
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.translated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms translated
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.spec_constructor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_constructor
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.spec_bid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_bid
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.spec_reveal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_reveal
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.spec_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_g
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.spec_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_h
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.spec_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_i
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.bid_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bid_forward
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.reveal_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reveal_forward
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.g_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms g_forward
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.h_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms h_forward
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.i_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms i_forward
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.nextStage_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms nextStage_refuted
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.nextStage_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms nextStage_forward
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.moves_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms moves_forward
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.calls_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms calls_forward
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.untimed_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms untimed_accepted
/-- info: 'Solidity.Examples.MachineSpec.StateMachine.g_untimed_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms g_untimed_refuted

end Solidity.Examples.MachineSpec.StateMachine
