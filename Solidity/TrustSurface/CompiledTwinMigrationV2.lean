import Solidity.Syntax.QuoteMemoV2
import Solidity.Syntax.Elab.CallFrameProducerV2
import Solidity.Correctness.IntrinsicSession.Storage.RunV2Bridge
import Solidity.Hash.MachineV2Bridge

/-!
# Checked compiled-twin migration

The audit key always names the original declarations. A replacement discharges
only the specified v2 consumer contract. Keep the key on the original link
audit even after accepting a replacement. No frozen caller is redirected here.
-/
namespace Solidity.TrustSurface.CompiledTwinMigrationV2

open QMemoV2.Certified

/-- Kernel names, including private numeric components and generated suffixes. -/
structure Pair where
  logical : Lean.Name
  compiled : Lean.Name
  deriving DecidableEq

/-- The closed set of replacement consumers supported by this version. -/
inductive Route where
  | quoteRead | quoteWrite | bodyRead | bodyWrite | frame | typedLoop | machineLoop
  deriving DecidableEq

def Route.key : Route → Pair
  | .quoteRead => ⟨`Solidity.QMemo.find, `Solidity.QMemo.findImpl⟩
  | .quoteWrite => ⟨`Solidity.QMemo.add, `Solidity.QMemo.addImpl⟩
  | .bodyRead => ⟨`Solidity.CallMemo.body?, `Solidity.CallMemo.bodyImpl?⟩
  | .bodyWrite => ⟨`Solidity.CallMemo.setBody, `Solidity.CallMemo.setBodyImpl⟩
  | .frame => ⟨`Solidity.RecThunk.get,
      .str (.str (.str (.num `_private.Solidity.Syntax.Elab.Context 0) "Solidity") "RecThunk") "getImpl"⟩
  | .typedLoop => ⟨``TLoop.run, ``TLoop.runImpl'⟩
  | .machineLoop => ⟨``Evm.loopRun, ``Evm.loopImpl⟩

/-- Only the two safe pairs can even be stated as kernel equations here.
No constructor admits an unsafe endpoint, arbitrary proposition or certificate name. -/
inductive Original : Pair → Prop where
  | typed (proof : ∀ (α : Type) (b : α → TRes α) (c : α → TRes Bool) (s : α),
      TLoop.run b c s = TLoop.runImpl' b c s) : Original Route.typedLoop.key
  | machine (proof : ∀ rc rb m, Evm.loopRun rc rb m = Evm.loopImpl rc rb m) :
      Original Route.machineLoop.key

variable {C : Contract}

/-- A fixed computation must account for every input affecting a body and its end index. -/
def Valid (compute : String → Nat → SProg C × Nat) (memo : CallBodiesV2 C) : Prop :=
  ∀ k i result, memo.body? k i = some result → result = compute k i

/-- The typed consumer shares a body only within one such interpretation. -/
def callBody (compute : String → Nat → SProg C × Nat) (k : String) (i : Nat)
    (memo : CallBodiesV2 C) : (SProg C × Nat) × CallBodiesV2 C :=
  match memo.body? k i with
  | some result => (result, memo)
  | none =>
    let result := compute k i
    (result, memo.setBody k i result.1 result.2)

/-- A miss records the full result without invalidating other keys. -/
theorem valid_write (compute : String → Nat → SProg C × Nat) (k : String) (i : Nat)
    (memo : CallBodiesV2 C) (h : Valid compute memo) :
    Valid compute (memo.setBody k i (compute k i).1 (compute k i).2) := by
  intro k' i' result hit
  by_cases same : (k', i') = (k, i)
  · cases same
    rw [CallBodiesV2.body?_setBody] at hit
    exact (Option.some.inj hit).symm
  · rw [CallBodiesV2.body?_setBody_ne same] at hit
    exact h _ _ _ hit

/-- Both branches return exactly the uncached result and preserve validity. -/
theorem callBody_correct (compute : String → Nat → SProg C × Nat) (k : String) (i : Nat)
    (memo : CallBodiesV2 C) (h : Valid compute memo) :
    (callBody compute k i memo).1 = compute k i ∧
    Valid compute (callBody compute k i memo).2 := by
  unfold callBody
  cases hit : memo.body? k i with
  | some result => exact ⟨h _ _ _ hit, h⟩
  | none => exact ⟨rfl, valid_write compute k i memo h⟩

/-- Consumers have fixed obligations. Quotation uses a complete typed key with
a fixed interpretation. The frame reader preserves both the lazy payload and
the mismatch refusal. Loop contracts include the enclosing executions. -/
def Guarantee : Route → Prop
  | .quoteRead => ∀ {K : Type} [BEq K] [Hashable K] [LawfulBEq K]
      (q : K → Lean.Expr) k m, (quoteWith q k m).1 = q k
  | .quoteWrite => ∀ {K : Type} [BEq K] [Hashable K] [LawfulBEq K]
      (q : K → Lean.Expr) k m, quoteWith q k (add k ⟨q k, rfl⟩ m) =
        (q k, add k ⟨q k, rfl⟩ m)
  | .bodyRead => ∀ {D : Contract} (f : String → Nat → SProg D × Nat) k i m,
      Valid f m → (callBody f k i m).1 = f k i ∧ Valid f (callBody f k i m).2
  | .bodyWrite => ∀ {D : Contract} (f : String → Nat → SProg D × Nat) k i m,
      Valid f m → Valid f (m.setBody k i (f k i).1 (f k i).2) ∧
        (m.setBody k i (f k i).1 (f k i).2).body? k i = some (f k i)
  | .frame => ∀ {D : Contract} name (rf : RecFrameV2 D) F,
      (∀ h : rf.frame = F, rf.getAt name F = .ok ((rf.below.castFrame h).thunk)) ∧
      (rf.frame ≠ F → rf.getAt name F =
        .error s!"internal: {name}'s recursive frame has another context")
  | .typedLoop =>
      (∀ {α : Type} (b : α → TRes α) c s, TLoop.V2.run b c s = TLoop.run b c s) ∧
      (∀ {D : Contract} {Γ Δ : Ctx} (p : Prog D Γ Δ), p.runCV2 = p.runR)
  | .machineLoop =>
      (∀ rc rb m, Evm.V2.loopRun rc rb m = Evm.loopRun rc rb m) ∧
      (∀ code pc m, Evm.V2.execFix code pc m = Evm.exec code pc m)

/-- The producer proves each complete contract independently of the inventory. -/
theorem produce : ∀ r, Guarantee r
  | .quoteRead => quoteWith_value
  | .quoteWrite => quoteWith_add
  | .bodyRead => callBody_correct
  | .bodyWrite => fun f k i m h =>
      ⟨valid_write f k i m h, CallBodiesV2.body?_setBody k i _ _ m⟩
  | .frame => fun name rf F => ⟨rf.getAt_eq name F, rf.getAt_ne name F⟩
  | .typedLoop => ⟨@TLoop.V2.run_eq, @Prog.runCV2_eq_runR⟩
  | .machineLoop => ⟨Evm.V2.loopRun_eq, Evm.V2.execFix_eq⟩

inductive Claim where
  | original
  | migration (route : Route)
  deriving DecidableEq

def Obligation (p : Pair) : Claim → Prop
  | .original => Original p
  | .migration r => p = r.key ∧ Guarantee r

structure Evidence where
  pair : Pair
  claim : Claim
  proof : Obligation pair claim

def replacement (r : Route) : Evidence := ⟨r.key, .migration r, rfl, produce r⟩

def consume (p : Pair) (c : Claim) (e : Evidence) : Bool :=
  decide (p = e.pair ∧ c = e.claim)

/-- Acceptance recovers exactly the requested obligation, including its endpoints. -/
theorem consume_sound {p : Pair} {c : Claim} {e : Evidence} (h : consume p c e = true) :
    Obligation p c := by
  obtain ⟨rfl, rfl⟩ := of_decide_eq_true h
  exact e.proof

/-- All replacement routes remain separate from the original audit. -/
theorem no_upgrade (p : Pair) (r : Route) : consume p .original (replacement r) = false := by
  simp [consume, replacement]

/-- These interpreter sites lack a checked replacement. -/
def interpreterOpen : List Pair := [
  ⟨.str (.str (.num `_private.Solidity.Calculus.RuleShapes 0) "Solidity") "evalNames",
   .str (.str (.num `_private.Solidity.Calculus.RuleShapes 0) "Solidity") "evalNamesImpl"⟩,
  ⟨`Solidity.Decide.evalCore.unsafe_impl_3, `Solidity.Decide.evalCore.unsafe_1⟩,
  ⟨`Solidity.Decide.reduceExpr.unsafe_impl_3, `Solidity.Decide.reduceExpr.unsafe_1⟩,
  ⟨`Solidity.DeclarationFacts.elabDeclarationFacts.unsafe_impl_3, `Solidity.DeclarationFacts.elabDeclarationFacts.unsafe_1⟩,
  ⟨`Solidity.elabAgainstWith.unsafe_impl_3, `Solidity.elabAgainstWith.unsafe_1⟩,
  ⟨`Solidity.freshName.unsafe_impl_3, `Solidity.freshName.unsafe_1⟩,
  ⟨`Solidity.intOf?.unsafe_impl_3, `Solidity.intOf?.unsafe_1⟩,
  ⟨`Solidity.natOf?.unsafe_impl_5, `Solidity.natOf?.unsafe_3⟩,
  ⟨`Solidity.Seq.goalFits.unsafe_impl_3, `Solidity.Seq.goalFits.unsafe_1⟩,
  ⟨`Solidity.Seq.prove.unsafe_impl_23, `Solidity.Seq.prove.unsafe_21⟩,
  ⟨`Solidity.Symex.normValid.unsafe_impl_3, `Solidity.Symex.normValid.unsafe_1⟩,
  ⟨`Solidity.Symex.normValid.unsafe_impl_6, `Solidity.Symex.normValid.unsafe_4⟩,
  ⟨`Solidity.Tools.certifyLong.unsafe_impl_3, `Solidity.Tools.certifyLong.unsafe_1⟩,
  ⟨`Solidity.Tools.elabCounterexample.unsafe_impl_10, `Solidity.Tools.elabCounterexample.unsafe_8⟩,
  ⟨`Solidity.Tools.elabCounterexample.unsafe_impl_7, `Solidity.Tools.elabCounterexample.unsafe_5⟩,
  ⟨`Solidity.Tools.evalLines.unsafe_impl_3, `Solidity.Tools.evalLines.unsafe_1⟩,
  ⟨`Solidity.Tools.evalSolRefute.unsafe_impl_5, `Solidity.Tools.evalSolRefute.unsafe_3⟩,
  ⟨`Solidity.Tools.evalSolRefute.unsafe_impl_8, `Solidity.Tools.evalSolRefute.unsafe_6⟩,
  ⟨`Solidity.Tools.resolveTarget?.unsafe_impl_3, `Solidity.Tools.resolveTarget?.unsafe_1⟩,
  ⟨`Solidity.Tools.resolveTarget?.unsafe_impl_6, `Solidity.Tools.resolveTarget?.unsafe_4⟩,
  ⟨`Solidity.Walk.evalQuoteOpt, `Solidity.Walk.evalQuoteOptImpl⟩]

def memoFrame : List Route := [.quoteRead, .quoteWrite, .bodyRead, .bodyWrite, .frame]
def loops : List Route := [.typedLoop, .machineLoop]

/-- Independent auditors can replay each supplied proof against its original key.
None of these entries supplies an original link. -/
def inventory : List (Pair × Option Evidence) :=
  interpreterOpen.map (·, none) ++
    (memoFrame ++ loops).map fun r => (r.key, some (replacement r))

end Solidity.TrustSurface.CompiledTwinMigrationV2
