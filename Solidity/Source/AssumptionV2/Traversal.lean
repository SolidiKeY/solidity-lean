import Solidity.Source.AssumptionV2.Provenance
import Solidity.Source.Semantics

/-! Payment traversal retains actual execution prefixes. Aggregate
root-to-site/runtime-entry completeness remains unfinished. -/
namespace Solidity.Source.AssumptionV2.Traversal
open Solidity.Roadmap

/-- Actual payment address evaluation, including typed getV. -/
def paymentAddress {E Γ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n : Nat) (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (a : RExpr E Γ (.address true)) : AM E Γ Address := do
  let .address x ← AM.lift (getV (← (family G program plan n).expression F known path calls a))
  pure x

/-- Actual payment amount evaluation, including typed getV. -/
def paymentValue {E Γ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n : Nat) (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (v : RExpr E Γ (.int IntTy.u256)) : AM E Γ Int := do
  let .int w _ ← AM.lift (getV (← (family G program plan n).expression F known path calls v))
  pure w

private theorem address_origin {E Γ} (G : Glob E) (program : Program G.prog) plan n F known path calls
    (a : RExpr E Γ (.address true)) before receipt
    (refused : ((paymentAddress G program plan n F known path calls a).run before).1 = .error (.refused receipt)) :
    (((family G program plan n).expression F known path calls a).run before).1 = .error (.refused receipt) := by
  rcases bind_origin _ _ before receipt refused with head | ⟨value, after, _, tail⟩
  · exact head
  · exact False.elim ((RefusalInvariant.bind (P := fun _ => False) (RefusalInvariant.lift _)
      (fun value => by cases value <;> first | exact RefusalInvariant.pure _ | contradiction)) after receipt tail)

private theorem value_origin {E Γ} (G : Glob E) (program : Program G.prog) plan n F known path calls
    (v : RExpr E Γ (.int IntTy.u256)) before receipt
    (refused : ((paymentValue G program plan n F known path calls v).run before).1 = .error (.refused receipt)) :
    (((family G program plan n).expression F known path calls v).run before).1 = .error (.refused receipt) := by
  rcases bind_origin _ _ before receipt refused with head | ⟨value, after, _, tail⟩
  · exact head
  · exact False.elim ((RefusalInvariant.bind (P := fun _ => False) (RefusalInvariant.lift _)
      (fun value => by cases value <;> first | exact RefusalInvariant.pure _ | contradiction)) after receipt tail)

/-- Address precedes amount, then the actual address call enters an empty scope
with the word, calldata and static flag used by Source.pay. -/
inductive PaymentEdge {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) :
    Config E → Config E → Prop where
  | address {Γ} (n F known path calls) (a : RExpr E Γ (.address true)) (v : RExpr E Γ (.int IntTy.u256))
      (before : State E Γ) :
      PaymentEdge G program plan (Config.of (n+1) (.pay F known path calls a v) before)
        (Config.of n (.expression F known (path ++ [0]) calls a) before)
  | value {Γ} (n F known path calls) (a : RExpr E Γ (.address true)) (v : RExpr E Γ (.int IntTy.u256))
      (before middle : State E Γ) (x : Address)
      (prior : (paymentAddress G program plan n F known (path ++ [0]) calls a).run before = (.ok x, middle)) :
      PaymentEdge G program plan (Config.of (n+1) (.pay F known path calls a v) before)
        (Config.of n (.expression F known (path ++ [1]) calls v) middle)
  | call {Γ} (n F known path calls) (a : RExpr E Γ (.address true)) (v : RExpr E Γ (.int IntTy.u256))
      (before middle after : State E Γ) (x : Address) (w : Int)
      (first : (paymentAddress G program plan n F known (path ++ [0]) calls a).run before = (.ok x, middle))
      (second : (paymentValue G program plan n F known (path ++ [1]) calls v).run middle = (.ok w, after)) :
      PaymentEdge G program plan (Config.of (n+1) (.pay F known path calls a v) before)
        (Config.of n (.address F (path ++ [2]) calls x ⟨w.toNat % 2^256, Nat.mod_lt _ (by decide)⟩ [] false)
          (.nil, after.2))

theorem PaymentEdge.fuel {E G program plan} {parent child : Config E}
    (edge : PaymentEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

private theorem same_bind {E Γ α β} (action : AM E Γ α) (left right : α → AM E Γ β)
    (same : ∀ value, left value = right value) : (action >>= left) = (action >>= right) :=
  congrArg (fun next => action >>= next) (funext same)

private theorem payment_run {E Γ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (a : RExpr E Γ (.address true)) (v : RExpr E Γ (.int IntTy.u256)) :
    (family G program plan (n+1)).pay F known path calls a v = (do
      let x ← paymentAddress G program plan n F known (path ++ [0]) calls a
      let w ← paymentValue G program plan n F known (path ++ [1]) calls v
      let (out, _) ← AM.sub (L0 E) ((family G program plan n).address F (path ++ [2]) calls x
        ⟨w.toNat % 2^256, Nat.mod_lt _ (by decide)⟩ [] false)
      pure out) := by
  simp only [family, Family.successor, PaymentStep.run, Family.expressionCalls, Family.arguments,
    paymentAddress, paymentValue, bind_assoc, pure_bind]
  apply same_bind
  intro addressResult
  apply same_bind
  intro addressVal
  cases addressVal <;> try contradiction
  case address x =>
    simp only [pure_bind]
    apply same_bind
    intro valueResult
    apply same_bind
    intro valueVal
    cases valueVal <;> try contradiction
    case int w bound => simp only [pure_bind]

/-- Actual refusal comes from a selected recursive child, never a primitive
projection or pure assembly; no runtime input or state is excluded. -/
theorem payment_origin {E Γ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (a : RExpr E Γ (.address true)) (v : RExpr E Γ (.int IntTy.u256)) before receipt
    (refused : (Config.of (n+1) (.pay F known path calls a v) before).Refused G program plan receipt) :
    ∃ child, PaymentEdge G program plan (Config.of (n+1) (.pay F known path calls a v) before) child ∧
      child.Refused G program plan receipt := by
  change (((family G program plan (n+1)).pay F known path calls a v).run before).1 = _ at refused
  rw [payment_run] at refused
  rcases bind_origin _ _ before receipt refused with head | ⟨x, middle, first, tail⟩
  · exact ⟨_, .address n F known path calls a v before, address_origin G program plan n F known _ calls a before receipt head⟩
  · rcases bind_origin _ _ middle receipt tail with head | ⟨w, after, second, tail⟩
    · exact ⟨_, .value n F known path calls a v before middle x first,
        value_origin G program plan n F known _ calls v middle receipt head⟩
    · rcases bind_origin _ _ after receipt tail with child | ⟨out, final, _, impossible⟩
      · exact ⟨_, .call n F known path calls a v before middle after x w first second,
          sub_origin _ _ after receipt child⟩
      · cases impossible

example {E Γ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls) (a : RExpr E Γ (.address true)) (v : RExpr E Γ (.int IntTy.u256)) before receipt
    (refused : (Config.of (n+1) (.pay F known path calls a v) before).Refused G program plan receipt) :
    ∃ child, PaymentEdge G program plan (Config.of (n+1) (.pay F known path calls a v) before) child ∧
      child.fuel = n ∧ child.Refused G program plan receipt := by
  obtain ⟨child, edge, same⟩ := payment_origin G program plan n F known path calls a v before receipt refused
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

/-- Actual zero-value payment selects the empty-scope address child and preserves
caller locals while appending precisely the ordinary call and answer events. -/
example {E} (G : Glob E) (F : Fr) (a : Address) :
    let source := { G with callee := fun _ => .answer (.success [0xAA]) }
    let frame := { F with depth := 0, static := false }
    let locals : Locals E.layout [.address true, .int IntTy.u256] := .cons (.address a) (.cons (.int 0 (by decide)) .nil)
    let parent := Config.of 4 (.pay frame true [] [] (.local .here) (.local (.there .here))) (locals, St.init E)
    PaymentEdge source (Program.legacy source.prog) none parent
      (Config.of 3 (.address frame [2] [] a ⟨0, by decide⟩ [] false) (.nil, St.init E)) ∧
    parent.run source (Program.legacy source.prog) none =
      (.ok (.success [0xAA]), (locals, { St.init E with events :=
        [.call a ⟨0, by decide⟩ [] false, .answer (.success [0xAA]) none] })) := by
  refine ⟨.call 3 _ true [] [] _ _ _
    (.cons (.address a) (.cons (.int 0 (by decide)) .nil), St.init E)
    (.cons (.address a) (.cons (.int 0 (by decide)) .nil), St.init E) a 0 rfl rfl, ?_⟩
  rfl

end Solidity.Source.AssumptionV2.Traversal
