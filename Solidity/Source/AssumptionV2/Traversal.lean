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

/-- Internal entry retains actual dispatch, body lookup and successful local initialization. -/
inductive InternalEdge {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) :
    Config E → Config E → Prop where
  | body {ps : List STy} (n : Nat) (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl) (d : Decl) (values : Vals E.layout ps) (rs : List STy)
      (before after : State E []) (b : RBody E) (rv : Vals E.layout rs)
      (found : G.prog.body (G.dispatchFn F.contract d) = some b)
      (initialized : (AM.lift (zeroVals (E := E) (Γ := []) n rs)).run before = (.ok rv, after))
      (frame : rs.reverseAux (ps.reverseAux []) = b.locals) :
      InternalEdge G program plan (Config.of (n+1) (.internal F known path calls d values rs) before)
        (Config.of n (.modifiers { F with checked := true } known b
          (program.body (G.dispatchFn F.contract d) b found) b.mods
          (frame ▸ rv.onto (values.onto (L0 E))) ((path ++ [0]) ++ [0]) ((path ++ [0]) ++ [1])
          (calls ++ [G.dispatchFn F.contract d])) after)

theorem InternalEdge.fuel {E G program plan} {parent child : Config E}
    (edge : InternalEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

private theorem option_origin {E Γ α β} (o : Option α) (no : o = none → AM E Γ β)
    (yes : (a : α) → o = some a → AM E Γ β) before receipt
    (refused : ((Option.casesOn (motive := fun x => o = x → AM E Γ β) o no yes rfl).run before).1 = .error (.refused receipt)) :
    (∃ h : o = none, ((no h).run before).1 = .error (.refused receipt)) ∨
    ∃ a, ∃ h : o = some a, ((yes a h).run before).1 = .error (.refused receipt) := by
  cases o with
  | none => exact .inl ⟨rfl, refused⟩
  | some a => exact .inr ⟨a, rfl, refused⟩

/-- No lookup, allocation, frame-check or return-conversion failure invents refusal. -/
theorem internal_origin {E ps} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n F known path calls d) (values : Vals E.layout ps) (rs : List STy) before receipt
    (refused : (Config.of (n+1) (.internal F known path calls d values rs) before).Refused G program plan receipt) :
    ∃ child, InternalEdge G program plan (Config.of (n+1) (.internal F known path calls d values rs) before) child ∧
      child.Refused G program plan receipt := by
  change ((InternalStep.run G F n known ((family G program plan n).bodyCall G program calls)
    path d values rs).run before).1 = _ at refused
  unfold InternalStep.run at refused
  delta InternalStep.run.match_1 at refused
  rcases option_origin (E := E) (Γ := []) (β := RVal E.layout (.ret rs)) (G.prog.body (G.dispatchFn F.contract d))
    (fun _ => AM.halt (.stuck "function without a body")) (fun b found => do
      let rv ← AM.lift (zeroVals (E := E) (Γ := []) n rs)
      if frame : rs.reverseAux (ps.reverseAux []) = b.locals then
        let out ← (family G program plan n).bodyCall G program calls (path ++ [0])
          { F with checked := true } known (G.dispatchFn F.contract d) b found
          (frame ▸ rv.onto (values.onto (L0 E)))
        let result ← AM.lift (EM.lift (retVals out 0 rs))
        pure (mkRet rs result)
      else AM.halt (.stuck "call frame")) before receipt refused with ⟨_, impossible⟩ | ⟨b, found, branch⟩
  · cases impossible
  · rcases bind_origin _ _ before receipt branch with impossible | ⟨rv, after, initialized, tail⟩
    · exact False.elim (RefusalInvariant.lift (P := fun _ => False) _ before receipt impossible)
    · split at tail
      · rename_i frame
        rcases bind_origin _ _ after receipt tail with child | ⟨out, final, _, impossible⟩
        · exact ⟨_, .body n F known path calls d values rs before after b rv found initialized frame, child⟩
        · exact False.elim ((RefusalInvariant.bind (P := fun _ => False) (RefusalInvariant.lift _)
            (fun _ => RefusalInvariant.pure _)) final receipt impossible)
      · cases tail

example {E ps} (G : Glob E) (program : Program G.prog) plan n F known path calls d
    (values : Vals E.layout ps) rs before receipt
    (refused : (Config.of (n+1) (.internal F known path calls d values rs) before).Refused G program plan receipt) :
    ∃ child, InternalEdge G program plan (Config.of (n+1) (.internal F known path calls d values rs) before) child ∧
      child.fuel = n ∧ child.Refused G program plan receipt := by
  obtain ⟨child, edge, same⟩ := internal_origin G program plan n F known path calls d values rs before receipt refused
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

/-- A legacy primitive cannot originate an additive refusal. -/
theorem lift_bind_origin {E Γ α β} (action : Solidity.Source.EM E Γ α) (next : α → AM E Γ β)
    before receipt (refused : ((AM.lift action >>= next).run before).1 = .error (.refused receipt)) :
    ∃ value after, (AM.lift action).run before = (.ok value, after) ∧
      ((next value).run after).1 = .error (.refused receipt) := by
  rcases bind_origin _ _ before receipt refused with impossible | result
  · exact False.elim (RefusalInvariant.lift (P := fun _ => False) _ before receipt impossible)
  · exact result

theorem attempt_origin {E Γ α} (action : AM E Γ α) before receipt
    (refused : ((AM.attempt action).run before).1 = .error (.refused receipt)) :
    (action.run before).1 = .error (.refused receipt) := by
  rcases h : action.run before with ⟨result, after⟩
  simp only [AM.attempt, ExceptT.run, ExceptT.mk] at h refused
  rw [h] at refused
  cases result with
  | ok value => cases refused
  | error why =>
    cases why with
    | source why => cases refused
    | refused prior => cases refused; rfl

/-- The selected preflight check succeeded at its actual post-state. -/
inductive PreflightEntry {E Γ} : FailureExecution.RuntimePlan → State E Γ → State E Γ → Prop where
  | plain (before) : PreflightEntry none before before
  | planned (points) (before entered : State E Γ)
      (checked : (AM.lift (FailureExecution.check (some points))).run before = (.ok (), entered)) :
      PreflightEntry (some points) before entered

theorem preflight_origin {E Γ α} (plan) (action : AM E Γ α) before receipt
    (refused : ((AM.preflight plan action).run before).1 = .error (.refused receipt)) :
    ∃ entered, PreflightEntry plan before entered ∧ (action.run entered).1 = .error (.refused receipt) := by
  cases plan with
  | none => exact ⟨before, .plain before, refused⟩
  | some points =>
    obtain ⟨unit, entered, checked, child⟩ := lift_bind_origin _ _ before receipt refused
    cases unit
    exact ⟨entered, .planned points before entered checked, child⟩

/-- Successful frame entry records both checks and the resource-frame mutation.
This is entry evidence only, not a replacement for ordinary catch cleanup. -/
inductive FrameEntry {E Γ} : FailureExecution.RuntimePlan → State E Γ → State E Γ → Prop where
  | plain (before) : FrameEntry none before before
  | planned (points) (before checked framed entered : State E Γ)
      (first : (AM.lift (FailureExecution.check (some points))).run before = (.ok (), checked))
      (pushed : (AM.lift (EM.modSt fun s => { s with resource := s.resource.enterFrame points })).run checked = (.ok (), framed))
      (second : (AM.lift (FailureExecution.check (some points))).run framed = (.ok (), entered)) :
      FrameEntry (some points) before entered

theorem frame_origin {E Γ α} (plan) (action : AM E Γ α) before receipt
    (refused : ((AM.frame plan action).run before).1 = .error (.refused receipt)) :
    ∃ entered, FrameEntry plan before entered ∧ (action.run entered).1 = .error (.refused receipt) := by
  cases plan with
  | none => exact ⟨before, .plain before, refused⟩
  | some points =>
    simp only [AM.frame] at refused
    obtain ⟨unit, checked, first, tail⟩ := lift_bind_origin _ _ before receipt refused
    cases unit
    obtain ⟨unit, framed, pushed, tail⟩ := lift_bind_origin _ _ checked receipt tail
    cases unit
    rcases bind_origin _ _ framed receipt tail with child | ⟨result, final, _, impossible⟩
    · have inner := attempt_origin _ framed receipt child
      obtain ⟨unit, entered, second, tail⟩ := lift_bind_origin _ _ framed receipt inner
      cases unit
      rcases bind_origin _ _ entered receipt tail with child | ⟨value, final, _, impossible⟩
      · exact ⟨entered, .planned points before checked framed entered first pushed second, child⟩
      · exact False.elim ((RefusalInvariant.bind (P := fun _ => False) (RefusalInvariant.lift _)
          (fun _ => RefusalInvariant.pure _)) final receipt impossible)
    · exact False.elim ((RefusalInvariant.bind (P := fun _ => False) (RefusalInvariant.lift _)
        (fun _ => by cases result <;> first | exact RefusalInvariant.pure _ | exact RefusalInvariant.halt _)) final receipt impossible)

/-- Actual conditional library calldata construction, before heap/frame entry. -/
def libraryInput {E ps} (G : Glob E) (F : Fr) (n : Nat) (d : Decl)
    (values : Vals E.layout ps) : AM E [] Bytes :=
  if ps.all STy.isValue then do
    let encoded ← AM.lift (encodeVals F n false values.toR)
    pure (G.selector (sigOf E.layout d.name ps) ++ encoded)
  else pure []

/-- Library entry follows the actual preflight, ABI, encoding, heap and frame prefixes. -/
inductive LibraryEdge {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) :
    Config E → Config E → Prop where
  | call {ps} (n : Nat) (F : Fr) (path : List Nat) (calls : List Decl) (d : Decl)
      (values : Vals E.layout ps) (rs : List STy) (before checked encoded marked cleared entered : State E [])
      (input : Bytes) (saved : Nat × Nat × Heap E.layout)
      (preflight : PreflightEntry plan before checked) (depth : ¬ F.depth ≥ 1024)
      (boundary : ¬ (!libraryBoundary ps rs) = true)
      (encoding : (libraryInput G F n d values).run checked = (.ok input, encoded))
      (mark : (AM.lift (Solidity.Source.mark (E := E) (Γ := []))).run encoded = (.ok saved, marked))
      (clear : (AM.lift (EM.modSt fun s => { s with heap := Heap.empty })).run marked = (.ok (), cleared))
      (frame : FrameEntry plan cleared entered) :
      LibraryEdge G program plan (Config.of (n+1) (.library F path calls d values rs) before)
        (Config.of n (.internal { F with cd := input, depth := F.depth + 1 } (ps.all STy.isValue)
          (path ++ [0]) calls d values rs) entered)

theorem LibraryEdge.fuel {E G program plan} {parent child : Config E}
    (edge : LibraryEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

theorem library_origin {E ps} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    n F path calls d (values : Vals E.layout ps) rs before receipt
    (refused : (Config.of (n+1) (.library F path calls d values rs) before).Refused G program plan receipt) :
    ∃ child, LibraryEdge G program plan (Config.of (n+1) (.library F path calls d values rs) before) child ∧
      child.Refused G program plan receipt := by
  change ((LibraryStep.run G F n plan
    (fun p f known decl _ vals result => (family G program plan n).internal f known p calls decl vals result)
    path d values rs).run before).1 = _ at refused
  unfold LibraryStep.run at refused
  obtain ⟨checked, preflight, tail⟩ := preflight_origin _ _ before receipt refused
  simp only [pure_bind] at tail
  split at tail
  · cases tail
  · rename_i depth
    split at tail
    · cases tail
    · rename_i boundary
      split at tail
      · rename_i known
        obtain ⟨raw, encoded, success, tail⟩ := lift_bind_origin _ _ checked receipt tail
        let input := G.selector (sigOf E.layout d.name ps) ++ raw
        have encoding : (libraryInput G F n d values).run checked = (.ok input, encoded) := by
          simp only [libraryInput, known, ↓reduceIte, AM.run_bind, success]
          rfl
        obtain ⟨saved, marked, mark, tail⟩ := lift_bind_origin _ _ encoded receipt tail
        obtain ⟨unit, cleared, clear, tail⟩ := lift_bind_origin _ _ marked receipt tail
        cases unit
        rcases bind_origin _ _ cleared receipt tail with child | ⟨result, final, _, impossible⟩
        · obtain ⟨entered, frame, child⟩ := frame_origin _ _ cleared receipt (attempt_origin _ _ _ child)
          exact ⟨_, .call n F path calls d values rs before checked encoded marked cleared entered
            input saved preflight depth boundary encoding mark clear frame, child⟩
        · apply False.elim
          apply RefusalInvariant.bind (P := fun _ => False) (RefusalInvariant.lift _) _ final receipt impossible
          intro _
          cases result with
          | ok value =>
            exact RefusalInvariant.bind (RefusalInvariant.lift _) (fun _ =>
              RefusalInvariant.bind (RefusalInvariant.lift _) (fun _ =>
                RefusalInvariant.preflight _ (RefusalInvariant.pure _)))
          | error why =>
            cases why <;> first
              | exact RefusalInvariant.halt _
              | exact RefusalInvariant.bind (RefusalInvariant.lift _) (fun _ =>
                  RefusalInvariant.preflight _ (RefusalInvariant.pure _))
      · rename_i known
        let input : Bytes := []
        let encoded := checked
        have encoding : (libraryInput G F n d values).run checked = (.ok input, encoded) := by
          simp only [libraryInput, known, ↓reduceIte]
          rfl
        obtain ⟨saved, marked, mark, tail⟩ := lift_bind_origin _ _ encoded receipt tail
        obtain ⟨unit, cleared, clear, tail⟩ := lift_bind_origin _ _ marked receipt tail
        cases unit
        rcases bind_origin _ _ cleared receipt tail with child | ⟨result, final, _, impossible⟩
        · obtain ⟨entered, frame, child⟩ := frame_origin _ _ cleared receipt (attempt_origin _ _ _ child)
          exact ⟨_, .call n F path calls d values rs before checked encoded marked cleared entered
            input saved preflight depth boundary encoding mark clear frame, child⟩
        · apply False.elim
          apply RefusalInvariant.bind (P := fun _ => False) (RefusalInvariant.lift _) _ final receipt impossible
          intro _
          cases result with
          | ok value =>
            exact RefusalInvariant.bind (RefusalInvariant.lift _) (fun _ =>
              RefusalInvariant.bind (RefusalInvariant.lift _) (fun _ =>
                RefusalInvariant.preflight _ (RefusalInvariant.pure _)))
          | error why =>
            cases why <;> first
              | exact RefusalInvariant.halt _
              | exact RefusalInvariant.bind (RefusalInvariant.lift _) (fun _ =>
                  RefusalInvariant.preflight _ (RefusalInvariant.pure _))

example {E ps} (G : Glob E) (program : Program G.prog) plan n F path calls d
    (values : Vals E.layout ps) rs before receipt
    (refused : (Config.of (n+1) (.library F path calls d values rs) before).Refused G program plan receipt) :
    ∃ child, LibraryEdge G program plan (Config.of (n+1) (.library F path calls d values rs) before) child ∧
      child.fuel = n ∧ child.Refused G program plan receipt := by
  obtain ⟨child, edge, same⟩ := library_origin G program plan n F path calls d values rs before receipt refused
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

/-- Instance entry selects dispatch only after heap clearing and actual frame entry. -/
inductive EntryEdge {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) :
    Config E → Config E → Prop where
  | dispatch (n : Nat) (path : List Nat) (calls : List Decl) (a sender : Address) (value : Word)
      (input : Bytes) (static : Bool) (contract : String) (depth : Nat) (saved : Nat × Nat × Heap E.layout)
      (before cleared entered : State E [])
      (clear : (AM.lift (EM.modSt fun s => { s with heap := Heap.empty })).run before = (.ok (), cleared))
      (frame : FrameEntry plan cleared entered) :
      EntryEdge G program plan (Config.of (n+1) (.entry path calls a sender value input static contract depth saved) before)
        (Config.of n (.dispatch { this := a, sender := sender, value := value, static := static, contract := contract, depth := depth, cd := input } (path ++ [0]) calls input) entered)

theorem EntryEdge.fuel {E G program plan} {parent child : Config E}
    (edge : EntryEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

theorem entry_origin {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    n path calls a sender value input static contract depth saved before receipt
    (refused : (Config.of (n+1) (.entry path calls a sender value input static contract depth saved) before).Refused G program plan receipt) :
    ∃ child, EntryEdge G program plan (Config.of (n+1) (.entry path calls a sender value input static contract depth saved) before) child ∧
      child.Refused G program plan receipt := by
  change ((EntryStep.run plan (fun p f data => (family G program plan n).dispatch f p calls data)
    path a sender value input static contract depth saved).run before).1 = _ at refused
  unfold EntryStep.run at refused
  obtain ⟨unit, cleared, clear, tail⟩ := lift_bind_origin _ _ before receipt refused
  cases unit
  rcases bind_origin _ _ cleared receipt tail with child | ⟨result, final, _, impossible⟩
  · obtain ⟨entered, frame, child⟩ := frame_origin _ _ cleared receipt (attempt_origin _ _ _ child)
    exact ⟨_, .dispatch n path calls a sender value input static contract depth saved before cleared entered clear frame, child⟩
  · apply False.elim
    apply RefusalInvariant.bind (P := fun _ => False) (RefusalInvariant.lift _) _ final receipt impossible
    intro _
    cases result with
    | ok data => exact RefusalInvariant.preflight _ (RefusalInvariant.pure _)
    | error why =>
      cases why <;> first
        | exact RefusalInvariant.halt _
        | exact RefusalInvariant.bind (RefusalInvariant.lift _) (fun _ =>
            RefusalInvariant.preflight _ (RefusalInvariant.pure _))

example {E} (G : Glob E) (program : Program G.prog) plan n path calls a sender value input static contract depth saved before receipt
    (refused : (Config.of (n+1) (.entry path calls a sender value input static contract depth saved) before).Refused G program plan receipt) :
    ∃ child, EntryEdge G program plan (Config.of (n+1) (.entry path calls a sender value input static contract depth saved) before) child ∧
      child.fuel = n ∧ child.Refused G program plan receipt := by
  obtain ⟨child, edge, same⟩ := entry_origin G program plan n path calls a sender value input static contract depth saved before receipt refused
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

/-- Actual plan entry changes the resource cursor; ordinary failure still performs cleanup. -/
example {E} (why : Solidity.Source.Halt) :
    let points : Roadmap.Evm.FailurePoints := { tx := fun _ => .runs 257 none, frame := fun _ => none }
    let before : State E [] := (.nil, St.init E)
    let entered : State E [] := (.nil, { St.init E with resource := FailureExecution.Cursor.empty.enterFrame points })
    FrameEntry (some points) before entered ∧
      (AM.frame (some points) (AM.halt why : AM E [] Unit)).run before =
        (.error (.source why), (.nil, { St.init E with resource :=
          (FailureExecution.Cursor.empty.enterFrame points).leaveFrame })) := by
  exact ⟨.planned _ _ _ _ _ rfl rfl rfl, rfl⟩

/-- Actual library operation reaches the decorated callee after clearing its heap. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let source := FamilyExamples.calleeGlob G
    let frame := { F with depth := 0 }
    let entered := { state with heap := Heap.empty }
    let callee := { frame with depth := 1, cd := G.selector (sigOf E.layout FamilyExamples.calleeDecl.name []) ++ [], checked := true }
    let point : Point E [] := ⟨.items (R := []) (M := false) (k := .body) (FamilyExamples.calleeGuard E) .nil,
      [0, 0, 0], [FamilyExamples.calleeDecl], source, callee, 0, none, none, true⟩
    ((family source (FamilyExamples.calleeProgram G) none 5).library frame [] [] FamilyExamples.calleeDecl
      (.nil : Vals E.layout []) []).run (.nil, state) =
      (.error (.refused ⟨[], point, (.nil, entered), (.nil, entered)⟩), (.nil, entered)) := by
  rfl

/-- At the depth boundary an ordinary library revert occurs without entering a child. -/
example {E} (G : Glob E) (program : Program G.prog) (F : Fr) (state : St E) :
    ((family G program none 8).library { F with depth := 1024 } [] [] FamilyExamples.calleeDecl
      (.nil : Vals E.layout []) []).run (.nil, state) = (.ok (.error []), (.nil, state)) := by
  rfl

/-- Actual recursive lvalue children. Index/key edges retain both base evaluation
and the successful typed projection; mapping keys require a storage reference. -/
inductive LocationEdge {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) :
    Config E → Config E → Prop where
  | arrayBase {Γ l τ σ len} (n : Nat) (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl)
      (a : RExpr E Γ (.array l τ len)) (hl : l ≠ .calldata) (i : RExpr E Γ σ) (hi : σ.isIndex = true) (before : State E Γ) :
      LocationEdge G program plan (Config.of (n+1) (.location F known path calls (.indexArray a hl i hi)) before)
        (Config.of n (.expression F known (path ++ [0]) calls a) before)
  | arrayIndex {Γ l τ σ len} (n : Nat) (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl)
      (a : RExpr E Γ (.array l τ len)) (hl : l ≠ .calldata) (i : RExpr E Γ σ) (hi : σ.isIndex = true)
      (before middle after : State E Γ) (value : RVal E.layout (.array l τ len)) (av : Val E.layout (.array l τ len))
      (base : ((family G program plan n).expression F known (path ++ [0]) calls a).run before = (.ok value, middle))
      (projected : (AM.lift (getV value)).run middle = (.ok av, after)) :
      LocationEdge G program plan (Config.of (n+1) (.location F known path calls (.indexArray a hl i hi)) before)
        (Config.of n (.expression F known (path ++ [1]) calls i) after)
  | mappingBase {Γ τk τv} (n : Nat) (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl)
      (a : RExpr E Γ (.mapping τk τv)) (key : RExpr E Γ τk) (before : State E Γ) :
      LocationEdge G program plan (Config.of (n+1) (.location F known path calls (.indexMapping a key)) before)
        (Config.of n (.expression F known (path ++ [0]) calls a) before)
  | mappingKey {Γ τk τv} (n : Nat) (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl)
      (a : RExpr E Γ (.mapping τk τv)) (key : RExpr E Γ τk) (before middle after : State E Γ)
      (value : RVal E.layout (.mapping τk τv)) (storage : SPath)
      (base : ((family G program plan n).expression F known (path ++ [0]) calls a).run before = (.ok value, middle))
      (projected : (AM.lift (getV value)).run middle = (.ok (.storRef rfl storage), after)) :
      LocationEdge G program plan (Config.of (n+1) (.location F known path calls (.indexMapping a key)) before)
        (Config.of n (.expression F known (path ++ [1]) calls key) after)
  | bytesBase {Γ l σ} (n : Nat) (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl)
      (a : RExpr E Γ (.bytes l)) (hl : l ≠ .calldata) (i : RExpr E Γ σ) (hi : σ.isIndex = true) (before : State E Γ) :
      LocationEdge G program plan (Config.of (n+1) (.location F known path calls (.indexBytes a hl i hi)) before)
        (Config.of n (.expression F known (path ++ [0]) calls a) before)
  | bytesIndex {Γ l σ} (n : Nat) (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl)
      (a : RExpr E Γ (.bytes l)) (hl : l ≠ .calldata) (i : RExpr E Γ σ) (hi : σ.isIndex = true)
      (before middle after : State E Γ) (value : RVal E.layout (.bytes l)) (av : Val E.layout (.bytes l))
      (base : ((family G program plan n).expression F known (path ++ [0]) calls a).run before = (.ok value, middle))
      (projected : (AM.lift (getV value)).run middle = (.ok av, after)) :
      LocationEdge G program plan (Config.of (n+1) (.location F known path calls (.indexBytes a hl i hi)) before)
        (Config.of n (.expression F known (path ++ [1]) calls i) after)
  | memberBase {Γ l dn τ} (n : Nat) (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl)
      (a : RExpr E Γ (.struct l dn)) (hl : l ≠ .calldata) (i : Nat) (field : E.fieldTy? dn l i = some τ) (before : State E Γ) :
      LocationEdge G program plan (Config.of (n+1) (.location F known path calls (.member a hl i field)) before)
        (Config.of n (.expression F known (path ++ [0]) calls a) before)

theorem LocationEdge.fuel {E G program plan} {parent child : Config E}
    (edge : LocationEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

/-- Every actual location refusal comes from a selected recursive expression.
Primitive projection, index/key conversion and validation failures stay ordinary. -/
theorem location_origin {E Γ τ} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    n F known path calls (loc : RLVal E Γ τ) before receipt
    (refused : (Config.of (n+1) (.location F known path calls loc) before).Refused G program plan receipt) :
    ∃ child, LocationEdge G program plan (Config.of (n+1) (.location F known path calls loc) before) child ∧
      child.Refused G program plan receipt := by
  change ((ArgumentStep.location F n ((family G program plan n).arguments F known calls) path loc).run before).1 = _ at refused
  cases loc <;> simp only [ArgumentStep.location, Family.arguments] at refused
  case «local» => cases refused
  case state => cases refused
  case indexArray =>
    rename_i l σ len hl i hi a
    rcases bind_origin _ _ before receipt refused with child | ⟨value, middle, base, tail⟩
    · exact ⟨_, .arrayBase n F known path calls a hl i hi before, child⟩
    · obtain ⟨av, after, projected, tail⟩ := lift_bind_origin _ _ middle receipt tail
      rcases bind_origin _ _ after receipt tail with child | ⟨index, final, _, impossible⟩
      · exact ⟨_, .arrayIndex n F known path calls a hl i hi before middle after value av base projected, child⟩
      · exact False.elim ((RefusalInvariant.bind (P := fun _ => False) (RefusalInvariant.lift _)
          (fun _ => RefusalInvariant.lift _)) final receipt impossible)
  case indexMapping =>
    rename_i τk key a
    rcases bind_origin _ _ before receipt refused with child | ⟨value, middle, base, tail⟩
    · exact ⟨_, .mappingBase n F known path calls a key before, child⟩
    · obtain ⟨av, after, projected, tail⟩ := lift_bind_origin _ _ middle receipt tail
      cases av <;> try cases tail
      case storRef storage h =>
        rcases bind_origin _ _ after receipt tail with child | ⟨keyValue, final, _, impossible⟩
        · exact ⟨_, .mappingKey n F known path calls a key before middle after value storage base projected, child⟩
        · exact False.elim ((RefusalInvariant.bind (P := fun _ => False) (RefusalInvariant.lift _)
            (fun _ => RefusalInvariant.pure _)) final receipt impossible)
  case indexBytes a hl i hi =>
    rcases bind_origin _ _ before receipt refused with child | ⟨value, middle, base, tail⟩
    · exact ⟨_, .bytesBase n F known path calls a hl i hi before, child⟩
    · obtain ⟨av, after, projected, tail⟩ := lift_bind_origin _ _ middle receipt tail
      rcases bind_origin _ _ after receipt tail with child | ⟨index, final, _, impossible⟩
      · exact ⟨_, .bytesIndex n F known path calls a hl i hi before middle after value av base projected, child⟩
      · apply False.elim
        apply RefusalInvariant.bind (P := fun _ => False) (RefusalInvariant.lift _) _ final receipt impossible
        intro k
        cases av <;> simp only [] <;> first
          | exact RefusalInvariant.pure _
          | exact RefusalInvariant.halt _
          | (intro state refusal h
             obtain ⟨len, after, _, h⟩ := lift_bind_origin _ _ state refusal h
             split at h
             · cases h
             · exact RefusalInvariant.lift (P := fun _ => False) _ after refusal h)
  case member a hl i field =>
    rcases bind_origin _ _ before receipt refused with child | ⟨value, middle, _, tail⟩
    · exact ⟨_, .memberBase n F known path calls a hl i field before, child⟩
    · apply False.elim
      apply RefusalInvariant.bind (P := fun _ => False) (RefusalInvariant.lift _) _ middle receipt tail
      intro av
      cases av <;> first | exact RefusalInvariant.pure _ | exact RefusalInvariant.halt _

example {E Γ τ} (G : Glob E) (program : Program G.prog) plan n F known path calls (loc : RLVal E Γ τ) before receipt
    (refused : (Config.of (n+1) (.location F known path calls loc) before).Refused G program plan receipt) :
    ∃ child, LocationEdge G program plan (Config.of (n+1) (.location F known path calls loc) before) child ∧
      child.fuel = n ∧ child.Refused G program plan receipt := by
  obtain ⟨child, edge, same⟩ := location_origin G program plan n F known path calls loc before receipt refused
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

/-- The selected byte index sees the base assignment's changed local reference. -/
example {E} (G : Glob E) (program : Program G.prog) (F : Fr) (state : St E) :
    let base : RExpr E [.bytes .memory, .bytes .memory] (.bytes .memory) :=
      .assign (.local .here) (.local (.there .here))
    let index : RExpr E [.bytes .memory, .bytes .memory] (.rational (Q.ofInt 0)) := .const (Q.ofInt 0)
    let before : State E [.bytes .memory, .bytes .memory] :=
      (.cons (.memRef rfl 0) (.cons (.memRef rfl 1) .nil), state)
    let after : State E [.bytes .memory, .bytes .memory] :=
      (.cons (.memRef rfl 1) (.cons (.memRef rfl 1) .nil), state)
    LocationEdge G program none
      (Config.of 9 (.location F true [] [] (.indexBytes base (by decide) index zero_isIndex)) before)
      (Config.of 8 (.expression F true [1] [] index) after) ∧
    ((family G program none 9).location F true [] [] (.indexBytes base (by decide) index zero_isIndex)).run before =
      (.ok (.memByte 1 0), after) := by
  refine ⟨.bytesIndex 8 F true [] [] _ (by decide) _ zero_isIndex _
    (.cons (.memRef rfl 1) (.cons (.memRef rfl 1) .nil), state) _
    (.val (.memRef rfl 1)) (.memRef rfl 1) ?_ ?_, ?_⟩ <;> rfl

/-- Insufficient predecessor fuel stops before projection or index selection. -/
example {E} (G : Glob E) (program : Program G.prog) plan (F : Fr) (state : State E [.bytes .memory]) :
    ((family G program plan 1).location F false [] []
      (.indexBytes (.local .here) (by decide) (.const (Q.ofInt 0)) zero_isIndex)).run state =
      (.error (.source .timeout), state) := by rfl

/-- An ordinary base failure prevents the index from running and stays stuck. -/
example {E} (G : Glob E) (program : Program G.prog) (F : Fr) (state : State E [.bytes .memory]) :
    let base : RExpr E [.bytes .memory] (.bytes .memory) :=
      .cond (.unary .neg (.bool true)) (.local .here) (.local .here)
    ((family G program none 8).location F true [] []
      (.indexBytes base (by decide) (.const (Q.ofInt 0)) zero_isIndex)).run state =
      (.error (.source (.stuck "boolean unary")), state) := by rfl

/-- Actual balance check or transfer preceding a known-instance entry. -/
def addressTransfer {E} (F : Fr) (a : Address) (value : Word) : AM E [] Bool :=
  if a = F.this then AM.lift (do pure (decide (value.val ≤ ((← EM.st).ex.world.accounts a).balance)))
  else AM.lift (do
    match (← EM.st).ex.transfer F.this a value with
    | some ex' => EM.modSt fun s => { s with ex := ex' }; pure true
    | none => pure false)

/-- Address-call edges retain the successful preflight, lookup, mark and value
handling before the child. Unknown instances emit the call before environment entry. -/
inductive AddressEdge {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) :
    Config E → Config E → Prop where
  | instance (n F path calls a value input static contract saved)
      (before checked looked marked entered : State E [])
      (preflight : PreflightEntry plan before checked)
      (depth : ¬ F.depth ≥ 1024) (allowed : ¬ (F.static && value.val ≠ 0))
      (lookup : (AM.lift (instanceAt G a)).run checked = (.ok (some contract), looked))
      (mark : (AM.lift mark).run looked = (.ok saved, marked))
      (transfer : (addressTransfer F a value).run marked = (.ok true, entered)) :
      AddressEdge G program plan (Config.of (n+1) (.address F path calls a value input static) before)
        (Config.of n (.entry (path ++ [0]) calls a F.this value input (static || F.static) contract (F.depth+1) saved) entered)
  | environment (n F path calls a value input static saved)
      (before checked looked marked debited entered : State E [])
      (preflight : PreflightEntry plan before checked)
      (depth : ¬ F.depth ≥ 1024) (allowed : ¬ (F.static && value.val ≠ 0))
      (lookup : (AM.lift (instanceAt G a)).run checked = (.ok none, looked))
      (mark : (AM.lift mark).run looked = (.ok saved, marked))
      (debit : (value.val = 0 ∧ debited = marked) ∨
        (value.val ≠ 0 ∧ (AM.lift (debit F.this value)).run marked = (.ok true, debited)))
      (event : (AM.lift (emitEvent (plan := plan) (.call a value input (static || F.static)))).run debited = (.ok (), entered)) :
      AddressEdge G program plan (Config.of (n+1) (.address F path calls a value input static) before)
        (Config.of n (.environment (path ++ [1]) calls (F.depth+1) (static || F.static)) entered)

theorem AddressEdge.fuel {E G program plan} {parent child : Config E}
    (edge : AddressEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

/-- Refusal follows one actual recursive exit; balance, depth, static and event
failures retain their ordinary classification and cannot manufacture a receipt. -/
theorem address_call_origin {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    n F path calls a value input static before receipt
    (refused : (Config.of (n+1) (.address F path calls a value input static) before).Refused G program plan receipt) :
    ∃ child, AddressEdge G program plan (Config.of (n+1) (.address F path calls a value input static) before) child ∧
      child.Refused G program plan receipt := by
  change ((AddressStep.run G F plan ((family G program plan n).addressCalls calls)
    path a value input static).run before).1 = _ at refused
  unfold AddressStep.run at refused
  obtain ⟨checked, preflight, tail⟩ := preflight_origin _ _ before receipt refused
  by_cases allowed : (F.static && value.val ≠ 0)
  · simp only [allowed, ↓reduceIte] at tail; cases tail
  · simp only [allowed, ↓reduceIte, pure_bind] at tail
    by_cases depth : F.depth ≥ 1024
    · simp only [depth, ↓reduceIte] at tail; cases tail
    · simp only [depth, ↓reduceIte, pure_bind] at tail
      obtain ⟨found, looked, lookup, tail⟩ := lift_bind_origin _ _ checked receipt tail
      cases found with
      | some contract =>
        obtain ⟨saved, marked, mark, tail⟩ := lift_bind_origin _ _ looked receipt tail
        have transferred : ((addressTransfer F a value >>= fun ok =>
            if !ok then pure (.revert []) else
              (family G program plan n).entry (path ++ [0]) calls a F.this value input
                (static || F.static) contract (F.depth+1) saved).run marked).1 = .error (.refused receipt) := by
          by_cases same : a = F.this <;> simpa only [addressTransfer, same, ↓reduceIte] using tail
        rcases bind_origin _ _ marked receipt transferred with impossible | ⟨ok, entered, transfer, tail⟩
        · exact False.elim (by
            change ((addressTransfer F a value).run marked).1 = _ at impossible
            unfold addressTransfer at impossible
            split at impossible <;> exact RefusalInvariant.lift (P := fun _ => False) _ marked receipt impossible)
        · cases ok with
          | false => cases tail
          | true => exact ⟨_, .instance n F path calls a value input static contract saved
              before checked looked marked entered preflight depth allowed lookup mark transfer, tail⟩
      | none =>
        obtain ⟨saved, marked, mark, tail⟩ := lift_bind_origin _ _ looked receipt tail
        have finish : ∀ debited, ((value.val = 0 ∧ debited = marked) ∨
            (value.val ≠ 0 ∧ (AM.lift (debit F.this value)).run marked = (.ok true, debited))) →
            ∀ (tail : ((do
              AM.lift (emitEvent (plan := plan) (.call a value input (static || F.static)))
              let o ← (family G program plan n).environment (path ++ [1]) calls (F.depth+1) (static || F.static)
              match o with
              | .revert _ => do AM.lift (rollbackTo saved); pure o
              | .success _ => pure o).run debited).1 = .error (.refused receipt)),
            ∃ child, AddressEdge G program plan (Config.of (n+1) (.address F path calls a value input static) before) child ∧
              child.Refused G program plan receipt := by
          intro debited debit tail
          obtain ⟨unit, entered, event, tail⟩ := lift_bind_origin _ _ debited receipt tail
          cases unit
          rcases bind_origin _ _ entered receipt tail with child | ⟨out, final, _, impossible⟩
          · exact ⟨_, .environment n F path calls a value input static saved before checked looked marked debited entered
              preflight depth allowed lookup mark debit event, child⟩
          · exact False.elim ((by
              cases out
              · exact RefusalInvariant.pure _
              · exact RefusalInvariant.bind (RefusalInvariant.lift _) (fun _ => RefusalInvariant.pure _)
              : RefusalInvariant (fun _ => False) _) final receipt impossible)
        by_cases nonzero : value.val ≠ 0
        · rw [if_pos nonzero] at tail
          obtain ⟨ok, debited, debit, tail⟩ := lift_bind_origin _ _ marked receipt tail
          cases ok with
          | false => cases tail
          | true => exact finish debited (.inr ⟨nonzero, debit⟩) tail
        · simp only [nonzero, ↓reduceIte, pure_bind] at tail
          exact finish marked (.inl ⟨by simpa using nonzero, rfl⟩) tail

example {E} (G : Glob E) (program : Program G.prog) plan n F path calls a value input static before receipt
    (refused : (Config.of (n+1) (.address F path calls a value input static) before).Refused G program plan receipt) :
    ∃ child, AddressEdge G program plan (Config.of (n+1) (.address F path calls a value input static) before) child ∧
      child.fuel = n ∧ child.Refused G program plan receipt := by
  obtain ⟨child, edge, same⟩ := address_call_origin G program plan n F path calls a value input static before receipt refused
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

/-- The selected unknown-instance child starts after exactly the call event. -/
example {E} (G : Glob E) (F : Fr) (a : Address) :
    let source := { G with callee := fun _ => .answer (.success [0xAA]) }
    let frame := { F with depth := 0, static := false }
    let initial : State E [] := (.nil, St.init E)
    let emitted : State E [] := (.nil, { St.init E with events := [.call a ⟨0, by decide⟩ [] false] })
    let parent := Config.of 2 (.address frame [] [] a ⟨0, by decide⟩ [] false) initial
    AddressEdge source (Program.legacy source.prog) none parent
      (Config.of 1 (.environment [1] [] 1 false) emitted) ∧
    parent.run source (Program.legacy source.prog) none =
      (.ok (.success [0xAA]), (.nil, { St.init E with events :=
        [.call a ⟨0, by decide⟩ [] false, .answer (.success [0xAA]) none] })) := by
  refine ⟨.environment 1 _ [] [] a ⟨0, by decide⟩ [] false (0, 0, Heap.empty)
    (.nil, St.init E) (.nil, St.init E) (.nil, St.init E) (.nil, St.init E) (.nil, St.init E)
    (.nil, { St.init E with events := [.call a ⟨0, by decide⟩ [] false] })
    (.plain _) (by simp) (by simp) rfl rfl (.inl ⟨rfl, rfl⟩) rfl, ?_⟩
  rfl

/-- One step emits the call, then predecessor timeout retains that event. -/
example {E} (G : Glob E) (program : Program G.prog) (F : Fr) (a : Address) :
    ((family G program none 1).address { F with depth := 0, static := false } [] [] a ⟨0, by decide⟩ [] false).run
      (.nil, St.init E) =
      (.error (.source .timeout), (.nil, { St.init E with events := [.call a ⟨0, by decide⟩ [] false] })) := by rfl

/-- In a non-static frame, depth rejection is a returned revert, before lookup or event emission. -/
example {E} (G : Glob E) (program : Program G.prog) n (F : Fr) a value input static (state : State E []) :
    ((family G program none (n+1)).address { F with depth := 1024, static := false } [] [] a value input static).run state =
      (.ok (.revert []), state) := by rfl

/-- Static value rejection is an ordinary halted revert, not a returned outcome. -/
example {E} (G : Glob E) (program : Program G.prog) n (F : Fr) a input static (state : State E []) :
    ((family G program none (n+1)).address { F with depth := 0, static := true } [] [] a ⟨1, by decide⟩ input static).run state =
      (.error (.source (.revert [])), state) := by rfl

/-- Insufficient funds prevent an unknown-instance call event. -/
example {E} (G : Glob E) (program : Program G.prog) n (F : Fr) a input static :
    ((family G program none (n+1)).address { F with depth := 0, static := false } [] [] a ⟨1, by decide⟩ input static).run
      (.nil, St.init E) = (.ok (.revert []), (.nil, St.init E)) := by rfl

/-- Actual reentry attempt before the environment emits its reentered event. -/
def environmentAttempt {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n : Nat) (path : List Nat) (calls : List Decl) (depth : Nat) (pstatic : Bool)
    (target sender : Address) (value : Word) (input : Bytes) (static : Bool) : AM E [] Outcome := do
  if depth ≥ 1024 || (pstatic && value.val ≠ 0) then pure (.revert []) else
    match ← AM.lift (instanceAt G target) with
    | some contract => do
      let saved ← AM.lift mark
      AM.lift (credit target value)
      (family G program plan n).entry (path ++ [1]) calls target sender value input (static || pstatic) contract (depth+1) saved
    | none => pure (.revert [])

/-- The strategy reads the actual starting trace. Every edge records event and
funds operations in order; a later continuation also retains the reentry result. -/
inductive EnvironmentEdge {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) :
    Config E → Config E → Prop where
  | credit (n path calls depth pstatic target value found)
      (before read emitted looked entered : State E []) (snapshot : St E)
      (readState : (AM.lift EM.st).run before = (.ok snapshot, read))
      (choice : G.callee snapshot.events = .credit target value)
      (event : (AM.lift (emitEvent (plan := plan) (.credit target value))).run read = (.ok (), emitted))
      (lookup : (AM.lift (instanceAt G target)).run emitted = (.ok found, looked))
      (funds : ((if found.isSome then AM.lift (credit target value) else pure ()) : AM E [] Unit).run looked = (.ok (), entered)) :
      EnvironmentEdge G program plan (Config.of (n+1) (.environment path calls depth pstatic) before)
        (Config.of n (.environment (path ++ [0]) calls depth pstatic) entered)
  | entry (n path calls depth pstatic target sender value input static contract saved)
      (before read emitted looked marked entered : State E []) (snapshot : St E)
      (readState : (AM.lift EM.st).run before = (.ok snapshot, read))
      (choice : G.callee snapshot.events = .reenter target sender value input static)
      (event : (AM.lift (emitEvent (plan := plan) (.reenter target sender value input static))).run read = (.ok (), emitted))
      (allowed : ¬ (depth ≥ 1024 || (pstatic && value.val ≠ 0)))
      (lookup : (AM.lift (instanceAt G target)).run emitted = (.ok (some contract), looked))
      (mark : (AM.lift Solidity.Source.mark).run looked = (.ok saved, marked))
      (funds : (AM.lift (credit target value)).run marked = (.ok (), entered)) :
      EnvironmentEdge G program plan (Config.of (n+1) (.environment path calls depth pstatic) before)
        (Config.of n (.entry (path ++ [1]) calls target sender value input (static || pstatic) contract (depth+1) saved) entered)
  | reentered (n path calls depth pstatic target sender value input static out)
      (before read emitted returned entered : State E []) (snapshot : St E)
      (readState : (AM.lift EM.st).run before = (.ok snapshot, read))
      (choice : G.callee snapshot.events = .reenter target sender value input static)
      (event : (AM.lift (emitEvent (plan := plan) (.reenter target sender value input static))).run read = (.ok (), emitted))
      (attempt : (environmentAttempt G program plan n path calls depth pstatic target sender value input static).run emitted = (.ok out, returned))
      (answer : (AM.lift (emitEvent (plan := plan) (.reentered out))).run returned = (.ok (), entered)) :
      EnvironmentEdge G program plan (Config.of (n+1) (.environment path calls depth pstatic) before)
        (Config.of n (.environment (path ++ [2]) calls depth pstatic) entered)

theorem EnvironmentEdge.fuel {E G program plan} {parent child : Config E}
    (edge : EnvironmentEdge G program plan parent child) : child.fuel + 1 = parent.fuel := by
  cases edge <;> rfl

/-- Answers and primitive failures cannot originate refusal. Credit, entered
reentry and post-reentry continuation exhaust the actual recursive exits. -/
theorem environment_origin {E} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    n path calls depth pstatic before receipt
    (refused : (Config.of (n+1) (.environment path calls depth pstatic) before).Refused G program plan receipt) :
    ∃ child, EnvironmentEdge G program plan (Config.of (n+1) (.environment path calls depth pstatic) before) child ∧
      child.Refused G program plan receipt := by
  change ((EnvironmentStep.run G plan ((family G program plan n).addressCalls calls) path depth pstatic).run before).1 = _ at refused
  unfold EnvironmentStep.run at refused
  obtain ⟨snapshot, read, readState, tail⟩ := lift_bind_origin _ _ before receipt refused
  cases choice : G.callee snapshot.events with
  | answer out =>
    simp only [choice] at tail
    exact False.elim ((RefusalInvariant.bind (P := fun _ => False) (RefusalInvariant.lift _)
      (fun _ => RefusalInvariant.pure _)) read receipt tail)
  | credit target value =>
    simp only [choice] at tail
    obtain ⟨unit, emitted, event, tail⟩ := lift_bind_origin _ _ read receipt tail
    cases unit
    obtain ⟨found, looked, lookup, tail⟩ := lift_bind_origin _ _ emitted receipt tail
    have joined : (((if found.isSome then AM.lift (credit target value) else pure ()) >>= fun _ =>
        (family G program plan n).environment (path ++ [0]) calls depth pstatic).run looked).1 = .error (.refused receipt) := by
      cases found <;> exact tail
    rcases bind_origin _ _ looked receipt joined with impossible | ⟨unit, entered, funds, child⟩
    · exact False.elim (by
        split at impossible
        · exact RefusalInvariant.lift (P := fun _ => False) _ looked receipt impossible
        · cases impossible)
    · cases unit
      exact ⟨_, .credit n path calls depth pstatic target value found before read emitted looked entered snapshot
        readState choice event lookup funds, child⟩
  | reenter target sender value input static =>
    simp only [choice] at tail
    obtain ⟨unit, emitted, event, tail⟩ := lift_bind_origin _ _ read receipt tail
    cases unit
    have joined : ((environmentAttempt G program plan n path calls depth pstatic target sender value input static >>= fun out => do
        AM.lift (emitEvent (plan := plan) (.reentered out))
        (family G program plan n).environment (path ++ [2]) calls depth pstatic).run emitted).1 = .error (.refused receipt) := by
      have normalize : ∀ (next : Outcome → AM E [] Outcome),
          (environmentAttempt G program plan n path calls depth pstatic target sender value input static >>= next) =
          (if depth ≥ 1024 || (pstatic && value.val ≠ 0) then (pure (.revert []) >>= next) else do
            match ← AM.lift (instanceAt G target) with
            | some contract => do
              let saved ← AM.lift mark
              AM.lift (credit target value)
              let out ← (family G program plan n).entry (path ++ [1]) calls target sender value input (static || pstatic) contract (depth+1) saved
              next out
            | none => pure (.revert []) >>= next) := by
        intro next
        unfold environmentAttempt
        split
        · rfl
        · simp only [bind_assoc]
          apply same_bind
          intro found
          cases found <;> simp only [bind_assoc]
      rw [normalize]
      exact tail
    rcases bind_origin _ _ emitted receipt joined with child | ⟨out, returned, attempt, tail⟩
    · change ((environmentAttempt G program plan n path calls depth pstatic target sender value input static).run emitted).1 = _ at child
      unfold environmentAttempt at child
      split at child
      · cases child
      · rename_i allowed
        obtain ⟨found, looked, lookup, child⟩ := lift_bind_origin _ _ emitted receipt child
        cases found with
        | none => cases child
        | some contract =>
          obtain ⟨saved, marked, mark, child⟩ := lift_bind_origin _ _ looked receipt child
          obtain ⟨unit, entered, funds, child⟩ := lift_bind_origin _ _ marked receipt child
          cases unit
          exact ⟨_, .entry n path calls depth pstatic target sender value input static contract saved
            before read emitted looked marked entered snapshot readState choice event allowed lookup mark funds, child⟩
    · obtain ⟨unit, entered, answer, child⟩ := lift_bind_origin _ _ returned receipt tail
      cases unit
      exact ⟨_, .reentered n path calls depth pstatic target sender value input static out
        before read emitted returned entered snapshot readState choice event attempt answer, child⟩

example {E} (G : Glob E) (program : Program G.prog) plan n path calls depth pstatic before receipt
    (refused : (Config.of (n+1) (.environment path calls depth pstatic) before).Refused G program plan receipt) :
    ∃ child, EnvironmentEdge G program plan (Config.of (n+1) (.environment path calls depth pstatic) before) child ∧
      child.fuel = n ∧ child.Refused G program plan receipt := by
  obtain ⟨child, edge, same⟩ := environment_origin G program plan n path calls depth pstatic before receipt refused
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

/-- Credit to an unknown account still emits credit before selecting continuation. -/
example {E} (G : Glob E) (a : Address) :
    let source := { G with callee := fun events => if events.isEmpty then .credit a ⟨0, by decide⟩ else .answer (.success []) }
    let emitted : State E [] := (.nil, { St.init E with events := [.credit a ⟨0, by decide⟩] })
    let parent := Config.of 2 (.environment [] [] 0 false) (.nil, St.init E)
    EnvironmentEdge source (Program.legacy source.prog) none parent
      (Config.of 1 (.environment [0] [] 0 false) emitted) ∧
    parent.run source (Program.legacy source.prog) none =
      (.ok (.success []), (.nil, { St.init E with events := [.credit a ⟨0, by decide⟩, .answer (.success []) none] })) := by
  refine ⟨.credit 1 [] [] 0 false a ⟨0, by decide⟩ none
    (.nil, St.init E) (.nil, St.init E)
    (.nil, { St.init E with events := [.credit a ⟨0, by decide⟩] })
    (.nil, { St.init E with events := [.credit a ⟨0, by decide⟩] })
    (.nil, { St.init E with events := [.credit a ⟨0, by decide⟩] }) (St.init E)
    rfl rfl rfl rfl rfl, ?_⟩
  rfl

/-- Reentry to an unknown account returns revert, then emits reentered before
continuation. It is not assumption refusal or an ordinary halted revert. -/
example {E} (G : Glob E) (target sender : Address) :
    let source := { G with callee := fun events => if events.isEmpty then .reenter target sender ⟨0, by decide⟩ [] false else .answer (.success []) }
    let first := .reenter target sender ⟨0, by decide⟩ [] false
    let parent := Config.of 2 (.environment [] [] 0 false) (.nil, St.init E)
    EnvironmentEdge source (Program.legacy source.prog) none parent
      (Config.of 1 (.environment [2] [] 0 false) (.nil, { St.init E with events := [first, .reentered (.revert [])] })) ∧
    parent.run source (Program.legacy source.prog) none =
      (.ok (.success []), (.nil, { St.init E with events := [first, .reentered (.revert []), .answer (.success []) none] })) := by
  refine ⟨.reentered 1 [] [] 0 false target sender ⟨0, by decide⟩ [] false (.revert [])
    (.nil, St.init E) (.nil, St.init E)
    (.nil, { St.init E with events := [.reenter target sender ⟨0, by decide⟩ [] false] })
    (.nil, { St.init E with events := [.reenter target sender ⟨0, by decide⟩ [] false] })
    (.nil, { St.init E with events := [.reenter target sender ⟨0, by decide⟩ [] false, .reentered (.revert [])] })
    (St.init E) rfl rfl rfl rfl rfl, ?_⟩
  rfl

/-- Finite traversal records actual refusal with one fixed receipt at every
visited configuration. The edge relation is supplied by the aggregate assembly. -/
inductive RefusalPath {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (edge : Config E → Config E → Prop)
    (receipt : Refusal E) : Nat → Config E → Config E → Prop where
  | nil (node : Config E) (refused : node.Refused G program plan receipt) :
      RefusalPath G program plan edge receipt 0 node node
  | cons {count parent child terminal}
      (refused : parent.Refused G program plan receipt) (selected : edge parent child)
      (rest : RefusalPath G program plan edge receipt count child terminal) :
      RefusalPath G program plan edge receipt (count+1) parent terminal

namespace RefusalPath
variable {E} {G : Glob E} {program : Program G.prog} {plan}
  {edge : Config E → Config E → Prop} {receipt : Refusal E}
  {count : Nat} {root terminal : Config E}

theorem root_refused (path : RefusalPath G program plan edge receipt count root terminal) :
    root.Refused G program plan receipt := by
  cases path with
  | nil _ refused => exact refused
  | cons refused _ _ => exact refused

theorem terminal_refused (path : RefusalPath G program plan edge receipt count root terminal) :
    terminal.Refused G program plan receipt := by
  induction path with
  | nil _ refused => exact refused
  | cons _ _ _ ih => exact ih

theorem fuel (step : ∀ {parent child}, edge parent child → child.fuel + 1 = parent.fuel)
    (path : RefusalPath G program plan edge receipt count root terminal) :
    count + terminal.fuel = root.fuel := by
  induction path with
  | nil => simp
  | cons _ selected _ ih => have smaller := step selected; omega

theorem length_lt (step : ∀ {parent child}, edge parent child → child.fuel + 1 = parent.fuel)
    (path : RefusalPath G program plan edge receipt count root terminal) : count < root.fuel := by
  have accounting := path.fuel step
  have positive := Config.refused_positive G program plan terminal receipt path.terminal_refused
  omega

theorem append {more : Nat} {last : Config E}
    (first : RefusalPath G program plan edge receipt count root terminal)
    (later : RefusalPath G program plan edge receipt more terminal last) :
    RefusalPath G program plan edge receipt (count + more) root last := by
  induction first with
  | nil => simpa using later
  | cons refused selected _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using RefusalPath.cons refused selected (ih later)

end RefusalPath

/-- Generic proof composition only: concrete Source completeness must discharge
both hypotheses for every invocation. Neither is an admission condition on a
program, and this lemma alone does not establish whole-family provenance. -/
theorem finite_refusal_descent {E} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (edge : Config E → Config E → Prop)
    (receipt : Refusal E)
    (step : ∀ {parent child}, edge parent child → child.fuel + 1 = parent.fuel)
    (decompose : ∀ root, root.Refused G program plan receipt →
      Leaf G program plan root receipt ∨
        ∃ child, edge root child ∧ child.Refused G program plan receipt)
    (root : Config E) (refused : root.Refused G program plan receipt) :
    ∃ count terminal, RefusalPath G program plan edge receipt count root terminal ∧
      Leaf G program plan terminal receipt := by
  have descend : ∀ n, ∀ node : Config E, node.fuel = n → node.Refused G program plan receipt →
      ∃ count terminal, RefusalPath G program plan edge receipt count node terminal ∧
        Leaf G program plan terminal receipt := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro node same reached
      rcases decompose node reached with leaf | ⟨child, selected, childRefused⟩
      · exact ⟨0, node, .nil node reached, leaf⟩
      · have smaller : child.fuel < n := by have accounting := step selected; omega
        obtain ⟨count, terminal, rest, leaf⟩ := ih child.fuel smaller child rfl childRefused
        exact ⟨count+1, terminal, .cons reached selected rest, leaf⟩
  exact descend root.fuel root rfl refused

/-- Actual assignment-to-assumption traversal uses the selected changed locals.
This concrete one-edge consumer does not assume global decomposition. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let first : Stmt E [] false .body [.bool] [.bool] := .legacy (.expr (.assign (.local .here) (.bool false)))
    let guard : Guard E [.bool] := ⟨"after-assignment", .local .here⟩
    let rest : Items E [] false .body [.bool] [.bool] := .assume guard .nil
    let child := Config.of 8 (.items F true [1] [] 0 none rest (.cons (.bool false) .nil)) (.nil, state)
    let root := Config.of 9 (.items F true [] [] 0 none (.stmt first rest) (.cons (.bool true) .nil)) (.nil, state)
    let receipt : Refusal E := ⟨[.bool], point G none F true 0 none [1] []
      (.items guard (.nil : Items E [] false .body [.bool] [.bool])),
      (.cons (.bool false) .nil, state), (.cons (.bool false) .nil, state)⟩
    RefusalPath G (Program.legacy G.prog) none (ItemsEdge G (Program.legacy G.prog) none) receipt 1 root child ∧
      Leaf G (Program.legacy G.prog) none child receipt := by
  have selected := Examples.mutation_then_leaf G F state
  exact ⟨.cons (by rfl) selected.1 (.nil _ selected.2.refused), selected.2⟩

end Solidity.Source.AssumptionV2.Traversal
