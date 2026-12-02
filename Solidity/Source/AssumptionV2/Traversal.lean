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

end Solidity.Source.AssumptionV2.Traversal
