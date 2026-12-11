import Solidity.Syntax.Elab.CallOutput
import Solidity.Syntax.Elab.MeasureV2
import Solidity.Syntax.Elab.MeasureV3.Narrow

/-!
Closing infrastructure for callbacks whose recursive sites carry descent proofs.
The body receives only calls below its current entry and reader. No synthetic
failure is inserted at an inaccessible call. A concrete functional must still
supply this body and prove its whole-action correspondence; this module does
not establish that correspondence for the modified public elaborator.
-/
namespace Solidity.ModifiedCallbackClosureV2

variable {ι : Type} {β : ι → Type} {α : Type}
  [WellFoundedRelation α]

/-- The complete action after supplying the reader, before either state layer. -/
abbrev Action (i : ι) :=
  StateT (ECtx × Nat) (StateT CallMemo (Except String)) (β i)

/-- A recursive body with an explicit descent witness at every callback site.
Readers may change at a site; contexts, counters and memo states stay in the
returned action, rather than being abstracted by a success-only relation. -/
abbrev Body (μ : ι → ElabScope → α) :=
  (i : ι) → (sc : ElabScope) →
    ((j : ι) → (sc' : ElabScope) →
      WellFoundedRelation.rel (μ j sc') (μ i sc) → Action (β := β) j) →
    Action (β := β) i

/-- Run a certified body recursively, with no cutoff or fallback action. -/
def closeAt (μ : ι → ElabScope → α) (body : Body (β := β) μ)
    (i : ι) (sc : ElabScope) : Action (β := β) i :=
  body i sc (fun j sc' _h => closeAt μ body j sc')
termination_by μ i sc

/-- The recursive callback family exposed as full elaborator actions. -/
def close (μ : ι → ElabScope → α) (body : Body (β := β) μ) :
    ElabV2.Knot ι β := fun i sc => closeAt μ body i sc

/-- Apply the same body to a supplied callback family. The proof argument
controls which sites the body can request, and does not change their actions. -/
def applyBody (μ : ι → ElabScope → α) (body : Body (β := β) μ)
    (k : ElabV2.Knot ι β) : ElabV2.Knot ι β :=
  fun i sc => body i sc (fun j sc' _ => (k j).run sc')

/-- The certified body closes unconditionally at the level of entire actions. -/
theorem close_eq (μ : ι → ElabScope → α) (body : Body (β := β) μ) :
    close μ body = applyBody μ body (close μ body) := by
  funext i sc
  change closeAt μ body i sc = _
  rw [closeAt]
  rfl

/-- Transport the recursive equation to an independently defined functional.
Its whole-action representation is a separate, concrete proof obligation. -/
theorem close_eq_of_representation (μ : ι → ElabScope → α)
    (body : Body (β := β) μ) (F : ElabV2.Knot ι β → ElabV2.Knot ι β)
    (represents : ∀ k, applyBody μ body k = F k) :
    close μ body = F (close μ body) :=
  (close_eq μ body).trans (represents (close μ body))

/-- A callback carries a proved invariant of its complete action. The invariant
may constrain successful outputs, refusals, or either returned state layer. -/
abbrev CertifiedKnot (Q : (i : ι) → ElabScope → Action (β := β) i → Prop) :=
  (i : ι) → (sc : ElabScope) → {action : Action (β := β) i // Q i sc action}

/-- A body can use the invariant of a smaller callback when constructing its
next request. Its own output certificate must be proved, not assumed globally. -/
abbrev CertifiedBody (μ : ι → ElabScope → α)
    (Q : (i : ι) → ElabScope → Action (β := β) i → Prop) :=
  (i : ι) → (sc : ElabScope) →
    ((j : ι) → (sc' : ElabScope) → WellFoundedRelation.rel (μ j sc') (μ i sc) →
      {action : Action (β := β) j // Q j sc' action}) →
    {action : Action (β := β) i // Q i sc action}

/-- Construct the action and its invariant together by well-founded recursion. -/
def closeCertified (μ : ι → ElabScope → α)
    (Q : (i : ι) → ElabScope → Action (β := β) i → Prop)
    (body : CertifiedBody μ Q) : CertifiedKnot Q := fun i sc =>
  body i sc (fun j sc' _h => closeCertified μ Q body j sc')
termination_by i sc => μ i sc

/-- Forget only proof fields; the complete action is unchanged. -/
def erase (Q : (i : ι) → ElabScope → Action (β := β) i → Prop)
    (k : CertifiedKnot Q) : ElabV2.Knot ι β := fun i sc => (k i sc).val

/-- One body application on a certified family. -/
def applyCertified (μ : ι → ElabScope → α)
    (Q : (i : ι) → ElabScope → Action (β := β) i → Prop)
    (body : CertifiedBody μ Q) (k : CertifiedKnot Q) : CertifiedKnot Q :=
  fun i sc => body i sc (fun j sc' _ => k j sc')

/-- The invariant follows from construction for every reader and whole action. -/
theorem closeCertified_spec (μ : ι → ElabScope → α)
    (Q : (i : ι) → ElabScope → Action (β := β) i → Prop)
    (body : CertifiedBody μ Q) (i : ι) (sc : ElabScope) :
    Q i sc ((erase Q (closeCertified μ Q body) i).run sc) :=
  (closeCertified μ Q body i sc).property

/-- Certified recursion has its defining equation without a cutoff action. -/
theorem closeCertified_eq (μ : ι → ElabScope → α)
    (Q : (i : ι) → ElabScope → Action (β := β) i → Prop)
    (body : CertifiedBody μ Q) :
    closeCertified μ Q body = applyCertified μ Q body (closeCertified μ Q body) := by
  funext i sc
  rw [closeCertified]
  rfl

/-- A concrete representation need only handle callbacks carrying the proved
invariant. This is a transport lemma, not a certificate for any particular F. -/
theorem closeCertified_eq_of_representation (μ : ι → ElabScope → α)
    (Q : (i : ι) → ElabScope → Action (β := β) i → Prop)
    (body : CertifiedBody μ Q) (F : ElabV2.Knot ι β → ElabV2.Knot ι β)
    (represents : ∀ k, erase Q (applyCertified μ Q body k) = F (erase Q k)) :
    erase Q (closeCertified μ Q body) = F (erase Q (closeCertified μ Q body)) :=
  (congrArg (erase Q) (closeCertified_eq μ Q body)).trans
    (represents (closeCertified μ Q body))

/-- Execute each real source child in order. Membership is retained at the
callback boundary, so no callback outside the source list is requested. -/
def sequenceMembers (C : Contract) (ss : List RawStmt)
    (child : (s : RawStmt) → s ∈ ss → Action (β := ElabV2.Call.Res C) (.stmt s)) :
    StateT (ECtx × Nat) (StateT CallMemo (Except String)) (SProg C) :=
  match ss with
  | [] => pure []
  | s :: rest => do
    let P ← child s (List.mem_cons_self ..)
    let Q ← sequenceMembers C rest (fun t ht => child t (List.mem_cons_of_mem s ht))
    pure (P ++ Q)

/-- The actual block arm, using only smaller statement callbacks. The published
child-rank theorem discharges every requested site's descent, including the
branch reader change. Restoration changes only the successful final context. -/
def blockAction (C : Contract) (ss : List RawStmt) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (sc' : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i sc')
        (ElabV2.rank C (.stmt (.block ss)) sc) → Action (β := ElabV2.Call.Res C) i) :
    Action (β := ElabV2.Call.Res C) (.stmt (.block ss)) := do
  let (Γ, _) ← get
  let P ← sequenceMembers C ss (fun s hs =>
    recur (.stmt s) { sc with top := false }
      (ElabV2.rank_child C (ElabV2.callRank_branch C sc)
        (by simp only [RawStmt.blocks, List.mem_singleton]) hs))
  let (_, n) ← get
  set (Γ, n)
  pure P

/-- Execute the unchanged source children of a checked entry at its chosen
mode. The overflow field does not affect call rank; every child is strictly
below the original checked statement, with the branch reader's top=false. -/
def checkedBranchAction (C : Contract) (o : OFMode) (ss : List RawStmt)
    (sc : ElabScope) (mode : Option OFMode)
    (recur : (i : ElabV2.Call) → (sc' : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i sc')
        (ElabV2.rank C (.stmt (.checked o ss)) sc) → Action (β := ElabV2.Call.Res C) i) :
    Action (β := ElabV2.Call.Res C) (.stmt (.checked o ss)) := do
  let (Γ, _) ← get
  let P ← sequenceMembers C ss (fun s hs =>
    recur (.stmt s) { sc with overflow := mode, top := false }
      (ElabV2.rank_child C (ElabV2.callRank_branch C sc)
        (by simp only [RawStmt.blocks, List.mem_singleton]) hs))
  let (_, n) ← get
  set (Γ, n)
  pure P

/-- The actual checked arm: reject conflicting nested modes before requesting
children, reuse a matching mode, or guard the outermost returned program.
These local V2 descent witnesses still require reconciliation with the final
shared rank before complete-body acceptance. -/
def checkedAction (C : Contract) (o : OFMode) (ss : List RawStmt) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (sc' : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i sc')
        (ElabV2.rank C (.stmt (.checked o ss)) sc) → Action (β := ElabV2.Call.Res C) i) :
    Action (β := ElabV2.Call.Res C) (.stmt (.checked o ss)) :=
  match sc.overflow with
  | some prior =>
    if prior == o then checkedBranchAction C o ss sc sc.overflow recur
    else throw "`checked { … }` and `ignoringOverflow { … }` do not nest in each other"
  | none => do
    let P ← checkedBranchAction C o ss sc (some o) recur
    pure (P.flatMap (SStmt.withOF o (sc.selfFrame || sc.retainFailureData)))

/-- The actual callback-free successful hoist inputs. This local enumeration
is not an admission restriction on the eventual public callback. -/
inductive AtomicHoist where
  | num (n : Nat)
  | name (x : String)
  | bool (b : Bool)
  | env (key : EnvKey)

def AtomicHoist.expr : AtomicHoist → RawExpr
  | .num n => .num n
  | .name x => .name x
  | .bool b => .bool b
  | .env key => .env key

/-- The complete leaf action, with neither state layer projected away. -/
def atomicHoistAction (C : Contract) (a : AtomicHoist) :
    Action (β := ElabV2.Call.Res C) (.hoist a.expr) :=
  pure ([], a.expr)

/-- An internally proved successful-output certificate for these actual leaves.
Recursive hoist arms still need their own certificates and descent proofs. -/
theorem atomicHoistAction_height (C : Contract) (a : AtomicHoist)
    (st st' : ECtx × Nat) (memo memo' : CallMemo) (out : SProg C × RawExpr)
    (h : atomicHoistAction C a st memo = .ok ((out, st'), memo')) :
    ElabCallHeight.height out.2 ≤ ElabCallHeight.height a.expr := by
  cases h
  exact Nat.le_refl _

/-- The actual tuple hoist refusal never requests its elements. -/
def tupleHoistAction (C : Contract) (args : List RawExpr) :
    Action (β := ElabV2.Call.Res C) (.hoist (.tuple args)) :=
  throw "a tuple is the right-hand side of a tuple assignment or of a `return`"

/-- The same successful-output obligation is discharged internally for refusal,
without assuming success or changing the error behavior. -/
theorem tupleHoistAction_height (C : Contract) (args : List RawExpr)
    (st st' : ECtx × Nat) (memo memo' : CallMemo) (out : SProg C × RawExpr)
    (h : tupleHoistAction C args st memo = .ok ((out, st'), memo')) :
    ElabCallHeight.height out.2 ≤ ElabCallHeight.height (.tuple args) := by
  cases h

/-- Execute actual unchecked preprocessing and request only normalized children.
The downstream specialization supplies the published descent proof; it is not
an admission hypothesis on the concrete action or eventual public closure. -/
def uncheckedActionWith (C : Contract) (ss : List RawStmt) (sc : ElabScope)
    (descend : ∀ out s, uncheckStmts ss = .ok out → s ∈ out →
      WellFoundedRelation.rel
        (ElabV2.rank C (.stmt s) {sc with unchecked := true, top := false})
        (ElabV2.rank C (.stmt (.unchecked ss)) sc))
    (recur : (i : ElabV2.Call) → (sc' : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i sc')
        (ElabV2.rank C (.stmt (.unchecked ss)) sc) → Action (β := ElabV2.Call.Res C) i) :
    Action (β := ElabV2.Call.Res C) (.stmt (.unchecked ss)) :=
  match run : uncheckStmts ss with
  | .error err => throw err
  | .ok out => do
    let (Γ, _) ← get
    let P ← sequenceMembers C out (fun s member =>
      recur (.stmt s) {sc with unchecked := true, top := false}
        (descend out s run member))
    let (_, n) ← get
    set (Γ, n)
    pure P

/-- Actual unchecked execution below `Stmt`, with every normalized child's
strict descent supplied by the published preprocessing theorem. This is a
local V2 arm, not a complete shared rank or recursively closed public entry. -/
def uncheckedBranchAction (C : Contract) (ss : List RawStmt) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (sc' : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i sc')
        (ElabV2.rank C (.stmt (.unchecked ss)) sc) → Action (β := ElabV2.Call.Res C) i) :
    Action (β := ElabV2.Call.Res C) (.stmt (.unchecked ss)) :=
  uncheckedActionWith C ss sc
    (fun out s run member =>
      ElabV3.rank_unchecked_child C sc ss out s run member) recur

/-- Allocation suffix with the actual size action supplied unchanged. -/
def allocationWithSize [FreshNames] (C : Contract) (T : RawTy)
    (size : ElabM (SProg C × RawExpr)) : ElabM (SProg C × RawExpr) := do
  let (P, n) ← size
  let ⟨R, hR⟩ ← elabNewTy C T
  let (Q, ⟨Γ, se⟩) ← elabSize C n
  let x ← captureRef C "mv" (.mem R) (.newArr T n)
  pure (P ++ Q ++ [.of Γ (.declMem R x (some (.newArr se hR)) rfl
    (Solidity.MRhs.newArr (C := C) se hR).mapFree)], .name (toString x))

/-- The suffix constructs its own output bound, without a size-output premise. -/
theorem allocationWithSize_height [FreshNames] (C : Contract) (T : RawTy)
    (size : ElabM (SProg C × RawExpr)) :
    ElabControlProof.Obs (allocationWithSize C T size)
      (fun out => ElabCallHeight.height out.2 = 1) := by
  let rc : ElabRec C := { (default : ElabRec C) with hoist := fun _ => size}
  change ElabControlProof.Obs (hoistWith C rc (.newArr T (.num 0))) _
  exact ElabCallHeight.newArr_output_height C rc (.newArr T (.num 0)) (.num 0) T rfl

/-- A real recursive allocation arm, with descent discharged at the call site. -/
def allocationCallAction [FreshNames] (C : Contract) (T : RawTy)
    (f : String) (args : List RawExpr) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (sc' : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i sc')
        (ElabV2.rank C (.hoist (.newArr T (.call f args))) sc) →
      Action (β := ElabV2.Call.Res C) i) :
    Action (β := ElabV2.Call.Res C) (.hoist (.newArr T (.call f args))) :=
  allocationWithSize C T (fun _ => recur (.hoist (.call f args)) sc
    (ElabV2.rank_hoist C sc (Or.inl (by simp only [ElabCallHeight.height]; omega)))) sc

/-- The actual function-value tuple-target refusal, before any callback.
Missing callee syntax has its own earlier error. This is a local call-return
arm, not a domain restriction on a future public entry. -/
def callValueTargetsAction (C : Contract) (args : List RawExpr) :
    ElabM (SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy)) :=
  match args with
  | [] => throw "internal: a call through a value with no callee"
  | h :: _ => throw s!"{h.toStr}(…): a call through a function value in a tuple assignment"


/-- Callback-free statements that elaborate to terminal program statements.
This case data does not restrict the inputs of the future public entry. -/
inductive TerminalStatement where
  | revert
  | assumeFalse
  | revertMsg (message : String)

/-- The original syntax of each terminal statement leaf. -/
def TerminalStatement.raw : TerminalStatement → RawStmt
  | .revert => .revert
  | .assumeFalse => .assumeFalse
  | .revertMsg message => .revertMsg message

/-- Actual successful elaboration of terminal leaves, preserving both states.
Literal-message revert retains its data exactly when the reader requests it. -/
def terminalStatementAction [FreshNames] (C : Contract) :
    TerminalStatement → ElabM (SProg C)
  | .revert => do pure [.of (← nctx) .revert]
  | .assumeFalse => do pure [.of (← nctx) .assumeFalse]
  | .revertMsg message => do
    if (← read).selfFrame || (← read).retainFailureData then
      pure [.of (← nctx) (.revertData [.bytes (Semantics.encodeError message.toUTF8.toList)])]
    else pure [.of (← nctx) .revert]


/-- The actual field suffix, including fixed-array length capture after the base. -/
def fieldWithBase [FreshNames] (C : Contract) (f : String)
    (base : ElabM (SProg C × RawExpr)) : ElabM (SProg C × RawExpr) := do
  let (P, e) ← base
  if f == "length" && e.hasIndex then
    match synth C (← nctx) e with
    | .ok (.path (.ref (.fixed ..)) _) | .ok (.mpath (.ref (.fixed ..)) _) =>
      let (Pc, e) ← captureExpr C e
      return (P ++ Pc, .field e f)
    | _ => pure ()
  pure (P, .field e f)

/-- The call-valued base is requested at the original reader with strict descent. -/
def fieldCallAction [FreshNames] (C : Contract) (f g : String)
    (args : List RawExpr) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (sc' : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i sc')
        (ElabV2.rank C (.hoist (.field (.call g args) f)) sc) →
      Action (β := ElabV2.Call.Res C) i) :
    Action (β := ElabV2.Call.Res C) (.hoist (.field (.call g args) f)) :=
  fieldWithBase C f (fun _ => recur (.hoist (.call g args)) sc
    (ElabV2.rank_hoist C sc (Or.inl (by simp only [ElabCallHeight.height]; omega)))) sc


/-- Field execution preserves a smaller callback's output invariant, including
fixed-array base capture. The bound is local certificate data, not public admission. -/
theorem fieldWithBase_height [FreshNames] (C : Contract) (f : String)
    (a : RawExpr) (base : ElabM (SProg C × RawExpr))
    (bound : ElabControlProof.Obs base
      (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height a)) :
    ElabControlProof.Obs (fieldWithBase C f base)
      (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height (.field a f)) := by
  let rc : ElabRec C := {(default : ElabRec C) with hoist := fun _ => base}
  change ElabControlProof.Obs (hoistWith C rc (.field a f)) _
  exact ElabCallHeight.field_output_height C rc (.field a f) a f rfl bound

/-- Successful hoist outputs preserve source height at the supplied reader. -/
def OutputBound (C : Contract) (i : ElabV2.Call) (_sc : ElabScope)
    (action : Action (β := ElabV2.Call.Res C) i) : Prop :=
  match i with
  | .hoist e => ElabControlProof.Obs (fun _ => action)
      (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height e)
  | _ => True

/-- The actual field arm constructs its certificate from its smaller callback. -/
def fieldCallCertified [FreshNames] (C : Contract) (f g : String)
    (args : List RawExpr) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (sc' : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i sc')
        (ElabV2.rank C (.hoist (.field (.call g args) f)) sc) →
      {action : Action (β := ElabV2.Call.Res C) i // OutputBound C i sc' action}) :
    {action : Action (β := ElabV2.Call.Res C) (.hoist (.field (.call g args) f)) //
      OutputBound C (.hoist (.field (.call g args) f)) sc action} := by
  refine ⟨fieldCallAction C f g args sc (fun i sc' h => (recur i sc' h).val), ?_⟩
  let child := recur (.hoist (.call g args)) sc
    (ElabV2.rank_hoist C sc (Or.inl (by simp only [ElabCallHeight.height]; omega)))
  have result := fieldWithBase_height C f (.call g args)
    (fun _ => child.val) child.property
  intro _ st memo out st' memo' run
  exact result sc st memo out st' memo' run

/-- The complete named-argument arm, with all guards and internal request descent. -/
def namedAction (C : Contract) (f : String) (ns : List String) (args : List RawExpr)
    (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (sc' : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i sc')
        (ElabV2.rank C (.hoist (.named f ns args)) sc) →
      Action (β := ElabV2.Call.Res C) i) :
    Action (β := ElabV2.Call.Res C) (.hoist (.named f ns args)) := do
  let flds := (C.structFields f).map (·.1)
  if flds.isEmpty then
    throw s!"{f}(\{…}): {f} is not a struct or a function declared before this one"
  unless ns.length == flds.length && flds.all ns.contains do
    throw s!"{f}(\{…}) names each member of {f} once: {flds}"
  if ns != flds && args.any (·.hasIncDec) then
    throw s!"{f}(\{…}): an argument with an effect, out of the members' order"
  recur (.hoist (.call f (flds.map fun g => (Semantics.lookupBy g (ns.zip args)).getD (.num 0)))) sc
    (ElabV2.rank_hoist C sc (Or.inl (by
      simpa only [flds, List.map_map, Function.comp_def] using
        ElabCallHeight.named_request_lt C f ns args)))

/-- Named-argument execution constructs its certificate from the selected child.
The three production refusals remain complete error actions. -/
def namedCertified (C : Contract) (f : String) (ns : List String) (args : List RawExpr)
    (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (sc' : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i sc')
        (ElabV2.rank C (.hoist (.named f ns args)) sc) →
      {action : Action (β := ElabV2.Call.Res C) i // OutputBound C i sc' action}) :
    {action : Action (β := ElabV2.Call.Res C) (.hoist (.named f ns args)) //
      OutputBound C (.hoist (.named f ns args)) sc action} := by
  refine ⟨namedAction C f ns args sc (fun i sc' h => (recur i sc' h).val), ?_⟩
  let request := RawExpr.call f (((C.structFields f).map (·.1)).map fun g =>
    (Semantics.lookupBy g (ns.zip args)).getD (.num 0))
  have smaller : ElabCallHeight.height request <
      ElabCallHeight.height (.named f ns args) := by
    simpa only [request, List.map_map, Function.comp_def] using
      ElabCallHeight.named_request_lt C f ns args
  let child := recur (.hoist request) sc (ElabV2.rank_hoist C sc (Or.inl smaller))
  intro _ st memo out st' memo' run
  by_cases h0 : ((C.structFields f).map (·.1)).isEmpty = true <;>
    by_cases h1 : (ns.length == ((C.structFields f).map (·.1)).length &&
      ((C.structFields f).map (·.1)).all ns.contains) = true <;>
    by_cases h2 : (ns != (C.structFields f).map (·.1) && args.any (·.hasIncDec)) = true
  all_goals simp only [namedAction, h0, h1, h2, Bool.false_eq_true, ↓reduceIte, pure_bind] at run
  all_goals first
    | (solve | cases run)
    | exact Nat.le_trans (child.property sc st memo out st' memo'
        run)
        (Nat.le_of_lt smaller)

/-- Actual atomic leaves construct their certificates without recursive callbacks. -/
def atomicHoistCertified (C : Contract) (a : AtomicHoist) (sc : ElabScope) :
    {action : Action (β := ElabV2.Call.Res C) (.hoist a.expr) //
      OutputBound C (.hoist a.expr) sc action} :=
  ⟨atomicHoistAction C a, fun _ st memo out st' memo' run =>
    atomicHoistAction_height C a st st' memo memo' out run⟩

/-- The actual refusal is retained; only its successful-output obligation is vacuous. -/
def tupleHoistCertified (C : Contract) (args : List RawExpr) (sc : ElabScope) :
    {action : Action (β := ElabV2.Call.Res C) (.hoist (.tuple args)) //
      OutputBound C (.hoist (.tuple args)) sc action} :=
  ⟨tupleHoistAction C args, fun _ st memo out st' memo' run =>
    tupleHoistAction_height C args st st' memo memo' out run⟩

/-- Allocation constructs a name, so its certificate needs no size-output bound.
The actual smaller call and all its effects/errors are retained in the value. -/
def allocationCallCertified [FreshNames] (C : Contract) (T : RawTy)
    (f : String) (args : List RawExpr) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (sc' : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i sc')
        (ElabV2.rank C (.hoist (.newArr T (.call f args))) sc) →
      Action (β := ElabV2.Call.Res C) i) :
    {action : Action (β := ElabV2.Call.Res C) (.hoist (.newArr T (.call f args))) //
      OutputBound C (.hoist (.newArr T (.call f args))) sc action} := by
  refine ⟨allocationCallAction C T f args sc recur, ?_⟩
  let child := recur (.hoist (.call f args)) sc
    (ElabV2.rank_hoist C sc (Or.inl (by simp only [ElabCallHeight.height]; omega)))
  intro _ st memo out st' memo' run
  have height := allocationWithSize_height C T (fun _ => child)
    sc st memo out st' memo' run
  rw [height]
  exact ElabCallHeight.height_pos _

/-- Actual unary suffix, retaining operand effects before narrow capture. -/
def unaryWithOperand [FreshNames] (C : Contract) (op : UnOp)
    (operand : ElabM (SProg C × RawExpr)) : ElabM (SProg C × RawExpr) := do
  let (P, a) ← operand
  let (Q, e) ← narrowCapture C (.unop op a)
  pure (P ++ Q, e)

/-- The unary suffix composes the actual operand and narrow-capture bounds. -/
theorem unaryWithOperand_height [FreshNames] (C : Contract) (op : UnOp)
    (a : RawExpr) (operand : ElabM (SProg C × RawExpr))
    (bound : ElabControlProof.Obs operand
      (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height a)) :
    ElabControlProof.Obs (unaryWithOperand C op operand)
      (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height (.unop op a)) := by
  unfold unaryWithOperand
  with_reducible apply ElabControlProof.obs_bind bound
  rintro ⟨P, a'⟩ ha
  with_reducible apply ElabControlProof.obs_bind (ElabCallHeight.narrowCapture_height_bound C (.unop op a'))
  rintro ⟨Q, e⟩ he
  apply ElabControlProof.obs_pure
  exact Nat.le_trans he (Nat.add_le_add_left ha 1)

/-- A call operand is requested once at the original reader with internal descent. -/
def unaryCallAction [FreshNames] (C : Contract) (op : UnOp) (f : String)
    (args : List RawExpr) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (sc' : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i sc')
        (ElabV2.rank C (.hoist (.unop op (.call f args))) sc) →
      Action (β := ElabV2.Call.Res C) i) :
    Action (β := ElabV2.Call.Res C) (.hoist (.unop op (.call f args))) :=
  unaryWithOperand C op (fun _ => recur (.hoist (.call f args)) sc
    (ElabV2.rank_hoist C sc (Or.inl (by simp only [ElabCallHeight.height]; omega)))) sc

/-- Erasure keeps the unary action; the smaller callback constructs its certificate. -/
def unaryCallCertified [FreshNames] (C : Contract) (op : UnOp) (f : String)
    (args : List RawExpr) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (sc' : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i sc')
        (ElabV2.rank C (.hoist (.unop op (.call f args))) sc) →
      {action : Action (β := ElabV2.Call.Res C) i // OutputBound C i sc' action}) :
    {action : Action (β := ElabV2.Call.Res C) (.hoist (.unop op (.call f args))) //
      OutputBound C (.hoist (.unop op (.call f args))) sc action} := by
  refine ⟨unaryCallAction C op f args sc (fun i sc' h => (recur i sc' h).val), ?_⟩
  let child := recur (.hoist (.call f args)) sc
    (ElabV2.rank_hoist C sc (Or.inl (by simp only [ElabCallHeight.height]; omega)))
  have result := unaryWithOperand_height C op (.call f args)
    (fun _ => child.val) child.property
  intro _ st memo out st' memo' run
  exact result sc st memo out st' memo' run

/-- Package the complete descended block action. Its statement certificate is
trivial; child actions and all their state/error effects are retained exactly. -/
def blockCertified (C : Contract) (ss : List RawStmt) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (scope : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i scope)
        (ElabV2.rank C (.stmt (.block ss)) sc) →
      {action : Action (β := ElabV2.Call.Res C) i // OutputBound C i scope action}) :
    {action : Action (β := ElabV2.Call.Res C) (.stmt (.block ss)) //
      OutputBound C (.stmt (.block ss)) sc action} :=
  ⟨blockAction C ss sc (fun i scope h => (recur i scope h).val), trivial⟩

/-- Fields are listed from the outermost field to the innermost. -/
def fieldPathExpr (a : RawExpr) : List String → RawExpr
  | [] => a
  | f :: fs => .field (fieldPathExpr a fs) f

/-- Structural field traversal retains each actual capture suffix. -/
def fieldPathAction [FreshNames] (C : Contract) (base : ElabM (SProg C × RawExpr)) :
    List String → ElabM (SProg C × RawExpr)
  | [] => base
  | f :: fs => fieldWithBase C f (fieldPathAction C base fs)

/-- Structural field suffixes invoke the base at the original reader. -/
theorem fieldPathAction_congr [FreshNames] (C : Contract)
    (base other : ElabM (SProg C × RawExpr)) (fs : List String) (sc : ElabScope)
    (h : base sc = other sc) : fieldPathAction C base fs sc = fieldPathAction C other fs sc := by
  induction fs with
  | nil => exact h
  | cons f fs ih =>
    simp only [fieldPathAction, fieldWithBase, bind, ReaderT.bind, ih]

theorem fieldPathExpr_height (a : RawExpr) (fs : List String) :
    ElabCallHeight.height (fieldPathExpr a fs) = ElabCallHeight.height a + fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [fieldPathExpr, ElabCallHeight.height, List.length_cons, ih]
    omega

/-- Each structural field suffix preserves the derived child output bound. -/
theorem fieldPathAction_height [FreshNames] (C : Contract) (a : RawExpr)
    (base : ElabM (SProg C × RawExpr)) (fs : List String)
    (bound : ElabControlProof.Obs base
      (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height a)) :
    ElabControlProof.Obs (fieldPathAction C base fs)
      (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height (fieldPathExpr a fs)) := by
  induction fs with
  | nil => exact bound
  | cons f fs ih => exact fieldWithBase_height C f (fieldPathExpr a fs) _ ih

/-- A nonempty structural field path makes only its original leaf call request. -/
def fieldPathCallAction [FreshNames] (C : Contract) (f : String) (fs : List String)
    (g : String) (args : List RawExpr) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (scope : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i scope)
        (ElabV2.rank C (.hoist (fieldPathExpr (.call g args) (f :: fs))) sc) →
      Action (β := ElabV2.Call.Res C) i) :
    Action (β := ElabV2.Call.Res C) (.hoist (fieldPathExpr (.call g args) (f :: fs))) :=
  fieldPathAction C (fun _ => recur (.hoist (.call g args)) sc
    (ElabV2.rank_hoist C sc (Or.inl (by
      rw [fieldPathExpr_height]; simp only [List.length_cons]; omega)))) (f :: fs) sc

/-- The path certificate follows from the actual fixed-reader leaf certificate. -/
def fieldPathCallCertified [FreshNames] (C : Contract) (f : String) (fs : List String)
    (g : String) (args : List RawExpr) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (scope : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i scope)
        (ElabV2.rank C (.hoist (fieldPathExpr (.call g args) (f :: fs))) sc) →
      {action : Action (β := ElabV2.Call.Res C) i // OutputBound C i scope action}) :
    {action : Action (β := ElabV2.Call.Res C) (.hoist (fieldPathExpr (.call g args) (f :: fs))) //
      OutputBound C (.hoist (fieldPathExpr (.call g args) (f :: fs))) sc action} := by
  refine ⟨fieldPathCallAction C f fs g args sc (fun i scope h => (recur i scope h).val), ?_⟩
  let child := recur (.hoist (.call g args)) sc
    (ElabV2.rank_hoist C sc (Or.inl (by
      rw [fieldPathExpr_height]; simp only [List.length_cons]; omega)))
  have result := fieldPathAction_height C (.call g args) (fun _ => child.val)
    (f :: fs) child.property
  intro _ st memo out st' memo' run
  exact result sc st memo out st' memo' run

/-- The allocation suffix invokes its size action at the unchanged reader. -/
theorem allocationWithSize_congr [FreshNames] (C : Contract) (T : RawTy)
    (size other : ElabM (SProg C × RawExpr)) (sc : ElabScope) (h : size sc = other sc) :
    allocationWithSize C T size sc = allocationWithSize C T other sc := by
  simp only [allocationWithSize, bind, ReaderT.bind, h]

/-- Structural size fields execute before allocation; only the leaf call recurs. -/
def allocationPathAction [FreshNames] (C : Contract) (T : RawTy) (fs : List String)
    (f : String) (args : List RawExpr) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (scope : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i scope)
        (ElabV2.rank C (.hoist (.newArr T (fieldPathExpr (.call f args) fs))) sc) →
      Action (β := ElabV2.Call.Res C) i) :
    Action (β := ElabV2.Call.Res C) (.hoist (.newArr T (fieldPathExpr (.call f args) fs))) :=
  allocationWithSize C T (fieldPathAction C (fun _ => recur (.hoist (.call f args)) sc
    (ElabV2.rank_hoist C sc (Or.inl (by
      simp only [ElabCallHeight.height]; rw [fieldPathExpr_height]
      simp only [ElabCallHeight.height]; omega)))) fs) sc

/-- Successful allocation constructs a name, regardless of the path output shape. -/
def allocationPathCertified [FreshNames] (C : Contract) (T : RawTy) (fs : List String)
    (f : String) (args : List RawExpr) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (scope : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i scope)
        (ElabV2.rank C (.hoist (.newArr T (fieldPathExpr (.call f args) fs))) sc) →
      Action (β := ElabV2.Call.Res C) i) :
    {action : Action (β := ElabV2.Call.Res C) (.hoist (.newArr T (fieldPathExpr (.call f args) fs))) //
      OutputBound C (.hoist (.newArr T (fieldPathExpr (.call f args) fs))) sc action} := by
  refine ⟨allocationPathAction C T fs f args sc recur, ?_⟩
  let child := recur (.hoist (.call f args)) sc
    (ElabV2.rank_hoist C sc (Or.inl (by
      simp only [ElabCallHeight.height]; rw [fieldPathExpr_height]
      simp only [ElabCallHeight.height]; omega)))
  intro _ st memo out nextState nextMemo run
  have height := allocationWithSize_height C T (fieldPathAction C (fun _ => child) fs)
    sc st memo out nextState nextMemo run
  rw [height]
  exact ElabCallHeight.height_pos _

/-- Certification retains the complete checked action, including mode refusal
and wrapping. The statement predicate is exactly the existing trivial bound. -/
def checkedCertified (C : Contract) (o : OFMode) (ss : List RawStmt) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (scope : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i scope)
        (ElabV2.rank C (.stmt (.checked o ss)) sc) →
      {action : Action (β := ElabV2.Call.Res C) i // OutputBound C i scope action}) :
    {action : Action (β := ElabV2.Call.Res C) (.stmt (.checked o ss)) //
      OutputBound C (.stmt (.checked o ss)) sc action} :=
  ⟨checkedAction C o ss sc (fun i scope h => (recur i scope h).val), trivial⟩

/-- The upstream normalized-child action retains every effect when certified. -/
def uncheckedCertified (C : Contract) (ss : List RawStmt) (sc : ElabScope)
    (recur : (i : ElabV2.Call) → (scope : ElabScope) →
      WellFoundedRelation.rel (ElabV2.rank C i scope)
        (ElabV2.rank C (.stmt (.unchecked ss)) sc) →
      {action : Action (β := ElabV2.Call.Res C) i // OutputBound C i scope action}) :
    {action : Action (β := ElabV2.Call.Res C) (.stmt (.unchecked ss)) //
      OutputBound C (.stmt (.unchecked ss)) sc action} :=
  ⟨uncheckedBranchAction C ss sc (fun i scope h => (recur i scope h).val), trivial⟩

/-- Terminal certification retains the reader-sensitive complete action. -/
def terminalStatementCertified [FreshNames] (C : Contract)
    (a : TerminalStatement) (sc : ElabScope) :
    {action : Action (β := ElabV2.Call.Res C) (.stmt a.raw) //
      OutputBound C (.stmt a.raw) sc action} :=
  ⟨terminalStatementAction C a sc, trivial⟩

end Solidity.ModifiedCallbackClosureV2
