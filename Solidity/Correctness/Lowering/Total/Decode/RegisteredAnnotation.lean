import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Normalize
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Steps
import Solidity.Syntax.Elab.CallMeasure
import Solidity.Correctness.Lowering.Total.CalleeAliases.Lookup
import Solidity.Correctness.Lowering.Total.CalleeInference
/-! Raw provenance retains registered data arguments without child typing or semantic faithfulness. -/
namespace Solidity.Correctness.Lowering.Total.Decode.RegisteredAnnotation
open Source (Syn STy Typed Ctx)
open CallSpellExt
/-- Immediate raw children, in original order, including arguments hidden by `ExprX.claimed`. -/
abbrev children := RawExpr.parts
/-- Complete child-mode provenance, including data arguments a registered spelling never evaluates. -/
inductive Tree : RawExpr → Type where
  | node (e : RawExpr) (checked : Bool) (descendants : (i : Fin (children e).length) → Tree ((children e)[i])) : Tree e
/-- Annotate every raw expression by original child path, without decoding or typing children. -/
def Tree.decorate (mode : List Nat → Bool) (path : List Nat) (e : RawExpr) : Tree e :=
  .node e (mode path) fun i => decorate mode (path ++ [i.val]) ((children e)[i])
termination_by sizeOf e
decreasing_by exact RawExpr.measure_sizeOf.part e _ (List.getElem_mem i.isLt)
/-- The root mode does not determine a child's mode. -/
def Tree.checked {e : RawExpr} : Tree e → Bool | .node _ checked _ => checked
/-- Select one original child without traversing its descendants. -/
def Tree.child {e : RawExpr} (t : Tree e) (i : Fin (children e).length) : Tree ((children e)[i]) := match t with | .node _ _ descendants => descendants i
/-- The total construction records exactly the requested root mode. -/
theorem Tree.checked_decorate (mode : List Nat → Bool) (path : List Nat) (e : RawExpr) : (Tree.decorate mode path e).checked = mode path := by rw [Tree.decorate]; rfl
/-- Selecting a child retains its original path and the entire child subtree. -/
theorem Tree.child_decorate (mode : List Nat → Bool) (path : List Nat) (e : RawExpr) (i : Fin (children e).length) :
    (Tree.decorate mode path e).child i = Tree.decorate mode (path ++ [i.val]) ((children e)[i]) := by rw [Tree.decorate]; rfl
/-- Syntactic wrapping changes only that operation's mode, not its children's ambient mode. -/
def rootMode (ambient : Bool) : RawExpr → Bool
  | .binop op .. | .opAssign op .. => match op with
    | .addW | .subW | .mulW | .powW => false
    | _ => ambient
  | _ => ambient
/-- Unchecked ambient mode makes every raw root unchecked, regardless of its tag. -/
theorem rootMode_false (e : RawExpr) : rootMode false e = false := by
  cases e <;> first | rfl | (simp only [rootMode]; split <;> rfl)
/-- Total raw annotation, including opaque registered data, derived from actual wrapping tags. -/
def Tree.fromRaw (ambient : Bool) (e : RawExpr) : Tree e :=
  .node e (rootMode ambient e) fun i => fromRaw ambient ((children e)[i])
termination_by sizeOf e
decreasing_by exact RawExpr.measure_sizeOf.part e _ (List.getElem_mem i.isLt)
theorem Tree.checked_fromRaw (ambient : Bool) (e : RawExpr) :
    (Tree.fromRaw ambient e).checked = rootMode ambient e := by rw [Tree.fromRaw]; rfl
/-- A wrapping parent's flag never replaces the inherited mode used to annotate its child. -/
theorem Tree.child_fromRaw (ambient : Bool) (e : RawExpr) (i : Fin (children e).length) :
    (Tree.fromRaw ambient e).child i = Tree.fromRaw ambient ((children e)[i]) := by rw [Tree.fromRaw]; rfl
/-- The entire syntax-derived unchecked tree is uniform, including opaque data.
The arbitrary decoration prefix records no extra assumption about raw or typed paths. -/
theorem Tree.fromRaw_false (e : RawExpr) (path : List Nat) :
    Tree.fromRaw false e = Tree.decorate (fun _ => false) path e := by
  rw [Tree.fromRaw, Tree.decorate, rootMode_false]
  congr 1
  funext i
  exact Tree.fromRaw_false ((children e)[i]) (path ++ [i.val])
termination_by sizeOf e
decreasing_by exact RawExpr.measure_sizeOf.part _ _ (List.getElem_mem i.isLt)
/-- Query original raw paths, including children hidden by registered spellings. -/
def Tree.at {e} (t : Tree e) : List Nat → Option (Σ raw, Tree raw)
  | [] => some ⟨e, t⟩
  | i :: path => if h : i < (children e).length then (t.child ⟨i, h⟩).at path else none
/-- Nested raw occurrence queries retain the entire selected provenance tree. -/
theorem Tree.at_append {e} (t : Tree e) (p q : List Nat) :
    t.at (p ++ q) = t.at p >>= fun child => child.2.at q := by
  induction p generalizing e with
  | nil => rfl
  | cons i p ih =>
    simp only [List.cons_append, Tree.at]
    split <;> simp_all
/-- An actual raw child keeps its entire syntax-derived subtree at every suffix. -/
theorem Tree.fromRaw_at_child {raw child : RawExpr} (ambient : Bool)
    {i : Nat} (slot : (children raw)[i]? = some child) (suffix : List Nat) :
    (Tree.fromRaw ambient raw).at (i :: suffix) =
      (Tree.fromRaw ambient child).at suffix := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp slot
  rw [Tree.at, dif_pos hi, Tree.child_fromRaw]
  exact congrArg (fun raw => (Tree.fromRaw ambient raw).at suffix) he
/-- Extract checkedness from actual provenance queries; nonexistent paths use an explicit fallback. -/
def Tree.mode {e} (fallback : Bool) (t : Tree e) : AnnotatedExpr.Mode := fun path =>
  ((t.at path).map (fun child => child.2.checked)).getD fallback
/-- A successful prefix transports the complete derived mode, including absent suffixes. -/
theorem Tree.mode_at {e child} (fallback : Bool) (t : Tree e) (subtree : Tree child) (path : List Nat)
    (found : t.at path = some ⟨child, subtree⟩) :
    (t.mode fallback).at path = subtree.mode fallback := by
  funext suffix
  simp only [AnnotatedExpr.Mode.at, Tree.mode, Tree.at_append, found]
  rfl
/-- Actual roots use their stored annotation rather than the fallback. -/
theorem Tree.mode_root {e} (fallback : Bool) (t : Tree e) : t.mode fallback [] = t.checked := rfl
/-- Reconstruct every raw annotation from its complete mode at an actual prefix.
No child decoding or typed occurrence is required, including opaque registered data. -/
theorem Tree.decorate_of_mode {e} (t : Tree e) (m : AnnotatedExpr.Mode) (path : List Nat)
    (fallback : Bool) (agree : m.at path = t.mode fallback) : Tree.decorate m path e = t := by
  cases t with
  | node e checked descendants =>
    rw [Tree.decorate]
    congr 1
    · simpa [AnnotatedExpr.Mode.at, Tree.mode, Tree.at, Tree.checked] using congrFun agree []
    · funext i
      apply Tree.decorate_of_mode (descendants i) m (path ++ [i.val]) fallback
      funext suffix
      have h := congrFun agree (i.val :: suffix)
      simpa [AnnotatedExpr.Mode.at, Tree.mode, Tree.at, i.isLt, Tree.child, List.append_assoc] using h
termination_by sizeOf e
decreasing_by exact RawExpr.measure_sizeOf.part _ _ (List.getElem_mem i.isLt)
/-- The fallback affects only nonexistent paths and cannot change the reconstructed tree. -/
theorem Tree.decorate_mode {e} (t : Tree e) (fallback : Bool) :
    Tree.decorate (t.mode fallback) [] e = t :=
  Tree.decorate_of_mode t _ [] fallback rfl
/-- A local placement certifies real raw and typed occurrences and their root mode.
Repeated origins, generated typed nodes, and erased raw nodes require no bijection.
Compose still supplies the actual child producer, context and inference equations. -/
structure Placement {e E Δ τ σ} (raw : Tree e) (root : AnnotatedExpr.Expr E Δ τ)
    (child : AnnotatedExpr.Expr E Δ σ) extends AnnotatedExpr.ChildLink root child where
  rawPath : List Nat
  original : RawExpr
  tree : Tree original
  origin : raw.at rawPath = some ⟨original, tree⟩
  checked : child.mode [] = tree.checked
/-- Preserve exact raw provenance when a resolved reannotation keeps this child's whole mode.
No agreement outside the selected child or whole-parent evaluator equality is asserted. -/
def Placement.reannotate {e E Δ τ σ} {raw : Tree e}
    {root : AnnotatedExpr.Expr E Δ τ} {child : AnnotatedExpr.Expr E Δ σ}
    (link : Placement raw root child) (m : AnnotatedExpr.Mode)
    (same : m.at link.path = child.mode) :
    Placement raw (AnnotatedExpr.Expr.mk root.term m) child where
  toChildLink := link.toChildLink.reannotate m same
  rawPath := link.rawPath
  original := link.original
  tree := link.tree
  origin := link.origin
  checked := link.checked
/-- Installing on a divergent branch preserves an established placement in full.
The explicit path split proves disjointness; no whole-parent evaluation equality is claimed. -/
def Placement.replaceElsewhere {e E Δ τ σ} {raw : Tree e}
    {root : AnnotatedExpr.Expr E Δ τ} {child : AnnotatedExpr.Expr E Δ σ}
    (link : Placement raw root child) (stem target suffix : List Nat) (i j : Nat)
    (m : AnnotatedExpr.Mode) (pathEq : link.path = stem ++ j :: suffix) (different : j ≠ i) :
    Placement raw (AnnotatedExpr.Expr.mk root.term (root.mode.replace (stem ++ i :: target) m)) child :=
  link.reannotate _ (by
    rw [pathEq]
    apply (AnnotatedExpr.Mode.replace_at_diverge root.mode stem target suffix i j m different).trans
    simpa only [pathEq] using AnnotatedExpr.Expr.mode_at_of_at link.occurrence)
/-- Install a complete child mode while retaining its exact raw provenance.
The new root flag must agree with that provenance; descendant coherence remains separate. -/
def Placement.replaceMode {e E Δ τ σ} {raw : Tree e}
    {root : AnnotatedExpr.Expr E Δ τ} {child : AnnotatedExpr.Expr E Δ σ}
    (link : Placement raw root child) (m : AnnotatedExpr.Mode)
    (checked : m [] = link.tree.checked) :
    Placement raw (AnnotatedExpr.Expr.mk root.term (root.mode.replace link.path m))
      (AnnotatedExpr.Expr.mk child.term m) where
  toChildLink := link.toChildLink.replaceMode m
  rawPath := link.rawPath
  original := link.original
  tree := link.tree
  origin := link.origin
  checked := checked
/-- Install two complete child annotations under one root, retaining both raw placements.
Their resolved branches must diverge; repeated raw origins are not excluded. -/
def Placement.replacePair {e E Δ τ σ ρ} {raw : Tree e}
    {root : AnnotatedExpr.Expr E Δ τ} {a : AnnotatedExpr.Expr E Δ σ} {b : AnnotatedExpr.Expr E Δ ρ}
    (left : Placement raw root a) (right : Placement raw root b)
    (stem lp rp : List Nat) (i j : Nat)
    (leftPath : left.path = stem ++ i :: lp) (rightPath : right.path = stem ++ j :: rp)
    (different : j ≠ i) (ma mb : AnnotatedExpr.Mode)
    (checkedA : ma [] = left.tree.checked) (checkedB : mb [] = right.tree.checked) :
    let updated := AnnotatedExpr.Expr.mk root.term ((root.mode.replace left.path ma).replace right.path mb)
    Placement raw updated (AnnotatedExpr.Expr.mk a.term ma) ×
      Placement raw updated (AnnotatedExpr.Expr.mk b.term mb) := by
  let installedLeft := left.replaceMode ma checkedA
  let keptLeft := installedLeft.replaceElsewhere stem rp lp j i mb leftPath (Ne.symm different)
  let keptRight := right.replaceElsewhere stem lp rp i j ma rightPath different
  let installedRight := keptRight.replaceMode mb checkedB
  have keptPath : keptRight.path = right.path := rfl
  exact ⟨by simpa only [leftPath, rightPath] using keptLeft,
    by simpa only [keptPath, leftPath, rightPath] using installedRight⟩
/-- Two local child-action equations compose under one parent on divergent branches.
This is evaluator preservation only; constructing the replaced raw placements separately
requires the root guards of replacePair, not just these semantic equations. -/
theorem Placement.eval_replacePair {e E Δ τ σ ρ} {raw : Tree e}
    {root : AnnotatedExpr.Expr E Δ τ} {a : AnnotatedExpr.Expr E Δ σ} {b : AnnotatedExpr.Expr E Δ ρ}
    (left : Placement raw root a) (right : Placement raw root b)
    (stem lp rp : List Nat) (i j : Nat)
    (leftPath : left.path = stem ++ i :: lp) (rightPath : right.path = stem ++ j :: rp)
    (different : j ≠ i) (ma mb : AnnotatedExpr.Mode)
    (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (p : Source.FailureExecution.RuntimePlan) (known : Bool)
    (actionA : ∀ frame k, k ≤ n → a.eval G frame k p known =
      (AnnotatedExpr.Expr.mk a.term ma).eval G frame k p known)
    (actionB : ∀ frame k, k ≤ n → b.eval G frame k p known =
      (AnnotatedExpr.Expr.mk b.term mb).eval G frame k p known) :
    root.eval G F n p known =
      (AnnotatedExpr.Expr.mk root.term ((root.mode.replace left.path ma).replace right.path mb)).eval
        G F n p known := by
  have first := left.toChildLink.eval_replace ma G F n p known actionA
  let keptRight := right.replaceElsewhere stem lp rp i j ma rightPath different
  have second := keptRight.toChildLink.eval_replace mb G F n p known actionB
  rw [leftPath] at first ⊢
  exact first.trans second
/-- Retain an established non-root placement when only the typed parent flag changes.
Raw provenance, both paths and the entire child annotation are preserved. -/
def Placement.withRootMode {e E Δ τ σ} {raw : Tree e}
    {root : AnnotatedExpr.Expr E Δ τ} {child : AnnotatedExpr.Expr E Δ σ}
    (link : Placement raw root child) (checked : Bool) (nonroot : link.path ≠ []) :
    Placement raw (root.withRootMode checked) child where
  toChildLink := link.toChildLink.withRootMode checked nonroot
  rawPath := link.rawPath
  original := link.original
  tree := link.tree
  origin := link.origin
  checked := link.checked
/-- A placed child's recorded raw and resolved paths have equal flags.
This transports one actual placement; it does not assert placement of every descendant. -/
theorem Placement.mode_eq {e E Δ τ σ} {raw : Tree e}
    {root : AnnotatedExpr.Expr E Δ τ} {child : AnnotatedExpr.Expr E Δ σ}
    (link : Placement raw root child) (fallback : Bool) :
    root.mode link.path = raw.mode fallback link.rawPath := by
  calc
    _ = child.mode [] := by
      simpa only [AnnotatedExpr.Mode.at, List.append_nil] using
        congrFun (AnnotatedExpr.Expr.mode_at_of_at link.occurrence) []
    _ = link.tree.checked := link.checked
    _ = raw.mode fallback link.rawPath := by simp only [Tree.mode, link.origin, Option.map_some, Option.getD_some]
/-- Lift an established placement through an actual typed prefix, including generated
conversions with no raw counterpart. The original raw path and entire child remain unchanged. -/
def Placement.lift {e E Δ τ σ ρ} {raw : Tree e}
    {root : AnnotatedExpr.Expr E Δ τ} {parent : AnnotatedExpr.Expr E Δ σ}
    {child : AnnotatedExpr.Expr E Δ ρ} (outer : AnnotatedExpr.ChildLink root parent)
    (inner : Placement raw parent child) : Placement raw root child where
  toChildLink := outer.compose inner.toChildLink
  rawPath := inner.rawPath
  original := inner.original
  tree := inner.tree
  origin := inner.origin
  checked := inner.checked
/-- Only the typed path grows when crossing a generated typed prefix. -/
theorem Placement.lift_paths {e E Δ τ σ ρ} {raw : Tree e}
    {root : AnnotatedExpr.Expr E Δ τ} {parent : AnnotatedExpr.Expr E Δ σ}
    {child : AnnotatedExpr.Expr E Δ ρ} (outer : AnnotatedExpr.ChildLink root parent)
    (inner : Placement raw parent child) :
    (Placement.lift outer inner).path = outer.path ++ inner.path ∧
      (Placement.lift outer inner).rawPath = inner.rawPath := ⟨rfl, rfl⟩
/-- Rebase through an actual raw prefix without adding a fictitious typed node.
The queried subtree must be the exact original annotation, not merely the same syntax. -/
def Placement.rebaseRaw {e e' E Δ τ σ} {raw : Tree e} {outer : Tree e'}
    {root : AnnotatedExpr.Expr E Δ τ} {child : AnnotatedExpr.Expr E Δ σ}
    (inner : Placement raw root child) (rawPrefix : List Nat)
    (found : outer.at rawPrefix = some ⟨e, raw⟩) : Placement outer root child where
  toChildLink := inner.toChildLink
  rawPath := rawPrefix ++ inner.rawPath
  original := inner.original
  tree := inner.tree
  origin := by rw [Tree.at_append, found]; exact inner.origin
  checked := inner.checked
/-- A raw prefix changes only the raw path; the typed occurrence remains exactly the same. -/
theorem Placement.rebaseRaw_paths {e e' E Δ τ σ} {raw : Tree e} {outer : Tree e'}
    {root : AnnotatedExpr.Expr E Δ τ} {child : AnnotatedExpr.Expr E Δ σ}
    (inner : Placement raw root child) (rawPrefix : List Nat)
    (found : outer.at rawPrefix = some ⟨e, raw⟩) :
    (inner.rebaseRaw rawPrefix found).path = inner.path ∧
      (inner.rebaseRaw rawPrefix found).rawPath = rawPrefix ++ inner.rawPath := ⟨rfl, rfl⟩
/-- Compose actual child placements, retaining the grandchild's entire annotation.
This transports established occurrences, not an assumed raw/spelled semantic relation. -/
def Placement.compose {e E Δ τ σ ρ} {raw : Tree e}
    {root : AnnotatedExpr.Expr E Δ τ} {child : AnnotatedExpr.Expr E Δ σ}
    {grandchild : AnnotatedExpr.Expr E Δ ρ} (outer : Placement raw root child)
    (inner : Placement outer.tree child grandchild) : Placement raw root grandchild :=
  (Placement.lift outer.toChildLink inner).rebaseRaw outer.rawPath outer.origin
/-- Raw and resolved paths concatenate independently; conversions need not occur in raw syntax. -/
theorem Placement.compose_paths {e E Δ τ σ ρ} {raw : Tree e}
    {root : AnnotatedExpr.Expr E Δ τ} {child : AnnotatedExpr.Expr E Δ σ}
    {grandchild : AnnotatedExpr.Expr E Δ ρ} (outer : Placement raw root child)
    (inner : Placement outer.tree child grandchild) :
    (outer.compose inner).path = outer.path ++ inner.path ∧
      (outer.compose inner).rawPath = outer.rawPath ++ inner.rawPath := ⟨rfl, rfl⟩
/-- Preserve both complete trees and the exact result equation of an unchanged producer. -/
def Tree.produce {e} (t : Tree e) (producer : RawExpr → Except String RawExpr) (m : List Nat → Bool) : Except String (Σ out, { ts : Tree e × Tree out // producer e = .ok out }) :=
  match h : producer e with | .error msg => .error msg | .ok out => .ok ⟨out, ⟨(t, Tree.decorate m [] out), rfl⟩⟩
theorem Tree.produce_result {e} (t : Tree e) (producer : RawExpr → Except String RawExpr) (m : List Nat → Bool) :
    (t.produce producer m).map Sigma.fst = producer e := by unfold Tree.produce; generalize h : producer e = result; cases result <;> rfl
/-- Retain an unchanged producer receipt and derive the complete output annotation
from its returned syntax. This does not equate original and output semantics. -/
def Tree.produceSyntax {e} (t : Tree e) (producer : RawExpr → Except String RawExpr) (ambient : Bool) :
    Except String (Σ out, { ts : Tree e × Tree out //
      producer e = .ok out ∧ ts.2 = Tree.fromRaw ambient out }) :=
  (t.produce producer (fun _ => ambient)).map fun ⟨out, ts⟩ =>
    ⟨out, ⟨(ts.val.1, Tree.fromRaw ambient out), ts.property, rfl⟩⟩
/-- Deriving output provenance adds no refusal or recursive child requirement. -/
theorem Tree.produceSyntax_result {e} (t : Tree e) (producer : RawExpr → Except String RawExpr)
    (ambient : Bool) : (t.produceSyntax producer ambient).map Sigma.fst = producer e := by
  calc
    _ = (t.produce producer (fun _ => ambient)).map Sigma.fst := by
      unfold Tree.produceSyntax
      generalize t.produce producer (fun _ => ambient) = result
      cases result <;> rfl
    _ = producer e := Tree.produce_result t producer _
/-- Actual success preserves the entire original tree and constructs the entire output tree. -/
theorem Tree.produceSyntax_ok {e out} (t : Tree e) (producer : RawExpr → Except String RawExpr)
    (ambient : Bool) (success : producer e = .ok out) :
    t.produceSyntax producer ambient = .ok ⟨out, ⟨(t, Tree.fromRaw ambient out), success, rfl⟩⟩ := by
  have receipt : t.produce producer (fun _ => ambient) =
      .ok ⟨out, ⟨(t, Tree.decorate (fun _ => ambient) [] out), success⟩⟩ := by
    unfold Tree.produce
    revert success
    generalize producer e = result
    intro success
    cases success
    rfl
  unfold Tree.produceSyntax
  rw [receipt]
  rfl
/-- Actual refusal preserves the producer's exact error before any output annotation exists. -/
theorem Tree.produceSyntax_error {e msg} (t : Tree e) (producer : RawExpr → Except String RawExpr)
    (ambient : Bool) (failure : producer e = .error msg) :
    t.produceSyntax producer ambient = .error msg := by
  have receipt : t.produce producer (fun _ => ambient) = .error msg := by
    unfold Tree.produce
    rw [failure]
  unfold Tree.produceSyntax
  rw [receipt]
  rfl
/-- Sequential annotation agrees with annotating the actual composed producer.
Only certificates are projected away; the complete original and final trees remain.
The intermediate output is passed unchanged to the second producer. -/
theorem Tree.produceSyntax_bind {e} (t : Tree e)
    (first second : RawExpr → Except String RawExpr) (ambient : Bool) :
    ((t.produceSyntax (fun raw => first raw >>= second) ambient).map
      (fun ⟨out, ts⟩ => (⟨out, ts.val⟩ : Σ out, Tree e × Tree out))) = (do
      let ⟨mid, before⟩ ← t.produceSyntax first ambient
      let ⟨out, after⟩ ← before.val.2.produceSyntax second ambient
      pure ⟨out, (before.val.1, after.val.2)⟩) := by
  have casesFirst : (∃ mid, first e = .ok mid) ∨ (∃ msg, first e = .error msg) := by
    cases h : first e with
    | ok mid => exact .inl ⟨mid, rfl⟩
    | error msg => exact .inr ⟨msg, rfl⟩
  rcases casesFirst with ⟨mid, hfirst⟩ | ⟨msg, hfirst⟩
  · have casesSecond : (∃ out, second mid = .ok out) ∨ (∃ msg, second mid = .error msg) := by
      cases h : second mid with
      | ok out => exact .inl ⟨out, rfl⟩
      | error msg => exact .inr ⟨msg, rfl⟩
    rcases casesSecond with ⟨out, hsecond⟩ | ⟨msg, hsecond⟩
    · have composed : (first e >>= second) = .ok out := by rw [hfirst]; exact hsecond
      rw [Tree.produceSyntax_ok t _ ambient composed, Tree.produceSyntax_ok t first ambient hfirst]
      simp [Bind.bind, Except.bind, Except.map, Tree.produceSyntax_ok _ second ambient hsecond] <;> rfl
    · have composed : (first e >>= second) = .error msg := by rw [hfirst]; exact hsecond
      rw [Tree.produceSyntax_error t _ ambient composed, Tree.produceSyntax_ok t first ambient hfirst]
      simp [Bind.bind, Except.bind, Except.map, Tree.produceSyntax_error _ second ambient hsecond]
  · have composed : (first e >>= second) = .error msg := by rw [hfirst]; rfl
    rw [Tree.produceSyntax_error t _ ambient composed, Tree.produceSyntax_error t first ambient hfirst]
    rfl
/-- Annotate the actual stateful hoist result without replaying callbacks or changing
its emitted program. Original and returned raw provenance remain separate. -/
def Tree.hoistSyntax {e} (t : Tree e) (C : Contract) [FreshNames] (rc : ElabRec C)
    (ambient : Bool) : ElabM (SProg C × (Σ out, Tree e × Tree out)) := do
  let (program, out) ← hoistWith C rc e
  pure (program, ⟨out, (t, Tree.fromRaw ambient out)⟩)
/-- The complete actual run retains scope, final context/counter, memo and every failure.
Only the returned raw expression gains provenance; no parent semantic premise is supplied. -/
theorem Tree.hoistSyntax_run {e} (t : Tree e) (C : Contract) [FreshNames] (rc : ElabRec C)
    (ambient : Bool) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    t.hoistSyntax C rc ambient sc st memo =
      (hoistWith C rc e sc st memo).map (fun (((program, out), st'), memo') =>
        (((program, ⟨out, (t, Tree.fromRaw ambient out)⟩), st'), memo')) := by
  change (hoistWith C rc e sc st memo >>= fun (((program, out), st'), memo') =>
    .ok (((program, (⟨out, (t, Tree.fromRaw ambient out)⟩ : Σ out, Tree e × Tree out)), st'), memo')) = _
  cases hoistWith C rc e sc st memo <;> rfl
/-- Actual annotated success contains exactly the original producer receipt and both trees.
The output tree is derived from the returned syntax, not from an assumed semantic relation. -/
theorem Tree.hoistSyntax_ok_iff {e out} (t original : Tree e) (output : Tree out)
    (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (program : SProg C)
    (sc : ElabScope) (st st' : ECtx × Nat) (memo memo' : CallMemo) :
    t.hoistSyntax C rc ambient sc st memo = .ok (((program, ⟨out, (original, output)⟩), st'), memo') ↔
      hoistWith C rc e sc st memo = .ok (((program, out), st'), memo') ∧
        original = t ∧ output = Tree.fromRaw ambient out := by
  rw [Tree.hoistSyntax_run]
  cases receipt : hoistWith C rc e sc st memo with
  | error msg => simp [Except.map]
  | ok result =>
    rcases result with ⟨⟨⟨P, raw⟩, state⟩, cache⟩
    constructor
    · intro success
      cases success
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨success, rfl, rfl⟩
      cases success
      rfl
/-- Annotating a refusal neither changes its message nor adds an output tree. -/
theorem Tree.hoistSyntax_error_iff {e msg} (t : Tree e) (C : Contract) [FreshNames] (rc : ElabRec C)
    (ambient : Bool) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    t.hoistSyntax C rc ambient sc st memo = .error msg ↔ hoistWith C rc e sc st memo = .error msg := by
  rw [Tree.hoistSyntax_run]
  cases hoistWith C rc e sc st memo <;> simp [Except.map]
/-- Erasing only the provenance recovers the complete original elaborator action. -/
theorem Tree.hoistSyntax_result {e} (t : Tree e) (C : Contract) [FreshNames] (rc : ElabRec C)
    (ambient : Bool) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; pure (program, out.1)) =
      hoistWith C rc e := by
  funext sc st memo
  change (t.hoistSyntax C rc ambient sc st memo >>= fun (((program, out), st'), memo') =>
    .ok (((program, out.1), st'), memo')) = _
  rw [Tree.hoistSyntax_run]
  cases hoistWith C rc e sc st memo <;> rfl
/-- A continuation receives the actual hoist output and final states exactly once.
The original scope is retained; returned context, counter and memo are passed onward. -/
theorem Tree.hoistSyntax_bind_run {e α} (t : Tree e) (C : Contract) [FreshNames] (rc : ElabRec C)
    (ambient : Bool) (next : SProg C → (Σ out, Tree e × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      (hoistWith C rc e sc st memo >>= fun (((program, out), st'), memo') =>
        next program ⟨out, (t, Tree.fromRaw ambient out)⟩ sc st' memo') := by
  change (t.hoistSyntax C rc ambient sc st memo >>= fun (((program, out), st'), memo') =>
    next program out sc st' memo') = _
  rw [Tree.hoistSyntax_run]
  cases hoistWith C rc e sc st memo <;> rfl
/-- Successful continuation recovers an actual intermediate producer receipt and exact final run.
No independently assumed decomposition or equality of intermediate and initial states is needed. -/
theorem Tree.hoistSyntax_bind_ok_iff {e α} (t : Tree e) (C : Contract) [FreshNames] (rc : ElabRec C)
    (ambient : Bool) (next : SProg C → (Σ out, Tree e × Tree out) → ElabM α)
    (sc : ElabScope) (st final : ECtx × Nat) (memo finalMemo : CallMemo) (value : α) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
        .ok ((value, final), finalMemo) ↔
      ∃ program out middle middleMemo,
        hoistWith C rc e sc st memo = .ok (((program, out), middle), middleMemo) ∧
        next program ⟨out, (t, Tree.fromRaw ambient out)⟩ sc middle middleMemo =
          .ok ((value, final), finalMemo) := by
  rw [Tree.hoistSyntax_bind_run]
  cases receipt : hoistWith C rc e sc st memo with
  | error msg => simp [bind, Except.bind]
  | ok result =>
    rcases result with ⟨⟨⟨program, out⟩, ⟨context, counter⟩⟩, middleMemo⟩
    simp only [bind, Except.bind]
    constructor
    · intro success
      exact ⟨program, out, (context, counter), middleMemo, rfl, success⟩
    · rintro ⟨P, raw, state, cache, receipt, success⟩
      cases receipt
      exact success
/-- Refusal occurs either in the producer or after its actual successful returned states.
The error itself carries no final state or memo. -/
theorem Tree.hoistSyntax_bind_error_iff {e α} (t : Tree e) (C : Contract) [FreshNames] (rc : ElabRec C)
    (ambient : Bool) (next : SProg C → (Σ out, Tree e × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (msg : String) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo = .error msg ↔
      hoistWith C rc e sc st memo = .error msg ∨
      ∃ program out middle middleMemo,
        hoistWith C rc e sc st memo = .ok (((program, out), middle), middleMemo) ∧
        next program ⟨out, (t, Tree.fromRaw ambient out)⟩ sc middle middleMemo = .error msg := by
  rw [Tree.hoistSyntax_bind_run]
  cases receipt : hoistWith C rc e sc st memo with
  | error err => simp [bind, Except.bind]
  | ok result =>
    rcases result with ⟨⟨⟨program, out⟩, ⟨context, counter⟩⟩, middleMemo⟩
    simp only [bind, Except.bind]
    constructor
    · intro failure
      exact Or.inr ⟨program, out, (context, counter), middleMemo, rfl, failure⟩
    · rintro (impossible | ⟨P, raw, state, cache, receipt, failure⟩)
      · cases impossible
      · cases receipt
        exact failure
/-- An actual producer receipt specializes the continuation at its returned, not original, states. -/
theorem Tree.hoistSyntax_bind_ok {e α out} (t : Tree e) (C : Contract) [FreshNames] (rc : ElabRec C)
    (ambient : Bool) (next : SProg C → (Σ out, Tree e × Tree out) → ElabM α)
    (sc : ElabScope) (st st' : ECtx × Nat) (memo memo' : CallMemo) (program : SProg C)
    (receipt : hoistWith C rc e sc st memo = .ok (((program, out), st'), memo')) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      next program ⟨out, (t, Tree.fromRaw ambient out)⟩ sc st' memo' := by
  rw [Tree.hoistSyntax_bind_run, receipt]; rfl
/-- A producer refusal prevents every continuation, including its state or memo effects. -/
theorem Tree.hoistSyntax_bind_error {e α msg} (t : Tree e) (C : Contract) [FreshNames] (rc : ElabRec C)
    (ambient : Bool) (next : SProg C → (Σ out, Tree e × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (receipt : hoistWith C rc e sc st memo = .error msg) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo = .error msg := by
  rw [Tree.hoistSyntax_bind_run, receipt]; rfl
/-- A whole numeric fold reaches its continuation at the original state without any callback.
Fractional children need not fold independently; only the actual whole-fold receipt is used. -/
theorem Tree.hoistSyntax_num_bind {e α k} (t : Tree e) (C : Contract) [FreshNames] (rc : ElabRec C)
    (ambient : Bool) (next : SProg C → (Σ out, Tree e × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (folded : e.foldConst = .ok (.num k)) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      next [] ⟨.num k, (t, Tree.fromRaw ambient (.num k))⟩ sc st memo := by
  apply Tree.hoistSyntax_bind_ok
  rw [SuccessfulExpr.Normalize.foldConst_hoist_num C rc folded]
  rfl
/-- Actual folding refusal occurs before both recursive callbacks and the continuation. -/
theorem Tree.hoistSyntax_fold_error_bind {e α msg} (t : Tree e) (C : Contract) [FreshNames] (rc : ElabRec C)
    (ambient : Bool) (next : SProg C → (Σ out, Tree e × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (folded : e.foldConst = .error msg) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo = .error msg := by
  apply Tree.hoistSyntax_bind_error
  rw [SuccessfulExpr.Normalize.foldConst_hoist_error C rc folded]
  rfl
/-- The complete negative-fold action exposes all three failure boundaries in order.
No child or narrowing success is assumed, and later actions use only returned states. -/
theorem Tree.hoistSyntax_neg_bind_run {e α k} (t : Tree e) (C : Contract) [FreshNames]
    (rc : ElabRec C) (ambient : Bool) (next : SProg C → (Σ out, Tree e × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (folded : e.foldConst = .ok (.unop .neg (.num k))) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      (rc.hoist (.num k) sc st memo >>= fun (((P, a), st₁), memo₁) =>
        narrowCapture C (.unop .neg a) sc st₁ memo₁ >>= fun (((Q, out), st₂), memo₂) =>
          next (P ++ Q) ⟨out, (t, Tree.fromRaw ambient out)⟩ sc st₂ memo₂) := by
  rw [Tree.hoistSyntax_bind_run, SuccessfulExpr.Normalize.foldConst_hoist_neg C rc folded]
  change ((rc.hoist (.num k) sc st memo >>= fun (((P, a), st₁), memo₁) =>
    narrowCapture C (.unop .neg a) sc st₁ memo₁ >>= fun (((Q, out), st₂), memo₂) =>
      .ok (((P ++ Q, out), st₂), memo₂)) >>= fun (((P, out), st₂), memo₂) =>
        next P ⟨out, (t, Tree.fromRaw ambient out)⟩ sc st₂ memo₂) = _
  cases rc.hoist (.num k) sc st memo with
  | error msg => rfl
  | ok result =>
    rcases result with ⟨⟨⟨P, a⟩, st₁⟩, memo₁⟩
    change ((narrowCapture C (.unop .neg a) sc st₁ memo₁ >>= fun (((Q, out), st₂), memo₂) =>
      .ok (((P ++ Q, out), st₂), memo₂)) >>= fun (((P', out), st₂), memo₂) =>
        next P' ⟨out, (t, Tree.fromRaw ambient out)⟩ sc st₂ memo₂) =
      (narrowCapture C (.unop .neg a) sc st₁ memo₁ >>= fun (((Q, out), st₂), memo₂) =>
        next (P ++ Q) ⟨out, (t, Tree.fromRaw ambient out)⟩ sc st₂ memo₂)
    cases narrowCapture C (.unop .neg a) sc st₁ memo₁ <;> rfl
/-- Equality of the one reached negative-fold callback run preserves the complete action.
Unrelated callback inputs need not agree; narrowing uses the actual returned states. -/
theorem Tree.hoistSyntax_neg_callback_congr {e α k} (t : Tree e) (C : Contract) [FreshNames]
    (rc rc' : ElabRec C) (ambient : Bool)
    (next : SProg C → (Σ out, Tree e × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (folded : e.foldConst = .ok (.unop .neg (.num k)))
    (callback : rc.hoist (.num k) sc st memo = rc'.hoist (.num k) sc st memo) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      (do let (program, out) ← t.hoistSyntax C rc' ambient; next program out) sc st memo := by
  rw [Tree.hoistSyntax_neg_bind_run t C rc ambient next sc st memo folded,
    Tree.hoistSyntax_neg_bind_run t C rc' ambient next sc st memo folded, callback]
/-- A negative fold sequences its real child callback, narrowing action and continuation.
Each receipt is at the preceding action's returned context/counter/memo. -/
theorem Tree.hoistSyntax_neg_bind_ok {e α k a out} (t : Tree e) (C : Contract) [FreshNames]
    (rc : ElabRec C) (ambient : Bool) (next : SProg C → (Σ out, Tree e × Tree out) → ElabM α)
    (sc : ElabScope) (st st₁ st₂ : ECtx × Nat) (memo memo₁ memo₂ : CallMemo) (P Q : SProg C)
    (folded : e.foldConst = .ok (.unop .neg (.num k)))
    (child : rc.hoist (.num k) sc st memo = .ok (((P, a), st₁), memo₁))
    (capture : narrowCapture C (.unop .neg a) sc st₁ memo₁ = .ok (((Q, out), st₂), memo₂)) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      next (P ++ Q) ⟨out, (t, Tree.fromRaw ambient out)⟩ sc st₂ memo₂ := by
  rw [Tree.hoistSyntax_neg_bind_run t C rc ambient next sc st memo folded, child]
  change (narrowCapture C (.unop .neg a) sc st₁ memo₁ >>= fun (((Q', out'), s''), m'') =>
    next (P ++ Q') ⟨out', (t, Tree.fromRaw ambient out')⟩ sc s'' m'') = _
  rw [capture]
  rfl
/-- Successful negative-fold continuation yields actual child and narrowing receipts.
Both intermediate contexts and memos are recovered, rather than assumed unchanged. -/
theorem Tree.hoistSyntax_neg_bind_ok_iff {e α k} (t : Tree e) (C : Contract) [FreshNames]
    (rc : ElabRec C) (ambient : Bool) (next : SProg C → (Σ out, Tree e × Tree out) → ElabM α)
    (sc : ElabScope) (st final : ECtx × Nat) (memo finalMemo : CallMemo) (value : α)
    (folded : e.foldConst = .ok (.unop .neg (.num k))) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
        .ok ((value, final), finalMemo) ↔
      ∃ P a st₁ memo₁ Q out st₂ memo₂,
        rc.hoist (.num k) sc st memo = .ok (((P, a), st₁), memo₁) ∧
        narrowCapture C (.unop .neg a) sc st₁ memo₁ = .ok (((Q, out), st₂), memo₂) ∧
        next (P ++ Q) ⟨out, (t, Tree.fromRaw ambient out)⟩ sc st₂ memo₂ =
          .ok ((value, final), finalMemo) := by
  rw [Tree.hoistSyntax_neg_bind_run t C rc ambient next sc st memo folded]
  cases child : rc.hoist (.num k) sc st memo with
  | error msg => simp [bind, Except.bind]
  | ok result =>
    rcases result with ⟨⟨⟨P, a⟩, ⟨ctx₁, n₁⟩⟩, memo₁⟩
    simp only [bind, Except.bind]
    cases capture : narrowCapture C (.unop .neg a) sc (ctx₁, n₁) memo₁ with
    | error msg => simp [bind, Except.bind, and_assoc, capture]
    | ok result =>
      rcases result with ⟨⟨⟨Q, out⟩, ⟨ctx₂, n₂⟩⟩, memo₂⟩
      simp [bind, Except.bind, and_assoc, capture]
/-- Actual narrowing failure after a successful child prevents the continuation.
The failure is checked at the child's returned states, without inventing returned error states. -/
theorem Tree.hoistSyntax_neg_bind_capture_error {e α k a msg} (t : Tree e) (C : Contract) [FreshNames]
    (rc : ElabRec C) (ambient : Bool) (next : SProg C → (Σ out, Tree e × Tree out) → ElabM α)
    (sc : ElabScope) (st st₁ : ECtx × Nat) (memo memo₁ : CallMemo) (P : SProg C)
    (folded : e.foldConst = .ok (.unop .neg (.num k)))
    (child : rc.hoist (.num k) sc st memo = .ok (((P, a), st₁), memo₁))
    (capture : narrowCapture C (.unop .neg a) sc st₁ memo₁ = .error msg) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo = .error msg := by
  rw [Tree.hoistSyntax_neg_bind_run t C rc ambient next sc st memo folded, child]
  change (narrowCapture C (.unop .neg a) sc st₁ memo₁ >>= fun (((Q, out), st₂), memo₂) =>
    next (P ++ Q) ⟨out, (t, Tree.fromRaw ambient out)⟩ sc st₂ memo₂) = _
  rw [capture]
  rfl
/-- Actual first-match origin used by named function ordering and named struct hoisting. -/
def namedOrigin (key : String) (ns : List String) (args : List RawExpr) : Option Nat :=
  CalleeAliases.firstIndex key (ns.zip args)
/-- A selected argument is an actual original occurrence, even with repeated names. -/
theorem namedOrigin_some {key ns args i} (h : namedOrigin key ns args = some i) :
    ∃ e, args[i]? = some e ∧ Semantics.lookupBy key (ns.zip args) = some e := by
  obtain ⟨e, he⟩ := CalleeAliases.firstIndex_key h
  exact ⟨e, (List.getElem?_zip_eq_some.mp he).2, CalleeAliases.lookupBy_eq_some_iff.mpr ⟨i, h, he⟩⟩
/-- Missing original values use the unchanged producer's synthetic zero. -/
theorem namedOrigin_none {key ns args} (h : namedOrigin key ns args = none) :
    (Semantics.lookupBy key (ns.zip args)).getD (.num 0) = .num 0 := by
  rw [CalleeAliases.lookupBy_eq_none_iff.mpr h]; rfl
/-- Declaration order retains first-match positions; origins need not be injective. -/
def namedSelections (ns : List String) (args : List RawExpr) (parameters : List String) : List (Option Nat × RawExpr) :=
  parameters.map fun key => (namedOrigin key ns args, (Semantics.lookupBy key (ns.zip args)).getD (.num 0))
/-- Exact pre-recursion list for orderNamed and pre-hoist list for named structs.
Original mapM fuel and hoist state equations remain local callback obligations. -/
theorem namedSelections_values (ns : List String) (args : List RawExpr) (parameters : List String) :
    (namedSelections ns args parameters).map Prod.snd = parameters.map (fun key => (Semantics.lookupBy key (ns.zip args)).getD (.num 0)) := by
  simp only [namedSelections, List.map_map]; rfl
/-- Actual declaration-order selection transports complete raw subtrees, including
repeated origins and synthetic zero. This is before recursive normalization or hoisting;
transport through those callbacks remains a separate local obligation. -/
theorem named_selected_subtrees (ambient : Bool) (f : String)
    (ns : List String) (args : List RawExpr) (ps : List String)
    (j : Nat) (key : String) (keyAt : ps[j]? = some key) :
    let selected := (namedSelections ns args ps).map Prod.snd
    match namedOrigin key ns args with
    | some i => ∀ suffix,
        (Tree.fromRaw ambient (.call f selected)).at (j :: suffix) =
          (Tree.fromRaw ambient (.named f ns args)).at (i :: suffix)
    | none => ∀ suffix,
        (Tree.fromRaw ambient (.call f selected)).at (j :: suffix) =
          (Tree.fromRaw ambient (.num 0)).at suffix := by
  dsimp only
  have selected : ((namedSelections ns args ps).map Prod.snd)[j]? =
      some ((Semantics.lookupBy key (ns.zip args)).getD (.num 0)) := by
    rw [namedSelections_values, List.getElem?_map, keyAt]; rfl
  cases origin : namedOrigin key ns args with
  | none =>
    intro suffix
    rw [Tree.fromRaw_at_child ambient selected, namedOrigin_none origin]
  | some i =>
    obtain ⟨e, original, lookup⟩ := namedOrigin_some origin
    intro suffix
    rw [Tree.fromRaw_at_child ambient selected, Tree.fromRaw_at_child ambient original]
    exact congrArg (fun value : Option RawExpr =>
      (Tree.fromRaw ambient (value.getD (.num 0))).at suffix) lookup
/-- Transport an established original placement into an actual selected declaration slot.
Repeated selections may share the same origin; this is before recursive callbacks. -/
def Placement.namedSelected {ambient f ns args ps E Δ τ σ}
    {root : AnnotatedExpr.Expr E Δ τ} {child : AnnotatedExpr.Expr E Δ σ}
    (inner : Placement (Tree.fromRaw ambient (.named f ns args)) root child)
    {j i : Nat} {key : String} {suffix : List Nat} (keyAt : ps[j]? = some key)
    (selected : namedOrigin key ns args = some i) (pathEq : inner.rawPath = i :: suffix) :
    Placement (Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd))) root child where
  toChildLink := inner.toChildLink
  rawPath := j :: suffix
  original := inner.original
  tree := inner.tree
  origin := by
    have subtrees := named_selected_subtrees ambient f ns args ps j key keyAt
    simp only [selected] at subtrees
    have found := inner.origin
    rw [pathEq] at found
    exact (subtrees suffix).trans found
  checked := inner.checked
/-- A missing zipped value selects the separate synthetic-zero provenance tree.
The selected placement gains a declaration prefix, never a fictional original argument. -/
def Placement.namedDefault {ambient f ns args ps E Δ τ σ}
    {root : AnnotatedExpr.Expr E Δ τ} {child : AnnotatedExpr.Expr E Δ σ}
    (inner : Placement (Tree.fromRaw ambient (.num 0)) root child)
    {j : Nat} {key : String} (keyAt : ps[j]? = some key)
    (missing : namedOrigin key ns args = none) :
    Placement (Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd))) root child where
  toChildLink := inner.toChildLink
  rawPath := j :: inner.rawPath
  original := inner.original
  tree := inner.tree
  origin := by
    have subtrees := named_selected_subtrees ambient f ns args ps j key keyAt
    simp only [missing] at subtrees
    exact (subtrees inner.rawPath).trans inner.origin
  checked := inner.checked
/-- Transport a selected child's placement back to its actual first-match named origin.
This is pre-recursion selection only; a synthetic default has no original occurrence. -/
def Placement.namedOriginal {ambient f ns args ps E Δ τ σ}
    {root : AnnotatedExpr.Expr E Δ τ} {child : AnnotatedExpr.Expr E Δ σ}
    (inner : Placement (Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd))) root child)
    {j i : Nat} {key : String} {suffix : List Nat} (keyAt : ps[j]? = some key)
    (selected : namedOrigin key ns args = some i) (pathEq : inner.rawPath = j :: suffix) :
    Placement (Tree.fromRaw ambient (.named f ns args)) root child where
  toChildLink := inner.toChildLink
  rawPath := i :: suffix
  original := inner.original
  tree := inner.tree
  origin := by
    have subtrees := named_selected_subtrees ambient f ns args ps j key keyAt
    simp only [selected] at subtrees
    have found := inner.origin
    rw [pathEq] at found
    exact (subtrees suffix).symm.trans found
  checked := inner.checked
/-- Total pre-recursion source transport: actual origins remain in the named tree;
missing zipped values retain a separate synthetic-zero tree instead of a fictional origin. -/
def Placement.namedSource {ambient f ns args ps E Δ τ σ}
    {root : AnnotatedExpr.Expr E Δ τ} {child : AnnotatedExpr.Expr E Δ σ}
    (inner : Placement (Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd))) root child)
    {j : Nat} {key : String} {suffix : List Nat} (keyAt : ps[j]? = some key)
    (pathEq : inner.rawPath = j :: suffix) :
    Placement (Tree.fromRaw ambient (.named f ns args)) root child ⊕
      Placement (Tree.fromRaw ambient (.num 0)) root child := by
  cases origin : namedOrigin key ns args with
  | some i => exact .inl (inner.namedOriginal keyAt origin pathEq)
  | none =>
    refine .inr {
      toChildLink := inner.toChildLink
      rawPath := suffix
      original := inner.original
      tree := inner.tree
      checked := inner.checked
      origin := ?_ }
    have subtrees := named_selected_subtrees ambient f ns args ps j key keyAt
    simp only [origin] at subtrees
    have found := inner.origin
    rw [pathEq] at found
    exact (subtrees suffix).symm.trans found
/-- Reordered or repeated origins retain their entire original mode subtree.
Synthetic arguments have an explicit mode, rather than borrowing a missing child's mode. -/
def namedMode (m : AnnotatedExpr.Mode) (synthetic : Bool) (origin : Option Nat) : AnnotatedExpr.Mode :=
  match origin with | none => fun _ => synthetic | some i => m.child i
/-- Named selection preserves the mode at every descendant of the selected original. -/
theorem namedMode_some (m : AnnotatedExpr.Mode) (b : Bool) (i : Nat) (path : List Nat) :
    namedMode m b (some i) path = m (i :: path) := rfl
/-- Syntax-derived named modes are constructed from the actual selected raw subtrees.
This covers every suffix and synthetic default, before recursive callbacks run. -/
theorem named_selected_modes (ambient : Bool) (f : String) (ns : List String) (args : List RawExpr)
    (ps : List String) (j : Nat) (key : String) (keyAt : ps[j]? = some key) :
    ((Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd))).mode ambient).child j =
      namedMode ((Tree.fromRaw ambient (.named f ns args)).mode ambient) ambient (namedOrigin key ns args) := by
  have subtrees := named_selected_subtrees ambient f ns args ps j key keyAt
  cases origin : namedOrigin key ns args with
  | some i =>
    simp only [origin] at subtrees
    funext suffix
    exact congrArg (fun query : Option (Σ raw, Tree raw) =>
      (query.map (fun child => child.2.checked)).getD ambient) (subtrees suffix)
  | none =>
    simp only [origin] at subtrees
    funext suffix
    change ((Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd))).mode ambient) (j :: suffix) = ambient
    unfold Tree.mode
    rw [subtrees suffix]
    cases suffix with
    | nil =>
      change (Tree.fromRaw ambient (.num 0)).checked = ambient
      exact Tree.checked_fromRaw ambient (.num 0)
    | cons i suffix =>
      simp only [Tree.at, children, RawExpr.parts, List.length_nil, Nat.not_lt_zero, ↓reduceDIte,
        Option.map_none, Option.getD_none]
/-- Reuse the producer callback exposed by Normalize; no second guard implementation. -/
def namedStep (funs : List (Name × FunDecl)) : RawExpr → Except String RawExpr :=
  SuccessfulExpr.Normalize.orderNamedStep funs
/-- The selected subtrees above belong to the actual declared-function callback,
with unchanged original-name/effect guards and modular declaration shadowing. -/
theorem named_step_selected (funs : List (Name × FunDecl)) (f g : String)
    (ns : List String) (args : List RawExpr) (d : FunDecl)
    (found : funs.find? (·.1 == f) = some (g, d))
    (names : (ns.length == (d.params.map Prod.fst).length && (d.params.map Prod.fst).all ns.contains) = true)
    (effects : (ns != d.params.map Prod.fst && args.any (·.hasIncDec)) = false) :
    namedStep funs (.named f ns args) =
      .ok (.call f ((namedSelections ns args (d.params.map Prod.fst)).map Prod.snd)) := by
  rw [namedSelections_values]
  simp only [namedStep, SuccessfulExpr.Normalize.orderNamedStep, found,
    names, effects, Bool.false_eq_true, reduceIte, pure_bind]; rfl
/-- The selected list is processed at the ORIGINAL input's predecessor fuel. -/
theorem orderNamed_selected (funs : List (Name × FunDecl)) (f g : String) (ns : List String)
    (args es : List RawExpr) (d : FunDecl) (found : funs.find? (·.1 == f) = some (g, d))
    (names : (ns.length == (d.params.map (·.1)).length && (d.params.map (·.1)).all ns.contains) = true)
    (effects : (ns != d.params.map (·.1) && args.any (·.hasIncDec)) = false)
    (children : ((namedSelections ns args (d.params.map (·.1))).map Prod.snd).mapM
      (RawExpr.mapMFuel (namedStep funs) (RawExpr.mapMSlack + (RawExpr.named f ns args).fuel - 1)) = .ok es) :
    (RawExpr.named f ns args).orderNamed funs = .ok (.call f es) := by
  apply (SuccessfulExpr.Normalize.orderNamed_named_run funs f g ns args (.call f es) d found).2
  refine ⟨names, effects, es, rfl, ?_⟩
  simpa only [namedSelections_values, namedStep, SuccessfulExpr.Normalize.orderNamedFuel] using children
/-- Full named-struct computation: unchanged guards and exactly the selected callback,
including its scope, locals, counter, memo and all failures. -/
theorem named_struct_eq (C : Contract) [FreshNames] (rc : ElabRec C) (f : String)
    (ns : List String) (args : List RawExpr) :
    hoistWith C rc (.named f ns args) = (do
      let fs := (C.structFields f).map (·.1)
      if fs.isEmpty then throw s!"{f}(\{…}): {f} is not a struct or a function declared before this one"
      unless ns.length == fs.length && fs.all ns.contains do
        throw s!"{f}(\{…}) names each member of {f} once: {fs}"
      if ns != fs && args.any (·.hasIncDec) then
        throw s!"{f}(\{…}): an argument with an effect, out of the members' order"
      rc.hoist (.call f ((namedSelections ns args fs).map Prod.snd))) := by
  simp only [namedSelections_values]; rfl
/-- Named-struct selection invokes its real callback at the original state, then passes
that callback's complete output and returned states to the annotated continuation. -/
theorem Tree.hoistSyntax_named_bind_run {α} (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr) (t : Tree (.named f ns args))
    (ambient : Bool) (next : SProg C → (Σ out, Tree (.named f ns args) × Tree out) → ElabM α)
    (nonempty : ((C.structFields f).map Prod.fst).isEmpty = false)
    (names : (ns.length == ((C.structFields f).map Prod.fst).length &&
      ((C.structFields f).map Prod.fst).all ns.contains) = true)
    (effects : (ns != (C.structFields f).map Prod.fst && args.any (·.hasIncDec)) = false)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      (rc.hoist (.call f ((namedSelections ns args ((C.structFields f).map Prod.fst)).map Prod.snd))
        sc st memo >>= fun (((program, out), st'), memo') =>
          next program ⟨out, (t, Tree.fromRaw ambient out)⟩ sc st' memo') := by
  rw [Tree.hoistSyntax_bind_run, named_struct_eq]
  simp only [nonempty, names, effects, Bool.false_eq_true, reduceIte, pure_bind]
/-- Under the actual named guards, only the selected call's callback run must agree.
The equation preserves synthetic defaults, repeated origins and returned context/memo. -/
theorem Tree.hoistSyntax_named_callback_congr {α} (C : Contract) [FreshNames] (rc rc' : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr) (t : Tree (.named f ns args))
    (ambient : Bool) (next : SProg C → (Σ out, Tree (.named f ns args) × Tree out) → ElabM α)
    (nonempty : ((C.structFields f).map Prod.fst).isEmpty = false)
    (names : (ns.length == ((C.structFields f).map Prod.fst).length &&
      ((C.structFields f).map Prod.fst).all ns.contains) = true)
    (effects : (ns != (C.structFields f).map Prod.fst && args.any (·.hasIncDec)) = false)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (callback : rc.hoist (.call f ((namedSelections ns args ((C.structFields f).map Prod.fst)).map Prod.snd))
      sc st memo = rc'.hoist (.call f ((namedSelections ns args ((C.structFields f).map Prod.fst)).map Prod.snd))
      sc st memo) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      (do let (program, out) ← t.hoistSyntax C rc' ambient; next program out) sc st memo := by
  rw [Tree.hoistSyntax_named_bind_run C rc f ns args t ambient next nonempty names effects,
    Tree.hoistSyntax_named_bind_run C rc' f ns args t ambient next nonempty names effects, callback]
/-- The original argument effect guard refuses before selection's callback or continuation.
Effects in omitted zipped arguments are still part of this unchanged producer guard. -/
theorem Tree.hoistSyntax_named_effect_error {α} (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr) (t : Tree (.named f ns args))
    (ambient : Bool) (next : SProg C → (Σ out, Tree (.named f ns args) × Tree out) → ElabM α)
    (nonempty : ((C.structFields f).map Prod.fst).isEmpty = false)
    (names : (ns.length == ((C.structFields f).map Prod.fst).length &&
      ((C.structFields f).map Prod.fst).all ns.contains) = true)
    (effects : (ns != (C.structFields f).map Prod.fst && args.any (·.hasIncDec)) = true)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      .error s!"{f}(\{…}): an argument with an effect, out of the members' order" := by
  apply Tree.hoistSyntax_bind_error
  rw [named_struct_eq]
  simp only [nonempty, names, effects, Bool.false_eq_true, reduceIte, pure_bind]
  rfl
private theorem reduce_eqv (a : Source.Q) : a.reduce.Eqv a := by
  let g := Nat.gcd a.num.natAbs a.den
  have hn : a.num / (g : Int) * g = a.num := Int.ediv_mul_cancel_of_dvd (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
  have hd : ((a.den / g : Nat) : Int) * g = a.den := by
    simpa only [Int.natCast_mul] using congrArg (fun k : Nat => (k : Int)) (Nat.div_mul_cancel (Nat.gcd_dvd_right a.num.natAbs a.den))
  change a.num / (g : Int) * (a.den : Int) = a.num * ((a.den / g : Nat) : Int)
  calc
    _ = a.num / (g : Int) * (((a.den / g : Nat) : Int) * g) := congrArg (fun z : Int => a.num / (g : Int) * z) hd.symm
    _ = (a.num / (g : Int) * g) * ((a.den / g : Nat) : Int) := by ac_rfl
    _ = _ := congrArg (fun z : Int => z * ((a.den / g : Nat) : Int)) hn
private theorem reduce_coprime (a : Source.Q) : Nat.gcd a.reduce.num.natAbs a.reduce.den = 1 := by
  have hn : (Nat.gcd a.num.natAbs a.den : Int) ∣ a.num := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  simp only [Source.Q.reduce, Int.natAbs_ediv_of_dvd hn, Int.natAbs_natCast]
  exact Nat.gcd_div_gcd_div_gcd_of_pos_right a.den_pos
/-- Actual Source bounded reduction preserves rational value and yields coprime fields; no bound is assumed away. -/
theorem bounded_normalform {a q : Source.Q} (h : a.bounded = some q) : q.Eqv a ∧ Nat.gcd q.num.natAbs q.den = 1 := by
  unfold Source.Q.bounded at h; dsimp only at h; split at h
  · cases Option.some.inj h; exact ⟨reduce_eqv a, reduce_coprime a⟩
  · cases h
private theorem integer_normalform (q : Source.Q) (k : Int) (hc : Nat.gcd q.num.natAbs q.den = 1)
    (hn : q.num = k * q.den) : q = Source.Q.ofInt k := by
  have hd : q.den ∣ q.num.natAbs := Int.ofNat_dvd_left.mp ⟨k, by rw [hn, Int.mul_comm]⟩
  have hd1 : q.den = 1 := (Nat.gcd_eq_right_iff_dvd.mpr hd).symm.trans hc
  cases q with
  | mk num den pos => dsimp at hd1 hn; subst den; simp at hn; subst num; rfl
/-- An integral pre-reduction rational has exactly the canonical integer result on actual Source success.
Compose still derives the numerator equation from its original spelling and whole-fold receipt. -/
theorem bounded_integer {a q : Source.Q} {k : Int} (h : a.bounded = some q)
    (integer : a.num = k * a.den) : q = Source.Q.ofInt k := by
  obtain ⟨eqv, coprime⟩ := bounded_normalform h
  apply integer_normalform q k coprime
  apply Int.eq_of_mul_eq_mul_right (a := (a.den : Int)) (by have := a.den_pos; omega)
  calc
    q.num * (a.den : Int) = a.num * (q.den : Int) := eqv
    _ = (k * (q.den : Int)) * (a.den : Int) := by rw [integer]; ac_rfl
/-- Actual inferred folded literal; no separate child typing is required. -/
structure Literal (T : Tables) (R : Registry) (Γ : Source.Ctx) (out : RawExpr) where
  source : Syn .expr
  value : Source.Q
  typed : Typed Γ source (.rational value)
  spelling : ExprX T R out source
  inference : ∀ n, Typed.inferN (n + 1) Γ source = some ⟨.rational value, typed⟩
  resolved : typed.toR = .const value
/-- Annotate the actual chosen literal using its complete syntax-derived output provenance.
Raw descendants remain provenance only: the resolved constant has no expression children. -/
def Literal.annotate {T R Γ out} (l : Literal T R Γ out) (ambient : Bool) :
    AnnotatedExpr.Expr Γ.env Γ.tys (.rational l.value) :=
  ⟨l.typed.toR, (Tree.fromRaw ambient out).mode ambient⟩
/-- A folded output root has an actual placement without a pre-fold semantic assumption. -/
def Literal.placement {T R Γ out} (l : Literal T R Γ out) (ambient : Bool) :
    Placement (Tree.fromRaw ambient out) (l.annotate ambient) (l.annotate ambient) where
  path := []
  occurrence := rfl
  rawPath := []
  original := out
  tree := Tree.fromRaw ambient out
  origin := rfl
  checked := rfl
/-- Constant collapse does not fabricate runtime children for retained raw syntax. -/
theorem Literal.annotate_no_child {T R Γ out} (l : Literal T R Γ out)
    (ambient : Bool) (i : Nat) (path : List Nat) : (l.annotate ambient).at (i :: path) = none := by
  simp only [Literal.annotate, AnnotatedExpr.Expr.at, l.resolved,
    AnnotatedExpr.Term.at, AnnotatedExpr.Term.parts]
  cases i <;> rfl
/-- The actual literal branch has a complete Source-compatible constant computation. -/
theorem Literal.eval {T R Γ out} (l : Literal T R Γ out) (m : AnnotatedExpr.Mode)
    (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat)
    (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (AnnotatedExpr.Expr.mk l.typed.toR m).eval G F (n + 1) p known = pure (.const l.value) := by
  unfold AnnotatedExpr.Expr.eval AnnotatedExpr.Expr.erase; rw [l.resolved]; cases known <;> rfl
/-- Whole-expression folding either preserves the input or constructs its actual literal.
The original tree remains available via Tree.produce; this never replays fractional children. -/
theorem fold_literal {T R Γ e out} (run : e.foldConst = .ok out) :
    out = e ∨ Nonempty (Literal T R Γ out) := (ElabHoist.foldConst_same_or_lit e out run).imp id fun h => by
  unfold RawExpr.isLit at h; split at h <;> cases h <;>
    exact ⟨⟨_, _, .const rfl rfl rfl, (by first | exact .num _ | exact .neg (.num _)), fun _ => rfl, rfl⟩⟩
/-- Actual inferred folding transports an established placement while retaining ORIGINAL
raw provenance and the complete resolved mode. Output provenance remains a separate tree. -/
theorem Placement.foldInput {T R Γ e out s τ σ} {d : Typed Γ s τ}
    {child : AnnotatedExpr.Expr Γ.env Γ.tys σ} (C : Contract) (n : Nat)
    (input : SuccessfulExpr.Input T R C e s)
    (inference : Typed.inferN (n + 1) Γ s = some ⟨τ, d⟩) (run : e.foldConst = .ok out)
    (raw : Tree e) (mode : AnnotatedExpr.Mode)
    (link : Placement raw (AnnotatedExpr.Expr.mk d.toR mode) child) :
    ∃ t, ∃ folded : Typed Γ t τ,
      Nonempty (SuccessfulExpr.Input T R C out t) ∧
      Typed.inferN (n + 1) Γ t = some ⟨τ, folded⟩ ∧
      ∃ moved : Placement raw (AnnotatedExpr.Expr.mk folded.toR mode) child,
        moved.path = link.path ∧ moved.rawPath = link.rawPath ∧
        (⟨moved.original, moved.tree⟩ : Σ r, Tree r) = ⟨link.original, link.tree⟩ := by
  obtain ⟨t, folded, carrier, inferred, aligned, _⟩ :=
    SuccessfulExpr.Normalize.foldConst_input_inferN_preserves C n input inference run
  let moved : Placement raw (AnnotatedExpr.Expr.mk folded.toR mode) child := {
    path := link.path
    occurrence := by simpa only [← aligned] using link.occurrence
    rawPath := link.rawPath
    original := link.original
    tree := link.tree
    origin := link.origin
    checked := link.checked }
  exact ⟨t, folded, carrier, inferred, moved, rfl, rfl, rfl⟩
/-- Exact selected entry, original arguments and typing; no global registry premise or evaluation certificate. -/
structure Registered (T : Tables) (R : Registry) (Γ : Source.Ctx)
    (f : String) (args : List RawExpr) (τ : STy) where
  entry : CallSpelling
  selected : R.lookup f = some entry
  source : Syn .expr
  spelled : entry.spell args = some source
  typed : Typed Γ source τ
  provenance : Tree (.call f args)
/-- Expose every original argument without child typing; consumers separately identify evaluated occurrences. -/
def Registered.child {T R Γ f args τ} (a : Registered T R Γ f args τ)
    (i : Fin args.length) : Tree args[i] := a.provenance.child i
/-- Retain the actual unchanged registered decoder equation. -/
theorem Registered.decode {T R Γ f args τ} (a : Registered T R Γ f args τ) : Calls.expr T R (.call f args) = some a.source := by simp only [Calls.expr, a.selected, a.spelled]
/-- The unchanged spelling relation includes the selected registered entry. -/
theorem Registered.spelling {T R Γ f args τ} (a : Registered T R Γ f args τ) : ExprX T R (.call f args) a.source := .claimed a.selected a.spelled
/-- Exact index bridge; mode placement is supplied separately, never a replacement derivation. -/
def Registered.annotate {T R Γ f args τ} (r : Registered T R Γ f args τ) (m : AnnotatedExpr.Mode) : AnnotatedExpr.Expr Γ.env Γ.tys τ := ⟨r.typed.toR, m⟩
theorem Registered.erase_annotate {T R Γ f args τ} (r : Registered T R Γ f args τ) (m : AnnotatedExpr.Mode) : (r.annotate m).erase = r.typed.toR := rfl
/-- Execute the actual selected spelling and inference, retaining the chosen derivation's equation. -/
def Registered.infer (T : Tables) (R : Registry) (Γ : Source.Ctx) (f : String) (args : List RawExpr) (n : Nat) (mode : List Nat → Bool) : Option (Σ τ, { r : Registered T R Γ f args τ // Typed.inferN n Γ r.source = some ⟨τ, r.typed⟩ }) :=
  match hl : R.lookup f with
  | none => none
  | some entry => match hs : entry.spell args with
    | none => none
    | some source => match hi : Typed.inferN n Γ source with
      | none => none
      | some ⟨τ, d⟩ => some ⟨τ, ⟨⟨entry, hl, source, hs, d, Tree.decorate mode [] (.call f args)⟩, hi⟩⟩
/-- The constructor adds no refusal to selected spelling followed by actual inference. -/
theorem Registered.infer_isSome (T : Tables) (R : Registry) (Γ : Source.Ctx) (f : String) (args : List RawExpr) (n : Nat) (m : List Nat → Bool) :
    (Registered.infer T R Γ f args n m).isSome = (R.lookup f).any (fun c => (c.spell args).any (fun s => (Typed.inferN n Γ s).isSome)) := by
  unfold Registered.infer; repeat' (split <;> simp_all only [Option.any, Option.isSome_none, Option.isSome_some])
/-- Actual inference with syntax-derived complete raw provenance; resolved placement remains a local obligation. -/
def Registered.inferSyntax (T : Tables) (R : Registry) (Γ : Source.Ctx) (f : String) (args : List RawExpr) (n : Nat) (ambient : Bool) :
    Option (Σ τ, { r : Registered T R Γ f args τ // Typed.inferN n Γ r.source = some ⟨τ, r.typed⟩ ∧ r.provenance = Tree.fromRaw ambient (.call f args) }) :=
  (Registered.infer T R Γ f args n (fun _ => ambient)).map fun ⟨τ, r⟩ =>
    ⟨τ, ⟨{ r.val with provenance := Tree.fromRaw ambient (.call f args) }, r.property, rfl⟩⟩
/-- Deriving raw modes introduces no refusal, child typing requirement, or different inference result. -/
theorem Registered.inferSyntax_isSome (T : Tables) (R : Registry) (Γ : Source.Ctx) (f : String) (args : List RawExpr) (n : Nat) (ambient : Bool) :
    (Registered.inferSyntax T R Γ f args n ambient).isSome = (R.lookup f).any (fun c => (c.spell args).any (fun s => (Typed.inferN n Γ s).isSome)) := by
  simp only [Registered.inferSyntax, Option.isSome_map, Registered.infer_isSome]
/-- The legacy inference API can construct the same complete registered record from
syntax-derived raw modes. This equates chosen derivations and provenance, not resolved placement. -/
theorem Registered.inferSyntax_records (T : Tables) (R : Registry) (Γ : Source.Ctx)
    (f : String) (args : List RawExpr) (n : Nat) (ambient fallback : Bool) :
    (Registered.inferSyntax T R Γ f args n ambient).map
      (fun ⟨τ, r⟩ => (⟨τ, r.val⟩ : Σ τ, Registered T R Γ f args τ)) =
      (Registered.infer T R Γ f args n ((Tree.fromRaw ambient (.call f args)).mode fallback)).map
        (fun ⟨τ, r⟩ => (⟨τ, r.val⟩ : Σ τ, Registered T R Γ f args τ)) := by
  unfold Registered.inferSyntax Registered.infer
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · simp only [Option.map_some, Tree.decorate_mode]
/-- Unchecked ambient inference preserves the entire legacy registered record,
including raw provenance and the chosen derivation, after removing certificate wrappers. -/
theorem Registered.inferSyntax_unchecked_records (T : Tables) (R : Registry) (Γ : Source.Ctx)
    (f : String) (args : List RawExpr) (n : Nat) :
    (Registered.inferSyntax T R Γ f args n false).map
      (fun ⟨τ, r⟩ => (⟨τ, r.val⟩ : Σ τ, Registered T R Γ f args τ)) =
      (Registered.infer T R Γ f args n (fun _ => false)).map
        (fun ⟨τ, r⟩ => (⟨τ, r.val⟩ : Σ τ, Registered T R Γ f args τ)) := by
  unfold Registered.inferSyntax Registered.infer
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · simp only [Option.map_some, Tree.fromRaw_false (.call f args) []]
/-- Syntax-derived provenance preserves the exact annotated projection of actual inference. -/
theorem Registered.inferSyntax_annotate (T : Tables) (R : Registry) (Γ : Source.Ctx)
    (f : String) (args : List RawExpr) (n : Nat) (ambient : Bool) (m : AnnotatedExpr.Mode) :
    (Registered.inferSyntax T R Γ f args n ambient).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate m⟩) =
      (Registered.infer T R Γ f args n (fun _ => ambient)).map
        (fun ⟨τ, r⟩ => (⟨τ, r.val.annotate m⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ)) := by
  simp only [Registered.inferSyntax, Option.map_map]; rfl
private theorem infer_project {T R Γ f args c s τ n} {d : Typed Γ s τ} (hl : R.lookup f = some c) (hs : c.spell args = some s) (hi : Typed.inferN n Γ s = some ⟨τ, d⟩) (rawMode m : AnnotatedExpr.Mode) :
    (Registered.infer T R Γ f args n rawMode).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate m⟩) = some (⟨τ, ⟨d.toR, m⟩⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  unfold Registered.infer; split
  · rename_i h; cases hl.symm.trans h
  · rename_i c' h; cases Option.some.inj (h.symm.trans hl); split
    · rename_i h; cases hs.symm.trans h
    · rename_i s' h; cases Option.some.inj (h.symm.trans hs); split
      · rename_i h; cases hi.symm.trans h
      · rename_i out h; cases Option.some.inj (h.symm.trans hi); rfl
/-- An actual first-match local lookup constructs both registered derivations across a
nonshadowing context extension. Opaque raw arguments remain independent of the Source name. -/
theorem Registered.infer_local_push {T R Γ f raw entry x fresh τ σ i n}
    (selected : R.lookup f = some entry) (spelled : entry.spell raw = some (.ident x))
    (index : (Γ.locals.map Prod.fst).idxOf? x = some i) (slot : Γ.tys[i]? = some τ)
    (distinct : x ≠ fresh) (ambient : Bool) (m : AnnotatedExpr.Mode) :
    (Registered.inferSyntax T R Γ f raw (n + 1) ambient).map
        (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
      some (⟨τ, ⟨.local (Source.Idx.ofGet? Γ.tys i slot), m⟩⟩ :
        Σ ty, AnnotatedExpr.Expr Γ.env Γ.tys ty) ∧
    (Registered.inferSyntax T R (Γ.push fresh σ) f raw (n + 1) ambient).map
        (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
      some (⟨τ, ⟨.local (.there (Source.Idx.ofGet? Γ.tys i slot)), m⟩⟩ :
        Σ ty, AnnotatedExpr.Expr Γ.env (σ :: Γ.tys) ty) := by
  have before : Γ.resolve x = some (.loc i) := by
    simp [Ctx.resolve, Source.Env.resolve, index]
  have after : (Γ.push fresh σ).resolve x = some (.loc (i + 1)) := by
    simp [Ctx.resolve, Ctx.push, Source.Env.resolve, List.idxOf?_cons,
      distinct, Ne.symm distinct, index]
  have shifted : (Γ.push fresh σ).tys[i + 1]? = some τ := by
    simpa [Ctx.push, Ctx.tys] using slot
  constructor
  · rw [Registered.inferSyntax_annotate]
    exact infer_project selected spelled (ArgumentInference.inferN_loc before slot) _ m
  · rw [Registered.inferSyntax_annotate]
    exact infer_project selected spelled (ArgumentInference.inferN_loc after shifted) _ m
/-- Join the actual registered local derivations to complete evaluation transport.
Inference fuel is independent of every runtime horizon; no successful evaluation is assumed. -/
theorem Registered.infer_local_push_eval {T R} {Γ : Source.Ctx} {f raw entry x fresh τ σ i n}
    (selected : R.lookup f = some entry) (spelled : entry.spell raw = some (.ident x))
    (index : (Γ.locals.map Prod.fst).idxOf? x = some i) (slot : Γ.tys[i]? = some τ)
    (distinct : x ≠ fresh) (ambient : Bool) (m : AnnotatedExpr.Mode) :
    ∃ before : AnnotatedExpr.Expr Γ.env Γ.tys τ,
    ∃ after : AnnotatedExpr.Expr Γ.env (σ :: Γ.tys) τ,
      (Registered.inferSyntax T R Γ f raw (n + 1) ambient).map
        (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
        some (⟨τ, before⟩ : Σ ty, AnnotatedExpr.Expr Γ.env Γ.tys ty) ∧
      (Registered.inferSyntax T R (Γ.push fresh σ) f raw (n + 1) ambient).map
        (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
        some (⟨τ, after⟩ : Σ ty, AnnotatedExpr.Expr Γ.env (σ :: Γ.tys) ty) ∧
      ∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (p : Source.FailureExecution.RuntimePlan) (known : Bool)
        (extra : Source.Val Γ.env.layout σ) (locals : Source.Locals Γ.env.layout Γ.tys)
        (state : Source.St Γ.env),
        (after.eval G F fuel p known).run (.cons extra locals, state) =
          let result := (before.eval G F fuel p known).run (locals, state)
          (result.1, (.cons extra result.2.1, result.2.2)) := by
  obtain ⟨before, after⟩ := Registered.infer_local_push (T := T) (n := n) (σ := σ)
    selected spelled index slot distinct ambient m
  refine ⟨_, _, before, after, ?_⟩
  intro G F fuel p known extra locals state
  exact AnnotatedExpr.Expr.eval_local_cons (Source.Idx.ofGet? Γ.tys i slot)
    m G F fuel p known extra locals state
private theorem index_context_heq {left right : Source.RCtx} {i j τ}
    (contexts : left = right) (positions : i = j)
    (a : left[i]? = some τ) (b : right[j]? = some τ) :
    HEq (Source.Idx.ofGet? left i a) (Source.Idx.ofGet? right j b) := by
  cases contexts; cases positions; rfl
private theorem prefix_get_index {Γ τ} (types : Source.RCtx) (i : Nat)
    (slot : Γ[i]? = some τ) :
    ∃ shifted : (types ++ Γ)[types.length + i]? = some τ,
      Source.Idx.ofGet? (types ++ Γ) (types.length + i) shifted =
        AnnotatedExpr.prefixIndex types (Source.Idx.ofGet? Γ i slot) := by
  induction types with
  | nil => simp only [List.nil_append, List.length_nil, Nat.zero_add, AnnotatedExpr.prefixIndex]; exact ⟨slot, trivial⟩
  | cons ty rest ih =>
    obtain ⟨shifted, same⟩ := ih
    have next : ((ty :: rest) ++ Γ)[(ty :: rest).length + i]? = some τ := by
      simpa only [List.cons_append, List.length_cons, Nat.succ_add, List.getElem?_cons_succ] using shifted
    refine ⟨next, ?_⟩
    simpa only [List.cons_append, List.length_cons, Nat.succ_add, Source.Idx.ofGet?,
      AnnotatedExpr.prefixIndex] using congrArg Source.Idx.there same
/-- Actual registered name inference across an arbitrary prefix that misses this name.
The heterogeneous equality records the real context-type transport; raw arguments stay opaque. -/
theorem Registered.infer_local_prefix {T R} {Γ : Source.Ctx} {f raw entry x τ i n}
    (added : List (String × Source.STy))
    (selected : R.lookup f = some entry) (spelled : entry.spell raw = some (.ident x))
    (index : (Γ.locals.map Prod.fst).idxOf? x = some i) (slot : Γ.tys[i]? = some τ)
    (miss : ∀ binding ∈ added, binding.1 ≠ x) (ambient : Bool) (m : AnnotatedExpr.Mode) :
    let next : Source.Ctx := {Γ with locals := added ++ Γ.locals}
    ∃ idx : Source.Idx next.tys τ,
      (Registered.inferSyntax T R next f raw (n + 1) ambient).map
          (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
        some (⟨τ, ⟨.local idx, m⟩⟩ : Σ ty, AnnotatedExpr.Expr Γ.env next.tys ty) ∧
      HEq idx (AnnotatedExpr.prefixIndex (added.map Prod.snd) (Source.Idx.ofGet? Γ.tys i slot)) := by
  dsimp only
  have found : ((added ++ Γ.locals).map Prod.fst).idxOf? x = some (added.length + i) := by
    induction added with
    | nil => simpa using index
    | cons binding rest ih =>
      have different := miss binding (by simp)
      have tail := ih (fun b hb => miss b (by simp [hb]))
      simp only [List.cons_append, List.map_cons, List.idxOf?_cons,
        show (binding.1 == x) = false from by simpa using different, Bool.false_eq_true,
        if_false, tail, Option.map_some, List.length_cons, Nat.succ_add]
  obtain ⟨shifted, same⟩ := prefix_get_index (added.map Prod.snd) i slot
  have nextSlot : ({Γ with locals := added ++ Γ.locals} : Source.Ctx).tys[added.length + i]? = some τ := by
    simpa [Ctx.tys, List.map_append] using shifted
  have resolved : ({Γ with locals := added ++ Γ.locals} : Source.Ctx).resolve x = some (.loc (added.length + i)) := by
    simp only [Ctx.resolve, Source.Env.resolve, found]
  refine ⟨Source.Idx.ofGet? _ _ nextSlot, ?_, ?_⟩
  · rw [Registered.inferSyntax_annotate]
    exact infer_project selected spelled (ArgumentInference.inferN_loc resolved nextSlot) _ m
  · exact (index_context_heq (by simp [Ctx.tys]) (by simp) nextSlot shifted).trans (heq_of_eq same)
/-- A first matching added binding shadows the old context and every later duplicate.
Only the earlier bindings must miss the name; inference retains the actual chosen local. -/
theorem Registered.infer_local_shadow_prefix {T R} {Γ : Source.Ctx} {f raw entry x τ n}
    (earlier later : List (String × Source.STy))
    (selected : R.lookup f = some entry) (spelled : entry.spell raw = some (.ident x))
    (miss : ∀ binding ∈ earlier, binding.1 ≠ x) (ambient : Bool) (m : AnnotatedExpr.Mode) :
    let next : Source.Ctx := {Γ with locals := earlier ++ (x, τ) :: (later ++ Γ.locals)}
    ∃ idx : Source.Idx next.tys τ,
      (Registered.inferSyntax T R next f raw (n + 1) ambient).map
          (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
        some (⟨τ, ⟨.local idx, m⟩⟩ : Σ ty, AnnotatedExpr.Expr Γ.env next.tys ty) ∧
      HEq idx (AnnotatedExpr.prefixIndex (earlier.map Prod.snd)
        (Source.Idx.here : Source.Idx (τ :: (later ++ Γ.locals).map Prod.snd) τ)) := by
  exact Registered.infer_local_prefix (i := 0) (Γ := {Γ with locals := (x, τ) :: (later ++ Γ.locals)})
    earlier selected spelled (by simp [List.idxOf?_cons]) rfl miss ambient m
/-- Install an ordered typed value prefix in the actual extended named context. -/
def namedPrefixLocals (Γ : Source.Ctx) (added : List (String × Source.STy))
    (values : Source.Locals Γ.env.layout (added.map Prod.snd)) (locals : Source.Locals Γ.env.layout Γ.tys) :
    Source.Locals Γ.env.layout ({Γ with locals := added ++ Γ.locals} : Source.Ctx).tys :=
  cast (congrArg (Source.Locals Γ.env.layout) (by simp [Ctx.tys])) (AnnotatedExpr.prefixLocals values locals)
private theorem local_prefix_cast {E Γ Δ types τ} (contexts : Δ = types ++ Γ)
    (i : Source.Idx Γ τ) (j : Source.Idx Δ τ) (same : HEq j (AnnotatedExpr.prefixIndex types i))
    (m : AnnotatedExpr.Mode) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (p : Source.FailureExecution.RuntimePlan) (known : Bool)
    (values : Source.Locals E.layout types) (locals : Source.Locals E.layout Γ) (state : Source.St E) :
    ((AnnotatedExpr.Expr.mk (.local j) m).eval G F fuel p known).run
        (cast (congrArg (Source.Locals E.layout) contexts.symm) (AnnotatedExpr.prefixLocals values locals), state) =
      let result := ((AnnotatedExpr.Expr.mk (.local i) m).eval G F fuel p known).run (locals, state)
      (result.1, (cast (congrArg (Source.Locals E.layout) contexts.symm)
        (AnnotatedExpr.prefixLocals values result.2.1), result.2.2)) := by
  cases contexts
  cases eq_of_heq same
  exact AnnotatedExpr.Expr.eval_local_prefix i m G F fuel p known values locals state
/-- Actual registered prefix inference joined to full evaluation with the real locals cast.
Static inference fuel and every runtime horizon remain independent. -/
theorem Registered.infer_local_prefix_eval {T R} {Γ : Source.Ctx} {f raw entry x τ i n}
    (added : List (String × Source.STy))
    (selected : R.lookup f = some entry) (spelled : entry.spell raw = some (.ident x))
    (index : (Γ.locals.map Prod.fst).idxOf? x = some i) (slot : Γ.tys[i]? = some τ)
    (miss : ∀ binding ∈ added, binding.1 ≠ x) (ambient : Bool) (m : AnnotatedExpr.Mode) :
    let next : Source.Ctx := {Γ with locals := added ++ Γ.locals}
    ∃ before : AnnotatedExpr.Expr Γ.env Γ.tys τ, ∃ after : AnnotatedExpr.Expr Γ.env next.tys τ,
      (Registered.inferSyntax T R Γ f raw (n + 1) ambient).map
          (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
        some (⟨τ, before⟩ : Σ ty, AnnotatedExpr.Expr Γ.env Γ.tys ty) ∧
      (Registered.inferSyntax T R next f raw (n + 1) ambient).map
          (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
        some (⟨τ, after⟩ : Σ ty, AnnotatedExpr.Expr Γ.env next.tys ty) ∧
      ∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (p : Source.FailureExecution.RuntimePlan) (known : Bool)
        (values : Source.Locals Γ.env.layout (added.map Prod.snd))
        (locals : Source.Locals Γ.env.layout Γ.tys) (state : Source.St Γ.env),
        (after.eval G F fuel p known).run (namedPrefixLocals Γ added values locals, state) =
          let result := (before.eval G F fuel p known).run (locals, state)
          (result.1, (namedPrefixLocals Γ added values result.2.1, result.2.2)) := by
  obtain ⟨idx, inferred, aligned⟩ := Registered.infer_local_prefix (T := T) (n := n)
    added selected spelled index slot miss ambient m
  refine ⟨⟨.local (Source.Idx.ofGet? Γ.tys i slot), m⟩, ⟨.local idx, m⟩, ?_, inferred, ?_⟩
  · have resolved : Γ.resolve x = some (.loc i) := by simp [Ctx.resolve, Source.Env.resolve, index]
    rw [Registered.inferSyntax_annotate]
    exact infer_project selected spelled (ArgumentInference.inferN_loc resolved slot) _ m
  · intro G F fuel p known values locals state
    exact local_prefix_cast (by simp [Ctx.tys]) _ idx aligned m G F fuel p known values locals state
/-- Join first-match shadowing to the complete selected-local action, including refusal.
The comparison reads the new binding, never the shadowed binding in the old context. -/
theorem Registered.infer_local_shadow_prefix_eval {T R} {Γ : Source.Ctx} {f raw entry x τ n}
    (earlier later : List (String × Source.STy))
    (selected : R.lookup f = some entry) (spelled : entry.spell raw = some (.ident x))
    (miss : ∀ binding ∈ earlier, binding.1 ≠ x) (ambient : Bool) (m : AnnotatedExpr.Mode) :
    let base : Source.Ctx := {Γ with locals := (x, τ) :: (later ++ Γ.locals)}
    let next : Source.Ctx := {Γ with locals := earlier ++ (x, τ) :: (later ++ Γ.locals)}
    ∃ after : AnnotatedExpr.Expr Γ.env next.tys τ,
      (Registered.inferSyntax T R next f raw (n + 1) ambient).map
          (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
        some (⟨τ, after⟩ : Σ ty, AnnotatedExpr.Expr Γ.env next.tys ty) ∧
      ∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (p : Source.FailureExecution.RuntimePlan) (known : Bool)
        (values : Source.Locals Γ.env.layout (earlier.map Prod.snd))
        (value : Source.Val Γ.env.layout τ)
        (locals : Source.Locals Γ.env.layout ((later ++ Γ.locals).map Prod.snd)) (state : Source.St Γ.env),
        (after.eval G F fuel p known).run (namedPrefixLocals base earlier values (.cons value locals), state) =
          let result := ((AnnotatedExpr.Expr.mk (.local .here) m).eval G F fuel p known).run
            (.cons value locals, state)
          (result.1, (namedPrefixLocals base earlier values result.2.1, result.2.2)) := by
  dsimp only
  let base : Source.Ctx := {Γ with locals := (x, τ) :: (later ++ Γ.locals)}
  obtain ⟨before, after, hb, ha, transport⟩ := Registered.infer_local_prefix_eval
    (T := T) (Γ := base) (n := n) (i := 0) earlier selected spelled
    (by simp [base, List.idxOf?_cons]) rfl miss ambient m
  have resolved : base.resolve x = some (.loc 0) := by
    simp [base, Ctx.resolve, Source.Env.resolve, List.idxOf?_cons]
  have chosen := infer_project (T := T) selected spelled
    (ArgumentInference.inferN_loc (k := n) resolved (show base.tys[0]? = some τ from rfl))
    (fun _ => ambient) m
  rw [Registered.inferSyntax_annotate, chosen] at hb
  have term : before = AnnotatedExpr.Expr.mk (.local .here) m :=
    (eq_of_heq (Sigma.mk.inj (Option.some.inj hb)).2).symm
  refine ⟨after, ha, ?_⟩
  intro G F fuel p known values value locals state
  simpa only [term] using transport G F fuel p known values (.cons value locals) state
/-- Registered builtin construction reuses actual argument inference and live status/type guards.
Registry and Source names remain distinct; raw origins are not inferred from equal names. -/
theorem Registered.infer_builtin {T R Γ f raw entry g args σs b τ feature n}
    {da : Source.TypedArgs Γ args σs} (hl : R.lookup f = some entry)
    (hs : entry.spell raw = some (.call (.ident g) (.positional args)))
    (ha : Source.TypedArgs.inferN n Γ args = some ⟨σs, da⟩)
    (hr : Γ.resolve g = some (.builtin b)) (hst : b.status = .admitted feature)
    (ht : b.callTy Γ.isBase Γ.mapFree σs = some τ) (rawMode argumentMode : AnnotatedExpr.Mode) (checked : Bool) :
    let built := AnnotatedExpr.Expr.builtin checked b ⟨da.toR, argumentMode⟩ ht
    (Registered.infer T R Γ f raw (n + 1) rawMode).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨τ, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) :=
  infer_project hl hs (SuccessfulExpr.Normalize.inferN_builtin ha hr hst ht) rawMode _
/-- Struct construction keeps actual member-fit conversions in RConvArgs, not invented expression nodes. -/
theorem Registered.infer_structNew {T R Γ f raw entry g args σs dn fs n}
    {da : Source.TypedArgs Γ args σs} (hl : R.lookup f = some entry)
    (hs : entry.spell raw = some (.call (.ident g) (.positional args)))
    (ha : Source.TypedArgs.inferN n Γ args = some ⟨σs, da⟩) (hc : Γ.convTarget g = none)
    (hd : Γ.structOf g = some dn) (hf : Γ.env.structFields dn .memory = some fs)
    (hfit : Source.argsFit Γ.isBase Γ.mapFree σs (fs.map Prod.snd) = true)
    (rawMode m : AnnotatedExpr.Mode) :
    (Registered.infer T R Γ f raw (n + 1) rawMode).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate m⟩) =
      some (⟨_, ⟨(Typed.structNew hd hf da hfit).toR, m⟩⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) :=
  infer_project hl hs (SuccessfulExpr.Normalize.inferN_structNew ha hc hd hf hfit) rawMode m
/-- Internal-call construction retains the actual singleton overload selection and signature. -/
theorem Registered.infer_internal {T R Γ f raw entry g args σs d ps rs n}
    {da : Source.TypedArgs Γ args σs} (hl : R.lookup f = some entry)
    (hs : entry.spell raw = some (.call (.ident g) (.positional args)))
    (ha : Source.TypedArgs.inferN n Γ args = some ⟨σs, da⟩)
    (selected : (Γ.functions g).filter (CalleeSelection.fits Γ σs) = [d])
    (signature : d.fnSig Γ.env = some (ps, rs)) (rawMode m : AnnotatedExpr.Mode) :
    (Registered.infer T R Γ f raw (n + 1) rawMode).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate m⟩) =
      some (⟨STy.ret rs, ⟨(CalleeSelection.typedCall da selected signature).toR, m⟩⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) :=
  infer_project hl hs (CalleeInference.inferN_call_selected ha selected signature) rawMode m
/-- Actual registered arithmetic inference from immediate child equations and unchanged guards.
Compose must discharge lookup/spelling, child inference at n, and raw-to-child provenance; no parent success is assumed. -/
theorem Registered.infer_arith {T R Γ f args c s a b τa τb τ n} {da : Typed Γ a τa} {db : Typed Γ b τb}
    (hl : R.lookup f = some c) (hs : c.spell args = some s) (hk : s.binOp? = some (.arith, a, b)) (hconst : s.const = none)
    (ha : Typed.inferN n Γ a = some ⟨τa, da⟩) (hb : Typed.inferN n Γ b = some ⟨τb, db⟩)
    (hc : STy.common? Γ.isBase Γ.mapFree τa τb = some τ) (hn : τ.isNumeric = true) (hz : (s.isDivMod && τb.isZeroConst) = false) (rawMode m : AnnotatedExpr.Mode) :
    (Registered.infer T R Γ f args (n + 1) rawMode).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate m⟩) =
      some (⟨τ, ⟨.binary s.binOpName (.conv da.toR (Source.common?_left hc)) (.conv db.toR (Source.common?_right hc)), m⟩⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  have hi : Typed.inferN (n + 1) Γ s = some ⟨τ, .arith hk da db hc hn hz⟩ := by rw [ArithmeticInference.inferN_bin hk, ArithmeticInference.tryConst_none hconst, Option.orElse_none, ha, hb]; exact ArithmeticInference.inferBin_arith hk hc hn hz
  exact infer_project hl hs hi rawMode m
/-- Constant collapse is a separate actual branch; it never requires child inference. -/
theorem Registered.infer_const {T R Γ f args c s q n} (hl : R.lookup f = some c) (hs : c.spell args = some s)
    (hc : s.const = some q) (ha : s.isAddressLit = false) (hx : s.hexLen? = none) (rawMode m : AnnotatedExpr.Mode) :
    (Registered.infer T R Γ f args (n + 1) rawMode).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate m⟩) = some (⟨.rational q, ⟨.const q, m⟩⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) :=
  infer_project hl hs (ArithmeticInference.inferN_const hc ha hx) rawMode m
/-- Power keeps the converted base, unconverted amount, and all actual inference guards. -/
theorem Registered.infer_exp {T R Γ f args c s a b τa τb n} {da : Typed Γ a τa} {db : Typed Γ b τb}
    (hl : R.lookup f = some c) (hs : c.spell args = some s) (hk : s.binOp? = some (.exp, a, b)) (hconst : s.const = none)
    (ha : Typed.inferN n Γ a = some ⟨τa, da⟩) (hb : Typed.inferN n Γ b = some ⟨τb, db⟩) (hi : τa.shiftTy.isInt = true) (hm : τb.isAmount = true)
    (hboth : (a.const.isSome && b.const.isSome) = false) (rawMode m : AnnotatedExpr.Mode) :
    (Registered.infer T R Γ f args (n + 1) rawMode).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate m⟩) = some (⟨τa.shiftTy, ⟨.shiftLike .exp (.conv da.toR Source.shiftTy_conv) db.toR hm, m⟩⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  have h : Typed.inferN (n + 1) Γ s = some ⟨τa.shiftTy, .exp hk da db hi hm hboth⟩ := by rw [ArithmeticInference.inferN_bin hk, ArithmeticInference.tryConst_none hconst, Option.orElse_none, ha, hb]; exact ArithmeticInference.inferBin_exp hk hi hm hboth
  exact infer_project hl hs h rawMode m
/-- Actual power inference with the resolved mode assembled through its real base conversion.
The child modes are independent; Compose still supplies their raw-origin and inference equations. -/
theorem Registered.infer_exp_assembled {T R Γ f args c s a b τa τb n} {da : Typed Γ a τa} {db : Typed Γ b τb}
    (hl : R.lookup f = some c) (hs : c.spell args = some s) (hk : s.binOp? = some (.exp, a, b)) (hconst : s.const = none)
    (ha : Typed.inferN n Γ a = some ⟨τa, da⟩) (hb : Typed.inferN n Γ b = some ⟨τb, db⟩) (hi : τa.shiftTy.isInt = true) (hm : τb.isAmount = true)
    (hboth : (a.const.isSome && b.const.isSome) = false) (rawMode ma mb : AnnotatedExpr.Mode) (ambient checked : Bool) :
    let built := AnnotatedExpr.Expr.shiftLike .exp checked
      ((⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa).convert ambient Source.shiftTy_conv) ⟨db.toR, mb⟩ hm
    (Registered.infer T R Γ f args (n + 1) rawMode).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) = some (⟨τa.shiftTy, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) :=
  Registered.infer_exp hl hs hk hconst ha hb hi hm hboth rawMode _
/-- Actual conditional inference preserves both mobile and common-type conversions on each branch. -/
theorem Registered.infer_conditional {T R Γ f args entry c a b τa τb τ n}
    {dc : Typed Γ c .bool} {da : Typed Γ a τa} {db : Typed Γ b τb}
    (hl : R.lookup f = some entry) (hs : entry.spell args = some (.cond c a b))
    (hc : Typed.inferN n Γ c = some ⟨.bool, dc⟩) (ha : Typed.inferN n Γ a = some ⟨τa, da⟩)
    (hb : Typed.inferN n Γ b = some ⟨τb, db⟩) (common : STy.common? Γ.isBase Γ.mapFree τa.mobile τb.mobile = some τ)
    (rawMode mc ma mb : AnnotatedExpr.Mode) (ambient : Bool) :
    let left := ((⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa).convert ambient Source.mobile_conv).convert ambient (Source.common?_left common)
    let right := ((⟨db.toR, mb⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τb).convert ambient Source.mobile_conv).convert ambient (Source.common?_right common)
    let built := AnnotatedExpr.Expr.conditional ambient ⟨dc.toR, mc⟩ left right
    (Registered.infer T R Γ f args (n + 1) rawMode).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨τ, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  have hi : Typed.inferN (n + 1) Γ (.cond c a b) = some ⟨τ, .cond dc da db common⟩ := by
    show (Typed.inferN n Γ c >>= _) = _; rw [hc]; show (Typed.inferN n Γ a >>= _) = _; rw [ha]; show (Typed.inferN n Γ b >>= _) = _; simp only [hb, Option.bind_eq_bind, Option.bind_some]; split <;> rename_i h <;> have he := h.symm.trans common <;> cases he <;> rfl
  exact infer_project hl hs hi rawMode _
/-- A registered spelling of a raw wrapping occurrence constructs actual inference and
both child placements through the real common-type conversions. Raw-child/spelling
correspondence and descendant mode coherence remain local composition obligations;
these structural placements do not assert that correspondence. -/
theorem Registered.infer_wrapping_arith {T R Γ f args entry a b sa sb τa τb τ n}
    {da : Typed Γ sa τa} {db : Typed Γ sb τb} (op : SuccessfulExpr.WrapOp)
    (hl : R.lookup f = some entry) (hs : entry.spell args = some (op.syntax sa sb))
    (kind : (op.syntax sa sb).binOp? = some (.arith, sa, sb))
    (constant : (op.syntax sa sb).const = none)
    (ia : Typed.inferN n Γ sa = some ⟨τa, da⟩) (ib : Typed.inferN n Γ sb = some ⟨τb, db⟩)
    (common : STy.common? Γ.isBase Γ.mapFree τa τb = some τ) (numeric : τ.isNumeric = true)
    (division : ((op.syntax sa sb).isDivMod && τb.isZeroConst) = false)
    (ma mb : AnnotatedExpr.Mode) (ambient : Bool) (path : List Nat)
    (origin : (Tree.fromRaw ambient (.call f args)).at path =
      some ⟨.binop op.raw a b, Tree.fromRaw ambient (.binop op.raw a b)⟩)
    (modeA : ma [] = rootMode ambient a) (modeB : mb [] = rootMode ambient b) :
    let left := (⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa).convert ambient (Source.common?_left common)
    let right := (⟨db.toR, mb⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τb).convert ambient (Source.common?_right common)
    let built := AnnotatedExpr.Expr.binary (op.syntax sa sb).binOpName false left right
    (Registered.inferSyntax T R Γ f args (n + 1) ambient).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) = some (⟨τ, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) ∧
    (∃ p : Placement (Tree.fromRaw ambient (.call f args)) built ⟨da.toR, ma⟩, p.path = [0, 0] ∧ p.rawPath = path ++ [0]) ∧
    (∃ p : Placement (Tree.fromRaw ambient (.call f args)) built ⟨db.toR, mb⟩, p.path = [1, 0] ∧ p.rawPath = path ++ [1]) := by
  dsimp only
  refine ⟨?_, ⟨⟨⟨[0, 0], rfl⟩, path ++ [0], a, Tree.fromRaw ambient a, ?_, ?_⟩, rfl, rfl⟩,
    ⟨⟨⟨[1, 0], rfl⟩, path ++ [1], b, Tree.fromRaw ambient b, ?_, ?_⟩, rfl, rfl⟩⟩
  · rw [Registered.inferSyntax_annotate]
    exact Registered.infer_arith hl hs kind constant ia ib common numeric division _ _
  · rw [Tree.at_append, origin]; simp [Tree.at, children, RawExpr.parts, Tree.child_fromRaw]
  · rw [Tree.checked_fromRaw]; exact modeA
  · rw [Tree.at_append, origin]; simp [Tree.at, children, RawExpr.parts, Tree.child_fromRaw]
  · rw [Tree.checked_fromRaw]; exact modeB
/-- Power's raw base and exponent occupy different resolved paths: only the base
has an inserted expression conversion. Actual syntax-derived provenance is retained. -/
theorem Registered.infer_wrapping_pow {T R Γ f args entry a b sa sb τa τb n}
    {da : Typed Γ sa τa} {db : Typed Γ sb τb}
    (hl : R.lookup f = some entry) (hs : entry.spell args = some (.exp sa sb))
    (constant : (Syn.exp sa sb).const = none)
    (ia : Typed.inferN n Γ sa = some ⟨τa, da⟩) (ib : Typed.inferN n Γ sb = some ⟨τb, db⟩)
    (integer : τa.shiftTy.isInt = true) (amount : τb.isAmount = true)
    (both : (sa.const.isSome && sb.const.isSome) = false)
    (ma mb : AnnotatedExpr.Mode) (ambient : Bool) (path : List Nat)
    (origin : (Tree.fromRaw ambient (.call f args)).at path =
      some ⟨.binop .powW a b, Tree.fromRaw ambient (.binop .powW a b)⟩)
    (modeA : ma [] = rootMode ambient a) (modeB : mb [] = rootMode ambient b) :
    let built := AnnotatedExpr.Expr.shiftLike .exp false
      ((⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa).convert ambient Source.shiftTy_conv) ⟨db.toR, mb⟩ amount
    (Registered.inferSyntax T R Γ f args (n + 1) ambient).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) = some (⟨τa.shiftTy, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) ∧
    (∃ p : Placement (Tree.fromRaw ambient (.call f args)) built ⟨da.toR, ma⟩, p.path = [0, 0] ∧ p.rawPath = path ++ [0]) ∧
    (∃ p : Placement (Tree.fromRaw ambient (.call f args)) built ⟨db.toR, mb⟩, p.path = [1] ∧ p.rawPath = path ++ [1]) := by
  dsimp only
  refine ⟨?_, ⟨⟨⟨[0, 0], rfl⟩, path ++ [0], a, Tree.fromRaw ambient a, ?_, ?_⟩, rfl, rfl⟩,
    ⟨⟨⟨[1], rfl⟩, path ++ [1], b, Tree.fromRaw ambient b, ?_, ?_⟩, rfl, rfl⟩⟩
  · rw [Registered.inferSyntax_annotate]
    exact Registered.infer_exp_assembled hl hs rfl constant ia ib integer amount both _ _ _ _ _
  · rw [Tree.at_append, origin]; simp [Tree.at, children, RawExpr.parts, Tree.child_fromRaw]
  · rw [Tree.checked_fromRaw]; exact modeA
  · rw [Tree.at_append, origin]; simp [Tree.at, children, RawExpr.parts, Tree.child_fromRaw]
  · rw [Tree.checked_fromRaw]; exact modeB
/-- Actual registered assignment inference inserts the real RHS conversion while retaining
independent location-expression and RHS modes. This does not admit wrapping opAssign syntax. -/
theorem Registered.infer_assign {T R Γ f raw entry a b τ σ n}
    {lhs : Source.LVal Γ a τ} {rhs : Typed Γ b σ} (selected : R.lookup f = some entry)
    (spelled : entry.spell raw = some (.assign .assign a b))
    (location : Source.LVal.inferN n Γ a = some ⟨τ, lhs⟩)
    (value : Typed.inferN n Γ b = some ⟨σ, rhs⟩)
    (implicit : σ.implicit Γ.isBase Γ.mapFree τ = true) (allowed : Γ.assignRefused τ a = false)
    (locationMode valueMode : AnnotatedExpr.Mode) (ambient checked : Bool) :
    let converted := (AnnotatedExpr.Expr.mk rhs.toR valueMode).convert ambient (.inl implicit)
    let built := AnnotatedExpr.Expr.assign checked ⟨lhs.toR, locationMode⟩ converted
    (Registered.inferSyntax T R Γ f raw (n + 1) ambient).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨τ, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  dsimp only
  rw [Registered.inferSyntax_annotate]
  exact infer_project selected spelled (SuccessfulExpr.inferN_assign location value implicit allowed) _ _
/-- The actual copy branch follows failed implicit conversion, without a synthetic RHS conversion. -/
theorem Registered.infer_assignCopy {T R Γ f raw entry a b τ σ n}
    {lhs : Source.LVal Γ a τ} {rhs : Typed Γ b σ} (selected : R.lookup f = some entry)
    (spelled : entry.spell raw = some (.assign .assign a b))
    (location : Source.LVal.inferN n Γ a = some ⟨τ, lhs⟩)
    (value : Typed.inferN n Γ b = some ⟨σ, rhs⟩)
    (implicit : σ.implicit Γ.isBase Γ.mapFree τ = false)
    (copies : σ.copiesTo τ = true) (notLocal : Γ.namesLocal a = false)
    (locationMode valueMode : AnnotatedExpr.Mode) (ambient checked : Bool) :
    let built := AnnotatedExpr.Expr.assignCopy checked ⟨lhs.toR, locationMode⟩ ⟨rhs.toR, valueMode⟩ copies
    (Registered.inferSyntax T R Γ f raw (n + 1) ambient).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨τ, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  dsimp only
  rw [Registered.inferSyntax_annotate]
  exact infer_project selected spelled (SuccessfulExpr.inferN_assignCopy location value implicit copies notLocal) _ _
/-- Derive the actual compound branch from its operator-specific fit and immediate child inference. -/
theorem Registered.infer_compound {T R Γ f raw entry a b τ σ n}
    {lhs : Source.LVal Γ a τ} {rhs : Typed Γ b σ} (op : Source.AssignOp) (notAssign : op ≠ .assign)
    (selected : R.lookup f = some entry) (spelled : entry.spell raw = some (.assign op a b))
    (location : Source.LVal.inferN n Γ a = some ⟨τ, lhs⟩)
    (value : Typed.inferN n Γ b = some ⟨σ, rhs⟩) (fits : op.fits Γ.isBase Γ.mapFree σ τ = true)
    (locationMode valueMode : AnnotatedExpr.Mode) (ambient checked : Bool) :
    let built := AnnotatedExpr.Expr.compound op checked ⟨lhs.toR, locationMode⟩ ⟨rhs.toR, valueMode⟩ fits
    (Registered.inferSyntax T R Γ f raw (n + 1) ambient).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨τ, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  dsimp only
  rw [Registered.inferSyntax_annotate]
  exact infer_project selected spelled (SuccessfulExpr.inferN_compound op notAssign location value fits) _ _
/-- Both prefix forms derive the actual chosen inference from a numeric lvalue child. -/
theorem Registered.infer_prefixUpdate {T R Γ f raw entry a τ n} {lhs : Source.LVal Γ a τ}
    (inc : Bool) (selected : R.lookup f = some entry)
    (spelled : entry.spell raw = some (.unaryPrefix (if inc then .inc else .dec) a))
    (location : Source.LVal.inferN n Γ a = some ⟨τ, lhs⟩) (numeric : τ.isNumeric = true)
    (locationMode : AnnotatedExpr.Mode) (ambient checked : Bool) :
    let built := AnnotatedExpr.Expr.incDec inc true checked ⟨lhs.toR, locationMode⟩
    (Registered.inferSyntax T R Γ f raw (n + 1) ambient).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨τ, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  dsimp only
  rw [Registered.inferSyntax_annotate]
  cases inc
  · exact infer_project selected spelled (SuccessfulExpr.inferN_preDec location numeric) _ _
  · exact infer_project selected spelled (SuccessfulExpr.inferN_preInc location numeric) _ _
/-- Suffix inference preserves the numeric guard and original postfix result selection. -/
theorem Registered.infer_suffixUpdate {T R Γ f raw entry a τ n} {lhs : Source.LVal Γ a τ}
    (op : Source.SuffixOp) (selected : R.lookup f = some entry)
    (spelled : entry.spell raw = some (.unarySuffix op a))
    (location : Source.LVal.inferN n Γ a = some ⟨τ, lhs⟩) (numeric : τ.isNumeric = true)
    (locationMode : AnnotatedExpr.Mode) (ambient checked : Bool) :
    let built := AnnotatedExpr.Expr.incDec (op == .inc) false checked ⟨lhs.toR, locationMode⟩
    (Registered.inferSyntax T R Γ f raw (n + 1) ambient).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨τ, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  dsimp only
  rw [Registered.inferSyntax_annotate]
  exact infer_project selected spelled (SuccessfulExpr.inferN_suffix op location numeric) _ _
/-- Actual deletion inference retains mapping and local-reference refusals. -/
theorem Registered.infer_delete {T R Γ f raw entry a τ n} {lhs : Source.LVal Γ a τ}
    (selected : R.lookup f = some entry) (spelled : entry.spell raw = some (.unaryPrefix .delete a))
    (location : Source.LVal.inferN n Γ a = some ⟨τ, lhs⟩)
    (notMapping : τ.isMapping = false) (allowed : Γ.deleteRefused τ a = false)
    (locationMode : AnnotatedExpr.Mode) (ambient checked : Bool) :
    let built := AnnotatedExpr.Expr.delete checked ⟨lhs.toR, locationMode⟩
    (Registered.inferSyntax T R Γ f raw (n + 1) ambient).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨.tuple [], built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  dsimp only
  rw [Registered.inferSyntax_annotate]
  exact infer_project selected spelled (SuccessfulExpr.inferN_delete location notMapping allowed) _ _
/-- Actual Source division transports child rational equations, including signed raw denominators. -/
theorem div_cross {a b result : Source.Q} {an ad bn bd : Int}
    (left : a.num * ad = an * (a.den : Int)) (right : b.num * bd = bn * (b.den : Int))
    (run : a.div b = some result) :
    result.num * (ad * bn) = (an * bd) * (result.den : Int) := by
  unfold Source.Q.div at run
  split at run
  · cases run
  · cases Option.some.inj run
    dsimp only
    rw [Int.natCast_mul]
    calc
      _ = (a.num * ad) * (bn * (b.den : Int)) * b.num.sign := by ac_rfl
      _ = (an * (a.den : Int)) * (b.num * bd) * b.num.sign := by rw [left, ← right]
      _ = (an * bd) * ((a.den : Int) * (b.num * b.num.sign)) := by ac_rfl
      _ = _ := by rw [Int.mul_sign_self]
/-- Transport a local value equation through actual bounded success; do not assume the bound succeeds. -/
theorem bounded_cross {a q : Source.Q} {n d : Int} (run : a.bounded = some q)
    (value : a.num * d = n * (a.den : Int)) :
    q.num * d = n * (q.den : Int) ∧ Nat.gcd q.num.natAbs q.den = 1 := by
  obtain ⟨eqv, coprime⟩ := bounded_normalform run
  refine ⟨?_, coprime⟩
  apply Int.eq_of_mul_eq_mul_right (a := (a.den : Int)) (by have := a.den_pos; omega)
  calc
    _ = (q.num * (a.den : Int)) * d := by ac_rfl
    _ = (a.num * (q.den : Int)) * d := by rw [eqv]
    _ = (a.num * d) * (q.den : Int) := by ac_rfl
    _ = _ := by rw [value]; ac_rfl
end Solidity.Correctness.Lowering.Total.Decode.RegisteredAnnotation
