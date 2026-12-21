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
/-- Pull flags through an explicit occurrence map. Generated paths and failed raw
queries retain their own fallback flag; repeated origins need no injectivity. This
constructs a mode, not a proof that the supplied map relates semantic occurrences. -/
def Tree.routeMode {e} (t : Tree e) (origins : List Nat → Option (List Nat))
    (fallback : AnnotatedExpr.Mode) : AnnotatedExpr.Mode := fun path =>
  ((origins path).bind fun origin => (t.at origin).map fun child => child.2.checked).getD (fallback path)
/-- Equal complete routed subtree queries give equal modes under the same fallback,
even across distinct raw roots and path spaces. This transports supplied query facts;
it does not establish that either occurrence map describes semantic production. -/
theorem Tree.routeMode_congr_queries {a b} (left : Tree a) (right : Tree b)
    (leftOrigins rightOrigins : List Nat → Option (List Nat)) (fallback : AnnotatedExpr.Mode)
    (same : ∀ path, (leftOrigins path).bind left.at = (rightOrigins path).bind right.at) :
    left.routeMode leftOrigins fallback = right.routeMode rightOrigins fallback := by
  funext path
  have flags := congrArg (fun query : Option (Σ raw, Tree raw) =>
    (query.map fun child => child.2.checked).getD (fallback path)) (same path)
  cases leftOrigins path <;> cases rightOrigins path <;>
    simpa [Tree.routeMode] using flags

/-- A mapped, actually present raw occurrence supplies its own checked flag. -/
theorem Tree.routeMode_found {e child} (t : Tree e) (subtree : Tree child)
    (origins : List Nat → Option (List Nat)) (fallback : AnnotatedExpr.Mode)
    (path origin : List Nat) (mapped : origins path = some origin)
    (found : t.at origin = some ⟨child, subtree⟩) :
    t.routeMode origins fallback path = subtree.checked := by
  simp [Tree.routeMode, mapped, found]
/-- No mapping and mappings to absent raw paths both preserve the explicit fallback. -/
theorem Tree.routeMode_fallback {e} (t : Tree e) (origins : List Nat → Option (List Nat))
    (fallback : AnnotatedExpr.Mode) (path : List Nat)
    (absent : (origins path).bind t.at = none) :
    t.routeMode origins fallback path = fallback path := by
  cases mapped : origins path with
  | none => simp [Tree.routeMode, mapped]
  | some origin =>
    have missing : t.at origin = none := by simpa [mapped] using absent
    simp [Tree.routeMode, mapped, missing]
/-- Compatible prefix routing transports the complete suffix mode, including
unmapped/generated slots and absent raw suffixes, without identifying path spaces. -/
theorem Tree.routeMode_at {e child} (t : Tree e) (subtree : Tree child)
    (origins childOrigins : List Nat → Option (List Nat)) (fallback : AnnotatedExpr.Mode)
    (path origin : List Nat) (found : t.at origin = some ⟨child, subtree⟩)
    (routing : ∀ suffix, origins (path ++ suffix) = (childOrigins suffix).map (origin ++ ·)) :
    (t.routeMode origins fallback).at path = subtree.routeMode childOrigins (fallback.at path) := by
  funext suffix
  simp only [AnnotatedExpr.Mode.at, Tree.routeMode, routing]
  cases childOrigins suffix <;> simp [Tree.at_append, found]

/-- Complete suffix equality requires fallback agreement at every failed query,
including helper and nonexistent expression paths, not just operational occurrences. -/
theorem Tree.routeMode_fallback_at {raw} (tree : Tree raw)
    (origins : List Nat → Option (List Nat)) (before after : AnnotatedExpr.Mode) (path : List Nat)
    (agree : ∀ suffix, (origins (path ++ suffix)).bind tree.at = none →
      before (path ++ suffix) = after (path ++ suffix)) :
    (tree.routeMode origins before).at path = (tree.routeMode origins after).at path := by
  funext suffix
  cases mapped : origins (path ++ suffix) with
  | none =>
    have same := agree suffix (by simp [mapped])
    simp [AnnotatedExpr.Mode.at, Tree.routeMode, mapped, same]
  | some origin =>
    cases queried : tree.at origin with
    | none =>
      have same := agree suffix (by simp [mapped, queried])
      simp [AnnotatedExpr.Mode.at, Tree.routeMode, mapped, queried, same]
    | some child => simp [AnnotatedExpr.Mode.at, Tree.routeMode, mapped, queried]

/-- Fallback flags matter only at actual expression occurrences whose raw query fails.
Successful origins fix their own flag; no injectivity or raw-child typing is needed. -/
theorem Tree.routeMode_fallback_agree {raw E Γ} (tree : Tree raw)
    (root : AnnotatedExpr.Term E Γ) (origins : List Nat → Option (List Nat))
    (fallback fallback' : AnnotatedExpr.Mode)
    (agree : ∀ path {τ} (e : Source.RExpr E Γ τ), root.at path = some (.expr e) →
      (origins path).bind tree.at = none → fallback path = fallback' path) :
    root.ModesAgree (tree.routeMode origins fallback) (tree.routeMode origins fallback') := by
  intro path τ e found
  cases mapped : origins path with
  | none =>
    have same := agree path e found (by simp [mapped])
    simp [Tree.routeMode, mapped, same]
  | some origin =>
    cases queried : tree.at origin with
    | none =>
      have same := agree path e found (by simp [mapped, queried])
      simp [Tree.routeMode, mapped, queried, same]
    | some child => simp [Tree.routeMode, mapped, queried]
/-- The failed-query suffix condition is also necessary: successful origins erase
fallback differences, but every failed query exposes its fallback flag verbatim. -/
theorem Tree.routeMode_fallback_at_iff {raw} (tree : Tree raw)
    (origins : List Nat → Option (List Nat)) (before after : AnnotatedExpr.Mode) (path : List Nat) :
    (tree.routeMode origins before).at path = (tree.routeMode origins after).at path ↔
      ∀ suffix, (origins (path ++ suffix)).bind tree.at = none →
        before (path ++ suffix) = after (path ++ suffix) := by
  constructor
  · intro same suffix absent
    have atSuffix := congrFun same suffix
    change tree.routeMode origins before (path ++ suffix) =
      tree.routeMode origins after (path ++ suffix) at atSuffix
    simpa only [tree.routeMode_fallback origins before _ absent,
      tree.routeMode_fallback origins after _ absent] using atSuffix
  · exact tree.routeMode_fallback_at origins before after path

/-- Operational mode agreement is equivalent to fallback agreement precisely at
failed queries of actual expression occurrences. This is not an equivalence with
runtime equality, which can hold even when unused checked flags differ. -/
theorem Tree.routeMode_fallback_agree_iff {raw E Γ} (tree : Tree raw)
    (root : AnnotatedExpr.Term E Γ) (origins : List Nat → Option (List Nat))
    (before after : AnnotatedExpr.Mode) :
    root.ModesAgree (tree.routeMode origins before) (tree.routeMode origins after) ↔
      ∀ path {τ} (e : Source.RExpr E Γ τ), root.at path = some (.expr e) →
        (origins path).bind tree.at = none → before path = after path := by
  constructor
  · intro same path τ e found absent
    have atPath := same path e found
    simpa only [tree.routeMode_fallback origins before _ absent,
      tree.routeMode_fallback origins after _ absent] using atPath
  · exact tree.routeMode_fallback_agree root origins before after

/-- Routed fallback locality preserves the complete computation for expressions and
all helper kinds, at every horizon, plan, calldata flag and argument direction. -/
theorem Tree.eval_routeMode_fallback {raw E Γ} (tree : Tree raw)
    (root : AnnotatedExpr.Term E Γ) (origins : List Nat → Option (List Nat))
    (fallback fallback' : AnnotatedExpr.Mode)
    (agree : ∀ path {τ} (e : Source.RExpr E Γ τ), root.at path = some (.expr e) →
      (origins path).bind tree.at = none → fallback path = fallback' path)
    (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (p : Source.FailureExecution.RuntimePlan) (known reverse : Bool) :
    root.eval G F n (tree.routeMode origins fallback) p known reverse =
      root.eval G F n (tree.routeMode origins fallback') p known reverse :=
  AnnotatedExpr.Term.eval_congr_modes n root G F _ _ p known reverse
    (tree.routeMode_fallback_agree root origins fallback fallback' agree)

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
/-- Complete raw modes determine the entire provenance tree at the same raw syntax.
The shared fallback is irrelevant to stored annotations; no typed path alignment is asserted. -/
theorem Tree.mode_injective {e} (fallback : Bool) :
    Function.Injective (fun t : Tree e => t.mode fallback) := by
  intro t u same
  calc
    t = Tree.decorate (t.mode fallback) [] e := (Tree.decorate_mode t fallback).symm
    _ = Tree.decorate (u.mode fallback) [] e := congrArg (fun m => Tree.decorate m [] e) same
    _ = u := Tree.decorate_mode u fallback
/-- All optional checked-bit observations characterize equality of raw provenance.
This includes opaque children and distinguishes absent paths from present unchecked nodes. -/
theorem Tree.eq_iff_checked_at {e} (t u : Tree e) :
    t = u ↔ ∀ path,
      (t.at path).map (fun child => child.2.checked) =
        (u.at path).map (fun child => child.2.checked) := by
  constructor
  · intro same
    subst u
    intro path
    rfl
  · intro observations
    apply Tree.mode_injective false
    funext path
    exact congrArg (fun flag => flag.getD false) (observations path)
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
/-- Construct a placement from actual raw and resolved occurrences under an explicit
origin map. The complete routed suffix is installed on the child, and root agreement
is derived from lookup. This is structural construction, not semantic correspondence. -/
def Placement.ofRouted {e original E Δ τ σ} {root : AnnotatedExpr.Expr E Δ τ}
    {child : AnnotatedExpr.Expr E Δ σ} (link : AnnotatedExpr.ChildLink root child)
    (raw : Tree e) (subtree : Tree original) (origins : List Nat → Option (List Nat))
    (fallback : AnnotatedExpr.Mode) (rawPath : List Nat)
    (mapped : origins link.path = some rawPath)
    (found : raw.at rawPath = some ⟨original, subtree⟩) :
    Placement raw (AnnotatedExpr.Expr.mk root.term (raw.routeMode origins fallback))
      (AnnotatedExpr.Expr.mk child.term ((raw.routeMode origins fallback).at link.path)) where
  path := link.path
  occurrence := AnnotatedExpr.Expr.at_reannotate link.occurrence _
  rawPath := rawPath
  original := original
  tree := subtree
  origin := found
  checked := by
    change raw.routeMode origins fallback (link.path ++ []) = subtree.checked
    rw [List.append_nil]
    exact Tree.routeMode_found raw subtree origins fallback link.path rawPath mapped found

/-- Construct the placed child's complete mode from a local origin map. Prefix
compatibility is required for every suffix, including unmapped/generated paths;
root mapping alone would not justify this whole-mode conclusion. -/
def Placement.ofRoutedSubtree {e original E Δ τ σ} {root : AnnotatedExpr.Expr E Δ τ}
    {child : AnnotatedExpr.Expr E Δ σ} (link : AnnotatedExpr.ChildLink root child)
    (raw : Tree e) (subtree : Tree original)
    (origins childOrigins : List Nat → Option (List Nat)) (fallback : AnnotatedExpr.Mode)
    (rawPath : List Nat) (found : raw.at rawPath = some ⟨original, subtree⟩)
    (rootMapped : childOrigins [] = some [])
    (routing : ∀ suffix, origins (link.path ++ suffix) = (childOrigins suffix).map (rawPath ++ ·)) :
    Placement raw (AnnotatedExpr.Expr.mk root.term (raw.routeMode origins fallback))
      (AnnotatedExpr.Expr.mk child.term (subtree.routeMode childOrigins (fallback.at link.path))) := by
  have mapped : origins link.path = some rawPath := by
    simpa only [List.append_nil, rootMapped, Option.map_some] using routing []
  have placed := Placement.ofRouted link raw subtree origins fallback rawPath mapped found
  simpa only [Tree.routeMode_at raw subtree origins childOrigins fallback link.path rawPath found routing]
    using placed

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
/-- Reannotate a routed parent while preserving the child's entire annotation and
raw provenance. Successful origins supply their flags; failed suffix queries require
local fallback agreement. No whole-parent evaluation claim is made. -/
def Placement.reannotateRouted {e E Δ τ σ} (raw : Tree e)
    (root : Source.RExpr E Δ τ) (origins : List Nat → Option (List Nat))
    (before after : AnnotatedExpr.Mode) {child : AnnotatedExpr.Expr E Δ σ}
    (link : Placement raw (AnnotatedExpr.Expr.mk root (raw.routeMode origins before)) child)
    (agree : ∀ suffix, (origins (link.path ++ suffix)).bind raw.at = none →
      before (link.path ++ suffix) = after (link.path ++ suffix)) :
    Placement raw (AnnotatedExpr.Expr.mk root (raw.routeMode origins after)) child :=
  link.reannotate _ ((raw.routeMode_fallback_at origins before after link.path agree).symm.trans
    (AnnotatedExpr.Expr.mode_at_of_at link.occurrence))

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
/-- Lift an established component placement through a real tuple argument occurrence.
The argument path includes every list helper and generated conversion actually traversed. -/
def Placement.liftTuple {e E Δ τs σ ρ} {raw : Tree e}
    {parent : AnnotatedExpr.Expr E Δ σ} {child : AnnotatedExpr.Expr E Δ ρ}
    (args : AnnotatedExpr.Args E Δ τs) (checked : Bool) (path : List Nat)
    (found : args.at path = some ⟨σ, parent⟩) (inner : Placement raw parent child) :
    Placement raw (AnnotatedExpr.Expr.tuple checked args) child :=
  inner.lift ⟨0 :: path, by exact found⟩
/-- Tuple lifting extends only the resolved path and preserves the exact original raw subtree. -/
theorem Placement.liftTuple_paths {e E Δ τs σ ρ} {raw : Tree e}
    {parent : AnnotatedExpr.Expr E Δ σ} {child : AnnotatedExpr.Expr E Δ ρ}
    (args : AnnotatedExpr.Args E Δ τs) (checked : Bool) (path : List Nat)
    (found : args.at path = some ⟨σ, parent⟩) (inner : Placement raw parent child) :
    (inner.liftTuple args checked path found).path = 0 :: (path ++ inner.path) ∧
      (inner.liftTuple args checked path found).rawPath = inner.rawPath ∧
      (inner.liftTuple args checked path found).tree = inner.tree := ⟨rfl, rfl, rfl⟩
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
/-- Continuation equality is needed only at actual successful hoist results, for
any raw input. Producer errors are unchanged; successful results retain the exact
program, output provenance, context, counter and memo at the continuation boundary. -/
theorem Tree.hoistSyntax_continuation_congr {e α} (t : Tree e) (C : Contract) [FreshNames]
    (rc : ElabRec C) (ambient : Bool)
    (next next' : SProg C → (Σ out, Tree e × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (agree : ∀ program out middle middleMemo,
      hoistWith C rc e sc st memo = .ok (((program, out), middle), middleMemo) →
      next program ⟨out, (t, Tree.fromRaw ambient out)⟩ sc middle middleMemo =
        next' program ⟨out, (t, Tree.fromRaw ambient out)⟩ sc middle middleMemo) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      (do let (program, out) ← t.hoistSyntax C rc ambient; next' program out) sc st memo := by
  rw [Tree.hoistSyntax_bind_run, Tree.hoistSyntax_bind_run]
  cases run : hoistWith C rc e sc st memo with
  | error msg => rfl
  | ok result =>
    rcases result with ⟨⟨⟨program, out⟩, middle⟩, middleMemo⟩
    exact agree program out middle middleMemo run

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
/-- A negative-fold continuation need agree only after both actual successful child
and narrowing runs, at the latter's returned states. Either earlier refusal is
preserved without any continuation agreement or success assumption. -/
theorem Tree.hoistSyntax_neg_continuation_congr {e α k} (t : Tree e) (C : Contract) [FreshNames]
    (rc : ElabRec C) (ambient : Bool)
    (next next' : SProg C → (Σ out, Tree e × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (folded : e.foldConst = .ok (.unop .neg (.num k)))
    (agree : ∀ P a st₁ memo₁ Q out st₂ memo₂,
      rc.hoist (.num k) sc st memo = .ok (((P, a), st₁), memo₁) →
      narrowCapture C (.unop .neg a) sc st₁ memo₁ = .ok (((Q, out), st₂), memo₂) →
      next (P ++ Q) ⟨out, (t, Tree.fromRaw ambient out)⟩ sc st₂ memo₂ =
        next' (P ++ Q) ⟨out, (t, Tree.fromRaw ambient out)⟩ sc st₂ memo₂) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      (do let (program, out) ← t.hoistSyntax C rc ambient; next' program out) sc st memo := by
  rw [Tree.hoistSyntax_neg_bind_run t C rc ambient next sc st memo folded,
    Tree.hoistSyntax_neg_bind_run t C rc ambient next' sc st memo folded]
  cases child : rc.hoist (.num k) sc st memo with
  | error msg => rfl
  | ok result =>
    rcases result with ⟨⟨⟨P, a⟩, st₁⟩, memo₁⟩
    simp only [bind, Except.bind]
    cases capture : narrowCapture C (.unop .neg a) sc st₁ memo₁ with
    | error msg => rfl
    | ok result =>
      rcases result with ⟨⟨⟨Q, out⟩, st₂⟩, memo₂⟩
      exact agree P a st₁ memo₁ Q out st₂ memo₂ child capture

/-- Replace a negative fold's callback and continuation together. Only the reached
numeral callback must agree; continuation agreement is required after its actual
successful narrowing run, preserving both earlier refusal branches and all states. -/
theorem Tree.hoistSyntax_neg_bind_congr {e α k} (t : Tree e) (C : Contract) [FreshNames]
    (rc rc' : ElabRec C) (ambient : Bool)
    (next next' : SProg C → (Σ out, Tree e × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (folded : e.foldConst = .ok (.unop .neg (.num k)))
    (callback : rc.hoist (.num k) sc st memo = rc'.hoist (.num k) sc st memo)
    (agree : ∀ P a st₁ memo₁ Q out st₂ memo₂,
      rc.hoist (.num k) sc st memo = .ok (((P, a), st₁), memo₁) →
      narrowCapture C (.unop .neg a) sc st₁ memo₁ = .ok (((Q, out), st₂), memo₂) →
      next (P ++ Q) ⟨out, (t, Tree.fromRaw ambient out)⟩ sc st₂ memo₂ =
        next' (P ++ Q) ⟨out, (t, Tree.fromRaw ambient out)⟩ sc st₂ memo₂) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      (do let (program, out) ← t.hoistSyntax C rc' ambient; next' program out) sc st memo :=
  (Tree.hoistSyntax_neg_continuation_congr t C rc ambient next next' sc st memo folded agree).trans
    (Tree.hoistSyntax_neg_callback_congr t C rc rc' ambient next' sc st memo folded callback)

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
/-- A negative-fold failure comes from the child, narrowing, or the continuation,
with actual success receipts preceding each later failure and no invented error post-state. -/
theorem Tree.hoistSyntax_neg_bind_error_iff {e α k} (t : Tree e) (C : Contract) [FreshNames]
    (rc : ElabRec C) (ambient : Bool) (next : SProg C → (Σ out, Tree e × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (msg : String)
    (folded : e.foldConst = .ok (.unop .neg (.num k))) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo = .error msg ↔
      rc.hoist (.num k) sc st memo = .error msg ∨
      ∃ P a st₁ memo₁,
        rc.hoist (.num k) sc st memo = .ok (((P, a), st₁), memo₁) ∧
        (narrowCapture C (.unop .neg a) sc st₁ memo₁ = .error msg ∨
          ∃ Q out st₂ memo₂,
            narrowCapture C (.unop .neg a) sc st₁ memo₁ = .ok (((Q, out), st₂), memo₂) ∧
            next (P ++ Q) ⟨out, (t, Tree.fromRaw ambient out)⟩ sc st₂ memo₂ = .error msg) := by
  rw [Tree.hoistSyntax_neg_bind_run t C rc ambient next sc st memo folded]
  cases child : rc.hoist (.num k) sc st memo with
  | error err => simp [bind, Except.bind]
  | ok result =>
    rcases result with ⟨⟨⟨P, a⟩, ⟨ctx₁, n₁⟩⟩, memo₁⟩
    simp only [bind, Except.bind]
    cases capture : narrowCapture C (.unop .neg a) sc (ctx₁, n₁) memo₁ with
    | error err => simp [bind, Except.bind, and_assoc, capture]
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
/-- Actual typing of a canonically spelled raw rational determines constant collapse
and its complete annotated computation. Source constant success is derived from the
chosen derivation, not assumed from raw folding; the transported derivation is unchanged. -/
theorem constRat_typed_annotate {T R Γ e s an ad τ} (spelling : ExprX T R e s)
    (raw : e.constRat? = some (an, ad)) (d : Typed Γ s τ) :
    ∃ (q : Source.Q) (typeEq : τ = .rational q),
      s.const = some q ∧
      ∀ (mode : AnnotatedExpr.Mode) (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (AnnotatedExpr.Expr.mk (typeEq ▸ d).toR mode).eval G F (n + 1) plan known =
          pure (.const q) := by
  obtain ⟨q, constant, typeEq, erased⟩ :=
    SuccessfulExpr.Normalize.constRat_typed_constant spelling raw d
  subst τ
  refine ⟨q, rfl, constant, ?_⟩
  intro mode G F n plan known
  have term : d.toR = .const q := eq_of_heq erased
  rw [term]
  cases known <;> rfl
/-- Actual raw computation supplies denominator validity; the chosen typed derivation
supplies Source success. Together they identify the signed rational value evaluated by
that same derivation, without imposing raw denominator positivity or a fold-success premise. -/
theorem constRat_typed_value_annotate {T R Γ e s an ad τ} (spelling : ExprX T R e s)
    (raw : e.constRat? = some (an, ad)) (d : Typed Γ s τ) :
    ad ≠ 0 ∧ ∃ (q : Source.Q) (typeEq : τ = .rational q),
      s.const = some q ∧ q.num * ad = an * (q.den : Int) ∧
      Nat.gcd q.num.natAbs q.den = 1 ∧
      ∀ (mode : AnnotatedExpr.Mode) (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (AnnotatedExpr.Expr.mk (typeEq ▸ d).toR mode).eval G F (n + 1) plan known =
          pure (.const q) := by
  obtain ⟨q, typeEq, constant, evaluated⟩ := constRat_typed_annotate spelling raw d
  exact ⟨SuccessfulExpr.Normalize.constRat_den_ne_zero e raw, q, typeEq, constant,
    SuccessfulExpr.Normalize.constRat_source_cross spelling raw constant,
    SuccessfulExpr.Normalize.constRat_source_coprime spelling raw constant, evaluated⟩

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
raw provenance and the complete resolved mode, together with the SAME folded derivation's
complete evaluator equality at every horizon. Output provenance remains a separate tree. -/
theorem Placement.foldInput_eval {T R Γ e out s τ σ} {d : Typed Γ s τ}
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
        (⟨moved.original, moved.tree⟩ : Σ r, Tree r) = ⟨link.original, link.tree⟩ ∧
        ∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
          (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
          (AnnotatedExpr.Expr.mk d.toR mode).eval G F fuel plan known =
            (AnnotatedExpr.Expr.mk folded.toR mode).eval G F fuel plan known := by
  obtain ⟨t, folded, carrier, inferred, aligned, evaluated⟩ :=
    SuccessfulExpr.Normalize.foldConst_input_inferN_preserves C n input inference run
  let moved : Placement raw (AnnotatedExpr.Expr.mk folded.toR mode) child := {
    path := link.path
    occurrence := by simpa only [← aligned] using link.occurrence
    rawPath := link.rawPath
    original := link.original
    tree := link.tree
    origin := link.origin
    checked := link.checked }
  exact ⟨t, folded, carrier, inferred, moved, rfl, rfl, rfl, evaluated mode⟩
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
  obtain ⟨t, folded, carrier, inferred, moved, path, rawPath, origin, _⟩ :=
    Placement.foldInput_eval C n input inference run raw mode link
  exact ⟨t, folded, carrier, inferred, moved, path, rawPath, origin⟩
/-- Reannotation through a successful fold separates operational flag agreement from
preservation of the placed child's COMPLETE suffix mode. These are local obligations,
not a claim that arbitrary raw production constructs coherent resolved annotations. -/
theorem Placement.foldInput_reannotate {T R Γ e out s τ σ} {d : Typed Γ s τ}
    {child : AnnotatedExpr.Expr Γ.env Γ.tys σ} (C : Contract) (n : Nat)
    (input : SuccessfulExpr.Input T R C e s)
    (inference : Typed.inferN (n + 1) Γ s = some ⟨τ, d⟩) (run : e.foldConst = .ok out)
    (raw : Tree e) (before after : AnnotatedExpr.Mode)
    (link : Placement raw (AnnotatedExpr.Expr.mk d.toR before) child)
    (suffix : after.at link.path = child.mode)
    (agree : (AnnotatedExpr.Term.expr d.toR).ModesAgree before after) :
    ∃ t, ∃ folded : Typed Γ t τ,
      Nonempty (SuccessfulExpr.Input T R C out t) ∧
      Typed.inferN (n + 1) Γ t = some ⟨τ, folded⟩ ∧
      ∃ moved : Placement raw (AnnotatedExpr.Expr.mk folded.toR after) child,
        moved.path = link.path ∧ moved.rawPath = link.rawPath ∧
        (⟨moved.original, moved.tree⟩ : Σ r, Tree r) = ⟨link.original, link.tree⟩ ∧
        ∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
          (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
          (AnnotatedExpr.Expr.mk d.toR before).eval G F fuel plan known =
            (AnnotatedExpr.Expr.mk folded.toR after).eval G F fuel plan known := by
  obtain ⟨t, folded, carrier, inferred, moved, path, rawPath, origin, evaluated⟩ :=
    Placement.foldInput_eval C n input inference run raw after (link.reannotate after suffix)
  refine ⟨t, folded, carrier, inferred, moved, path, rawPath, origin, ?_⟩
  intro G F fuel plan known
  have modes := AnnotatedExpr.Term.eval_congr_modes fuel (.expr d.toR) G F
    before after plan known false agree
  exact modes.trans (evaluated G F fuel plan known)

/-- Routed inferred folding keeps one chosen folded derivation for both full
placement preservation and evaluator equality. Whole child suffix agreement and
operational agreement are separately derived from their actual failed raw queries. -/
theorem Placement.foldInput_routed {T R Γ e out s τ σ} {d : Typed Γ s τ}
    {child : AnnotatedExpr.Expr Γ.env Γ.tys σ} (C : Contract) (n : Nat)
    (input : SuccessfulExpr.Input T R C e s)
    (inference : Typed.inferN (n + 1) Γ s = some ⟨τ, d⟩) (run : e.foldConst = .ok out)
    (raw : Tree e) (origins : List Nat → Option (List Nat)) (before after : AnnotatedExpr.Mode)
    (link : Placement raw (AnnotatedExpr.Expr.mk d.toR (raw.routeMode origins before)) child)
    (suffix : ∀ tail, (origins (link.path ++ tail)).bind raw.at = none →
      before (link.path ++ tail) = after (link.path ++ tail))
    (agree : ∀ path {ρ} (term : Source.RExpr Γ.env Γ.tys ρ),
      (AnnotatedExpr.Term.expr d.toR).at path = some (.expr term) →
      (origins path).bind raw.at = none → before path = after path) :
    ∃ t, ∃ folded : Typed Γ t τ,
      Nonempty (SuccessfulExpr.Input T R C out t) ∧
      Typed.inferN (n + 1) Γ t = some ⟨τ, folded⟩ ∧
      ∃ moved : Placement raw (AnnotatedExpr.Expr.mk folded.toR (raw.routeMode origins after)) child,
        moved.path = link.path ∧ moved.rawPath = link.rawPath ∧
        (⟨moved.original, moved.tree⟩ : Σ r, Tree r) = ⟨link.original, link.tree⟩ ∧
        ∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
          (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
          (AnnotatedExpr.Expr.mk d.toR (raw.routeMode origins before)).eval G F fuel plan known =
            (AnnotatedExpr.Expr.mk folded.toR (raw.routeMode origins after)).eval G F fuel plan known :=
  Placement.foldInput_reannotate C n input inference run raw _ _ link
    ((raw.routeMode_fallback_at origins before after link.path suffix).symm.trans
      (AnnotatedExpr.Expr.mode_at_of_at link.occurrence))
    (raw.routeMode_fallback_agree (.expr d.toR) origins before after agree)

/-- Actual inferred folding preserves routed evaluation even when fallback modes
change away from unresolved operational origins. Original raw provenance is retained;
raw fold success alone is not substituted for the required actual Source inference. -/
theorem foldInput_routed_eval {T R Γ e out s τ} {d : Typed Γ s τ}
    (C : Contract) (n : Nat) (input : SuccessfulExpr.Input T R C e s)
    (inference : Typed.inferN (n + 1) Γ s = some ⟨τ, d⟩) (run : e.foldConst = .ok out)
    (raw : Tree e) (origins : List Nat → Option (List Nat))
    (before after : AnnotatedExpr.Mode)
    (agree : ∀ path {σ} (child : Source.RExpr Γ.env Γ.tys σ),
      (AnnotatedExpr.Term.expr d.toR).at path = some (.expr child) →
      (origins path).bind raw.at = none → before path = after path) :
    ∃ t, ∃ folded : Typed Γ t τ,
      Nonempty (SuccessfulExpr.Input T R C out t) ∧
      Typed.inferN (n + 1) Γ t = some ⟨τ, folded⟩ ∧
      ∀ (G : Source.Glob Γ.env) (F : Source.Fr) (fuel : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (AnnotatedExpr.Expr.mk d.toR (raw.routeMode origins before)).eval G F fuel plan known =
          (AnnotatedExpr.Expr.mk folded.toR (raw.routeMode origins after)).eval G F fuel plan known := by
  obtain ⟨t, folded, carrier, inferred, aligned, evaluated⟩ :=
    SuccessfulExpr.Normalize.foldConst_input_inferN_preserves C n input inference run
  refine ⟨t, folded, carrier, inferred, ?_⟩
  intro G F fuel plan known
  have modes := raw.eval_routeMode_fallback (.expr d.toR) origins before after agree
    G F fuel plan known false
  exact modes.trans (evaluated (raw.routeMode origins after) G F fuel plan known)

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
/-- Install component modes beneath every real mobile conversion in an inferred slot list. -/
def annotateSlots {Γ s τs} (slots : Source.TypedSlots Γ s τs) (ambient : Bool)
    (modes : Nat → AnnotatedExpr.Mode) : AnnotatedExpr.Args Γ.env Γ.tys (τs.map STy.mobile) :=
  match slots with
  | .nil => AnnotatedExpr.Args.nil
  | .cons first rest => AnnotatedExpr.Args.cons
      ((AnnotatedExpr.Expr.mk first.toR (modes 0)).convert ambient Source.mobile_conv)
      (annotateSlots rest ambient (fun i => modes (i + 1)))
/-- Recursive mode assembly leaves the actual resolved slot erasure unchanged. -/
theorem annotateSlots_term {Γ s τs} (slots : Source.TypedSlots Γ s τs) (ambient : Bool)
    (modes : Nat → AnnotatedExpr.Mode) : (annotateSlots slots ambient modes).term = slots.toR := by
  cases slots with
  | nil => rfl
  | cons first rest =>
    change Source.RArgs.cons (.conv first.toR Source.mobile_conv) _ =
      Source.RArgs.cons (.conv first.toR Source.mobile_conv) _
    rw [annotateSlots_term rest ambient (fun i => modes (i + 1))]
termination_by structural slots
/-- The original head is reached below its conversion with its entire component mode. -/
theorem annotateSlots_head {Γ a s τ τs} (first : Typed Γ a τ) (rest : Source.TypedSlots Γ s τs)
    (ambient : Bool) (modes : Nat → AnnotatedExpr.Mode) :
    (annotateSlots (.cons first rest) ambient modes).at [0, 0] =
      some ⟨τ, ⟨first.toR, modes 0⟩⟩ := rfl
/-- Every descendant of the original head retains its complete mode beneath the mobile conversion. -/
theorem annotateSlots_head_at {Γ a s τ τs} (first : Typed Γ a τ) (rest : Source.TypedSlots Γ s τs)
    (ambient : Bool) (modes : Nat → AnnotatedExpr.Mode) (path : List Nat) :
    (annotateSlots (.cons first rest) ambient modes).at (0 :: 0 :: path) =
      (AnnotatedExpr.Expr.mk first.toR (modes 0)).at path := rfl
/-- Tail queries follow the real list spine and increment only the component-mode index. -/
theorem annotateSlots_tail {Γ a s τ τs} (first : Typed Γ a τ) (rest : Source.TypedSlots Γ s τs)
    (ambient : Bool) (modes : Nat → AnnotatedExpr.Mode) (path : List Nat) :
    (annotateSlots (.cons first rest) ambient modes).at (1 :: path) =
      (annotateSlots rest ambient (fun i => modes (i + 1))).at path := rfl
/-- Actual predecessor computations assemble a nonempty slot list before installing component modes. -/
theorem annotateSlots_infer_cons {Γ a s τ τs n} {head : Typed Γ a τ}
    {tail : Source.TypedSlots Γ s τs}
    (first : Typed.inferN n Γ a = some ⟨τ, head⟩)
    (rest : Source.TypedSlots.inferN n Γ s = some ⟨τs, tail⟩)
    (ambient : Bool) (modes : Nat → AnnotatedExpr.Mode) :
    (Source.TypedSlots.inferN (n + 1) Γ (.cons (.some a) s)).map
      (fun ⟨types, slots⟩ => ⟨types, annotateSlots slots ambient modes⟩) =
        some (⟨τ :: τs, annotateSlots (.cons head tail) ambient modes⟩ :
          Σ types, AnnotatedExpr.Args Γ.env Γ.tys (types.map STy.mobile)) := by
  unfold Source.TypedSlots.inferN
  dsimp only
  rw [first, rest]
  rfl
/-- Actual slot-cons success recovers the exact predecessor computations and selected derivations. -/
theorem slots_infer_cons_iff {Γ a s n}
    (result : (types : List STy) × Source.TypedSlots Γ (.cons (.some a) s) types) :
    Source.TypedSlots.inferN (n + 1) Γ (.cons (.some a) s) = some result ↔
      ∃ (head : (τ : STy) × Typed Γ a τ) (tail : (types : List STy) × Source.TypedSlots Γ s types),
        Typed.inferN n Γ a = some head ∧ Source.TypedSlots.inferN n Γ s = some tail ∧
          result = ⟨head.1 :: tail.1, .cons head.2 tail.2⟩ := by
  conv => lhs; lhs; unfold Source.TypedSlots.inferN
  dsimp only
  cases first : Typed.inferN n Γ a with
  | none => simp [first]
  | some head =>
    cases rest : Source.TypedSlots.inferN n Γ s with
    | none => simp [first, rest]
    | some tail => simp [first, rest, eq_comm]
/-- Actual nonempty tuple success recovers its exact head and nonempty slot-tail derivations. -/
theorem tuple_infer_success {Γ a b bs n} {result : Source.Inferred Γ (.tuple (.some a) (.cons b bs))}
    (success : Typed.inferN (n + 1) Γ (.tuple (.some a) (.cons b bs)) = some result) :
    ∃ (τ σ : STy) (σs : List STy) (head : Typed Γ a τ)
      (tail : Source.TypedSlots Γ (.cons b bs) (σ :: σs)),
      Typed.inferN n Γ a = some ⟨τ, head⟩ ∧
        Source.TypedSlots.inferN n Γ (.cons b bs) = some ⟨σ :: σs, tail⟩ ∧
        result = ⟨_, .tuple head tail (List.cons_ne_nil σ σs)⟩ := by
  change (Typed.inferN n Γ a >>= _) = some result at success
  cases first : Typed.inferN n Γ a with
  | none => simp [first] at success
  | some head =>
    rcases head with ⟨τ, head⟩
    simp only [first, Option.bind_some] at success
    cases rest : Source.TypedSlots.inferN n Γ (.cons b bs) with
    | none => simp [rest] at success
    | some tail =>
      rcases tail with ⟨types, tail⟩
      cases types with
      | nil => simp [rest] at success
      | cons σ σs =>
        refine ⟨τ, σ, σs, head, tail, rfl, rfl, ?_⟩
        simp only [rest, Option.bind_some] at success
        exact (Option.some.inj success).symm
/-- Successful tuple inference constructs the annotated carrier from recovered children, not assumed decomposition. -/
theorem tuple_infer_assembled {Γ a b bs n} {result : Source.Inferred Γ (.tuple (.some a) (.cons b bs))}
    (success : Typed.inferN (n + 1) Γ (.tuple (.some a) (.cons b bs)) = some result)
    (ambient checked : Bool) (modes : Nat → AnnotatedExpr.Mode) :
    ∃ (τ σ : STy) (σs : List STy) (head : Typed Γ a τ)
      (tail : Source.TypedSlots Γ (.cons b bs) (σ :: σs)),
      Typed.inferN n Γ a = some ⟨τ, head⟩ ∧
        Source.TypedSlots.inferN n Γ (.cons b bs) = some ⟨σ :: σs, tail⟩ ∧
        let built := AnnotatedExpr.Expr.tuple checked (annotateSlots (.cons head tail) ambient modes)
        (⟨result.1, ⟨result.2.toR, built.mode⟩⟩ : Σ type, AnnotatedExpr.Expr Γ.env Γ.tys type) = ⟨_, built⟩ := by
  obtain ⟨τ, σ, σs, head, tail, first, rest, same⟩ := tuple_infer_success success
  subst result
  refine ⟨τ, σ, σs, head, tail, first, rest, ?_⟩
  dsimp only
  simp only [AnnotatedExpr.Expr.tuple, annotateSlots_term]
  rfl
/-- Uniform component and conversion modes recover complete Source argument evaluation in either order. -/
theorem annotateSlots_eval_inherit {Γ s τs} (slots : Source.TypedSlots Γ s τs)
    (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known reverse : Bool) :
    (annotateSlots slots F.checked (fun _ _ => F.checked)).eval G F n plan known reverse =
      (if reverse then Source.evalArgsRev G F n slots.toR plan known
       else Source.evalArgs G F n slots.toR plan known) := by
  cases slots with
  | nil => cases n <;> cases reverse <;> rfl
  | cons first rest =>
    cases n with
    | zero => cases reverse <;> rfl
    | succ n =>
      have converted :
          (AnnotatedExpr.Expr.mk first.toR (fun _ => F.checked)).convert F.checked Source.mobile_conv =
            AnnotatedExpr.Expr.inherit F.checked (.conv first.toR Source.mobile_conv) := by
        unfold AnnotatedExpr.Expr.convert AnnotatedExpr.Expr.inherit
        congr 1
        funext path
        cases path <;> rfl
      change (AnnotatedExpr.Args.cons _ (annotateSlots rest F.checked (fun _ _ => F.checked))).eval
        G F (n + 1) plan known reverse = _
      rw [converted, AnnotatedExpr.Args.eval_cons]
      cases reverse <;> simp only [Bool.false_eq_true, reduceIte, AnnotatedExpr.Expr.eval_inherit,
        annotateSlots_eval_inherit rest, Source.evalArgs, Source.evalArgsRev, Source.TypedSlots.toR]
termination_by structural slots
/-- Uniform slot assembly preserves the complete enclosing Source tuple action, including its wrapper fuel. -/
theorem annotateSlots_tuple_eval_inherit {Γ s τs} (slots : Source.TypedSlots Γ s τs)
    (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (AnnotatedExpr.Expr.tuple F.checked (annotateSlots slots F.checked (fun _ _ => F.checked))).eval
        G F n plan known = Source.evalE G F n (.tuple slots.toR) plan known := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [AnnotatedExpr.Expr.eval_tuple]
    change Source.withLibraryCalldata known (.tuple (τs.map STy.mobile))
      (do pure (Source.RVal.tuple (← (annotateSlots slots F.checked (fun _ _ => F.checked)).eval G F n plan known false))) = _
    rw [annotateSlots_eval_inherit]
    rfl
/-- Assembly depends on complete modes only at indices of actual components. -/
theorem annotateSlots_modes_congr {Γ s τs} (slots : Source.TypedSlots Γ s τs)
    (ambient : Bool) (left right : Nat → AnnotatedExpr.Mode)
    (agree : ∀ i, i < τs.length → left i = right i) :
    annotateSlots slots ambient left = annotateSlots slots ambient right := by
  cases slots with
  | nil => rfl
  | cons first rest =>
    change AnnotatedExpr.Args.cons _ (annotateSlots rest ambient (fun i => left (i + 1))) =
      AnnotatedExpr.Args.cons _ (annotateSlots rest ambient (fun i => right (i + 1)))
    rw [agree 0 (by simp)]
    congr 1
    exact annotateSlots_modes_congr rest ambient _ _ (fun i hi => agree (i + 1) (by simpa using Nat.succ_lt_succ hi))
termination_by structural slots
/-- The assembled mode retains every actual component's complete descendant function. -/
theorem annotateSlots_modes_of_eq {Γ s τs} (slots : Source.TypedSlots Γ s τs)
    (ambient : Bool) (left right : Nat → AnnotatedExpr.Mode)
    (same : (annotateSlots slots ambient left).mode = (annotateSlots slots ambient right).mode) :
    ∀ i, i < τs.length → left i = right i := by
  cases slots with
  | nil => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | cons first rest =>
    intro i hi
    cases i with
    | zero => exact congrArg (fun mode => AnnotatedExpr.Mode.at mode [0, 0]) same
    | succ i =>
      exact annotateSlots_modes_of_eq rest ambient (fun j => left (j + 1))
        (fun j => right (j + 1))
        (congrArg (fun mode => AnnotatedExpr.Mode.child mode 1) same) i
        (Nat.lt_of_succ_lt_succ hi)
termination_by structural slots
/-- Slot annotation equality is exactly complete mode agreement on the actual component indices. -/
theorem annotateSlots_eq_iff {Γ s τs} (slots : Source.TypedSlots Γ s τs)
    (ambient : Bool) (left right : Nat → AnnotatedExpr.Mode) :
    annotateSlots slots ambient left = annotateSlots slots ambient right ↔
      ∀ i, i < τs.length → left i = right i := by
  constructor
  · intro same
    exact annotateSlots_modes_of_eq slots ambient left right (congrArg AnnotatedExpr.Args.mode same)
  · exact annotateSlots_modes_congr slots ambient left right

section NormalizeModes
open SuccessfulExpr.Normalize (orderNamedStep orderNamedFuel descend)
/-- The actual named-ordering callback never changes a root's wrapping flag. -/
theorem rootMode_orderNamedStep {funs e root} (ambient : Bool)
    (step : orderNamedStep funs e = .ok root) : rootMode ambient root = rootMode ambient e := by
  cases e <;> simp only [orderNamedStep] at step <;> (repeat' split at step) <;>
    first | (cases step; rfl) | (simp [bind, Except.bind, pure, Except.pure] at step) | skip
/-- Off named roots the callback keeps every original child, in order, including a modular rewrite. -/
theorem children_orderNamedStep {funs e root} (notNamed : ∀ f ns as, e ≠ .named f ns as)
    (step : orderNamedStep funs e = .ok root) : children root = children e := by
  cases e <;> simp only [orderNamedStep] at step <;> (repeat' split at step) <;>
    first | (cases step; rfl) | (simp [bind, Except.bind, pure, Except.pure] at step) | skip
  all_goals first | exact absurd rfl (notNamed _ _ _) | (cases step; simp_all [children, RawExpr.parts])
/-- Producer descent keeps the root flag and runs the actual callback on each child in order. -/
theorem descend_children {H root out} (ambient : Bool) (run : descend H root = .ok out) :
    rootMode ambient out = rootMode ambient root ∧ (children root).mapM H = .ok (children out) := by
  cases root <;> simp only [descend, bind, Except.bind, pure, Except.pure] at run <;>
    (repeat' split at run) <;> cases run <;>
    simp_all [children, RawExpr.parts, rootMode, List.mapM_cons, bind, Except.bind, pure, Except.pure]
/-- No named call anywhere, including inside registered data arguments. This also excludes
unresolved named nodes, which the producer leaves in place. -/
def namedFree (e : RawExpr) : Bool :=
  (match e with | .named .. => false | _ => true) && (children e).attach.all fun c => namedFree c.1
termination_by sizeOf e
decreasing_by exact RawExpr.measure_sizeOf.part e _ c.2
theorem namedFree_root {e} (free : namedFree e = true) : ∀ f ns as, e ≠ .named f ns as := by
  rintro f ns as rfl; rw [namedFree] at free; simp at free
theorem namedFree_child {e c} (free : namedFree e = true) (mem : c ∈ children e) :
    namedFree c = true := by
  rw [namedFree.eq_def, Bool.and_eq_true, List.all_eq_true] at free
  exact free.2 ⟨c, mem⟩ (List.mem_attach _ _)
/-- A successful `Except` traversal relates each input to the output at the same index. -/
theorem mapM_ok_getElem {α β ε} {g : α → Except ε β} : ∀ {xs : List α} {ys : List β},
    xs.mapM g = .ok ys →
      ys.length = xs.length ∧ ∀ i (hx : i < xs.length) (hy : i < ys.length), g xs[i] = .ok ys[i]
  | [], ys, run => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at run; subst run; simp
  | x :: xs, ys, run => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at run
    split at run; · cases run
    rename_i y hx; split at run; · cases run
    rename_i zs hxs; cases run
    obtain ⟨len, each⟩ := mapM_ok_getElem hxs
    refine ⟨by simp [len], fun i hi hj => ?_⟩
    cases i with
    | zero => exact hx
    | succ i => exact each i (by simpa using hi) (by simpa using hj)
/-- At any fuel, the actual named-ordering producer keeps the complete syntax-derived
mode tree of a named-free input: every original path keeps its flag, and no path
appears or disappears. Open for composition: recursive transport through named
nodes at any depth, combining root selection (`named_selected_subtrees`) with this. -/
theorem orderNamed_fromRaw_at {funs} (ambient : Bool) : ∀ (n : Nat) {e out : RawExpr},
    namedFree e = true → RawExpr.mapMFuel (orderNamedStep funs) n e = .ok out → ∀ path,
      ((Tree.fromRaw ambient out).at path).map (·.2.checked) =
        ((Tree.fromRaw ambient e).at path).map (·.2.checked)
  | 0, _, _, _, run, _ => by cases run
  | n + 1, e, out, free, run, path => by
    have unfold : RawExpr.mapMFuel (orderNamedStep funs) (n + 1) e =
        (orderNamedStep funs e >>= descend (RawExpr.mapMFuel (orderNamedStep funs) n)) := rfl
    rw [unfold] at run
    cases step : orderNamedStep funs e with
    | error _ => simp [step, bind, Except.bind] at run
    | ok root =>
      simp only [step, bind, Except.bind] at run
      obtain ⟨flag, kids⟩ := descend_children ambient run
      rw [children_orderNamedStep (namedFree_root free) step] at kids
      obtain ⟨len, each⟩ := mapM_ok_getElem kids
      cases path with
      | nil =>
        simp only [Tree.at, Option.map_some, Tree.checked_fromRaw, flag,
          rootMode_orderNamedStep ambient step]
      | cons i rest =>
        by_cases hi : i < (children e).length
        · have hi' : i < (children out).length := len ▸ hi
          rw [Tree.fromRaw_at_child ambient (List.getElem?_eq_getElem hi'),
            Tree.fromRaw_at_child ambient (List.getElem?_eq_getElem hi)]
          exact orderNamed_fromRaw_at ambient n (namedFree_child free (List.getElem_mem hi))
            (each i hi hi') rest
        · have hi' : ¬ i < (children out).length := len ▸ hi
          simp only [Tree.at, hi, hi', dite_false]
/-- The actual normalizer's output has exactly the input's syntax-derived mode. -/
theorem orderNamed_fromRaw_mode {funs e out} (ambient fallback : Bool)
    (free : namedFree e = true) (run : e.orderNamed funs = .ok out) :
    (Tree.fromRaw ambient out).mode fallback = (Tree.fromRaw ambient e).mode fallback := by
  funext path
  simp only [Tree.mode]
  rw [orderNamed_fromRaw_at ambient _ free run path]
end NormalizeModes
end Solidity.Correctness.Lowering.Total.Decode.RegisteredAnnotation
