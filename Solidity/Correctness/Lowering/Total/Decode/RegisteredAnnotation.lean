import Solidity.Correctness.Lowering.Total.Decode.RegisteredAnnotation.Provenance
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
/-- Construct the entire selected raw call mode from declaration positions and original
named provenance; synthetic values and absent selected slots use the ambient flag. -/
def namedCallMode (ambient : Bool) (f : String) (ns : List String) (args : List RawExpr)
    (ps : List String) : AnnotatedExpr.Mode
  | [] => ambient
  | j :: suffix => match ps[j]? with
    | none => ambient
    | some key => namedMode ((Tree.fromRaw ambient (.named f ns args)).mode ambient)
        ambient (namedOrigin key ns args) suffix
/-- Actual declaration-position origins extended to every suffix. The generated call
root, synthetic zero arguments and absent declaration positions have no original path. -/
def namedOrigins (ns : List String) (args : List RawExpr) (ps : List String) :
    List Nat → Option (List Nat)
  | [] => none
  | j :: suffix => (ps[j]?).bind fun key => (namedOrigin key ns args).map (· :: suffix)
/-- A successful named-origin query transports the actual complete subtree query.
This includes descendant suffixes and repeated selections, before any callbacks. -/
theorem namedOrigins_at (ambient : Bool) (f : String) (ns : List String)
    (args : List RawExpr) (ps : List String) (path origin : List Nat)
    (mapped : namedOrigins ns args ps path = some origin) :
    (Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd))).at path =
      (Tree.fromRaw ambient (.named f ns args)).at origin := by
  cases path with
  | nil => simp [namedOrigins] at mapped
  | cons j suffix =>
    cases keyAt : ps[j]? with
    | none => simp [namedOrigins, keyAt] at mapped
    | some key =>
      cases selected : namedOrigin key ns args with
      | none => simp [namedOrigins, keyAt, selected] at mapped
      | some i =>
        have equal : i :: suffix = origin := by
          simpa [namedOrigins, keyAt, selected] using mapped
        subst origin
        have same := named_selected_subtrees ambient f ns args ps j key keyAt
        simp only [selected] at same
        exact same suffix
/-- Route an entire selected argument subtree through its actual first-match origin,
or through synthetic zero when no zipped value exists. Arbitrary child routing and
fallback flags survive, including missing descendants. This is pre-recursion only. -/
theorem named_selected_routeMode (ambient : Bool) (f : String)
    (ns : List String) (args : List RawExpr) (ps : List String)
    (j : Nat) (key : String) (keyAt : ps[j]? = some key)
    (origins : List Nat → Option (List Nat)) (fallback : AnnotatedExpr.Mode) :
    let selected := Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd))
    match namedOrigin key ns args with
    | some i => selected.routeMode (fun path => (origins path).map (j :: ·)) fallback =
        (Tree.fromRaw ambient (.named f ns args)).routeMode
          (fun path => (origins path).map (i :: ·)) fallback
    | none => selected.routeMode (fun path => (origins path).map (j :: ·)) fallback =
        (Tree.fromRaw ambient (.num 0)).routeMode origins fallback := by
  dsimp only
  have subtrees := named_selected_subtrees ambient f ns args ps j key keyAt
  cases origin : namedOrigin key ns args with
  | none =>
    simp only [origin] at subtrees ⊢
    apply Tree.routeMode_congr_queries
    intro path
    cases routed : origins path with
    | none => rfl
    | some suffix => exact subtrees suffix
  | some i =>
    simp only [origin] at subtrees ⊢
    apply Tree.routeMode_congr_queries
    intro path
    cases routed : origins path with
    | none => rfl
    | some suffix => exact subtrees suffix

/-- Re-express an established original placement using the selected subtree's routed
mode. The entire typed child and raw subtree survive; first-match selection supplies
the mode equality rather than an independently assumed descendant-mode equation. -/
def Placement.namedSelectedRouted {ambient f ns args ps E Δ τ σ}
    (root : Source.RExpr E Δ τ) (origins : List Nat → Option (List Nat))
    (fallback : AnnotatedExpr.Mode) {child : AnnotatedExpr.Expr E Δ σ}
    {j i : Nat} {key : String} {suffix : List Nat} (keyAt : ps[j]? = some key)
    (selected : namedOrigin key ns args = some i)
    (inner : Placement (Tree.fromRaw ambient (.named f ns args))
      (AnnotatedExpr.Expr.mk root ((Tree.fromRaw ambient (.named f ns args)).routeMode
        (fun path => (origins path).map (i :: ·)) fallback)) child)
    (pathEq : inner.rawPath = i :: suffix) :
    Placement (Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd)))
      (AnnotatedExpr.Expr.mk root
        ((Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd))).routeMode
          (fun path => (origins path).map (j :: ·)) fallback)) child := by
  have modes := named_selected_routeMode ambient f ns args ps j key keyAt origins fallback
  simp only [selected] at modes
  rw [modes]
  exact inner.namedSelected keyAt selected pathEq

/-- A synthetic-zero placement likewise retains its complete typed child when routed
through the selected call. No original named occurrence is invented for the default. -/
def Placement.namedDefaultRouted {ambient f ns args ps E Δ τ σ}
    (root : Source.RExpr E Δ τ) (origins : List Nat → Option (List Nat))
    (fallback : AnnotatedExpr.Mode) {child : AnnotatedExpr.Expr E Δ σ}
    {j : Nat} {key : String} (keyAt : ps[j]? = some key)
    (missing : namedOrigin key ns args = none)
    (inner : Placement (Tree.fromRaw ambient (.num 0))
      (AnnotatedExpr.Expr.mk root ((Tree.fromRaw ambient (.num 0)).routeMode origins fallback)) child) :
    Placement (Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd)))
      (AnnotatedExpr.Expr.mk root
        ((Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd))).routeMode
          (fun path => (origins path).map (j :: ·)) fallback)) child := by
  have modes := named_selected_routeMode ambient f ns args ps j key keyAt origins fallback
  simp only [missing] at modes
  rw [modes]
  exact inner.namedDefault keyAt missing

/-- Construct an original named placement from an actual typed child and a selected
raw lookup. The original lookup is derived from first-match selection, not assumed. -/
def Placement.ofNamedRouted {ambient f ns args ps E Δ τ σ original}
    {root : AnnotatedExpr.Expr E Δ τ} {child : AnnotatedExpr.Expr E Δ σ}
    (link : AnnotatedExpr.ChildLink root child) (subtree : Tree original)
    (selectedOrigins : List Nat → Option (List Nat)) (fallback : AnnotatedExpr.Mode)
    (selectedPath rawPath : List Nat)
    (selected : selectedOrigins link.path = some selectedPath)
    (mapped : namedOrigins ns args ps selectedPath = some rawPath)
    (found : (Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd))).at
      selectedPath = some ⟨original, subtree⟩) :
    let mode := (Tree.fromRaw ambient (.named f ns args)).routeMode
      (fun path => (selectedOrigins path).bind (namedOrigins ns args ps)) fallback
    Placement (Tree.fromRaw ambient (.named f ns args))
      (AnnotatedExpr.Expr.mk root.term mode) (AnnotatedExpr.Expr.mk child.term (mode.at link.path)) :=
  Placement.ofRouted link _ subtree _ fallback rawPath (by simp [selected, mapped])
    ((namedOrigins_at ambient f ns args ps selectedPath rawPath mapped).symm.trans found)

/-- The selected mode is routed from actual first-match origins, with ambient fallback
for generated/default/absent paths. No uniqueness or raw argument typing is required. -/
theorem namedCallMode_route (ambient : Bool) (f : String) (ns : List String)
    (args : List RawExpr) (ps : List String) :
    namedCallMode ambient f ns args ps =
      (Tree.fromRaw ambient (.named f ns args)).routeMode (namedOrigins ns args ps) (fun _ => ambient) := by
  funext path
  cases path with
  | nil => rfl
  | cons j suffix =>
    cases position : ps[j]? with
    | none => simp [namedCallMode, namedOrigins, Tree.routeMode, position]
    | some key =>
      cases origin : namedOrigin key ns args <;>
        simp [namedCallMode, namedOrigins, Tree.routeMode, position, origin,
          namedMode, Tree.mode, AnnotatedExpr.Mode.child]
/-- The constructed mode is exactly the complete pre-recursion selected-call mode,
including nonexistent paths. No callback or resolved expression is substituted. -/
theorem namedCallMode_eq (ambient : Bool) (f : String) (ns : List String) (args : List RawExpr)
    (ps : List String) :
    namedCallMode ambient f ns args ps =
      (Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd))).mode ambient := by
  funext path
  cases path with
  | nil =>
    change ambient = (Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd))).checked
    rw [Tree.checked_fromRaw]; rfl
  | cons j suffix =>
    cases position : ps[j]? with
    | some key =>
      simp only [namedCallMode, position]
      exact (congrFun (named_selected_modes ambient f ns args ps j key position) suffix).symm
    | none =>
      have bound : ¬ j < ps.length := by
        intro h
        simp [h] at position
      simp [namedCallMode, Tree.mode, Tree.at, children, RawExpr.parts, namedSelections, bound]
/-- Complete routed original modes equal the actual selected raw call's modes,
including repeated first matches and missing zipped values; callbacks have not run. -/
theorem namedOrigins_selected_mode (ambient : Bool) (f : String) (ns : List String)
    (args : List RawExpr) (ps : List String) :
    (Tree.fromRaw ambient (.named f ns args)).routeMode (namedOrigins ns args ps) (fun _ => ambient) =
      (Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd))).mode ambient := by
  rw [← namedCallMode_route, namedCallMode_eq]
/-- A second occurrence map composes with actual named selections without losing
complete descendant modes. Synthetic defaults, generated roots and absent paths keep
ambient fallback. This is pre-recursion routing, not a typing or callback theorem. -/
theorem namedOrigins_route_mode (ambient : Bool) (f : String) (ns : List String)
    (args : List RawExpr) (ps : List String) (selectedOrigins : List Nat → Option (List Nat)) :
    (Tree.fromRaw ambient (.named f ns args)).routeMode
      (fun path => (selectedOrigins path).bind (namedOrigins ns args ps)) (fun _ => ambient) =
    (Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd))).routeMode
      selectedOrigins (fun _ => ambient) := by
  funext path
  cases mapped : selectedOrigins path with
  | none => simp [Tree.routeMode, mapped]
  | some selected =>
    have same := congrFun (namedOrigins_selected_mode ambient f ns args ps) selected
    cases origin : namedOrigins ns args ps selected <;>
      simpa [Tree.routeMode, Tree.mode, mapped, origin] using same

/-- Routed placement in the actual selected tree also covers synthetic defaults.
Its mode is constructed through original named routing, but no original occurrence is
invented for a generated zero. `namedSource` can retain that separate provenance. -/
def Placement.ofNamedSelectedRouted {ambient f ns args ps E Δ τ σ original}
    {root : AnnotatedExpr.Expr E Δ τ} {child : AnnotatedExpr.Expr E Δ σ}
    (link : AnnotatedExpr.ChildLink root child) (subtree : Tree original)
    (selectedOrigins : List Nat → Option (List Nat)) (selectedPath : List Nat)
    (selected : selectedOrigins link.path = some selectedPath)
    (found : (Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd))).at
      selectedPath = some ⟨original, subtree⟩) :
    let mode := (Tree.fromRaw ambient (.named f ns args)).routeMode
      (fun path => (selectedOrigins path).bind (namedOrigins ns args ps)) (fun _ => ambient)
    Placement (Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd)))
      (AnnotatedExpr.Expr.mk root.term mode) (AnnotatedExpr.Expr.mk child.term (mode.at link.path)) := by
  dsimp only
  rw [namedOrigins_route_mode]
  exact Placement.ofRouted link _ subtree selectedOrigins (fun _ => ambient) selectedPath selected found

/-- The whole selected raw provenance tree is constructed from original named modes,
retaining repeated origins and synthetic zeros before any recursive callback. -/
theorem namedCallMode_decorate (ambient : Bool) (f : String) (ns : List String)
    (args : List RawExpr) (ps : List String) :
    Tree.decorate (namedCallMode ambient f ns args ps) []
      (.call f ((namedSelections ns args ps).map Prod.snd)) =
        Tree.fromRaw ambient (.call f ((namedSelections ns args ps).map Prod.snd)) := by
  rw [namedCallMode_eq]
  exact Tree.decorate_mode _ ambient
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
/-- Successful annotated named hoisting recovers the original guards and the selected
callback receipt, with the continuation at its actual returned context and memo. -/
theorem Tree.hoistSyntax_named_bind_ok_iff {α} (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr) (t : Tree (.named f ns args))
    (ambient : Bool) (next : SProg C → (Σ out, Tree (.named f ns args) × Tree out) → ElabM α)
    (sc : ElabScope) (st final : ECtx × Nat) (memo finalMemo : CallMemo) (value : α) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
        .ok ((value, final), finalMemo) ↔
      let fs := (C.structFields f).map Prod.fst
      fs.isEmpty = false ∧ (ns.length == fs.length && fs.all ns.contains) = true ∧
        (ns != fs && args.any (·.hasIncDec)) = false ∧
        ∃ program out middle middleMemo,
          rc.hoist (.call f ((namedSelections ns args fs).map Prod.snd)) sc st memo =
            .ok (((program, out), middle), middleMemo) ∧
          next program ⟨out, (t, Tree.fromRaw ambient out)⟩ sc middle middleMemo =
            .ok ((value, final), finalMemo) := by
  rw [Tree.hoistSyntax_bind_ok_iff]
  simp only [namedSelections_values]
  constructor
  · rintro ⟨program, out, middle, middleMemo, producer, continuation⟩
    rcases (SuccessfulExpr.named_run C rc f ns args sc st middle memo middleMemo
      (program, out)).mp producer with ⟨nonempty, names, effects, callback⟩
    exact ⟨nonempty, names, effects, program, out, middle, middleMemo, callback, continuation⟩
  · rintro ⟨nonempty, names, effects, program, out, middle, middleMemo, callback, continuation⟩
    exact ⟨program, out, middle, middleMemo,
      (SuccessfulExpr.named_run C rc f ns args sc st middle memo middleMemo
        (program, out)).mpr ⟨nonempty, names, effects, callback⟩, continuation⟩
/-- Once the original named guards pass, failure is exactly a selected callback failure
or a continuation failure after its actual successful returned state and memo. -/
theorem Tree.hoistSyntax_named_bind_error_iff {α} (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr) (t : Tree (.named f ns args))
    (ambient : Bool) (next : SProg C → (Σ out, Tree (.named f ns args) × Tree out) → ElabM α)
    (nonempty : ((C.structFields f).map Prod.fst).isEmpty = false)
    (names : (ns.length == ((C.structFields f).map Prod.fst).length &&
      ((C.structFields f).map Prod.fst).all ns.contains) = true)
    (effects : (ns != (C.structFields f).map Prod.fst && args.any (·.hasIncDec)) = false)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (msg : String) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo = .error msg ↔
      let selected := .call f ((namedSelections ns args ((C.structFields f).map Prod.fst)).map Prod.snd)
      rc.hoist selected sc st memo = .error msg ∨
        ∃ program out middle middleMemo,
          rc.hoist selected sc st memo = .ok (((program, out), middle), middleMemo) ∧
          next program ⟨out, (t, Tree.fromRaw ambient out)⟩ sc middle middleMemo = .error msg := by
  rw [Tree.hoistSyntax_bind_error_iff]
  simp only [named_struct_eq, nonempty, names, effects, Bool.false_eq_true, reduceIte, pure_bind]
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
/-- Continuations need agree only after actual successful selected callback runs.
Callback failure is retained, and returned context/counter/memo are never replaced
by the caller's state. This is a local sequencing rule, not callback correctness. -/
theorem Tree.hoistSyntax_named_continuation_congr {α} (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr) (t : Tree (.named f ns args))
    (ambient : Bool) (next next' : SProg C → (Σ out, Tree (.named f ns args) × Tree out) → ElabM α)
    (nonempty : ((C.structFields f).map Prod.fst).isEmpty = false)
    (names : (ns.length == ((C.structFields f).map Prod.fst).length &&
      ((C.structFields f).map Prod.fst).all ns.contains) = true)
    (effects : (ns != (C.structFields f).map Prod.fst && args.any (·.hasIncDec)) = false)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (agree : ∀ program out middle middleMemo,
      rc.hoist (.call f ((namedSelections ns args ((C.structFields f).map Prod.fst)).map Prod.snd))
        sc st memo = .ok (((program, out), middle), middleMemo) →
      next program ⟨out, (t, Tree.fromRaw ambient out)⟩ sc middle middleMemo =
        next' program ⟨out, (t, Tree.fromRaw ambient out)⟩ sc middle middleMemo) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      (do let (program, out) ← t.hoistSyntax C rc ambient; next' program out) sc st memo := by
  apply Tree.hoistSyntax_continuation_congr t C rc ambient next next' sc st memo
  intro program out middle middleMemo run
  apply agree program out middle middleMemo
  rw [named_struct_eq] at run
  simpa only [nonempty, names, effects, Bool.false_eq_true, reduceIte, pure_bind] using run
/-- Replace both the selected callback and its continuation using only the actual
selected run and its successful returned states. Unselected callback behavior and
unreached continuation states need not agree; original named guards remain intact. -/
theorem Tree.hoistSyntax_named_bind_congr {α} (C : Contract) [FreshNames] (rc rc' : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr) (t : Tree (.named f ns args))
    (ambient : Bool) (next next' : SProg C → (Σ out, Tree (.named f ns args) × Tree out) → ElabM α)
    (nonempty : ((C.structFields f).map Prod.fst).isEmpty = false)
    (names : (ns.length == ((C.structFields f).map Prod.fst).length &&
      ((C.structFields f).map Prod.fst).all ns.contains) = true)
    (effects : (ns != (C.structFields f).map Prod.fst && args.any (·.hasIncDec)) = false)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (callback : rc.hoist (.call f ((namedSelections ns args ((C.structFields f).map Prod.fst)).map Prod.snd))
      sc st memo = rc'.hoist (.call f ((namedSelections ns args ((C.structFields f).map Prod.fst)).map Prod.snd))
      sc st memo)
    (agree : ∀ program out middle middleMemo,
      rc.hoist (.call f ((namedSelections ns args ((C.structFields f).map Prod.fst)).map Prod.snd))
        sc st memo = .ok (((program, out), middle), middleMemo) →
      next program ⟨out, (t, Tree.fromRaw ambient out)⟩ sc middle middleMemo =
        next' program ⟨out, (t, Tree.fromRaw ambient out)⟩ sc middle middleMemo) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      (do let (program, out) ← t.hoistSyntax C rc' ambient; next' program out) sc st memo :=
  (Tree.hoistSyntax_named_continuation_congr C rc f ns args t ambient next next'
    nonempty names effects sc st memo agree).trans
    (Tree.hoistSyntax_named_callback_congr C rc rc' f ns args t ambient next'
      nonempty names effects sc st memo callback)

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
/-- The empty declaration guard refuses before inspecting names, effects or callbacks. -/
theorem Tree.hoistSyntax_named_empty_error {α} (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr) (t : Tree (.named f ns args))
    (ambient : Bool) (next : SProg C → (Σ out, Tree (.named f ns args) × Tree out) → ElabM α)
    (empty : ((C.structFields f).map Prod.fst).isEmpty = true)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      .error s!"{f}(\{…}): {f} is not a struct or a function declared before this one" := by
  apply Tree.hoistSyntax_bind_error
  rw [named_struct_eq]
  simp only [empty, reduceIte]
  rfl
/-- Invalid original names refuse before the effect-order guard and every callback. -/
theorem Tree.hoistSyntax_named_names_error {α} (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr) (t : Tree (.named f ns args))
    (ambient : Bool) (next : SProg C → (Σ out, Tree (.named f ns args) × Tree out) → ElabM α)
    (nonempty : ((C.structFields f).map Prod.fst).isEmpty = false)
    (names : (ns.length == ((C.structFields f).map Prod.fst).length &&
      ((C.structFields f).map Prod.fst).all ns.contains) = false)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      .error s!"{f}(\{…}) names each member of {f} once: {(C.structFields f).map Prod.fst}" := by
  apply Tree.hoistSyntax_bind_error
  rw [named_struct_eq]
  simp only [nonempty, names, Bool.false_eq_true, reduceIte]
  rfl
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
/-- A successful registered tuple record recovers children and assembles its own chosen carrier. -/
theorem Registered.tuple_assembled {T R Γ f raw type a b bs n}
    (r : Registered T R Γ f raw type)
    (shape : r.source = .tuple (.some a) (.cons b bs))
    (success : Typed.inferN (n + 1) Γ r.source = some ⟨type, r.typed⟩)
    (ambient checked : Bool) (modes : Nat → AnnotatedExpr.Mode) :
    ∃ (τ σ : STy) (σs : List STy) (head : Typed Γ a τ)
      (tail : Source.TypedSlots Γ (.cons b bs) (σ :: σs)),
      Typed.inferN n Γ a = some ⟨τ, head⟩ ∧
        Source.TypedSlots.inferN n Γ (.cons b bs) = some ⟨σ :: σs, tail⟩ ∧
        let built := AnnotatedExpr.Expr.tuple checked (annotateSlots (.cons head tail) ambient modes)
        (⟨type, r.annotate built.mode⟩ : Σ type, AnnotatedExpr.Expr Γ.env Γ.tys type) = ⟨_, built⟩ := by
  rcases r with ⟨entry, selected, source, spelled, typed, provenance⟩
  dsimp only at shape success ⊢
  cases shape
  exact tuple_infer_assembled success ambient checked modes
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
/-- Actual selected-call inference retains the complete record when its raw modes
are constructed from original named provenance. This is pre-recursion selection,
not admission of the original named form or resolved semantic mode placement. -/
theorem Registered.inferSyntax_named_records (T : Tables) (R : Registry) (Γ : Source.Ctx)
    (f : String) (ns : List String) (args : List RawExpr) (ps : List String)
    (n : Nat) (ambient : Bool) :
    let selected := (namedSelections ns args ps).map Prod.snd
    (Registered.inferSyntax T R Γ f selected n ambient).map
      (fun ⟨τ, r⟩ => (⟨τ, r.val⟩ : Σ τ, Registered T R Γ f selected τ)) =
      (Registered.infer T R Γ f selected n (namedCallMode ambient f ns args ps)).map
        (fun ⟨τ, r⟩ => (⟨τ, r.val⟩ : Σ τ, Registered T R Γ f selected τ)) := by
  dsimp only
  rw [namedCallMode_eq]
  exact Registered.inferSyntax_records T R Γ f _ n ambient ambient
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
/-- Actual nonempty tuple inference retains the head mobile conversion and converted slot-tail modes. -/
theorem Registered.infer_tuple {T R Γ f raw entry a b bs τ σ σs n}
    {head : Typed Γ a τ} {tail : Source.TypedSlots Γ (.cons b bs) (σ :: σs)}
    (selected : R.lookup f = some entry)
    (spelled : entry.spell raw = some (.tuple (.some a) (.cons b bs)))
    (first : Typed.inferN n Γ a = some ⟨τ, head⟩)
    (rest : Source.TypedSlots.inferN n Γ (.cons b bs) = some ⟨σ :: σs, tail⟩)
    (rawMode headMode tailMode : AnnotatedExpr.Mode) (ambient checked : Bool) :
    let converted := (AnnotatedExpr.Expr.mk head.toR headMode).convert ambient Source.mobile_conv
    let args := AnnotatedExpr.Args.cons converted ⟨tail.toR, tailMode⟩
    let built := AnnotatedExpr.Expr.tuple checked args
    (Registered.infer T R Γ f raw (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨_, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  dsimp only
  exact infer_project selected spelled (SuccessfulExpr.inferN_tuple first rest) rawMode _
/-- Actual tuple inference consumes recursively installed component modes beneath all mobile conversions. -/
theorem Registered.infer_tuple_components {T R Γ f raw entry a b bs τ σ σs n}
    {head : Typed Γ a τ} {tail : Source.TypedSlots Γ (.cons b bs) (σ :: σs)}
    (selected : R.lookup f = some entry)
    (spelled : entry.spell raw = some (.tuple (.some a) (.cons b bs)))
    (first : Typed.inferN n Γ a = some ⟨τ, head⟩)
    (rest : Source.TypedSlots.inferN n Γ (.cons b bs) = some ⟨σ :: σs, tail⟩)
    (rawMode : AnnotatedExpr.Mode) (modes : Nat → AnnotatedExpr.Mode) (ambient checked : Bool) :
    let built := AnnotatedExpr.Expr.tuple checked (annotateSlots (.cons head tail) ambient modes)
    (Registered.infer T R Γ f raw (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨_, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  dsimp only
  have h := infer_project (T := T) selected spelled (SuccessfulExpr.inferN_tuple first rest) rawMode
    (AnnotatedExpr.Expr.tuple checked (annotateSlots (.cons head tail) ambient modes)).mode
  simpa only [AnnotatedExpr.Expr.tuple, annotateSlots_term] using h
/-- Actual registered tuple production and inherited Source evaluation share the same constructed carrier. -/
theorem Registered.infer_tuple_inherit {T R Γ f raw entry a b bs τ σ σs n}
    {head : Typed Γ a τ} {tail : Source.TypedSlots Γ (.cons b bs) (σ :: σs)}
    (selected : R.lookup f = some entry)
    (spelled : entry.spell raw = some (.tuple (.some a) (.cons b bs)))
    (first : Typed.inferN n Γ a = some ⟨τ, head⟩)
    (rest : Source.TypedSlots.inferN n Γ (.cons b bs) = some ⟨σ :: σs, tail⟩)
    (rawMode : AnnotatedExpr.Mode) (G : Source.Glob Γ.env) (F : Source.Fr) :
    let slots := Source.TypedSlots.cons head tail
    let built := AnnotatedExpr.Expr.tuple F.checked (annotateSlots slots F.checked (fun _ _ => F.checked))
    (Registered.infer T R Γ f raw (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
        some (⟨_, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) ∧
      ∀ (fuel : Nat) (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        built.eval G F fuel plan known = Source.evalE G F fuel (.tuple slots.toR) plan known := by
  refine ⟨infer_tuple_components selected spelled first rest rawMode (fun _ _ => F.checked)
    F.checked F.checked, ?_⟩
  exact fun fuel plan known => annotateSlots_tuple_eval_inherit _ G F fuel plan known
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
/-- Actual registered bitwise inference retains both conversions and the bits-type guard. -/
theorem Registered.infer_bit {T R Γ f args entry s a b τa τb τ n}
    {da : Typed Γ a τa} {db : Typed Γ b τb}
    (selected : R.lookup f = some entry) (spelled : entry.spell args = some s)
    (kind : s.binOp? = some (.bit, a, b)) (constant : s.const = none)
    (left : Typed.inferN n Γ a = some ⟨τa, da⟩)
    (right : Typed.inferN n Γ b = some ⟨τb, db⟩)
    (common : STy.common? Γ.isBase Γ.mapFree τa τb = some τ) (bits : τ.isBits = true)
    (rawMode ma mb : AnnotatedExpr.Mode) (ambient checked : Bool) :
    let lhs := (⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa).convert ambient
      (Source.common?_left common)
    let rhs := (⟨db.toR, mb⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τb).convert ambient
      (Source.common?_right common)
    let built := AnnotatedExpr.Expr.binary s.binOpName checked lhs rhs
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨τ, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  have inferred : Typed.inferN (n + 1) Γ s = some ⟨τ, .bit kind da db common bits⟩ := by
    rw [ArithmeticInference.inferN_bin kind, ArithmeticInference.tryConst_none constant,
      Option.orElse_none, left, right]
    exact ArithmeticInference.inferBin_bit kind common bits
  exact infer_project selected spelled inferred rawMode _
/-- Actual shift inference converts only the left operand, retaining the amount's own type. -/
theorem Registered.infer_shift {T R Γ f args entry s a b τa τb n}
    {da : Typed Γ a τa} {db : Typed Γ b τb}
    (selected : R.lookup f = some entry) (spelled : entry.spell args = some s)
    (kind : s.binOp? = some (.shift, a, b)) (constant : s.const = none)
    (left : Typed.inferN n Γ a = some ⟨τa, da⟩) (right : Typed.inferN n Γ b = some ⟨τb, db⟩)
    (bits : τa.shiftTy.isBits = true) (amount : τb.isAmount = true)
    (both : (a.const.isSome && b.const.isSome) = false)
    (rawMode ma mb : AnnotatedExpr.Mode) (ambient checked : Bool) :
    let lhs := (⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa).convert ambient Source.shiftTy_conv
    let built := AnnotatedExpr.Expr.shiftLike s.binOpName checked lhs ⟨db.toR, mb⟩ amount
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨τa.shiftTy, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  have inferred : Typed.inferN (n + 1) Γ s = some ⟨τa.shiftTy, .shift kind da db bits amount both⟩ := by
    rw [ArithmeticInference.inferN_bin kind, ArithmeticInference.tryConst_none constant,
      Option.orElse_none, left, right]
    exact ArithmeticInference.inferBin_shift kind bits amount both
  exact infer_project selected spelled inferred rawMode _
/-- Logical inference admits both Boolean children while runtime short-circuiting stays in eval_logical. -/
theorem Registered.infer_logical {T R Γ f args entry s a b n}
    {da : Typed Γ a .bool} {db : Typed Γ b .bool}
    (selected : R.lookup f = some entry) (spelled : entry.spell args = some s)
    (kind : s.binOp? = some (.logic, a, b)) (constant : s.const = none)
    (left : Typed.inferN n Γ a = some ⟨.bool, da⟩)
    (right : Typed.inferN n Γ b = some ⟨.bool, db⟩)
    (rawMode ma mb : AnnotatedExpr.Mode) (checked : Bool) :
    let built := AnnotatedExpr.Expr.binary s.binOpName checked ⟨da.toR, ma⟩ ⟨db.toR, mb⟩
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨.bool, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  have inferred : Typed.inferN (n + 1) Γ s = some ⟨.bool, .logic kind da db⟩ := by
    rw [ArithmeticInference.inferN_bin kind, ArithmeticInference.tryConst_none constant,
      Option.orElse_none, left, right]
    rfl
  exact infer_project selected spelled inferred rawMode _
/-- Boolean negation derives actual inference and retains the complete direct child annotation. -/
theorem Registered.infer_not {T R Γ f args entry a n} {da : Typed Γ a .bool}
    (selected : R.lookup f = some entry) (spelled : entry.spell args = some (.unaryPrefix .not a))
    (child : Typed.inferN n Γ a = some ⟨.bool, da⟩)
    (rawMode childMode : AnnotatedExpr.Mode) (checked : Bool) :
    let built := AnnotatedExpr.Expr.unary .not checked ⟨da.toR, childMode⟩
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨.bool, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) :=
  infer_project selected spelled (ArgumentInference.inferN_not child) rawMode _
/-- Procedural bitwise complement retains the actual nonconstant and bits-type guards. -/
theorem Registered.infer_bitNot {T R Γ f args entry a τ n} {da : Typed Γ a τ}
    (selected : R.lookup f = some entry) (spelled : entry.spell args = some (.unaryPrefix .bitNot a))
    (nonconstant : a.const = none) (bits : τ.isBits = true)
    (child : Typed.inferN n Γ a = some ⟨τ, da⟩)
    (rawMode childMode : AnnotatedExpr.Mode) (checked : Bool) :
    let built := AnnotatedExpr.Expr.unary .bitNot checked ⟨da.toR, childMode⟩
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨τ, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) :=
  infer_project selected spelled (ArithmeticInference.inferN_bitNot nonconstant da bits child) rawMode _
/-- Procedural signed negation retains actual nonconstant, signedness and child inference guards. -/
theorem Registered.infer_neg_int {T R Γ f args entry a t n} {da : Typed Γ a (.int t)}
    (selected : R.lookup f = some entry) (spelled : entry.spell args = some (.unaryPrefix .neg a))
    (nonconstant : a.const = none) (signed : t.signed = true)
    (child : Typed.inferN n Γ a = some ⟨.int t, da⟩)
    (rawMode childMode : AnnotatedExpr.Mode) (checked : Bool) :
    let built := AnnotatedExpr.Expr.unary .neg checked ⟨da.toR, childMode⟩
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨.int t, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  have inferred : Typed.inferN (n + 1) Γ (.unaryPrefix .neg a) = some ⟨.int t, .neg da signed⟩ := by
    rw [Typed.inferN, ArithmeticInference.tryConst_none (ArithmeticInference.const_neg nonconstant)]
    dsimp only [Option.orElse]
    rw [child]; simp [signed]
  exact infer_project selected spelled inferred rawMode _
/-- Fixed negation preserves the actual fixed type with no invented integer conversion. -/
theorem Registered.infer_neg_fixed {T R Γ f args entry a t n} {da : Typed Γ a (.fixed t)}
    (selected : R.lookup f = some entry) (spelled : entry.spell args = some (.unaryPrefix .neg a))
    (nonconstant : a.const = none) (child : Typed.inferN n Γ a = some ⟨.fixed t, da⟩)
    (rawMode childMode : AnnotatedExpr.Mode) (checked : Bool) :
    let built := AnnotatedExpr.Expr.unary .neg checked ⟨da.toR, childMode⟩
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨.fixed t, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  have inferred : Typed.inferN (n + 1) Γ (.unaryPrefix .neg a) = some ⟨.fixed t, .negFixed da⟩ := by
    rw [Typed.inferN, ArithmeticInference.tryConst_none (ArithmeticInference.const_neg nonconstant)]
    dsimp only [Option.orElse]
    rw [child]; rfl
  exact infer_project selected spelled inferred rawMode _
/-- Nonconstant parentheses consume inference fuel but erase to the same resolved child and full mode. -/
theorem Registered.infer_paren {T R Γ f args entry a τ n} {child : Typed Γ a τ}
    (selected : R.lookup f = some entry)
    (spelled : entry.spell args = some (.tuple (.some a) .nil))
    (nonconstant : a.const = none) (inferred : Typed.inferN n Γ a = some ⟨τ, child⟩)
    (rawMode mode : AnnotatedExpr.Mode) :
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨τ, ⟨child.toR, mode⟩⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  have constant : (Syn.tuple (.some a) .nil).const = none := nonconstant
  have parent : Typed.inferN (n + 1) Γ (.tuple (.some a) .nil) = some ⟨τ, .paren child⟩ := by
    rw [Typed.inferN, ArithmeticInference.tryConst_none constant]
    dsimp only [Option.orElse]
    rw [inferred]; rfl
  exact infer_project selected spelled parent rawMode mode
/-- Actual selected child inference transports through parentheses, including constant-first and literal guards. -/
theorem Registered.infer_paren_selected {T R Γ f args entry a τ n} {child : Typed Γ a τ}
    (selected : R.lookup f = some entry)
    (spelled : entry.spell args = some (.tuple (.some a) .nil))
    (inferred : Typed.inferN n Γ a = some ⟨τ, child⟩)
    (rawMode mode : AnnotatedExpr.Mode) :
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨τ, ⟨child.toR, mode⟩⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  cases n with
  | zero => cases inferred
  | succ k =>
    cases hc : a.const with
    | none => exact Registered.infer_paren selected spelled hc inferred rawMode mode
    | some q =>
      have fallback (hp : Source.tryConst Γ (.tuple (.some a) .nil) = none) :
          Typed.inferN (k + 2) Γ (.tuple (.some a) .nil) = some ⟨τ, .paren child⟩ := by
        rw [Typed.inferN, hp]
        dsimp only [Option.orElse]
        rw [inferred]; rfl
      cases ha : a.isAddressLit with
      | true =>
        have hp : (.tuple (.some a) .nil : Syn .expr).isAddressLit = true := ha
        have hq : (.tuple (.some a) .nil : Syn .expr).const = some q := hc
        exact infer_project selected spelled (fallback (by unfold Source.tryConst; split <;> simp_all)) rawMode mode
      | false =>
        cases hx : a.hexLen? with
        | some size =>
          have hp : (.tuple (.some a) .nil : Syn .expr).isAddressLit = false := ha
          have hq : (.tuple (.some a) .nil : Syn .expr).const = some q := hc
          have hh : (.tuple (.some a) .nil : Syn .expr).hexLen? = some size := hx
          exact infer_project selected spelled (fallback (by unfold Source.tryConst; split <;> simp_all)) rawMode mode
        | none =>
          have actual := ArithmeticInference.inferN_const (Γ := Γ) (n := k) hc ha hx
          rw [actual] at inferred
          cases inferred
          exact infer_project selected spelled
            (ArithmeticInference.inferN_const (s := .tuple (.some a) .nil) (n := k + 1) hc ha hx) rawMode mode
/-- Constant collapse is a separate actual branch; it never requires child inference. -/
theorem Registered.infer_const {T R Γ f args c s q n} (hl : R.lookup f = some c) (hs : c.spell args = some s)
    (hc : s.const = some q) (ha : s.isAddressLit = false) (hx : s.hexLen? = none) (rawMode m : AnnotatedExpr.Mode) :
    (Registered.infer T R Γ f args (n + 1) rawMode).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate m⟩) = some (⟨.rational q, ⟨.const q, m⟩⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) :=
  infer_project hl hs (ArithmeticInference.inferN_const hc ha hx) rawMode m
/-- Constant negation derives the folded parent from the operand's actual Source constant receipt. -/
theorem Registered.infer_neg_const {T R Γ f args entry a q n}
    (selected : R.lookup f = some entry)
    (spelled : entry.spell args = some (.unaryPrefix .neg a))
    (constant : a.const = some q) (rawMode mode : AnnotatedExpr.Mode) :
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨.rational q.neg, ⟨.const q.neg, mode⟩⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  apply Registered.infer_const selected spelled _ rfl rfl rawMode mode
  change a.const.map Source.Q.neg = some q.neg
  rw [constant]; rfl
/-- Constant complement requires the actual integer extraction, not just rational constancy. -/
theorem Registered.infer_bitNot_const {T R Γ f args entry a q k n}
    (selected : R.lookup f = some entry)
    (spelled : entry.spell args = some (.unaryPrefix .bitNot a))
    (constant : a.const = some q) (integer : q.int? = some k)
    (rawMode mode : AnnotatedExpr.Mode) :
    let result := Source.Q.ofInt (Source.Int.bitNot k)
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨.rational result, ⟨.const result, mode⟩⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  apply Registered.infer_const selected spelled _ rfl rfl rawMode mode
  change (a.const.bind fun q => q.int?.bind fun k => some (Source.Q.ofInt (Source.Int.bitNot k))) = _
  rw [constant]; simp only [Option.bind_some, integer]
/-- Constant division retains both the actual division and intermediate bounded-success receipts. -/
theorem Registered.infer_div_const {T R Γ f args entry a b qa qb quotient result n}
    (selected : R.lookup f = some entry)
    (spelled : entry.spell args = some (.mulDivMod .div a b))
    (left : a.const = some qa) (right : b.const = some qb)
    (division : qa.div qb = some quotient) (bounded : quotient.bounded = some result)
    (rawMode mode : AnnotatedExpr.Mode) :
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨.rational result, ⟨.const result, mode⟩⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  apply Registered.infer_const selected spelled _ rfl rfl rawMode mode
  change (a.const.bind fun x => b.const.bind fun y => (x.div y).bind Source.Q.bounded) = _
  rw [left, right]; simp only [Option.bind_some, division, bounded]
/-- Constant power uses actual integer extraction and the unchanged bounded power computation. -/
theorem Registered.infer_pow_const {T R Γ f args entry a b qa qb exponent result n}
    (selected : R.lookup f = some entry) (spelled : entry.spell args = some (.exp a b))
    (left : a.const = some qa) (right : b.const = some qb)
    (integer : qb.int? = some exponent) (power : qa.pow exponent = some result)
    (rawMode mode : AnnotatedExpr.Mode) :
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨.rational result, ⟨.const result, mode⟩⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  apply Registered.infer_const selected spelled _ rfl rfl rawMode mode
  change (b.const.bind fun y => y.int?.bind fun k => a.const.bind fun x => x.pow k) = _
  rw [left, right]; simp only [Option.bind_some, integer, power]
/-- Constant remainder preserves truncation in Q.mod and the actual bounded-result receipt. -/
theorem Registered.infer_mod_const {T R Γ f args entry a b qa qb remainder result n}
    (selected : R.lookup f = some entry)
    (spelled : entry.spell args = some (.mulDivMod .mod a b))
    (left : a.const = some qa) (right : b.const = some qb)
    (modulo : qa.mod qb = some remainder) (bounded : remainder.bounded = some result)
    (rawMode mode : AnnotatedExpr.Mode) :
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨.rational result, ⟨.const result, mode⟩⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  apply Registered.infer_const selected spelled _ rfl rfl rawMode mode
  change (a.const.bind fun x => b.const.bind fun y => (x.mod y).bind Source.Q.bounded) = _
  rw [left, right]; simp only [Option.bind_some, modulo, bounded]
/-- Constant sums and differences retain the actual bounded reduction of the rational operands. -/
theorem Registered.infer_addSub_const {T R Γ f args entry a b qa qb result n}
    (subtract : Bool) (selected : R.lookup f = some entry)
    (spelled : entry.spell args = some (.addSub (if subtract then .sub else .add) a b))
    (left : a.const = some qa) (right : b.const = some qb)
    (bounded : (if subtract then qa.sub qb else qa.add qb).bounded = some result)
    (rawMode mode : AnnotatedExpr.Mode) :
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨.rational result, ⟨.const result, mode⟩⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  apply Registered.infer_const selected spelled _ rfl rfl rawMode mode
  cases subtract <;> change (a.const.bind fun x => b.const.bind fun y => _ ) = _
  all_goals rw [left, right]; exact bounded
/-- Constant products retain the actual bounded reduction rather than assuming it always succeeds. -/
theorem Registered.infer_mul_const {T R Γ f args entry a b qa qb result n}
    (selected : R.lookup f = some entry) (spelled : entry.spell args = some (.mulDivMod .mul a b))
    (left : a.const = some qa) (right : b.const = some qb)
    (bounded : (qa.mul qb).bounded = some result) (rawMode mode : AnnotatedExpr.Mode) :
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨.rational result, ⟨.const result, mode⟩⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  apply Registered.infer_const selected spelled _ rfl rfl rawMode mode
  change (a.const.bind fun x => b.const.bind fun y => (x.mul y).bounded) = _
  rw [left, right]; exact bounded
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
/-- Registered nonconstant comparisons retain the actual common-type conversions and guards.
The supplied child modes still require provenance coherence from the caller. -/
theorem Registered.infer_compare {T R Γ f args entry s a b τa τb τ n}
    {da : Typed Γ a τa} {db : Typed Γ b τb} (equality : Bool)
    (selected : R.lookup f = some entry) (spelled : entry.spell args = some s)
    (kind : s.binOp? = some (if equality then .eq else .order, a, b))
    (constant : s.const = none) (both : (a.const.isSome && b.const.isSome) = false)
    (left : Typed.inferN n Γ a = some ⟨τa, da⟩)
    (right : Typed.inferN n Γ b = some ⟨τb, db⟩)
    (common : STy.common? Γ.isBase Γ.mapFree τa τb = some τ)
    (allowed : (if equality then τ.hasEq else τ.isOrdered) = true)
    (rawMode ma mb : AnnotatedExpr.Mode) (ambient checked : Bool) :
    let lhs := (⟨da.toR, ma⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τa).convert ambient
      (Source.common?_left common)
    let rhs := (⟨db.toR, mb⟩ : AnnotatedExpr.Expr Γ.env Γ.tys τb).convert ambient
      (Source.common?_right common)
    let built := AnnotatedExpr.Expr.compare s.binOpName checked lhs rhs
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) =
      some (⟨.bool, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  have inferred : Typed.inferN (n + 1) Γ s = some ⟨.bool,
      SuccessfulExpr.Normalize.comparisonTyped equality kind common allowed (da := da) (db := db)⟩ := by
    rw [ArithmeticInference.inferN_bin kind, ArithmeticInference.tryConst_none constant,
      Option.orElse_none, left, right]
    cases equality
    · exact ArithmeticInference.inferBin_order kind both common allowed
    · exact ArithmeticInference.inferBin_eq kind both common allowed
  dsimp only
  cases equality <;> exact infer_project selected spelled inferred rawMode _
/-- The constant-comparison branch precedes child inference and creates no runtime children. -/
theorem Registered.infer_compareConst {T R f args entry s a b qa qb n} {Γ : Source.Ctx}
    (equality : Bool) (selected : R.lookup f = some entry)
    (spelled : entry.spell args = some s)
    (kind : s.binOp? = some (if equality then .eq else .order, a, b))
    (constant : s.const = none) (left : a.const = some qa) (right : b.const = some qb)
    (rawMode mode : AnnotatedExpr.Mode) :
    let built : AnnotatedExpr.Expr Γ.env Γ.tys .bool :=
      AnnotatedExpr.Expr.compareConst s.binOpName qa qb mode
    (Registered.infer T R Γ f args (n + 1) rawMode).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate mode⟩) =
      some (⟨.bool, built⟩ : Σ τ, AnnotatedExpr.Expr Γ.env Γ.tys τ) := by
  have inferred : Typed.inferN (n + 1) Γ s = some ⟨.bool,
      SuccessfulExpr.Normalize.comparisonConstTyped equality kind left right⟩ := by
    rw [ArithmeticInference.inferN_bin kind, ArithmeticInference.tryConst_none constant,
      Option.orElse_none]
    cases equality
    · exact ArithmeticInference.inferBin_order_const kind left right
    · exact ArithmeticInference.inferBin_eq_const kind left right
  dsimp only
  cases equality <;> exact infer_project selected spelled inferred rawMode mode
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
end Solidity.Correctness.Lowering.Total.Decode.RegisteredAnnotation
