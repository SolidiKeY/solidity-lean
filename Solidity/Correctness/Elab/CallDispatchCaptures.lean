import Solidity.Correctness.Elab.AbiDecodeCongruence
import Solidity.Correctness.Elab.CallInternalDispatch
import Solidity.Correctness.Elab.CallMemoryDispatch
import Solidity.Syntax.Elab.MeasureV2

/-! Structural bounds for the actual dispatch captures. -/
namespace Solidity.ElabAgree

open Semantics ElabCallHeight ElabV2

/-- A list of rewritten operands consists entirely of generated names. -/
def DispatchNames (actuals : List RawExpr) : Prop :=
  ∀ a ∈ actuals, ∃ x, a = .name x

/-- Named operands have at most the leaf height, including the empty list. -/
theorem DispatchNames.heights_le {actuals : List RawExpr}
    (hn : DispatchNames actuals) : heights actuals ≤ 1 := by
  induction actuals with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    obtain ⟨x, rfl⟩ := hn a (by simp)
    have ht := ih (fun b hb => hn b (by simp [hb]))
    simp only [heights, height]
    omega

/-- Nonempty named operands attain exactly the leaf height. -/
theorem DispatchNames.heights_eq {actuals : List RawExpr}
    (hn : DispatchNames actuals) (hne : actuals ≠ []) : heights actuals = 1 := by
  have upper := hn.heights_le
  cases actuals with
  | nil => exact False.elim (hne rfl)
  | cons a rest =>
    have lower := mem_height_le (a := a) (args := a :: rest) (by simp)
    have positive := height_pos a
    omega

/-- The generated named statement call retains the actual callee cost. -/
theorem DispatchNames.call_stmtHeight {actuals : List RawExpr}
    (hn : DispatchNames actuals) (g : String) :
    stmtHeight (.call (.name g) actuals) ≤ cost g + 1 := by
  have := hn.heights_le
  simp only [stmtHeight, height] at *
  omega

/-- The generated result assignment has the same weighted upper bound. -/
theorem DispatchNames.assign_stmtHeight {actuals : List RawExpr}
    (hn : DispatchNames actuals) (g x : String) :
    stmtHeight (.assign (.name x) (.call g actuals)) ≤ cost g + 1 := by
  have := hn.heights_le
  simp only [stmtHeight, RawStmt.exprs, heights, height] at *
  omega

/-- One direct typed declaration at an argument's formal type. -/
inductive DispatchDirect (C : Contract) (a : RawExpr) (c y : String) : RawStmt → Prop
  | ordinary (he : fnRefElem? C c = none) (hs : fnRefStruct? C c = none) :
      DispatchDirect C a c y (.decl (.named c) y (some a))
  | memoryArray (e : String) (he : fnRefElem? C c = some (e, false)) :
      DispatchDirect C a c y (.declMemory (.array (.named e)) y (some a))
  | storageArray (e : String) (he : fnRefElem? C c = some (e, true)) :
      DispatchDirect C a c y (.declStorage (.array (.named e)) y (some a))
  | memoryStruct (st : String) (he : fnRefElem? C c = none)
      (hs : fnRefStruct? C c = some (st, false)) :
      DispatchDirect C a c y (.declMemory (.named st) y (some a))
  | storageStruct (st : String) (he : fnRefElem? C c = none)
      (hs : fnRefStruct? C c = some (st, true)) :
      DispatchDirect C a c y (.declStorage (.named st) y (some a))

/-- A memory formal's exact array or struct spelling. -/
inductive DispatchMemoryType (C : Contract) (c : String) : RawTy → Prop
  | array (e : String) (he : fnRefElem? C c = some (e, false)) :
      DispatchMemoryType C c (.array (.named e))
  | struct (st : String) (he : fnRefElem? C c = none)
      (hs : fnRefStruct? C c = some (st, false)) :
      DispatchMemoryType C c (.named st)

/-- Ordered argument captures, separating position-time declarations from
copies deferred until all operands have run. This relation produces no code. -/
inductive DispatchTrace (C : Contract) (late : Bool) :
    List (RawExpr × String) → List RawStmt → List RawStmt → List RawExpr → Prop
  | nil : DispatchTrace C late [] [] [] []
  | direct {rows pre post actuals a c y s} :
      DispatchTrace C late rows pre post actuals → DispatchDirect C a c y s →
      DispatchTrace C late (rows ++ [(a,c)]) (pre ++ [s]) post (actuals ++ [.name y])
  | deferred {rows pre post actuals a c y z T} :
      DispatchTrace C late rows pre post actuals → late = true →
      DispatchMemoryType C c T →
      DispatchTrace C late (rows ++ [(a,c)])
        (pre ++ [.declStorage T z (some a)])
        (post ++ [.declMemory T y (some (.name z))]) (actuals ++ [.name y])

/-- Direct capture declarations have precisely their operand's height. -/
theorem DispatchDirect.stmtHeight {C : Contract} {a : RawExpr} {c y : String} {s : RawStmt}
    (h : DispatchDirect C a c y s) : stmtHeight s = height a := by
  cases h <;> simp only [ElabV2.stmtHeight, RawStmt.exprs, Option.toList, ElabCallHeight.heights, Nat.max_zero]

/-- The ordered trace rewrites exactly one name for every paired operand. -/
theorem DispatchTrace.names_length {C : Contract} {late : Bool} {rows pre post actuals}
    (h : DispatchTrace C late rows pre post actuals) :
    DispatchNames actuals ∧ actuals.length = rows.length := by
  induction h with
  | nil =>
    constructor
    · intro a ha; cases ha
    · rfl
  | direct _ _ ih | deferred _ _ _ ih =>
    constructor
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih.1 a ha
      · obtain rfl := List.mem_singleton.mp ha
        exact ⟨_, rfl⟩
    · simp only [List.length_append, List.length_singleton, ih.2]

/-- Legacy argument evaluation introduces no deferred copies. -/
theorem DispatchTrace.legacy_post {C : Contract} {rows pre post actuals}
    (h : DispatchTrace C false rows pre post actuals) : post = [] := by
  generalize he : false = late at h
  induction h with
  | nil => rfl
  | direct _ _ ih => exact ih
  | deferred _ hl _ _ => cases he.trans hl

private theorem capture_listHeight_append (xs ys : List RawStmt) :
    listHeight (xs ++ ys) = max (listHeight xs) (listHeight ys) := by
  induction xs with
  | nil => simp [listHeight]
  | cons x xs ih => simp only [List.cons_append, listHeight, ih, Nat.max_assoc]

/-- The exact ordered declarations are bounded by source operands and the
leaf height of deferred alias reads. -/
theorem DispatchTrace.listHeight_bound {C : Contract} {late : Bool} {rows pre post actuals}
    (h : DispatchTrace C late rows pre post actuals) (n : Nat)
    (hn : ∀ row ∈ rows, height row.1 ≤ n) :
    listHeight (pre ++ post) ≤ max n 1 := by
  induction h with
  | nil => simp [listHeight]
  | @direct rows pre post actuals a c y s trace typed ih =>
    have hb := ih (fun row hr => hn row (List.mem_append_left _ hr))
    have ha := hn (a,c) (List.mem_append_right _ (by simp))
    change height a ≤ n at ha
    simp only [capture_listHeight_append] at hb
    simp only [capture_listHeight_append, listHeight, Nat.max_zero, typed.stmtHeight]
    omega
  | @deferred rows pre post actuals a c y z T trace late memory ih =>
    have hb := ih (fun row hr => hn row (List.mem_append_left _ hr))
    have ha := hn (a,c) (List.mem_append_right _ (by simp))
    change height a ≤ n at ha
    simp only [capture_listHeight_append] at hb
    simp only [capture_listHeight_append, listHeight, stmtHeight, RawStmt.exprs,
      Option.toList, heights, height, Nat.max_zero]
    omega

private theorem dispatch_out_forIn_indexed {α β : Type} (sc : ElabScope)
    (P : List α → β → Prop) (f : α → β → ElabM (ForInStep β))
    (xs doneRows : List α) (init out : β) (hinit : P doneRows init)
    (hstep : ∀ doneRows a b r, P doneRows b → Out sc (f a b) r →
      ∃ next, r = .yield next ∧ P (doneRows ++ [a]) next)
    (hout : Out sc (forIn xs init f) out) : P (doneRows ++ xs) out := by
  induction xs generalizing doneRows init with
  | nil =>
    simp only [List.forIn_nil] at hout
    have hv : out = init := Out.pure_value hout
    simpa only [List.append_nil, hv] using hinit
  | cons a xs ih =>
    simp only [List.forIn_cons] at hout
    obtain ⟨r, hr, hrest⟩ := Out.bind hout
    obtain ⟨next, rfl, hnext⟩ := hstep doneRows a init r hinit hr
    have h := ih (doneRows ++ [a]) next hnext hrest
    simpa only [List.append_assoc, List.singleton_append] using h

/-- The actual tag policy: source order or an impure callee captures the
callee before arguments; otherwise the original callee is retained. -/
def DispatchTag (C : Contract) (h : RawExpr) (ty : String)
    (pre : List RawStmt) (tag : RawExpr) : Prop :=
  if C.evalOrder.binaryLeftToRight || !h.isPure then
    ∃ t, pre = [.decl (.named ty) t (some h)] ∧ tag = .name t
  else pre = [] ∧ tag = h

/-- The complete ordered shape of the production output, including both
schedules and the original-or-captured tag. -/
def DispatchCaptureShape (C : Contract) (h : RawExpr) (ty : String)
    (ps : List String) (args : List RawExpr)
    (out : List RawStmt × RawExpr × List RawExpr) : Prop :=
  ∃ tagPre argPre post,
    DispatchTag C h ty tagPre out.2.1 ∧
    DispatchTrace C C.evalOrder.binaryLeftToRight (args.zip ps) argPre post out.2.2 ∧
    out.1 = (tagPre ++ argPre) ++ post

attribute [local irreducible] fnRefElem? fnRefStruct? synthM freshCapture

/-- Every successful production run has the ordered typed capture shape. -/
theorem dispatchCaptures_shape (C : Contract) [FreshNames] (sc : ElabScope)
    (h : RawExpr) (ty : String) (ps : List String) (args : List RawExpr)
    (out : List RawStmt × RawExpr × List RawExpr)
    (hout : Out sc (dispatchCaptures C h ty ps args) out) :
    DispatchCaptureShape C h ty ps args out := by
  unfold dispatchCaptures at hout
  extract_lets pre tag actuals late finish at hout
  have hfinish (tagPre : List RawStmt) (tag : RawExpr)
      (htag : DispatchTag C h ty tagPre tag) (u : PUnit)
      (hrun : Out sc (finish tagPre tag u) out) :
      DispatchCaptureShape C h ty ps args out := by
    dsimp -zeta only [finish] at hrun
    obtain ⟨r, hr, hrun⟩ := hrun.bind
    have htrace : ∃ argPre, r.snd.snd = tagPre ++ argPre ∧
        DispatchTrace C late (args.zip ps) argPre r.snd.fst r.fst := by
      refine dispatch_out_forIn_indexed sc
        (fun rows r => ∃ argPre, r.snd.snd = tagPre ++ argPre ∧
          DispatchTrace C late rows argPre r.snd.fst r.fst)
        _ _ [] _ _ ?_ ?_ hr
      · exact ⟨[], by simp, .nil⟩
      · intro rows row acc result hacc hstep
        rcases row with ⟨a,c⟩
        rcases acc with ⟨as,post,prepared⟩
        obtain ⟨argPre, heq, htrace⟩ := hacc
        change prepared = tagPre ++ argPre at heq
        dsimp only at hstep
        obtain ⟨y, hy, hstep⟩ := hstep.bind
        have hd (s : RawStmt) (typed : DispatchDirect C a c (toString y) s)
            (hs : Out sc (pure (.yield ⟨as ++ [.name (toString y)], post,
              prepared ++ [s]⟩)) result) :
            ∃ next, result = .yield next ∧ ∃ argPre,
              next.snd.snd = tagPre ++ argPre ∧
              DispatchTrace C late (rows ++ [(a,c)]) argPre next.snd.fst next.fst := by
          refine ⟨_, Out.pure_value hs, argPre ++ [s], ?_, .direct htrace typed⟩
          simp only [heq, List.append_assoc]
        have hm (T : RawTy) (typed : DispatchMemoryType C c T) (hl : late = true)
            (z : Var) (hs : Out sc (pure (.yield ⟨as ++ [.name (toString y)],
              post ++ [.declMemory T (toString y) (some (.name (toString z)))],
              prepared ++ [.declStorage T (toString z) (some a)]⟩)) result) :
            ∃ next, result = .yield next ∧ ∃ argPre,
              next.snd.snd = tagPre ++ argPre ∧
              DispatchTrace C late (rows ++ [(a,c)]) argPre next.snd.fst next.fst := by
          refine ⟨_, Out.pure_value hs, _, ?_, .deferred htrace hl typed⟩
          simp only [heq, List.append_assoc]
        cases he : fnRefElem? C c with
        | none =>
          cases hs : fnRefStruct? C c with
          | none =>
            simp only [he, hs, Option.isSome, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, pure_bind] at hstep
            exact hd _ (.ordinary he hs) hstep
          | some pair =>
            rcases pair with ⟨st,b⟩
            cases b with
            | true =>
              simp only [he, hs, Option.isSome, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, pure_bind] at hstep
              exact hd _ (.storageStruct st he hs) hstep
            | false =>
              simp only [he, hs, Option.isSome, Bool.and_true] at hstep
              split at hstep
              · rename_i hl
                obtain ⟨fromStorage, _, hstep⟩ := hstep.bind
                cases fromStorage with
                | false => exact hd _ (.memoryStruct st he hs) (by simpa only [pure_bind] using hstep)
                | true =>
                  obtain ⟨z, _, hstep⟩ := hstep.bind
                  exact hm _ (.struct st he hs) hl z hstep
              · exact hd _ (.memoryStruct st he hs) (by simpa only [pure_bind] using hstep)
        | some pair =>
          rcases pair with ⟨e,b⟩
          cases b with
          | true =>
            simp only [he, Option.isSome, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, pure_bind] at hstep
            exact hd _ (.storageArray e he) hstep
          | false =>
            simp only [he, Option.isSome, Bool.and_true] at hstep
            split at hstep
            · rename_i hl
              obtain ⟨fromStorage, _, hstep⟩ := hstep.bind
              cases fromStorage with
              | false => exact hd _ (.memoryArray e he) (by simpa only [pure_bind] using hstep)
              | true =>
                obtain ⟨z, _, hstep⟩ := hstep.bind
                exact hm _ (.array e he) hl z hstep
            · exact hd _ (.memoryArray e he) (by simpa only [pure_bind] using hstep)
    obtain ⟨argPre, heq, ht⟩ := htrace
    rw [Out.pure_value hrun]
    refine ⟨tagPre, argPre, r.snd.fst, htag, ht, ?_⟩
    dsimp only
    rw [heq]
  split at hout
  · rename_i hcond
    obtain ⟨t, _, hout⟩ := hout.bind
    dsimp only at hout
    apply hfinish _ _ (u := PUnit.unit) ?_ (by simpa only [pure_bind] using hout)
    simp only [DispatchTag, hcond, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  · rename_i hcond
    apply hfinish _ _ (u := PUnit.unit) ?_ (by simpa only [pure_bind] using hout)
    simp [DispatchTag, hcond, pre, tag]

/-- Exact production declarations retain source heights; rewritten operands
are one name per zipped pair, and the tag never grows. -/
theorem DispatchCaptureShape.bounds {C : Contract} {h : RawExpr} {ty : String}
    {ps : List String} {args : List RawExpr} {out : List RawStmt × RawExpr × List RawExpr}
    (hs : DispatchCaptureShape C h ty ps args out) :
    DispatchNames out.2.2 ∧ out.2.2.length = (args.zip ps).length ∧
      height out.2.1 ≤ height h ∧
      listHeight out.1 ≤ max (height h) (max (heights args) 1) := by
  obtain ⟨tagPre, argPre, post, htag, trace, hp⟩ := hs
  have hn := trace.names_length
  have hb := trace.listHeight_bound (heights args)
    (fun row hr => mem_height_le (List.of_mem_zip hr).1)
  have ht : listHeight tagPre ≤ height h ∧ height out.2.1 ≤ height h := by
    have positive := height_pos h
    unfold DispatchTag at htag
    split at htag
    · obtain ⟨t, hpre, hname⟩ := htag
      rw [hpre, hname]
      simp only [listHeight, stmtHeight, RawStmt.exprs, Option.toList, heights, height,
        Nat.max_zero]
      omega
    · obtain ⟨rfl, hname⟩ := htag
      rw [hname]
      exact ⟨Nat.zero_le _, Nat.le_refl _⟩
  refine ⟨hn.1, hn.2, ht.2, ?_⟩
  rw [hp, List.append_assoc, capture_listHeight_append]
  omega

/-- Bounds of the successful actual computation, at arbitrary reader and
initial locals, counter and memo (as quantified by `Out`). -/
theorem dispatchCaptures_bounds (C : Contract) [FreshNames] (sc : ElabScope)
    (h : RawExpr) (ty : String) (ps : List String) (args : List RawExpr)
    (out : List RawStmt × RawExpr × List RawExpr)
    (hout : Out sc (dispatchCaptures C h ty ps args) out) :
    DispatchNames out.2.2 ∧ out.2.2.length = (args.zip ps).length ∧
      height out.2.1 ≤ height h ∧
      listHeight out.1 ≤ max (height h) (max (heights args) 1) :=
  (dispatchCaptures_shape C sc h ty ps args out hout).bounds

/-- Generated candidate statements are bounded from the actual successful run. -/
theorem dispatchCaptures_generated_bounds (C : Contract) [FreshNames] (sc : ElabScope)
    (h : RawExpr) (ty : String) (ps : List String) (args : List RawExpr) (out)
    (hout : Out sc (dispatchCaptures C h ty ps args) out) (g x : String) :
    stmtHeight (.call (.name g) out.2.2) ≤ cost g + 1 ∧
      stmtHeight (.assign (.name x) (.call g out.2.2)) ≤ cost g + 1 := by
  have hn := (dispatchCaptures_bounds C sc h ty ps args out hout).1
  exact ⟨hn.call_stmtHeight g, hn.assign_stmtHeight g x⟩

attribute [local irreducible] dispatchCaptures internalDispatchCandidates fnCompTy?

/-- Internal prefix validation supplies full arity and the actual capture run. -/
theorem internalDispatchPrefix_captures (C : Contract) [FreshNames] (sc : ElabScope)
    (h ty : String) (ps rs : List String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (new : Bool) (d)
    (hout : Out sc (internalDispatchPrefix C h ty ps rs args res w new) d) :
    ps.length = args.length ∧
      Out sc (dispatchCaptures C (.name h) ty ps args) (d.2.1, d.2.2.1, d.2.2.2.1) := by
  unfold internalDispatchPrefix at hout
  dsimp only at hout
  split at hout
  · rename_i hlen
    have hlen' : ps.length = args.length := by simpa only [beq_iff_eq] using hlen
    simp only [pure_bind] at hout
    split at hout
    · rcases hout with ⟨st, m, st', m', hr⟩; cases hr
    · obtain ⟨scope, _, hout⟩ := hout.bind
      obtain ⟨cands, _, hout⟩ := hout.bind
      obtain ⟨⟨pre,tag,actuals⟩, hc, hout⟩ := hout.bind
      obtain ⟨state, _, hout⟩ := hout.bind
      dsimp only at hout
      cases new <;> cases res <;> dsimp only at hout
      all_goals first
        | (have he := Out.pure_value hout; subst d; exact ⟨hlen', hc⟩)
        | (obtain ⟨_, _, hout⟩ := hout.bind
           have he := Out.pure_value hout
           subst d
           exact ⟨hlen', hc⟩)
  · rcases hout with ⟨st, m, st', m', hr⟩; cases hr

attribute [local irreducible] fnParts?

/-- The nonempty memory prefix uses the actual shared captures; validation
supplies the parsed formals and full arity. The empty path is separate. -/
theorem memoryDispatchPrefix_captures (C : Contract) [FreshNames] (sc : ElabScope)
    (h : RawExpr) (ty : String) (args : List RawExpr) (hne : args ≠ []) (d)
    (hout : Out sc (memoryDispatchPrefix C h ty args) d) :
    ∃ ps r, fnParts? ty = some (ps, [r], false) ∧ ps.length = args.length ∧
      Out sc (dispatchCaptures C h ty ps args) (d.pre, d.tag, d.actuals) := by
  unfold memoryDispatchPrefix at hout
  split at hout
  · rename_i ps r hparts
    dsimp -zeta only at hout
    extract_lets taken cands finish at hout
    have hf (T : RawTy) (hrun : Out sc (finish T) d) :
        ∃ ps r, fnParts? ty = some (ps, [r], false) ∧ ps.length = args.length ∧
          Out sc (dispatchCaptures C h ty ps args) (d.pre, d.tag, d.actuals) := by
      dsimp only [finish] at hrun
      split at hrun
      · rename_i hlen
        have hlen' : ps.length = args.length := by simpa only [beq_iff_eq] using hlen
        simp only [pure_bind] at hrun
        split at hrun
        · rcases hrun with ⟨st, m, st', m', hr⟩; cases hr
        · obtain ⟨scope, _, hrun⟩ := hrun.bind
          obtain ⟨cands, _, hrun⟩ := hrun.bind
          have hempty := List.isEmpty_eq_false_iff.mpr hne
          simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hrun
          obtain ⟨actual, hc, hrun⟩ := hrun.bind
          obtain ⟨dst, _, hrun⟩ := hrun.bind
          have he := Out.pure_value hrun
          subst d
          exact ⟨ps, r, hparts, hlen', hc⟩
      · rcases hrun with ⟨st, m, st', m', hr⟩; cases hr
    repeat' first
      | exact hf _ hout
      | (simp only [pure_bind] at hout)
      | split at hout
      | (rcases hout with ⟨st, m, st', m', hr⟩; cases hr)
  · rcases hout with ⟨st, m, st', m', hr⟩; cases hr

/-- Validated internal prefixes have full-arity names and the source bound. -/
theorem internalDispatchPrefix_bounds (C : Contract) [FreshNames] (sc : ElabScope)
    (h ty : String) (ps rs : List String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (new : Bool) (d)
    (hout : Out sc (internalDispatchPrefix C h ty ps rs args res w new) d) :
    DispatchCaptureShape C (.name h) ty ps args (d.2.1,d.2.2.1,d.2.2.2.1) ∧
      DispatchNames d.2.2.2.1 ∧ d.2.2.2.1.length = args.length ∧
      listHeight d.2.1 ≤ max 1 (heights args) := by
  obtain ⟨hlen, hc⟩ := internalDispatchPrefix_captures C sc h ty ps rs args res w new d hout
  have shape := dispatchCaptures_shape C sc (.name h) ty ps args _ hc
  obtain ⟨hn, ha, ht, hp⟩ := shape.bounds
  refine ⟨shape, hn, ?_, ?_⟩
  · simpa only [List.length_zip, hlen, Nat.min_self] using ha
  · simp only [height] at hp
    omega

/-- The nonempty memory prefix inherits the same shape and source bound;
only its validated signature turns zip length into full argument arity. -/
theorem memoryDispatchPrefix_bounds (C : Contract) [FreshNames] (sc : ElabScope)
    (h : RawExpr) (ty : String) (args : List RawExpr) (hne : args ≠ []) (d)
    (hout : Out sc (memoryDispatchPrefix C h ty args) d) :
    ∃ ps r, fnParts? ty = some (ps,[r],false) ∧
      DispatchCaptureShape C h ty ps args (d.pre,d.tag,d.actuals) ∧
      DispatchNames d.actuals ∧ d.actuals.length = args.length ∧
      listHeight d.pre ≤ max (height h) (max (heights args) 1) := by
  obtain ⟨ps, r, hparts, hlen, hc⟩ := memoryDispatchPrefix_captures C sc h ty args hne d hout
  have shape := dispatchCaptures_shape C sc h ty ps args _ hc
  obtain ⟨hn, ha, ht, hp⟩ := shape.bounds
  refine ⟨ps, r, hparts, shape, hn, ?_, hp⟩
  simpa only [List.length_zip, hlen, Nat.min_self] using ha

end Solidity.ElabAgree
