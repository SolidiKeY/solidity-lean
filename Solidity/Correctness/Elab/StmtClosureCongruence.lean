import Solidity.Correctness.Elab.Congruence
import Solidity.Syntax.Elab.Stmt
import Solidity.Syntax.Elab.MeasureV3.Preprocessing
import Solidity.Syntax.Elab.StatementPreprocessingControl

/-! Slice agreement and the exact callback-free statement entry prefix.
The decomposition follows production, including quotation admission. The
height and loop-count lemmas measure the existing preprocessing passes.
No measure or equation for the knot is assumed. -/
namespace Solidity.ElabAgree
open Solidity Semantics
variable (C : Contract) [FreshNames]

/-- The base hoist and the context in which its returned expression is synthesized. -/
def sliceBasePrefix (rc : ElabRec C) (e : RawExpr) :
    ElabM ((SProg C × RawExpr) × ECtx) := do
  let out ← rc.hoist e
  let Γ ← ctx
  pure (out, Γ)

/-- Fresh-name allocation and opening, including refusal, before tuple decoding. -/
def sliceDecodeOpen (view : RawExpr) := do
  let t := toString (← freshCapture "mv")
  ElabM.lift (inlineSliceOpen t view)

/-- The actual opening and prelude, retaining the view for the resumed decode. -/
def sliceDecodePrefix (rc : ElabRec C) (view : RawExpr) := do
  let (v, pre) ← sliceDecodeOpen view
  let P ← rc.elabStmtsP pre
  pure (v, P)

/-- Compare only the block actually returned by opening at the allocated name. -/
theorem sliceDecodePrefix_agree (rc rc' : ElabRec C) (sc : ElabScope) (view : RawExpr)
    (h : ∀ out, Out sc (sliceDecodeOpen view) out →
      Agree sc (rc.elabStmtsP out.2) (rc'.elabStmtsP out.2)) :
    Agree sc (sliceDecodePrefix C rc view) (sliceDecodePrefix C rc' view) := by
  unfold sliceDecodePrefix
  apply agree_bind (agree_refl _ _)
  intro out ho
  apply agree_bind (h out ho)
  intro P _
  exact agree_refl _ _

/-- The suffix of the base branch, at the hoisted expression and its context. -/
def sliceBaseContinue (rc : ElabRec C) (x : String)
    (out : (SProg C × RawExpr) × ECtx) : ElabM (SProg C) := do
  let ((P, e), Γ) := out
  let .mpath (.ref R@(.array _)) _ ← ElabM.lift (synth C Γ.toNCtx e)
    | throw "a calldata slice needs a dynamic array base"
  let ws := exprShape C Γ e
  let Q ← elabStmtPWith C rc (.declMemory (rawTyW ws (.ref R) "") x (some e))
  declareShape x ws
  pure (P ++ Q)

/-- The exact base branch of the production closed arm. -/
theorem elabStmtPClosedWith_sliceBase (rc : ElabRec C) (x : String) (e : RawExpr) :
    elabStmtPClosedWith C rc (.declMemory (.named "#sliceBase") x (some e)) =
      (sliceBasePrefix C rc e >>= sliceBaseContinue C rc x) := by
  simp only [sliceBasePrefix, sliceBaseContinue, bind_assoc, pure_bind]
  rfl

omit [FreshNames] in
private theorem slice_out_lift {α : Type} {sc : ElabScope} {v : Except String α} {a : α}
    (h : Out sc (ElabM.lift v) a) : v = .ok a := by
  rcases h with ⟨st, m, st', m', h⟩
  cases hv : v with
  | error err =>
    rw [hv] at h
    change Except.error err = Except.ok ((a, st'), m') at h
    cases h
  | ok b =>
    rw [hv] at h
    change Except.ok ((b, st), m) = Except.ok ((a, st'), m') at h
    cases h
    rfl

/-- Only the synthesized array declaration needs inner-arm agreement.  Its
context and expression are outputs of the actual base prefix. -/
theorem elabStmtPClosedWith_sliceBase_agree (rc rc' : ElabRec C)
    (sc : ElabScope) (x : String) (e : RawExpr)
    (hh : Agree sc (rc.hoist e) (rc'.hoist e))
    (ha : ∀ out, Out sc (sliceBasePrefix C rc e) out →
      ∀ E (p : MPath C out.2.toNCtx.ctx (.ref (.array E))),
        synth C out.2.toNCtx out.1.2 = .ok (.mpath (.ref (.array E)) p) →
        Agree sc
          (elabStmtPWith C rc (.declMemory
            (.array (rawTyW (exprShape C out.2 out.1.2) E "[]")) x (some out.1.2)))
          (elabStmtPWith C rc' (.declMemory
            (.array (rawTyW (exprShape C out.2 out.1.2) E "[]")) x (some out.1.2)))) :
    Agree sc (elabStmtPClosedWith C rc (.declMemory (.named "#sliceBase") x (some e)))
      (elabStmtPClosedWith C rc' (.declMemory (.named "#sliceBase") x (some e))) := by
  rw [elabStmtPClosedWith_sliceBase, elabStmtPClosedWith_sliceBase]
  have hp : Agree sc (sliceBasePrefix C rc e) (sliceBasePrefix C rc' e) := by
    unfold sliceBasePrefix
    apply agree_bind hh
    intro out _
    exact agree_refl _ _
  apply agree_bind hp
  intro out ho
  unfold sliceBaseContinue
  apply agree_bind (agree_refl _ _)
  intro t ht
  have hs := slice_out_lift ht
  cases t with
  | path T p => exact agree_refl _ _
  | val T v => exact agree_refl _ _
  | mpath T p =>
    cases T with
    | prim T => exact agree_refl _ _
    | ref R =>
      cases R with
      | struct n => exact agree_refl _ _
      | fixed E n => exact agree_refl _ _
      | mapping K V => exact agree_refl _ _
      | array E =>
        simp only [rawTyW_array]
        apply agree_bind (ha out ho E p hs)
        intro Q _
        exact agree_refl _ _

/-- The suffix resumes with exactly the opened slice view. -/
def sliceDecodeContinue (rc : ElabRec C) (resume : RawExpr → RawStmt)
    (out : SliceView × SProg C) : ElabM (SProg C) := do
  let (v, P) := out
  let Q ← elabStmtPWith C rc
    (resume (.call sliceViewName [.name v.base, v.off, v.len]))
  pure (P ++ Q)

/-- The nonempty tuple assignment branch of the production closed arm. -/
theorem elabStmtPClosedWith_sliceAssign (rc : ElabRec C)
    (ts : List (Option RawExpr)) (view : RawExpr) (rest : List RawExpr) :
    elabStmtPClosedWith C rc (.tupleAssign ts (.call "#sliceDecode" (view :: rest))) =
      (sliceDecodePrefix C rc view >>= sliceDecodeContinue C rc
        (fun data => .tupleAssign ts (.call "abi.decode" (data :: rest)))) := by
  simp only [sliceDecodePrefix, sliceDecodeOpen, sliceDecodeContinue, bind_assoc, pure_bind]
  rfl

/-- The nonempty tuple declaration branch of the production closed arm. -/
theorem elabStmtPClosedWith_sliceDecl (rc : ElabRec C)
    (ts : List (Option (RawTy × String))) (view : RawExpr) (rest : List RawExpr) :
    elabStmtPClosedWith C rc (.tupleDecl ts (.call "#sliceDecode" (view :: rest))) =
      (sliceDecodePrefix C rc view >>= sliceDecodeContinue C rc
        (fun data => .tupleDecl ts (.call "abi.decode" (data :: rest)))) := by
  simp only [sliceDecodePrefix, sliceDecodeOpen, sliceDecodeContinue, bind_assoc, pure_bind]
  rfl

/-- Prefix-local agreement for either tuple continuation, including prefix errors. -/
theorem sliceDecodeRun_agree (rc rc' : ElabRec C) (sc : ElabScope)
    (view : RawExpr) (resume : RawExpr → RawStmt)
    (hp : ∀ out, Out sc (sliceDecodeOpen view) out →
      Agree sc (rc.elabStmtsP out.2) (rc'.elabStmtsP out.2))
    (hr : ∀ out, Out sc (sliceDecodePrefix C rc view) out →
      Agree sc
        (elabStmtPWith C rc (resume (.call sliceViewName
          [.name out.1.base, out.1.off, out.1.len])))
        (elabStmtPWith C rc' (resume (.call sliceViewName
          [.name out.1.base, out.1.off, out.1.len])))) :
    Agree sc (sliceDecodePrefix C rc view >>= sliceDecodeContinue C rc resume)
      (sliceDecodePrefix C rc' view >>= sliceDecodeContinue C rc' resume) := by
  apply agree_bind (sliceDecodePrefix_agree C rc rc' sc view hp)
  intro out ho
  unfold sliceDecodeContinue
  apply agree_bind (hr out ho)
  intro Q _
  exact agree_refl _ _

/-- Whole-run closed tuple-assignment agreement at its real slice callbacks. -/
theorem elabStmtPClosedWith_sliceAssign_agree (rc rc' : ElabRec C) (sc : ElabScope)
    (ts : List (Option RawExpr)) (view : RawExpr) (rest : List RawExpr)
    (hp : ∀ out, Out sc (sliceDecodeOpen view) out →
      Agree sc (rc.elabStmtsP out.2) (rc'.elabStmtsP out.2))
    (hr : ∀ out, Out sc (sliceDecodePrefix C rc view) out →
      Agree sc
        (elabStmtPWith C rc (.tupleAssign ts (.call "abi.decode"
          (.call sliceViewName [.name out.1.base, out.1.off, out.1.len] :: rest))))
        (elabStmtPWith C rc' (.tupleAssign ts (.call "abi.decode"
          (.call sliceViewName [.name out.1.base, out.1.off, out.1.len] :: rest))))) :
    Agree sc
      (elabStmtPClosedWith C rc (.tupleAssign ts (.call "#sliceDecode" (view :: rest))))
      (elabStmtPClosedWith C rc' (.tupleAssign ts (.call "#sliceDecode" (view :: rest)))) := by
  rw [elabStmtPClosedWith_sliceAssign, elabStmtPClosedWith_sliceAssign]
  exact sliceDecodeRun_agree C rc rc' sc view _ hp hr

/-- Whole-run closed tuple-declaration agreement at its real slice callbacks. -/
theorem elabStmtPClosedWith_sliceDecl_agree (rc rc' : ElabRec C) (sc : ElabScope)
    (ts : List (Option (RawTy × String))) (view : RawExpr) (rest : List RawExpr)
    (hp : ∀ out, Out sc (sliceDecodeOpen view) out →
      Agree sc (rc.elabStmtsP out.2) (rc'.elabStmtsP out.2))
    (hr : ∀ out, Out sc (sliceDecodePrefix C rc view) out →
      Agree sc
        (elabStmtPWith C rc (.tupleDecl ts (.call "abi.decode"
          (.call sliceViewName [.name out.1.base, out.1.off, out.1.len] :: rest))))
        (elabStmtPWith C rc' (.tupleDecl ts (.call "abi.decode"
          (.call sliceViewName [.name out.1.base, out.1.off, out.1.len] :: rest))))) :
    Agree sc
      (elabStmtPClosedWith C rc (.tupleDecl ts (.call "#sliceDecode" (view :: rest))))
      (elabStmtPClosedWith C rc' (.tupleDecl ts (.call "#sliceDecode" (view :: rest)))) := by
  rw [elabStmtPClosedWith_sliceDecl, elabStmtPClosedWith_sliceDecl]
  exact sliceDecodeRun_agree C rc rc' sc view _ hp hr

/-- Closing erases the original direct self callback, at run level as well. -/
theorem elabStmtPClosedWith_self_agree (rc : ElabRec C)
    (f : RawStmt → ElabM (SProg C)) (sc : ElabScope) (s : RawStmt) :
    Agree sc (elabStmtPClosedWith C {rc with elabStmtP := f} s)
      (elabStmtPClosedWith C rc s) := by
  rw [elabStmtPClosedWith_independent]
  exact agree_refl _ _


/-! The callback-free normal entry prefix. The following stages preserve the
production guards and monadic sequencing, including error retention and the
whole-call function-value fallback. -/

def entryErrorArgs (e : String) (args : List RawExpr) : ElabM (List RawExpr) := do
  let some d := lookupBy e C.errors | pure args
  unless d.params.length == args.length do
    throw s!"`{e}` takes {d.params.length} arguments, given {args.length}"
  let Γ ← ctx
  (d.params.zip args).mapM fun ((n, _), a) =>
    ElabM.lift (toBytesAt? C Γ (lookupBy (n ++ "#bytes") d.widths) a a)

def entryCustomErrors (self : Bool) (s : RawStmt) : ElabM RawStmt := do
  let s ← match s with
    | .revertErr e args => pure (.revertErr e (← entryErrorArgs C e args))
    | .requireErr c e args => pure (.requireErr c e (← entryErrorArgs C e args))
    | s => pure s
  let s ← match s with
    | .requireErr c e args => do
      if (lookupBy e C.errors).isNone then
        pure (RawStmt.requireReason c (.call e args))
      else do
        let total ← args.allM (canDiscardArg C)
        if self then
          pure (.ite c (if total then [] else [.eval args]) [.revertErr e args])
        else pure (if total then .require c else RawStmt.requireWith c args)
    | s => pure s
  pure s

def entryReasonCheck (s : RawStmt) : ElabM Unit := do
  match s with
  | .revertReason m | .requireReason _ m => do
    let Γ ← ctx
    -- Validate nested string conversions before bytesPure erases them too.
    let invalid := m.any fun e => match e with
      | .call "string" [_] | .call "string.concat" _ => !stringReason? C Γ e
      | _ => false
    unless stringReason? C Γ m && !invalid do
      throw "a revert reason is a string; convert bytes with string(data)"
  | _ => pure ()

def entryBuiltin (s : RawStmt) : RawStmt := match s with
    | .call (.field (.name n) g) args =>
      if builtinMember n g then .eval [.call (n ++ "." ++ g) args] else s
    | .call (.name f) args =>
      if (byteBuiltin f || f == "erc7201" || f.startsWith "#slice") && (lookupBy f C.funs).isNone then
        .eval [.call f args]
      else s
    | _ => s

def entryValue (s : RawStmt) : RawStmt := match s with
    | .call (.name _) _ => s
    | .call e@(.field _ m) args =>
      if ["push", "pop", "transfer"].contains m then s else .call (.name callValueName) (e :: args)
    | .call e args => .call (.name callValueName) (e :: args)
    | s => s

def entryFn (s : RawStmt) : ElabM RawStmt := do
  match s with
    | .call (.name f) as =>
      if f == callValueName then do
        let as' ← match ← ElabM.lift (fnPure C (← ctx) (.call f as)) with
          | .call _ as' => pure as'
          | _ => pure as
        pure (.call (.name f) as')
      else ElabM.lift (s.mapExprsM (fnPure C (← ctx)))
    | s => ElabM.lift (s.mapExprsM (fnPure C (← ctx)))

/-- Statement preprocessing with named-argument ordering, stopping before tuple decoding. -/
def entryPrefix (s : RawStmt) : ElabM RawStmt := do
  let s ← ElabM.lift (s.mapExprsM (RawExpr.orderNamed (← read).funs))
  let sc ← read
  let s ← entryCustomErrors C (sc.selfFrame || sc.retainFailureData) s
  entryReasonCheck C s
  entryFn C (entryValue (entryBuiltin C s))

/-- The continuation prefix after argument ordering and quotation admission. -/
private def entryAfterOrderingK {α : Type} (s : RawStmt) (next : RawStmt → ElabM α) : ElabM α := do
  let sc ← read
  let self := sc.selfFrame || sc.retainFailureData
  let errorArgs (e : String) (args : List RawExpr) : ElabM (List RawExpr) := do
    let some d := lookupBy e C.errors | pure args
    unless d.params.length == args.length do
      throw s!"`{e}` takes {d.params.length} arguments, given {args.length}"
    let Γ ← ctx
    (d.params.zip args).mapM fun ((n, _), a) =>
      ElabM.lift (toBytesAt? C Γ (lookupBy (n ++ "#bytes") d.widths) a a)
  let s ← match s with
    | .revertErr e args => pure (.revertErr e (← errorArgs e args))
    | .requireErr c e args => pure (.requireErr c e (← errorArgs e args))
    | s => pure s
  let s ← match s with
    | .requireErr c e args => do
      if (lookupBy e C.errors).isNone then
        pure (RawStmt.requireReason c (.call e args))
      else do
        let total ← args.allM (canDiscardArg C)
        if self then
          pure (.ite c (if total then [] else [.eval args]) [.revertErr e args])
        else pure (if total then .require c else RawStmt.requireWith c args)
    | s => pure s
  match s with
  | .revertReason m | .requireReason _ m => do
    let Γ ← ctx
    let invalid := m.any fun e => match e with
      | .call "string" [_] | .call "string.concat" _ => !stringReason? C Γ e
      | _ => false
    unless stringReason? C Γ m && !invalid do
      throw "a revert reason is a string; convert bytes with string(data)"
  | _ => pure ()
  let s : RawStmt := match s with
    | .call (.field (.name n) g) args =>
      if builtinMember n g then .eval [.call (n ++ "." ++ g) args] else s
    | .call (.name f) args =>
      if (byteBuiltin f || f == "erc7201" || f.startsWith "#slice") && (lookupBy f C.funs).isNone then
        .eval [.call f args]
      else s
    | _ => s
  let s := match s with
    | .call (.name _) _ => s
    | .call e@(.field _ m) args =>
      if ["push", "pop", "transfer"].contains m then s else .call (.name callValueName) (e :: args)
    | .call e args => .call (.name callValueName) (e :: args)
    | s => s
  let s ← match s with
    | .call (.name f) as =>
      if f == callValueName then do
        let as' ← match ← ElabM.lift (fnPure C (← ctx) (.call f as)) with
          | .call _ as' => pure as'
          | _ => pure as
        pure (.call (.name f) as')
      else ElabM.lift (s.mapExprsM (fnPure C (← ctx)))
    | s => ElabM.lift (s.mapExprsM (fnPure C (← ctx)))
  next s

/-- The preprocessing prefix with an abstract continuation at the tuple boundary. -/
def entryPrefixK {α : Type} (s : RawStmt) (next : RawStmt → ElabM α) : ElabM α := do
  let s ← ElabM.lift (s.mapExprsM (RawExpr.orderNamed (← read).funs))
  entryAfterOrderingK C s next

/-- Continuation passing is exactly the state-threaded prefix bind. -/
theorem entryPrefixK_eq {α : Type} (s : RawStmt) (next : RawStmt → ElabM α) :
    entryPrefixK C s next = (entryPrefix C s >>= next) := by
  unfold entryPrefixK entryAfterOrderingK entryPrefix entryCustomErrors entryErrorArgs entryReasonCheck
    entryBuiltin entryValue entryFn
  simp only [bind_assoc, pure_bind, bind_pure]
  congr 1
  funext scope
  congr 1
  funext ordered
  congr 1
  funext retention
  cases ordered <;> simp only [bind_assoc, pure_bind]
  all_goals try rfl
  · rename_i f args
    generalize entryValue (entryBuiltin C (.call f args)) = dispatched
    split <;> (try split) <;> simp only [bind_assoc]
    all_goals try rfl
    congr 1
    funext Γ
    congr 1
    funext out
    cases out <;> rfl
  · rename_i m
    congr 1
    funext Γ
    split <;> simp only [pure_bind] <;> rfl
  · rename_i c m
    congr 1
    funext Γ
    split <;> simp only [pure_bind] <;> rfl
  · rename_i c e args
    congr 1
    funext converted
    by_cases found : (lookupBy e C.errors).isNone = true
    · rw [if_pos found, if_pos found]
      simp only [bind_assoc, pure_bind]
      congr 1
      funext Γ
      split <;> simp only [pure_bind] <;> rfl
    · rw [if_neg found, if_neg found, bind_assoc]
      congr 1
      funext total
      cases converted <;> cases total <;> cases hs : (retention.selfFrame || retention.retainFailureData) <;>
        simp only [Bool.false_eq_true, ↓reduceIte,
          RawStmt.requireWith, bind_assoc, pure_bind] <;> rfl

/-- The earlier guards and callbacks, with a continuation at the tuple boundary. -/
def entryGuarded (rc : ElabRec C) (s : RawStmt)
    (next : RawStmt → ElabM (SProg C)) : ElabM (SProg C) := do
  if let .declMemory (.named "#sliceBase") x (some e) := s then
    let (P, e) ← rc.hoist e
    let Γ ← ctx
    let .mpath (.ref R@(.array _)) _ ← ElabM.lift (synth C Γ.toNCtx e)
      | throw "a calldata slice needs a dynamic array base"
    let ws := exprShape C Γ e
    let T := rawTyW ws (.ref R) ""
    let Q ← rc.elabStmtP (.declMemory T x (some e))
    -- Retain source-only markers too (rawTyW intentionally omits enum
    -- identity and whole string metadata). Copies must see them to refuse
    -- unsupported nominal elements instead of treating them as integers.
    declareShape x ws
    return P ++ Q
  -- Tuple decoding must retain its ABI continuation instead of taking
  -- the generic multi-return function-call path.
  let slicedDecode := match s with
    | .tupleAssign ts (.call "#sliceDecode" (view :: rest)) =>
      some (view, fun data => RawStmt.tupleAssign ts (.call "abi.decode" (data :: rest)))
    | .tupleDecl ts (.call "#sliceDecode" (view :: rest)) =>
      some (view, fun data => RawStmt.tupleDecl ts (.call "abi.decode" (data :: rest)))
    | _ => none
  if let some (view, resume) := slicedDecode then
    let t := toString (← freshCapture "mv")
    let (v, pre) ← ElabM.lift (inlineSliceOpen t view)
    let P ← rc.elabStmtsP pre
    let Q ← rc.elabStmtP (resume (.call sliceViewName [.name v.base, v.off, v.len]))
    return P ++ Q
  let literalTarget : RawExpr → Bool
    | .call "#array" _ => true
    | _ => false
  match s with
  | .assign l _ | .opAssign _ l _ | .incDec _ l | .delete l =>
    if literalTarget l then throw "an inline array literal is not an assignment or delete target"
  | _ => pure ()
  let s ← ElabM.lift (s.mapExprsM (RawExpr.orderNamed (← read).funs))
  let s ← admitQuotedHexWithContext C s
  entryAfterOrderingK C s next

omit [FreshNames] in
private theorem entry_map_count (f : RawExpr → Except String RawExpr) (s out : RawStmt)
    (run : s.mapExprsM f = .ok out) :
    ElabLoopMeasure.stmtCount out = ElabLoopMeasure.stmtCount s := by
  have h := ElabLoopMeasure.mapExprsM_count f s
  rw [run] at h
  exact Except.ok.inj h

omit [FreshNames] in
/-- Named ordering bounds the entire statement, retaining nested blocks. -/
theorem entryNamed_bounds (funs : List (Name × FunDecl)) (s out : RawStmt)
    (run : s.mapExprsM (RawExpr.orderNamed funs) = .ok out) :
    ElabV2.stmtHeight out ≤ ElabV2.stmtHeight s + 9 ∧
      ElabLoopMeasure.stmtCount out = ElabLoopMeasure.stmtCount s := by
  refine ⟨?_, entry_map_count _ _ _ run⟩
  simpa only [Nat.one_mul, Nat.add_zero] using
    RawStmt.mapExprsM_stmtHeight (RawExpr.orderNamed funs) s out run 1 0 (by decide)
      (fun x y h => by simpa only [Nat.one_mul, Nat.add_zero] using
        ElabV3.orderNamed_height funs x y h)

private theorem entryCustomErrors_count (self : Bool) (s : RawStmt) :
    ElabControlProof.Obs (entryCustomErrors C self s) (fun out =>
      ElabLoopMeasure.stmtCount out = ElabLoopMeasure.stmtCount s) := by
  cases s <;> simp only [entryCustomErrors, pure_bind, bind_pure]
  case revertErr e args =>
    apply ElabControlProof.obs_any
    intro converted
    exact ElabControlProof.obs_pure rfl
  case requireErr c e args =>
    apply ElabControlProof.obs_any
    intro converted
    split
    · exact ElabControlProof.obs_pure rfl
    · apply ElabControlProof.obs_any
      intro total
      cases self <;> cases total <;> cases converted <;> exact ElabControlProof.obs_pure rfl
  all_goals exact ElabControlProof.obs_pure rfl

omit [FreshNames] in
private theorem entryBuiltin_shape (s : RawStmt) :
    (entryBuiltin C s).blocks = s.blocks ∧
      ElabLoopMeasure.stmtCount (entryBuiltin C s) = ElabLoopMeasure.stmtCount s := by
  unfold entryBuiltin
  split <;> (try split) <;> exact ⟨rfl, rfl⟩

omit [FreshNames] in
private theorem entryValue_shape (s : RawStmt) :
    (entryValue s).blocks = s.blocks ∧
      ElabLoopMeasure.stmtCount (entryValue s) = ElabLoopMeasure.stmtCount s := by
  unfold entryValue
  split <;> (try split) <;> exact ⟨rfl, rfl⟩

omit [FreshNames] in
/-- Builtin and value-call dispatch have a full-statement bound, including
unchanged child blocks and the direct-call reserve. -/
theorem entryDispatch_bounds (s : RawStmt) :
    ElabV2.stmtHeight (entryValue (entryBuiltin C s)) ≤ ElabV2.stmtHeight s + 18 ∧
    ElabLoopMeasure.stmtCount (entryValue (entryBuiltin C s)) =
      ElabLoopMeasure.stmtCount s := by
  have hb := ElabV3.builtin_statement_height C s
  change ElabCallHeight.heights (entryBuiltin C s).exprs ≤ _ at hb
  have hv : ElabCallHeight.heights (entryValue (entryBuiltin C s)).exprs =
      ElabCallHeight.heights (entryBuiltin C s).exprs := by
    generalize entryBuiltin C s = t
    unfold entryValue
    split <;> (try split) <;> first | rfl | exact ElabV3.call_value_statement_height _ _
  have hs := ElabV2.exprs_le_stmtHeight s
  have blocks := (entryValue_shape (entryBuiltin C s)).1.trans (entryBuiltin_shape C s).1
  have full := RawStmt.stmtHeight_le_of_blocks_eq blocks
    (show ElabV2.stmtHeight s ≤ ElabV2.stmtHeight s + 9 by omega)
    (show ElabCallHeight.heights (entryValue (entryBuiltin C s)).exprs ≤
      ElabV2.stmtHeight s + 9 by omega)
  exact ⟨by omega, (entryValue_shape _).2.trans (entryBuiltin_shape C s).2⟩

/-- Both function-value success and fallback preserve child blocks and loops. -/
theorem entryFn_shape (s : RawStmt) :
    ElabControlProof.Obs (entryFn C s) (fun out => out.blocks = s.blocks ∧
      ElabLoopMeasure.stmtCount out = ElabLoopMeasure.stmtCount s) := by
  have mapped (Γ : ECtx) (s : RawStmt) :
      ElabControlProof.Obs (ElabM.lift (s.mapExprsM (fnPure C Γ))) (fun out =>
        out.blocks = s.blocks ∧ ElabLoopMeasure.stmtCount out = ElabLoopMeasure.stmtCount s) :=
    ElabControlProof.obs_lift (fun out run =>
      ⟨RawStmt.mapExprsM_blocks _ _ _ run, entry_map_count _ _ _ run⟩)
  unfold entryFn
  split
  · split
    · apply ElabControlProof.obs_any
      intro Γ
      apply ElabControlProof.obs_any
      intro out
      cases out <;> exact ElabControlProof.obs_pure ⟨rfl, rfl⟩
    · apply ElabControlProof.obs_any
      intro Γ
      exact mapped Γ _
  · apply ElabControlProof.obs_any
    intro Γ
    exact mapped Γ _

/-- Source loop count is preserved by every successful prefix run, uniformly
in the fresh-name spelling, scope, context, state and memo. -/
theorem entryPrefix_count (s : RawStmt) :
    ElabControlProof.Obs (entryPrefix C s) (fun out =>
      ElabLoopMeasure.stmtCount out = ElabLoopMeasure.stmtCount s) := by
  unfold entryPrefix
  apply ElabControlProof.obs_any
  intro scope
  refine ElabControlProof.obs_bind (ElabControlProof.obs_lift (entryNamed_bounds scope.funs s)) ?_
  intro ordered hn
  apply ElabControlProof.obs_any
  intro retention
  refine ElabControlProof.obs_bind (entryCustomErrors_count C _ ordered) ?_
  intro custom hc
  apply ElabControlProof.obs_any
  intro _
  intro sc st m out st' m' run
  have hf := (entryFn_shape C _ sc st m out st' m' run).2
  exact hf.trans ((entryDispatch_bounds C _).2.trans (hc.trans hn.2))


private theorem entryErrorArgs_height (e : String) (args : List RawExpr) :
    ElabControlProof.Obs (entryErrorArgs C e args) (fun out =>
      ElabCallHeight.heights out ≤ ElabCallHeight.heights args + 10) := by
  have observed := ElabControlProof.errorArgs_height C e args
  unfold entryErrorArgs
  cases found : lookupBy e C.errors with
  | none => exact ElabControlProof.obs_pure (Nat.le_add_right _ _)
  | some d =>
    by_cases arity : (d.params.length == args.length) = true
    · simp only [found, arity, if_true, pure_bind] at observed ⊢
      exact observed
    · simp only [arity]
      intro sc st memo out st' memo' run
      cases run

private theorem entryCustomErrors_height (self : Bool) (s : RawStmt) :
    ElabControlProof.Obs (entryCustomErrors C self s) (fun out =>
      ElabV2.stmtHeight out ≤ ElabV2.stmtHeight s + 19) := by
  cases s <;> simp only [entryCustomErrors, pure_bind, bind_pure]
  case revertErr e args =>
    refine ElabControlProof.obs_bind (entryErrorArgs_height C e args) ?_
    intro out h
    apply ElabControlProof.obs_pure
    simp only [ElabV2.stmtHeight, RawStmt.exprs]
    omega
  case requireErr c e args =>
    refine ElabControlProof.obs_bind (entryErrorArgs_height C e args) ?_
    intro converted hc
    have hconvert : ElabV2.stmtHeight (.requireErr c e converted) ≤
        ElabV2.stmtHeight (.requireErr c e args) + 10 := by
      simp only [ElabV2.stmtHeight, RawStmt.exprs, ElabCallHeight.heights]
      omega
    split
    next known =>
      apply ElabControlProof.obs_pure
      have bound := (ElabV3.requireErr_lower_bounds C c e converted self false).1
      simp only [known, if_true] at bound
      omega
    next unknown =>
      apply ElabControlProof.obs_any
      intro total
      have bound := (ElabV3.requireErr_lower_bounds C c e converted self total).1
      by_cases retained : self = true <;>
        simp only [unknown, retained, Bool.false_eq_true, if_true, if_false] at bound ⊢ <;>
        exact ElabControlProof.obs_pure (Nat.le_trans bound (Nat.add_le_add_right hconvert 9))
  all_goals exact ElabControlProof.obs_pure (by omega)

private theorem entryFn_height (s : RawStmt) :
    ElabControlProof.Obs (entryFn C s) (fun out =>
      ElabV2.stmtHeight out ≤ 12 * ElabV2.stmtHeight s + 9) := by
  have mapped (Γ : ECtx) (a : RawStmt) :
      ElabControlProof.Obs (ElabM.lift (a.mapExprsM (fnPure C Γ))) (fun b =>
        ElabV2.stmtHeight b ≤ 12 * ElabV2.stmtHeight a + 9) :=
    ElabControlProof.obs_lift (fun b h =>
      RawStmt.mapExprsM_stmtHeight (fnPure C Γ) a b h 12 0 (by decide)
        (fun x y run => by simpa only [Nat.add_zero] using ElabV3.fnPure_weighted_height_fresh C Γ x y run))
  unfold entryFn
  split
  next f args =>
    split
    next marker =>
      apply ElabControlProof.obs_any
      intro Γ
      refine ElabControlProof.obs_bind (ElabControlProof.obs_lift (fun e h => h)) ?_
      intro e run
      have measured := ElabV3.fnPure_weighted_height_fresh C Γ _ e run
      have reserve := ElabV3.call_cost_le f
      cases e <;> apply ElabControlProof.obs_pure <;>
        simp only [ElabV2.stmtHeight, ElabCallHeight.height] at measured ⊢ <;> omega
    next =>
      apply ElabControlProof.obs_any
      intro Γ
      exact mapped Γ _
  next =>
    apply ElabControlProof.obs_any
    intro Γ
    exact mapped Γ _

/-- The preprocessing passes bound the full statement, including nested
blocks and direct-call height, and preserve its source loop count. -/
theorem entryPrefix_bounds (s : RawStmt) :
    ElabControlProof.Obs (entryPrefix C s) (fun out =>
      ElabV2.stmtHeight out ≤ 12 * ElabV2.stmtHeight s + 561 ∧
        ElabLoopMeasure.stmtCount out = ElabLoopMeasure.stmtCount s) := by
  have height : ElabControlProof.Obs (entryPrefix C s) (fun out =>
      ElabV2.stmtHeight out ≤ 12 * ElabV2.stmtHeight s + 561) := by
    unfold entryPrefix
    apply ElabControlProof.obs_any
    intro scope
    refine ElabControlProof.obs_bind (ElabControlProof.obs_lift (entryNamed_bounds scope.funs s)) ?_
    intro ordered named
    apply ElabControlProof.obs_any
    intro retention
    refine ElabControlProof.obs_bind (entryCustomErrors_height C _ ordered) ?_
    intro custom errors
    apply ElabControlProof.obs_any
    intro _
    intro sc st memo out st' memo' run
    have functionBound := entryFn_height C _ sc st memo out st' memo' run
    have dispatch := (entryDispatch_bounds C custom).1
    have namedHeight := named.1
    omega
  intro sc st memo out st' memo' run
  exact ⟨height sc st memo out st' memo' run, entryPrefix_count C s sc st memo out st' memo' run⟩

/-- The continuation form of measured preprocessing preserves the height
and loop-count bounds of `entryPrefix`. -/
theorem entryPrefixK_bounds (s : RawStmt) :
    ElabControlProof.Obs (entryPrefixK C s (pure : RawStmt → ElabM RawStmt)) (fun out =>
      ElabV2.stmtHeight out ≤ 12 * ElabV2.stmtHeight s + 561 ∧
        ElabLoopMeasure.stmtCount out = ElabLoopMeasure.stmtCount s) := by
  rw [entryPrefixK_eq, bind_pure]
  exact entryPrefix_bounds C s

/-- A single continuation, independent of the source statement, is the actual
suffix of the production arm. Equality in `ElabM` retains failures and all
scope, context, fresh-name and memo threading, as well as successful results. -/
theorem elabStmtPWith_entry_decomposition (rc : ElabRec C) :
    ∃ next : RawStmt → ElabM (SProg C), ∀ s,
      elabStmtPWith C rc s = entryGuarded C rc s next := by
  refine ⟨?next, fun s => ?proof⟩
  case proof => rfl

/-- Check the production decomposition and successful-run bounds together,
including the context and memo arguments of the measured preprocessing prefix. -/
example (rc : ElabRec C) :
    ∃ next : RawStmt → ElabM (SProg C), ∀ s,
      elabStmtPWith C rc s = entryGuarded C rc s next ∧
      ∀ sc st memo out st' memo',
        entryPrefixK C s (pure : RawStmt → ElabM RawStmt) sc st memo =
          .ok ((out, st'), memo') →
        ElabV2.stmtHeight out ≤ 12 * ElabV2.stmtHeight s + 561 ∧
          ElabLoopMeasure.stmtCount out = ElabLoopMeasure.stmtCount s := by
  obtain ⟨next, production⟩ := elabStmtPWith_entry_decomposition C rc
  refine ⟨next, fun s => ⟨production s, ?_⟩⟩
  intro sc st memo out st' memo' run
  exact entryPrefixK_bounds C s sc st memo out st' memo' run

end Solidity.ElabAgree
