import Solidity.Correctness.Elab.Congruence
import Solidity.Syntax.Elab.Stmt

/-! Agreement for the early slice rewrites of the closed statement arm.
The continuation premises describe the actual prefix, rather than `StmtPSite`.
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

end Solidity.ElabAgree
