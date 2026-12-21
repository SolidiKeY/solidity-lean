import Solidity.Correctness.Elab.HoistCongruence
import Solidity.Correctness.Elab.StmtClosureCongruence

/-! Guards and refusals at the view-related Hoist callbacks. -/
namespace Solidity.Examples.ElabTotal.HoistViewCongruence

open Solidity ElabAgree ElabCallHeight

variable [FreshNames]

private theorem invalidOpen (sc : ElabScope) (opened : SliceView × List RawStmt)
    (h : Out sc (sliceDecodeOpen (.num 7)) opened) : False := by
  obtain ⟨_, _, he⟩ := sliceDecodeOpen_origin sc (.num 7) opened h
  change Except.error "internal: a slice descriptor" = Except.ok opened at he
  cases he

private theorem invalidPrefix (C : Contract) (rc : ElabRec C) (sc : ElabScope)
    (out : SliceView × SProg C)
    (h : Out sc (sliceDecodePrefix C rc (.num 7)) out) : False := by
  unfold sliceDecodePrefix at h
  obtain ⟨opened, hop, _⟩ := Out.bind h
  exact invalidOpen sc opened hop

/-- An invalid descriptor cannot reach either callback, even when the
records have unrelated callbacks. -/
example (C : Contract) (rc rd : ElabRec C) (sc : ElabScope) (k : RawExpr) :
    Agree sc (hoistWith C rc (.call "#sliceLength" [.num 7]))
      (hoistWith C rd (.call "#sliceLength" [.num 7])) ∧
    Agree sc (hoistWith C rc (.call "#sliceAt" [.num 7, k]))
      (hoistWith C rd (.call "#sliceAt" [.num 7, k])) ∧
    Agree sc (hoistWith C rc (.call "#sliceDecode" [.num 7, k]))
      (hoistWith C rd (.call "#sliceDecode" [.num 7, k])) := by
  refine ⟨?_, ?_, ?_⟩
  · apply hoistWith_sliceLength_agree
    · intro out ho
      exact (invalidOpen sc out ho).elim
    · intro out ho
      exact (invalidPrefix C rc sc out ho).elim
  · apply hoistWith_sliceAt_agree
    · intro out ho
      exact (invalidOpen sc out ho).elim
    · intro out ho
      exact (invalidPrefix C rc sc out ho).elim
  · apply hoistWith_sliceDecode_agree
    · intro out ho
      exact (invalidOpen sc out ho).elim
    · intro out ho
      exact (invalidPrefix C rc sc out ho).elim

private def heightGate {C : Contract} (rc : ElabRec C) (parent e : RawExpr) :
    ElabM (SProg C × RawExpr) :=
  if height e < height parent then rc.hoist e else throw "slice callback exceeds parent height"

omit [FreshNames] in
private theorem heightGate_agree {C : Contract} (rc : ElabRec C) (sc : ElabScope)
    {parent e : RawExpr} (h : height e < height parent) :
    Agree sc (rc.hoist e) (heightGate rc parent e) := by
  rw [heightGate, if_pos h]
  exact agree_refl _ _

/-- The height gate preserves results for each view arm, with the original
prelude and both forms of opening. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) (view k : RawExpr)
    (rest : List RawExpr) :
    let len := RawExpr.call "#sliceLength" [view]
    let atExpr := RawExpr.call "#sliceAt" [view, k]
    let decode := RawExpr.call "#sliceDecode" (view :: rest)
    Agree sc (hoistWith C rc len)
      (hoistWith C {rc with hoist := heightGate rc len} len) ∧
    Agree sc (hoistWith C rc atExpr)
      (hoistWith C {rc with hoist := heightGate rc atExpr} atExpr) ∧
    Agree sc (hoistWith C rc decode)
      (hoistWith C {rc with hoist := heightGate rc decode} decode) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply hoistWith_sliceLength_agree
    · intro _ _
      exact agree_refl _ _
    · intro out ho
      exact heightGate_agree rc sc (sliceLength_run_request_lt C rc sc view out ho)
  · apply hoistWith_sliceAt_agree
    · intro _ _
      exact agree_refl _ _
    · intro out ho
      exact heightGate_agree rc sc (sliceAt_run_request_lt C rc sc view k out ho)
  · apply hoistWith_sliceDecode_agree
    · intro _ _
      exact agree_refl _ _
    · intro out ho
      exact heightGate_agree rc sc (sliceDecode_run_request_lt C rc sc view rest out ho)

/-- A direct descriptor reaches the guarded callback and returns its computed length. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) :
    let len := RawExpr.call "#sliceLength" [.call "#sliceDesc" [.name "a", .num 1, .num 4]]
    let body : ElabRec C := {rc with
      elabStmtsP := fun _ => pure []
      hoist := fun e => pure ([], e)}
    Out sc (hoistWith C {body with hoist := heightGate body len} len) ([], .num 3) := by
  exact ⟨([], 0), {}, ([], 1), {}, rfl⟩

/-- Only the original operands and the shifted-byte expression reach the
hoisting callback. A callback that refuses every other form still agrees. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) :
    let guarded : RawExpr → ElabM (SProg C × RawExpr) := fun e =>
      match e with
      | .num 4 | .num 0 => rc.hoist e
      | .binop .mod
          (.binop .shr _ (.binop .mulW (.num 8) (.binop .subW (.num 7) _)))
          (.num 256) => rc.hoist e
      | _ => throw "unexpected byte expression"
    Agree sc (hoistWith C rc (.call "#bytesIndex" [.num 4, .num 0, .num 8]))
      (hoistWith C {rc with hoist := guarded} (.call "#bytesIndex" [.num 4, .num 0, .num 8])) := by
  apply hoistWith_bytesIndex_agree
  · exact agree_refl _ _
  · exact agree_refl _ _
  · intros
    exact agree_refl _ _

end Solidity.Examples.ElabTotal.HoistViewCongruence
