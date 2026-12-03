import Solidity.Correctness.Elab.KnotStable.HoistHashConditional

/-! Controls for conditional hash byte capture, including arbitrary incoming
state and memo and the failure when its strict decrease is omitted. -/
namespace Solidity.Examples.ElabTotal.HoistHashConditional
open Solidity ElabAgree
variable (C : Contract) [FreshNames]

private def statementKnot : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt _ => pure []
  | .hoist _ => throw "unexpected hoist"
  | .callRet .. => throw "unexpected call"

/-- The allocated byte name and incremented state survive the cut, with the
complete incoming context and memo retained. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    abiMemBytesWith C
      (fun s => ElabV2.cut (fun _ _ => (0 : Nat)) 1 (statementKnot C) (.stmt s))
      (.num 7) sc st memo =
      .ok ((([], toString (Var.fresh "mv" st.2)), (st.1, st.2 + 1)), memo) := by
  rw [hashBytes_cut_run C (fun _ _ => (0 : Nat)) 1 (statementKnot C)
    sc st memo (.num 7) (fun _ => Nat.zero_lt_succ 0)]
  rfl

/-- Cutting at the child's own level refuses the reached byte declaration.
This control detects replacing strict decrease by non-strict decrease. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    abiMemBytesWith C
      (fun s => ElabV2.cut (fun _ _ => (0 : Nat)) 0 (statementKnot C) (.stmt s))
      (.num 7) sc st memo = .error "" := by
  rfl

/-- A failing reached callback keeps its original error when below the cut;
no successful-run assumption is needed by the helper. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    abiMemBytesWith C
      (fun s => ElabV2.cut (fun _ _ => (0 : Nat)) 1
        (fun i => (throw "byte declaration" : ElabM (ElabV2.Call.Res C i))) (.stmt s))
      (.num 7) sc st memo = .error "byte declaration" := by
  rw [hashBytes_cut_run C (fun _ _ => (0 : Nat)) 1
    (fun i => (throw "byte declaration" : ElabM (ElabV2.Call.Res C i)))
    sc st memo (.num 7) (fun _ => Nat.zero_lt_succ 0)]
  rfl

/-- The memory-name bypass requires no decrease, even at an empty cut. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (a : RawExpr)
    (h : ¬hashBytesNeedsCapture C a st) :
    abiMemBytesWith C
      (fun s => ElabV2.cut (fun _ _ => (0 : Nat)) 0 (statementKnot C) (.stmt s))
      a sc st memo = abiMemBytesWith C (fun s => statementKnot C (.stmt s)) a sc st memo := by
  exact hashBytes_cut_run C (fun _ _ => (0 : Nat)) 0 (statementKnot C)
    sc st memo a (fun hc => (h hc).elim)

/-- A selective successful declaration retains its entire program and arbitrary
replacement context, counter, and memo; its input is the allocated declaration. -/
example (sc : ElabScope) (st st' : ECtx × Nat) (memo memo' : CallMemo)
    (P : SProg C)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (h : k (.stmt (.declMemory (.named "bytes")
      (toString (Var.fresh "mv" st.2)) (some (.num 7))))
      sc (st.1, st.2 + 1) memo = .ok ((P, st'), memo')) :
    abiMemBytesWith C
      (fun s => ElabV2.cut (fun _ _ => (0 : Nat)) 1 k (.stmt s))
      (.num 7) sc st memo =
      .ok (((P, toString (Var.fresh "mv" st.2)), st'), memo') := by
  rw [hashBytes_cut_run C (fun _ _ => (0 : Nat)) 1 k
    sc st memo (.num 7) (fun _ => Nat.zero_lt_succ 0)]
  simp only [abiMemBytesWith, elabStmtsPWith, pure_bind, List.append_nil, bind_pure]
  change (do
    let ((p, s), m) ← k (.stmt (.declMemory (.named "bytes")
      (toString (Var.fresh "mv" st.2)) (some (.num 7))))
      sc (st.1, st.2 + 1) memo
    pure (((p, toString (Var.fresh "mv" st.2)), s), m)) = _
  rw [h]
  rfl

end Solidity.Examples.ElabTotal.HoistHashConditional
