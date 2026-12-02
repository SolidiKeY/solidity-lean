import Solidity.Correctness.Elab.HoistCongruence
import Solidity.Correctness.Elab.Total
import Solidity.Syntax.Elab.MeasureV2

namespace Solidity.ElabAgree

open Solidity Semantics

/-- The guarded unsigned-power arm's generated statement list. -/
inductive PowerBody (a b : RawExpr) : List RawStmt → Prop
  | intro (n : Nat) (r i : String) :
      PowerBody a b [
        .decl (.named (tyName .uint n)) r (some (.num 1)),
        .ite (.binop .le a (.num 1))
          [.assign (.name r) (.ternary (.binop .eqB b (.num 0)) (.num 1) a)]
          [.ite (.binop .lt b (.num 256)) []
             [.revertRaw (.bytesLit ((Semantics.encodePanic 0x11).map UInt8.toNat))],
           .decl (.named "uint") i (some (.num 0)),
           .whileLoop {} (.binop .lt (.name i) b)
             [.assign (.name r) (.binop .mul (.name r) a),
              .assign (.name i) (.binop .add (.name i) (.num 1))]]]

section

variable (C : Contract) [FreshNames]

/-- Compare the exact unsigned-power expansion and its ordinary binary fallback. -/
theorem hoistWith_pow_agree (rc rd : ElabRec C) (sc : ElabScope) (a b : RawExpr)
    (ha : Agree sc (rc.hoist a) (rd.hoist a))
    (hb : Agree sc (rc.hoist b) (rd.hoist b))
    (hbin : Agree sc (rc.hoistBinop .pow a b) (rd.hoistBinop .pow a b))
    (hbody : ∀ captured first last ss,
      Out sc (eagerArgsWith C rc.hoist
        (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false
        [some .uint, some .uint]) captured →
      captured.2 = [first, last] →
      let operands := if C.evalOrder.binaryLeftToRight then (first, last) else (last, first)
      PowerBody operands.1 operands.2 ss → Agree sc (rc.elabStmtsP ss) (rd.elabStmtsP ss)) :
    Agree sc (hoistWith C rc (.binop .pow a b)) (hoistWith C rd (.binop .pow a b)) := by
  have fold : (RawExpr.binop .pow a b).foldConst = .ok (.binop .pow a b) := by
    simp only [RawExpr.foldConst, RawExpr.constRat?]
    cases a.constRat? <;> cases b.constRat? <;> rfl
  have hlift : (liftM (RawExpr.binop .pow a b).foldConst : ElabM RawExpr) =
      pure (.binop .pow a b) := by
    rw [fold]
    rfl
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind, show BinOp.pow.shortCircuits = false from rfl,
    Bool.false_eq_true, if_false]
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    let g ← g.replaceTargetDefEq (← g.getType).consumeMData
    Lean.Elab.Tactic.replaceMainGoal (← Engine.run [0] (← IO.mkRef 0) g)
  all_goals first
    | exact hbin
    | exact hbody _ _ _ _ (by assumption) (by assumption) (.intro ..)
    | apply eagerArgsWith_agree
      intro e he
      split at he <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      all_goals rcases he with rfl | rfl <;> assumption

end

/-- The guarded branch generates one syntactic loop, independently of captured values. -/
theorem PowerBody.loopCount {a b : RawExpr} {ss : List RawStmt} (h : PowerBody a b ss) :
    ElabLoopMeasure.listCount ss = 1 := by
  cases h
  rfl

open ElabCallHeight ElabCaptureProof

private theorem numerals_height_le (ns : List Nat) : heights (ns.map RawExpr.num) ≤ 1 := by
  induction ns with
  | nil => decide
  | cons n rest ih =>
    simp only [List.map_cons, heights, height]
    omega

private theorem bytesLit_height_le (bs : List Nat) : height (.bytesLit bs) ≤ 2 := by
  simpa only [RawExpr.bytesLit, height, show cost bytesLitName = 1 from rfl] using
    Nat.add_le_add_left (numerals_height_le bs) 1

/-- The guarded body adds one level above the captured base and two above
the captured exponent. In particular, its panic literal is within the same bound. -/
theorem PowerBody.listHeight_eq {a b : RawExpr} {ss : List RawStmt}
    (h : PowerBody a b ss) :
    ElabV2.listHeight ss = max (height a + 1) (height b + 2) := by
  have ha := height_pos a
  have hb := height_pos b
  have hfail := bytesLit_height_le ((Semantics.encodePanic 0x11).map UInt8.toNat)
  cases h
  simp only [ElabV2.listHeight, ElabV2.stmtHeight, RawLoopSpec.exprs, RawStmt.exprs,
    Option.toList, List.nil_append, heights, Nat.max_zero]
  generalize height (.bytesLit ((Semantics.encodePanic 0x11).map UInt8.toNat)) = panicHeight at hfail ⊢
  simp only [List.flatMap_nil, List.nil_append, heights, height, Nat.max_self, Nat.max_zero]
  omega

private theorem capture_height_le {e : RawExpr} (h : CaptureAtom e) : height e ≤ 2 := by
  rcases captureAtom_cases e h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨bs, rfl⟩
  · simp only [height]; decide
  · simp only [height]; decide
  · simp only [height]; decide
  · simp only [height]; decide
  · exact bytesLit_height_le bs

/-- The exact production capture step bounds the ensuing guarded power list
in either binary evaluation order, independently of the input heights. -/
theorem powerBody_height_of_capture [FreshNames] (C : Contract) (rc : ElabRec C) (sc : ElabScope)
    (a b : RawExpr) (captured : SProg C × List RawExpr) (first last : RawExpr) (ss : List RawStmt)
    (hout : Out sc (eagerArgsWith C rc.hoist
      (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false
      [some .uint, some .uint]) captured)
    (hpair : captured.2 = [first, last])
    (hbody : let operands := if C.evalOrder.binaryLeftToRight then (first, last) else (last, first)
      PowerBody operands.1 operands.2 ss) : ElabV2.listHeight ss ≤ 4 := by
  obtain ⟨st, m, st', m', hrun⟩ := hout
  have atoms : ∃ x y, captured.2 = [x, y] ∧ CaptureAtom x ∧ CaptureAtom y := by
    split at hrun
    · exact eagerArgs_pair_captureAtoms C rc.hoist a b .uint .uint sc st st' m m' captured hrun
    · exact eagerArgs_pair_captureAtoms C rc.hoist b a .uint .uint sc st st' m m' captured hrun
  obtain ⟨x, y, hxy, hx, hy⟩ := atoms
  rw [hpair] at hxy
  simp only [List.cons.injEq, and_true] at hxy
  obtain ⟨rfl, rfl⟩ := hxy
  have hfirst := capture_height_le hx
  have hlast := capture_height_le hy
  dsimp only at hbody
  split at hbody
  · have hbody : PowerBody first last ss := hbody
    rw [hbody.listHeight_eq]
    omega
  · have hbody : PowerBody last first ss := hbody
    rw [hbody.listHeight_eq]
    omega

end Solidity.ElabAgree
