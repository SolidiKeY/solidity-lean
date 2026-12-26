import Solidity.Correctness.Elab.KnotStable.RankClosed.DeclaredCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.LexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputCodings

/-!
# Leading coding bounds for declared `#callValue`

The named target and captured call each pay their head charge plus the maximum
argument cost. The statement traversal also sees the synthetic expression root
for a result-free call. These estimates apply to arbitrary fresh-name spellings.

The generated wrappers use only the parent operands, names, and the explicit
charges of the memory candidates and panic literal. The final leading measure
supplies the local cutoff inequalities to `callValueNoRise`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueCodings
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional
  CallArm RankPotential.LexLift OutputCodings

variable {u : String → Nat} {m : Nat}

/-- Maximum coding cost of the augmented expression roots, including nested branches. -/
abbrev stmtCount (u : String → Nat) (s : RawStmt) : Nat :=
  exprPotentials (callWeights u) (s.flatMapDeep statementCallExprs)

private theorem stmtCount_le {s : RawStmt}
    (own : ∀ e ∈ statementCallExprs s, count u e ≤ m)
    (nested : ∀ b ∈ s.blocks, ∀ t ∈ b, stmtCount u t ≤ m) :
    stmtCount u s ≤ m := by
  apply potentials_le
  intro e he
  rw [RawStmt.flatMapDeep_eq] at he
  rcases List.mem_append.mp he with he | he
  · exact own e he
  · obtain ⟨b, hb, he⟩ := List.mem_flatMap.mp he
    obtain ⟨t, ht, he⟩ := List.mem_flatMap.mp he
    exact Nat.le_trans (argument_le _ he) (nested b hb t ht)

theorem namedTarget (g : String) (rest : List RawExpr) :
    count u (.call g rest) = u g + exprPotentials (callWeights u) rest := by
  simp only [exprPotential, callWeights]

theorem capturedCall [FreshNames] (res : Option (Var × PrimTy)) (rest : List RawExpr) (g : String) :
    stmtCount u (candidateCall res rest g) = count u (.call g rest) := by
  rcases res with _ | ⟨x, ty⟩ <;> simp only [stmtCount, candidateCall, RawStmt.flatMapDeep, statementCallExprs,
    RawStmt.exprs, List.append_nil, exprPotentials, exprPotential, callWeights] <;> omega

theorem capturedName [FreshNames] (res : Option (Var × PrimTy)) (rest : List RawExpr) (k : Nat) :
    stmtCount u (candidateCall res rest (seName k)) =
      u (seName k) + exprPotentials (callWeights u) rest :=
  (capturedCall ..).trans (namedTarget ..)

theorem calleeDecl (ty y : String) (h : RawExpr) :
    stmtCount u (.decl (.named ty) y (some h)) = count u h := by
  simp [stmtCount, RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs, exprPotentials]

theorem capture_le {args : List RawExpr} {s : RawStmt}
    (parent : exprPotentials (callWeights u) args ≤ m) (hs : Capture (Operand args) s) :
    stmtCount u s ≤ m := by
  obtain ⟨e, T, y, he, rfl | rfl | rfl⟩ := hs <;>
    simp only [stmtCount, RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs, Option.toList,
      List.append_nil, exprPotentials, Nat.max_zero] <;>
    rcases he with he | ⟨z, rfl⟩
  all_goals first | exact Nat.le_trans (argument_le _ he) parent | exact Nat.zero_le _

theorem destination_zero (T : RawTy) (y : String) :
    stmtCount u (.declMemory T y none) = 0 := by
  simp [stmtCount, RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs, exprPotentials]

theorem member_le {r r' : RawExpr} {g : String} {rest : List RawExpr} {s : RawStmt}
    (parent : exprPotentials (callWeights u) (.field r g :: rest) ≤ m)
    (receiver : r' = r ∨ r' = .env .selfAddress) (hs : GeneratedExtCall r' g rest s) :
    stmtCount u s ≤ m := by
  simp only [exprPotentials, exprPotential, callWeights, Nat.zero_add] at parent
  have hr : count u r' ≤ m := by
    rcases receiver with rfl | rfl
    · exact Nat.le_trans (Nat.le_max_left _ _) parent
    · exact Nat.zero_le _
  have ha : exprPotentials (callWeights u) rest ≤ m :=
    Nat.le_trans (Nat.le_max_right _ _) parent
  have roots : ∀ a ∈ r' :: rest, count u a ≤ m := by
    intro a he
    rcases List.mem_cons.mp he with rfl | he
    · exact hr
    · exact Nat.le_trans (argument_le _ he) ha
  cases hs <;> apply stmtCount_le
  all_goals first
    | exact roots
    | simp [RawStmt.blocks, stmtCount, RawStmt.flatMapDeep, statementCallExprs,
        RawStmt.exprs, exprPotentials, exprPotential, callWeights]

theorem memoryChain_le {tag : RawExpr} {dst : String} {as : List RawExpr}
    {fail : RawStmt} {cands : List (String × Nat)}
    (tagBound : count u tag ≤ m) (names : DispatchNames as)
    (candidate : ∀ c ∈ cands, u c.1 ≤ m)
    (panic : u bytesLitName ≤ m) (hf : fail = .revert ∨ fail = panicRevert) :
    stmtCount u (CallArm.memoryChain tag dst as fail cands) ≤ m := by
  have args : exprPotentials (callWeights u) as = 0 := by
    apply Nat.le_zero.mp
    apply potentials_le
    intro e he
    obtain ⟨_, rfl⟩ := names e he
    exact Nat.le_refl 0
  unfold CallArm.memoryChain
  induction cands with
  | nil =>
    rcases hf with rfl | rfl
    · simp [stmtCount, RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs, exprPotentials]
    · have h := bytesLit_potential_le (callWeights u) ((encodePanic 0x51).map UInt8.toNat)
      apply Nat.le_trans _ panic
      simpa [stmtCount, panicRevert, RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs,
        exprPotentials, callWeights, Nat.max_zero] using h
  | cons c cs ih =>
    obtain ⟨g, t⟩ := c
    simp only [List.foldr_cons]
    apply stmtCount_le
    · simpa [statementCallExprs, RawStmt.exprs, exprPotential, callWeights] using tagBound
    · have body : stmtCount u (.assign (.name dst) (.call g as)) ≤ m := by
        have nameZero : count u (.name dst) = 0 := rfl
        simp only [stmtCount, RawStmt.flatMapDeep, statementCallExprs, RawStmt.exprs,
          List.append_nil, exprPotentials, nameZero, Nat.max_zero, Nat.zero_max, namedTarget,
          args, Nat.add_zero]
        exact candidate (g, t) (List.mem_cons_self ..)
      have tail := ih (fun c hc => candidate c (List.mem_cons_of_mem _ hc))
      simpa [RawStmt.blocks] using And.intro body tail

/-- Assemble the seven no-rise fields from a comparison with the coding traversal
and local inequalities at the parent cutoff. Each fresh spelling pays its own
charge, even if it spells a charged encoder. -/
theorem callValueNoRise [FreshNames] {C : Contract} {d : Call → ElabScope → Nat}
    {sc : ElabScope} {h : RawExpr} {rest : List RawExpr} {res : Option (Var × PrimTy)}
    {w : Nat} {rn : Bool}
    (stmt : ∀ s, d (.stmt s) sc ≤ stmtCount u s)
    (named : ∀ g, h = .name g →
      d (.callRet g rest res w false false rn false) sc ≤ count u (.call g rest))
    (operands : exprPotentials (callWeights u) (h :: rest) ≤ m)
    (target : ∀ g, h = .name g → u g + exprPotentials (callWeights u) rest ≤ m)
    (captured : ∀ k, u (seName k) + exprPotentials (callWeights u) rest ≤ m)
    (candidate : res = none → ∀ g, sc.funs.any (·.1 == g) = true → u g ≤ m)
    (panic : res = none → u bytesLitName ≤ m) :
    CallValueNoRise C d sc h rest res w rn m where
  named g hg := Nat.lt_succ_of_le <| Nat.le_trans (named g hg) (by
    rw [namedTarget]; exact target g hg)
  callee ty y := Nat.lt_succ_of_le <| Nat.le_trans (stmt _) (by
    rw [calleeDecl]; exact Nat.le_trans (argument_le _ (List.mem_cons_self ..)) operands)
  captured k := Nat.lt_succ_of_le <| Nat.le_trans (stmt _) (by
    rw [capturedName]; exact captured k)
  member r r' g s hh hr hs := Nat.lt_succ_of_le <|
    Nat.le_trans (stmt s) (member_le (by simpa only [hh] using operands) hr hs)
  capture _ s hs := Nat.lt_succ_of_le <| Nat.le_trans (stmt s) (capture_le operands hs)
  destination _ T y := Nat.lt_succ_of_le <| Nat.le_trans (stmt _) (by
    rw [destination_zero]; exact Nat.zero_le _)
  memoryChain hr tag dst as cands fail ht names _ _ scope hf := Nat.lt_succ_of_le <|
    Nat.le_trans (stmt _) (memoryChain_le (dst := dst) (by
      rcases ht with ht | ⟨x, rfl⟩
      · exact Nat.le_trans (argument_le _ ht) operands
      · exact Nat.zero_le _) names (fun c hc => candidate hr c.1 (scope c hc)) (panic hr) hf)

end Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueCodings
