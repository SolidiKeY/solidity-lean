import Solidity.Correctness.Elab.HoistArrayMeasure
import Solidity.Correctness.Elab.KnotStable.RankClosed.BuiltinCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment

/-!
# Loop payment for member and early hoists

The member requests and generated statements satisfy `member_noRise`; the
early requests and generated statements satisfy `early_noRise`. Both use
`LoopPayment.OutputsKeep` for the supplied output relation.
-/
namespace Solidity.ElabKnotLaws.RankClosed.BuiltinLoopPayment
open Semantics ElabAgree ElabAgree.HoistBuiltinDecreases ElabCaptureProof ElabV3
open ElabLoopMeasure LoopCodings LoopPayment
open RankPotential.LexLift (NoRise)
open StatementLexLift (stays_nat_iff)

variable {C : Contract} {R : RawExpr → RawExpr → Prop}

private theorem castFree (n : Nat) (hn : n ≤ 32) :
    hoistWeights.call (tyName .uint (8 * n)) = 0 := by
  have free : ∀ i < 33, hoistWeights.call (tyName .uint (8 * i)) = 0 := by decide
  exact free n (Nat.lt_succ_of_le hn)

private theorem atomFree {e : RawExpr} (h : CaptureAtom e) : hoistLoops e = 0 := by
  have := captureAtom_potential_le hoistWeights e h
  exact Nat.eq_zero_of_le_zero this

private theorem recover {args : List RawExpr} :
    hoistLoops (.call "abi.encode" args) ≤ hoistLoops (.call "ecrecover" args) := by
  simp only [hoistLoops, exprPotential, show hoistWeights.call "abi.encode" = 0 from rfl,
    show hoistWeights.call "ecrecover" = 0 from rfl, Nat.zero_add, Nat.le_refl]

private theorem memberRequest {e a : RawExpr} (h : MemberRequest C e a) :
    hoistLoops a ≤ hoistLoops e := by
  cases h with
  | operand h => exact part_potential_le _ _ _ (BuiltinCodings.operand_part h)
  | named f ns args =>
    simpa only [namedCall, exprPotential, show hoistWeights.atom = 0 from rfl,
      show hoistWeights.named = 0 from rfl, Nat.zero_max, Nat.zero_add] using
      Nat.add_le_add_left
        (named_selection_potential hoistWeights ((C.structFields f).map Prod.fst) ns args)
        (hoistWeights.call f)
  | ecrecover => exact recover

private theorem earlyRequest {e a : RawExpr} (h : EarlyRequest e a) :
    hoistLoops a ≤ hoistLoops e := by
  cases h with
  | erc7201 a =>
    simp only [erc7201Synth, hoistLoops, exprPotential, exprPotentials,
      show hoistWeights.binary .band = 0 from rfl, show hoistWeights.binary .subW = 0 from rfl,
      show hoistWeights.call "uint256" = 0 from rfl, show hoistWeights.call "keccak256" = 0 from rfl,
      show hoistWeights.call "abi.encode" = 0 from rfl, show hoistWeights.call "erc7201" = 0 from rfl,
      show hoistWeights.atom = 0 from rfl, Nat.zero_add, Nat.max_zero, Nat.le_refl]
  | prefixWord a w hf hn =>
    simp only [hoistLoops, exprPotential, exprPotentials, castFree _ hn, show hoistWeights.atom = 0 from rfl,
      Nat.max_self, Nat.zero_add, Nat.zero_le]

private theorem memberCount {s : RawStmt} {ss : List RawStmt}
    (hs : s ∈ ss) (h : listCount ss = 0) : stmtCount s = 0 :=
  Nat.eq_zero_of_le_zero (h ▸ (ElabV2.mem_le hs).1)

private theorem structuralPayment {sc : ElabScope} (keep : OutputsKeep R)
    {e : RawExpr} {s : RawStmt} (h : HoistCallTailDecreases.Generated R e s) :
    payment (.stmt s) sc ≤ payment (.hoist e) sc :=
  stays_nat_iff.mp (generated_stays keep h)

local macro "peak_charge" : tactic => `(tactic|
  simp only [peak, peaks, most, RawStmt.exprs, Option.toList, hoistLoops, exprPotential, exprPotentials,
    show hoistWeights.atom = 0 from rfl, show hoistWeights.unary = 0 from rfl,
    show hoistWeights.call "uint8" = 0 from rfl, show hoistWeights.binary .lt = 0 from rfl,
    show hoistWeights.binary .add = 0 from rfl, show hoistWeights.binary .mul = 0 from rfl,
    Nat.max_zero, Nat.zero_max, Nat.zero_add])

private theorem memberStatement (keep : OutputsKeep R) {sc : ElabScope}
    {e : RawExpr} {s : RawStmt} (h : Generated R e s) :
    payment (.stmt s) sc ≤ payment (.hoist e) sc := by
  cases h with
  | @power a b x y ss s hx hy body hs =>
    cases body with
    | intro n r i =>
      exact power_payment (T := .named (tyName .uint n)) (r := r) (i := i)
        (a := a) (b := b) (a' := x) (b' := y)
        (by rw [atomFree hx]; exact Nat.zero_le _) (by rw [atomFree hy]; exact Nat.zero_le _) hs
  | shortLeft b x short h =>
    exact structuralPayment keep (.shortCircuit x short h (.head _))
  | shortRight a b x short =>
    exact structuralPayment (R := Eq) (fun _ _ h => by cases h; exact Nat.le_refl _)
      (.shortCircuit x short (a' := a) rfl (.tail _ (.head _)))
  | conditional h body hs =>
    apply structuralPayment keep
    cases body with
    | string x =>
      refine .ternary (.named "string") x h ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
      exact hs.elim Or.inl (Or.inr ∘ Or.inr)
    | memory ws T x =>
      refine .ternary (rawTyW ws (.ref T) "") x h ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
      exact Or.inl hs
    | copy x =>
      refine .ternary (.named "string") x h ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
      exact Or.inr (Or.inr hs)
    | value p w x =>
      refine .ternary (.named (tyName p w)) x h ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
      exact hs.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)
  | assign l h held =>
    rcases held with rfl | atom
    · exact structuralPayment keep (.assign (.inr h))
    · change stmtPayment _ ≤ hoistLoops (.assign l _)
      unfold stmtPayment
      have hz := atomFree atom
      simp only [peak, most, RawStmt.exprs, stmtCount, hz, Nat.max_zero, Nat.add_zero, hoistLoops, exprPotential]
      omega
  | opAssign op l r => exact structuralPayment keep (.opAssign op l r)
  | @array T args x s hs =>
    change stmtPayment s ≤ hoistLoops (.call "#array" args)
    unfold stmtPayment
    rw [memberCount hs (inlineArrayBody_loopCount T args x), Nat.add_zero]
    simp only [inlineArrayBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩
    · peak_charge
      exact Nat.zero_le _
    · peak_charge
      exact part_potential_le _ (.call "#array" args) _ (List.fst_mem_of_mem_zipIdx hm)
  | @bytes f x args bs s literal hs =>
    change stmtPayment s ≤ hoistLoops (.call f args)
    unfold stmtPayment
    rw [memberCount hs (bytesLiteralBody_loopCount bs x), Nat.add_zero]
    simp only [bytesLiteralBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨a, i⟩, _, rfl⟩ <;> peak_charge <;> exact Nat.zero_le _
  | @hashBytes kind a a' x h =>
    change stmtPayment _ ≤ hoistLoops (.call kind.toStr [a])
    simp only [stmtPayment, stmtCount, Nat.add_zero]
    peak_charge
    simpa only [hoistLoops, exprPotential, exprPotentials, Nat.max_zero] using
      Nat.le_trans (keep _ _ h)
        (part_potential_le hoistWeights (.call kind.toStr [a]) a (List.mem_cons_self ..))
  | recoverBytes x h =>
    change stmtPayment _ ≤ hoistLoops (.call "ecrecover" _)
    simp only [stmtPayment, stmtCount, Nat.add_zero]
    peak_charge
    exact Nat.le_trans (keep _ _ h) recover
  | hashWord =>
    simp only [payment, stmtPayment, stmtCount, Nat.add_zero]
    peak_charge
    exact Nat.zero_le _

private theorem earlyStatement (keep : OutputsKeep R) {sc : ElabScope}
    {e : RawExpr} {s : RawStmt} (h : EarlyGenerated R e s) :
    payment (.stmt s) sc ≤ payment (.hoist e) sc := by
  cases h with
  | @prefixBytes f a a' x hf h =>
    have arg : hoistLoops a ≤ hoistLoops (.call f [a]) :=
      part_potential_le _ _ _ (by simp [RawExpr.parts])
    have inner : hoistLoops (HoistBytesPrefix.operand a) ≤ hoistLoops a := by
      unfold HoistBytesPrefix.operand
      split
      · exact part_potential_le _ _ _ (by simp [RawExpr.parts])
      · exact Nat.le_refl _
    change stmtPayment _ ≤ hoistLoops (.call f [a])
    simp only [stmtPayment, stmtCount, Nat.add_zero]
    peak_charge
    simpa only [hoistLoops, exprPotential, exprPotentials, Nat.max_zero] using
      Nat.le_trans (keep _ _ h) (Nat.le_trans inner arg)
  | prefixStep a hf hn hs =>
    simp only [HoistBytesPrefix.stmts, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨i, _, rfl⟩ <;>
      simp only [HoistBytesPrefix.step, payment, stmtPayment, stmtCount, listCount, Nat.add_zero] <;>
      peak_charge <;> exact Nat.zero_le _

/-- Member requests and their generated statements stay within loop payment. -/
theorem member_noRise (keep : OutputsKeep R) :
    NoRise (MemberRequest C) (Generated R) payment :=
  ⟨fun _ _ _ => memberRequest, fun _ _ _ => memberStatement keep⟩

/-- Early requests and their generated statements stay within loop payment. -/
theorem early_noRise (keep : OutputsKeep R) :
    NoRise EarlyRequest (EarlyGenerated R) payment :=
  ⟨fun _ _ _ => earlyRequest, fun _ _ _ => earlyStatement keep⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinLoopPayment.member_noRise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinLoopPayment.early_noRise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early_noRise

end Solidity.ElabKnotLaws.RankClosed.BuiltinLoopPayment
