import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncoderStatements.Packed
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.EncodingRoute
import Solidity.Correctness.Elab.KnotStable.RankClosed.LeadingCount

/-!
# Encoder statements below the reserved rank

`statements_below` supplies the statement premise of `EncodingRoute.encoding_at_scope`
for the selector and restored-argument standard routes and the packed route, including
the string and bytes concatenations. The leading component charges no dispatch roots
on these statements, including inside generated loops.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EncoderGeneratedLeading
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases
open HoistBuiltinDecreases.Encodings (isEncoder packed_below)
open EncoderCodings OutputCodings

private theorem no_roots {V : RawExpr → Prop} {s : RawStmt} (h : Encoded V s) :
    s.flatMapDeep DispatchReserve.roots = [] := by
  induction h with
  | word | memory | assign | byte => rw [RawStmt.flatMapDeep_eq] <;> rfl
  | loop _ _ ih =>
    rw [RawStmt.flatMapDeep_eq]
    simpa only [DispatchReserve.roots, RawStmt.blocks, List.nil_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] using List.flatMap_eq_nil_iff.mpr ih

private theorem leading_le {u head : ElabScope → String → Nat} {sc : ElabScope}
    {V : RawExpr → Prop} {s : RawStmt} (h : Encoded V s) :
    DispatchReserve.value (fun sc => DispatchReserve.scheme (u sc) (head sc) .leading)
      (.stmt s) sc ≤ stmtCount (u sc) s := by
  simpa only [DispatchReserve.value, DispatchReserve.scheme, DispatchReserve.Scheme.weight,
    no_roots h, LoopCodings.most, Nat.max_zero, Nat.zero_mul, Nat.add_zero] using
    LeadingCount.peak_le_stmtCount (u sc) s

private theorem planHolds_and {C : Contract} {β : Type} {P Q : RawStmt → Prop}
    (plan : Packed.Plan C β) (hP : planHolds P plan (fun _ => True))
    (hQ : planHolds Q plan (fun _ => True)) :
    planHolds (fun s => P s ∧ Q s) plan (fun _ => True) := by
  induction plan with
  | pure => trivial
  | effect _ _ ih => exact fun v reached => ih v (hP v reached) (hQ v reached)
  | stmt _ _ ih => exact ⟨⟨hP.1, hQ.1⟩, fun v => ih v (hP.2 v) (hQ.2 v)⟩

/-- Reached encoder statements strictly descend for any root charges and lower components,
at an undeclared encoder with paid expression charges and count-preserving output. -/
theorem statements_below [FreshNames] {C : Contract} {k : DecodeKnot C}
    {u head : ElabScope → String → Nat} {m q : Call → ElabScope → Nat}
    {sc : ElabScope} {f : String} {args : List RawExpr}
    (paid : EncodingRoute.Paid u) (builtin : sc.funs.all (·.1 != f) = true)
    (selected : isEncoder f = true)
    (out : OutputsWithin (fun e a => count (u sc) a ≤ count (u sc) e) k) :
    let d := DispatchReserve.value (fun sc => DispatchReserve.scheme (u sc) (head sc) .leading)
    let p := StatementLexLift.pair (CallLexLift.pair d m) q
    StatementsBelow (weightedRank C p) (weightedRank C p (.hoist (.call f args)) sc) k f args sc := by
  let d := DispatchReserve.value (fun sc => DispatchReserve.scheme (u sc) (head sc) .leading)
  let p := StatementLexLift.pair (CallLexLift.pair d m) q
  change StatementsBelow (weightedRank C p) (weightedRank C p (.hoist (.call f args)) sc) k f args sc
  let n := exprPotentials (callWeights (u sc)) args
  have charges := paid sc f selected builtin
  have inputs : ∀ a ∈ args, count (u sc) a ≤ n := (counts_le (u := u sc) (es := args)).mp (Nat.le_refl n)
  have lower {s : RawStmt} (bound : stmtCount (u sc) s ≤ n)
      (shape : Encoded (fun _ => True) s) :
      LowerV2 C p (.call f args) sc (.stmt s) sc :=
    lowerV2_stmt (Prod.Lex.left _ _ (Prod.Lex.left _ _
      (Nat.lt_of_le_of_lt (leading_le shape) (charges.lt bound))))
  have standard {strs vals marks sel} (hv : ∀ a ∈ vals, count (u sc) a ≤ n)
      (hs : ∀ e, sel = some e → count (u sc) e ≤ n) (st memo site) :
      HoistEncodeConditional.EncodingM.StandardBelow (weightedRank C p)
        (weightedRank C p (.hoist (.call f args)) sc) k strs vals marks sel sc st memo site := by
    intro s sc' st' memo' reached
    have measured :=
      (standard_hold charges.byte strs vals marks sel hv hs _ sc st memo).1 _ _ _ _ _ reached
    have shape := (EncoderStatements.standard_covered (V := fun _ => True) strs vals marks sel
      (fun _ _ => trivial) (fun _ _ => trivial) _ sc st memo).1 _ _ _ _ _ reached
    have same := measured.1
    subst sc'
    exact lower measured.2 shape.2
  refine ⟨fun P sel rest marks run => ?_, fun v run strs marks st memo => ?_⟩
  · obtain ⟨hs, hr⟩ := preparation_le out charges.hash inputs run
    exact standard hr fun _ e => by cases e; exact hs
  · have hv := restored_le out inputs run
    exact ⟨standard hv (by simp) st memo,
      packed_below (Φ := fun s => stmtCount (u sc) s ≤ n ∧ Encoded (fun _ => True) s)
        (fun _ h => lower h.1 h.2) _
        (planHolds_and _ (packed_hold charges.byte strs _ marks hv)
          (EncoderStatements.packed_covered strs _ marks (fun _ _ => trivial))) st memo⟩

/--
info: 'Solidity.ElabKnotLaws.RankClosed.EncoderGeneratedLeading.statements_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms statements_below

end Solidity.ElabKnotLaws.RankClosed.EncoderGeneratedLeading
