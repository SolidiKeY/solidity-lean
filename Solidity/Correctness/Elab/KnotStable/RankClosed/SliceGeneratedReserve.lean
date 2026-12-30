import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.LeadingCount

/-!
# Dispatch reserve at the statements written by slice indexing and copying

The held index and the copy body have no statement-call roots, including the
assignments nested inside a row copy. At these sites arbitrary scope-dependent
head charges leave the leading count and payment unchanged. The comparisons
retain the bounds on the held output and the minimum payment for a slice copy.
-/
namespace Solidity.ElabKnotLaws.RankClosed.SliceGeneratedReserve

open Semantics ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases
open DispatchReserve (roots scheme value)
open LoopCodings (most peak)
open OutputCodings (callWeights count)
open SlicePayment (cost)

theorem held_roots (x : String) (ix' : RawExpr) :
    (RawStmt.decl (.named "uint") x (some ix')).flatMapDeep roots = [] := by
  simp only [RawStmt.flatMapDeep_eq, roots, RawStmt.blocks, List.flatMap_nil, List.nil_append]

/-- Neither a word copy nor a row loop writes a statement-call root. -/
theorem copy_roots {v : SliceView} {T : RawTy} {L j r : String} {copy : List RawStmt}
    (hc : ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j)) copy) {s : RawStmt} (mem : s ∈ sliceCopyBody v T L j r copy) :
    s.flatMapDeep roots = [] := by
  revert s
  cases hc <;>
    simp only [sliceCopyBody, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      RawStmt.flatMapDeep_eq, roots, RawStmt.blocks, List.cons_append, List.nil_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, eq_self, and_true]

variable {c u h k : ElabScope → String → Nat} {sc : ElabScope} {s : RawStmt}

/-- With no statement-call roots, the leading component reads the expression peak. -/
theorem leading_eq (empty : s.flatMapDeep roots = []) :
    value (fun τ => scheme (c τ) (h τ) .leading) (.stmt s) sc = peak (count (c sc)) s := by
  simp only [value, DispatchReserve.Scheme.weight, empty, most, Nat.max_zero, scheme,
    Nat.zero_mul, Nat.add_zero, count]

/-- With no statement-call roots, payment reads the expression peak and loop count. -/
theorem payment_eq (empty : s.flatMapDeep roots = []) :
    value (fun τ => scheme (u τ) (k τ) .payment) (.stmt s) sc = SlicePayment.stmtCost (u sc) s := by
  simp only [value, DispatchReserve.Scheme.weight, empty, most, Nat.max_zero, scheme,
    Nat.one_mul, SlicePayment.stmtCost]

/-- The held declaration stays below its index call in both components if its output
does not raise either expression measure. -/
theorem held_le {off len ix past ix' : RawExpr} (x : String)
    (keepCount : count (c sc) ix' ≤ count (c sc) ix)
    (keepPayment : cost (u sc) ix' ≤ cost (u sc) ix) :
    let s := RawStmt.decl (.named "uint") x (some ix')
    let e := RawExpr.call "#sliceIndex" [off, len, ix, past]
    value (fun τ => scheme (c τ) (h τ) .leading) (.stmt s) sc ≤
      value (fun τ => scheme (c τ) (h τ) .leading) (.hoist e) sc ∧
    value (fun τ => scheme (u τ) (k τ) .payment) (.stmt s) sc ≤
      value (fun τ => scheme (u τ) (k τ) .payment) (.hoist e) sc := by
  dsimp only
  rw [leading_eq (held_roots x ix'), payment_eq (held_roots x ix')]
  simp only [SlicePayment.stmtCost, peak, RawStmt.exprs, Option.toList, most,
    ElabLoopMeasure.stmtCount, Nat.max_zero, Nat.add_zero]
  have mem : ix ∈ [off, len, ix, past] := by simp
  constructor
  · exact Nat.le_trans keepCount <| Nat.le_trans (argument_le (callWeights (c sc)) mem)
      (Nat.le_add_left _ _)
  · exact Nat.le_trans keepPayment <| Nat.le_trans (argument_le (SlicePayment.withCalls (u sc)) mem)
      (Nat.le_add_left _ _)

private theorem copy_count {w : String → Nat} {t : String} {view : RawExpr} {v : SliceView}
    {pre copy : List RawStmt} (run : inlineSliceOpen t view = .ok (v, pre)) (T : RawTy)
    (L j r : String)
    (hc : ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j)) copy) :
    ∀ s ∈ sliceCopyBody v T L j r copy, EncoderCodings.stmtCount w s ≤ count w view := by
  obtain ⟨off, len⟩ := SliceCodings.open_count (u := w) run
  have add := sliceAdd_potential_max (callWeights w) rfl rfl v.off (.name j)
  change count w (sliceAdd v.off (.name j)) = max (count w v.off) (count w (.name j)) at add
  have inner := SliceCodings.elementCopy_count (u := w) hc
    (n := count w view) (by simpa only [EncoderCodings.parts, add, Nat.zero_max, Nat.max_zero] using off)
    (by simp only [EncoderCodings.parts, Nat.max_self, Nat.zero_le])
  have written := EncoderCodings.written (u := w) (n := count w view)
  simp only [sliceCopyBody, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨(written.1 ..).mpr len, (written.2.1 ..).mpr (Nat.zero_le _),
    (written.1 ..).mpr (Nat.zero_le _), (written.2.2.2 ..).mpr ⟨?_, ?_⟩⟩
  · simp only [EncoderCodings.parts, Nat.max_self, Nat.zero_le]
  · simp only [EncoderCodings.Below, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨inner, (written.2.2.1 ..).mpr ⟨Nat.zero_le _, Nat.zero_le _⟩⟩

/-- Each reached body statement stays below its slice copy in both reserved components. -/
theorem copy_le {t : String} {view : RawExpr} {v : SliceView} {pre copy : List RawStmt}
    (copies : 2 ≤ u sc "#sliceCopy") (run : inlineSliceOpen t view = .ok (v, pre))
    (T : RawTy) (L j r : String)
    (hc : ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j)) copy) (mem : s ∈ sliceCopyBody v T L j r copy) :
    value (fun τ => scheme (c τ) (h τ) .leading) (.stmt s) sc ≤
      value (fun τ => scheme (c τ) (h τ) .leading) (.hoist (.call "#sliceCopy" [view])) sc ∧
    value (fun τ => scheme (u τ) (k τ) .payment) (.stmt s) sc ≤
      value (fun τ => scheme (u τ) (k τ) .payment) (.hoist (.call "#sliceCopy" [view])) sc := by
  rw [leading_eq (copy_roots hc mem), payment_eq (copy_roots hc mem)]
  constructor
  · have below := Nat.le_trans (LeadingCount.peak_le_stmtCount (c sc) s)
      (copy_count run T L j r hc s mem)
    change _ ≤ c sc "#sliceCopy" + max (count (c sc) view) 0
    simpa only [Nat.max_zero] using Nat.le_trans below (Nat.le_add_left _ (c sc "#sliceCopy"))
  · have below := SlicePayment.copyBody_cost (u := u sc) run T L j r hc s mem
    change _ ≤ u sc "#sliceCopy" + max (cost (u sc) view) 0
    omega

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceGeneratedReserve.held_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms held_le

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceGeneratedReserve.copy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms copy_le

end Solidity.ElabKnotLaws.RankClosed.SliceGeneratedReserve
