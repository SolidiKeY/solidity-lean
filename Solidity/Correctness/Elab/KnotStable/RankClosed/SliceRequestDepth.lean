import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLastComponent
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceOpenBoundsV2

/-!
# Depth at the slice request readers

The shifted byte index, offset, length and decode requests do not raise
`EntryLastComponent.level`. The shifted request assumes that hoist outputs
do not raise depth. Successful raw openings supply zero-depth bounds from
the final two bindings; descriptor openings retain the depths of their bounds.
The decode transfer carries the entire argument tail.
-/

namespace Solidity.ElabKnotLaws.RankClosed.SliceRequestDepth
open Semantics ElabV2 ElabAgree.HoistBuiltinDecreases
open EntryLastComponent
open ElabSliceOpen (bindBound bindBound_eq openWith inlineSliceOpen_raw_eq)
open SliceOpenBoundsV2 (Runs)
open StatementLexLift (Stays)

variable {R : RawExpr → RawExpr → Prop} {e a : RawExpr}
  {t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}

private theorem slice_tolls (p : Nat × Nat) :
    toll "#bytesIndex" p = p ∧ toll "#sliceIndex" p = p ∧
    toll "#sliceDesc" p = p ∧ toll "#sliceLength" p = p ∧
    toll "#sliceDecode" p = p ∧ toll sliceViewName p = p ∧
    toll "abi.decode" p = p := by
  have plain (f : String) (hb : f.data.take "bytes".length ≠ "bytes".data)
      (hp : f.data.take "#bytesPrefix".length ≠ "#bytesPrefix".data)
      (hn : (f == callValueName) = false) (he : encoder f = false) : toll f p = p := by
    have starts := Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit
    have bytes : f.startsWith "bytes" = false := (starts f.data "bytes").trans (decide_eq_false hb)
    have prefixed : f.startsWith "#bytesPrefix" = false :=
      (starts f.data "#bytesPrefix").trans (decide_eq_false hp)
    have count : counted f = false := by simp [counted, bytesTy?, bytes, prefixed, hn]
    simp only [toll, count, he, Bool.false_eq_true, if_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact plain _ (by decide) (by decide) (by decide) (by decide)

private theorem held_depth (out : Shallow R) {a b : RawExpr} (h : Held R a b) :
    Le (depth b) (depth a) := by
  rcases h with h | ⟨x, rfl⟩
  · exact out _ _ h
  · exact le_iff.2 fun B => by
      rw [depth, enc_zero]
      exact Nat.zero_le _

/-- The arithmetic requested by `#bytesIndex` uses only the captured base and index. -/
theorem shifted_level {b b' i i' : RawExpr} (n : Nat) (out : Shallow R)
    (hb : Held R b b') (hi : Held R i i') :
    Le (level (.hoist (.binop .mod (.binop .shr b'
      (.binop .mulW (.num 8) (.binop .subW (.num (n - 1)) i'))) (.num 256))))
      (level (.hoist (.call "#bytesIndex" [b, i, .num n]))) := by
  refine le_iff.2 fun B => ?_
  have hb' := le_iff.1 (held_depth out hb) B
  have hi' := le_iff.1 (held_depth out hi) B
  simp only [level, depth, depths, step, id, slice_tolls, sup_zero, zero_sup, enc_sup]
  omega

/-- The offset reader adds only a literal or held index name to the original offset. -/
theorem offset_level (off len ix past : RawExpr) {xv : RawExpr}
    (h : (∃ n, xv = .num n) ∨ ∃ x, xv = .name x) :
    Le (level (.hoist (sliceAdd off xv))) (level (.hoist (.call "#sliceIndex" [off, len, ix, past]))) := by
  have atom : depth xv = (0, 0) := by
    rcases h with ⟨n, rfl⟩ | ⟨x, rfl⟩ <;> rfl
  refine le_iff.2 fun B => ?_
  have off_le := depth_mem (B := B) (List.mem_cons_self (a := off) (l := [len, ix, past]))
  apply Nat.le_trans _ (by simpa only [level, depth, slice_tolls] using off_le)
  change enc B (depth (sliceAdd off xv)) ≤ enc B (depth off)
  unfold sliceAdd
  split <;> simp only [depth, atom, step, id, sup_zero, enc_zero, Nat.le_refl]

private theorem sub_depth (B : Nat) (fin off : RawExpr) :
    enc B (depth (sliceSub fin off)) ≤ max (enc B (depth fin)) (enc B (depth off)) := by
  unfold sliceSub
  split
  · exact Nat.le_max_left _ _
  · rw [depth, enc_zero]
    exact Nat.zero_le _
  · simp only [depth, step, id, enc_sup, Nat.le_refl]

-- The policy can retain a field of a name only when that field is length.
private theorem bound_depth (t base suffix : String) (x : RawExpr) (ss : Array RawStmt) :
    depth (bindBound t base suffix x ss).1 = (0, 0) := by
  rw [bindBound_eq]
  split <;> (try split) <;> first | rfl | contradiction

private def ViewZero : Option SliceView → Prop
  | none => True
  | some v => depth v.off = (0, 0) ∧ depth v.fin = (0, 0)

private theorem runs_any {α β : Type} {x : SliceM α} {f : α → SliceM β} {P : β → Prop}
    (h : ∀ a, Runs (fun _ => True) (f a) P) : Runs (fun _ => True) (x >>= f) P :=
  Runs.bind (P := fun _ => True) (fun _ _ _ => ⟨trivial, trivial⟩) (fun a _ => h a)

private theorem openWith_zero (t : String) (b i j : RawExpr) :
    Runs (fun _ => True) (openWith sliceOpen sliceNode t b i j) ViewZero := by
  unfold openWith
  extract_lets t toEnd body
  have finish (outer : SliceView) : Runs (fun _ => True) (body outer) ViewZero := by
    dsimp -zeta -zetaHave only [body]
    apply runs_any
    intro start
    apply runs_any
    intro stop
    apply runs_any
    intro ignored
    exact Runs.pure ⟨bound_depth .., bound_depth ..⟩
  clear_value body
  have refused : Runs (fun _ => True) (pure none) ViewZero := Runs.pure True.intro
  repeat' first
    | with_reducible exact finish _
    | with_reducible exact refused
    | (with_reducible apply runs_any; intro value)
    | split

private theorem raw_bounds_zero {b i j : RawExpr}
    (h : inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre)) :
    depth v.off = (0, 0) ∧ depth v.fin = (0, 0) := by
  rw [inlineSliceOpen_raw_eq] at h
  have hz := (openWith_zero t b i j (false, false) ([], [], 0, #[]) trivial).2
  simp only [StateT.run', StateT.run, Functor.map, StateT.map] at h
  generalize openWith sliceOpen sliceNode t b i j (false, false) ([], [], 0, #[]) = result at h hz
  rcases result with ⟨⟨opened, flags⟩, views, origins, counter, stmts⟩
  cases opened with
  | none => cases h
  | some w =>
    cases h
    exact hz

/-- The offset and length from either successful opener fit within the input view's depth. -/
theorem opened_depths (B : Nat) (h : inlineSliceOpen t view = .ok (v, pre)) :
    enc B (depth v.off) ≤ enc B (depth view) ∧ enc B (depth v.len) ≤ enc B (depth view) := by
  have len := sub_depth B v.fin v.off
  change enc B (depth v.len) ≤ _ at len
  rcases ElabCallHeight.inlineSliceOpen_cases t view v pre h with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩
  · simp only [depth, depths, slice_tolls, zero_sup, sup_zero, enc_sup]
    exact ⟨Nat.le_max_left .., by omega⟩
  · obtain ⟨off, fin⟩ := raw_bounds_zero h
    simp only [off, fin, enc_zero, Nat.max_self] at len ⊢
    exact ⟨Nat.zero_le _, Nat.le_trans len (Nat.zero_le _)⟩

/-- The length reader returns the opened view's length. -/
theorem length_level (h : inlineSliceOpen t view = .ok (v, pre)) :
    Le (level (.hoist v.len)) (level (.hoist (.call "#sliceLength" [view]))) := by
  refine le_iff.2 fun B => ?_
  simpa only [level, depth, depths, slice_tolls, sup_zero] using (opened_depths B h).2

/-- The decode reader replaces only the view operand with the opened descriptor. -/
theorem decode_level (rest : List RawExpr) (h : inlineSliceOpen t view = .ok (v, pre)) :
    Le (level (.hoist (.call "abi.decode" (.call sliceViewName [.name v.base, v.off, v.len] :: rest))))
      (level (.hoist (.call "#sliceDecode" (view :: rest)))) := by
  refine le_iff.2 fun B => ?_
  obtain ⟨off, len⟩ := opened_depths B h
  simp only [level, depth, depths, slice_tolls, zero_sup, sup_zero, enc_sup]
  omega

/-- The four readers transfer the base drop when the earlier components stay.
The element reader has its own transfer. -/
theorem request_keeps {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α}
    {q : Call → ElabScope → Nat} {sc sc' : ElabScope}
    (out : Shallow R) (h : SliceRequest R e a) (other : ∀ view ix, e ≠ .call "#sliceAt" [view, ix])
    (stay : Stays d (.hoist a) sc' (d (.hoist e) sc)) (low : q (.hoist a) sc' < q (.hoist e) sc) :
    WellFoundedRelation.rel (closing d q (.hoist a) sc') (closing d q (.hoist e) sc) := by
  refine keeps stay ?_ low
  cases h with
  | shifted n hb hi => exact shifted_level n out hb hi
  | offset off len ix past h => exact offset_level off len ix past h
  | element ix h => exact (other _ ix rfl).elim
  | length h => exact length_level h
  | decode rest h => exact decode_level rest h

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceRequestDepth.opened_depths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms opened_depths
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceRequestDepth.request_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms request_keeps

end Solidity.ElabKnotLaws.RankClosed.SliceRequestDepth
