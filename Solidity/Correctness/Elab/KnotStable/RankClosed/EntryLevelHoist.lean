import Solidity.Correctness.Elab.KnotStable.RankClosed.CallTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTail
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntrySlices
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryEncodeDecode

/-!
# Where the level of the last component rises below a hoist

`CallTrailing.transfer` keeps a drop of the base `t` as one of `last C t`, where neither `refined C` nor `level`
rises. This file compares the level at the requests of a hoist. `t` is any base with
`Follows C t`; what is used of the output relation is `CallTrailing.Outputs`, or one of its fields.

* **The call tail** (`tail_level`, `tail_last`): the level does not rise at any constructor of
  `TailLexLift.TailRequest`, so `last C t` drops at each. The exception is `dispatchTree` at a name that the
  passes may write (`TryPushCodings.Written`), such as `bool8`, where it can rise: such a name
  counts nothing, but a candidate does.
* **Before the tail** (`HoistRoute`, `route_level`): it does not rise at the members, the named calls,
  `ecrecover`, `erc7201`, byte prefixes, `**`, conditionals, assignments, arrays, literals and hashes, at the
  inputs and statements of the encoders, at the statements of `#abiDecode`, and at the slices but for two cases.
  `route_last` is the transfer, from a drop of `t`, if `refined C` does not rise. `route_cost` proves that
  condition, with a drop, for all but the encoders and `#abiDecode`. At these it stays a hypothesis: their
  comparisons at the entry rank rest on the leading count (`EntryEncodeDecode.input_drops`, `decode_bounds`),
  under conditions on the charges that a raised enum can break (`EntryEncodeDecode.enum_fails`).
* `HoistRoute` leaves out **three requests**: the internal call of `abi.decode`, the read that `#sliceAt` asks for,
  and the statements that open a `#sliceRaw` (`EntrySlices.OpensRaw`). They are not
  treated here; the internal call of `abi.decode` is above it, for example.

No final rank is defined, and `Solidity.Goals.elabKernelTotal` is not proved here.
-/

namespace Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist
open Semantics ElabV2 ElabV3 ElabAgree RankPotential CallArm CallTrailing
open ElabAgree.HoistBuiltinDecreases Encodings Decode CallEntry
open ElabAgree.CallDispatchConditional (candidateCall)
open HoistCallTailDecreases (Requests Prepared Output)
open TailLexLift (TailRequest)
open TryPushCodings (Written)
open RaisedEntry (unwritten)
open FreshCallValue (refined)
open ElabCaptureProof (CaptureAtom captureAtom_cases)
export CallTrailing (level)

variable {C : Contract} {M n : Nat} {sc : ElabScope} {i : Call} {e a x : RawExpr} {f g : String}
  {args as bs : List RawExpr} {s : RawStmt} {R : RawExpr → RawExpr → Prop} {V : RawExpr → Prop}
  {t : Call → ElabScope → Nat} {res : Option (Var × PrimTy)} {w : Nat} {rn sf : Bool}

/-! ## Tallies and levels of what is written -/
private theorem list_le : tallies C M as ≤ n ↔ ∀ a ∈ as, tally C M a ≤ n := by
  induction as <;> simp_all [tallies, Nat.max_le]
private theorem mem_le (h : a ∈ as) : tally C M a ≤ tallies C M as := list_le.1 (Nat.le_refl _) a h
private theorem free (h : Written f) (n : Nat) : count f n = 0 := if_pos h
private theorem paid (h : ¬ Written f) (n : Nat) : count f n = n + 1 := if_neg h
private theorem hoist_level (e : RawExpr) : level C M (.hoist e) = 2 * tally C M e := rfl
/-- **The level of a statement** is that of its own call or expressions, or of a statement nested in it. -/
theorem stmt_le : level C M (.stmt s) ≤ n ↔
    top C M s ≤ n ∧ ∀ b ∈ s.blocks, ∀ u ∈ b, level C M (.stmt u) ≤ n := by
  have fold {l : List Nat} : l.foldr max 0 ≤ n ↔ ∀ x ∈ l, x ≤ n := by induction l <;> simp_all [Nat.max_le]
  simp only [level, fold, RawStmt.flatMapDeep_eq _ s]
  simp only [List.mem_append, List.mem_flatMap, List.mem_singleton]
  exact ⟨fun h => ⟨h _ (.inl rfl), fun b hb u hu x hx => h x (.inr ⟨b, hb, u, hu, hx⟩)⟩,
    fun h x hx => hx.elim (· ▸ h.1) fun ⟨b, hb, u, hu, hx⟩ => h.2 b hb u hu x hx⟩
private theorem leaf_le (h : s.blocks = []) : level C M (.stmt s) ≤ n ↔ top C M s ≤ n := by
  rw [stmt_le, h]; exact and_iff_left nofun
/-- Bound a statement that is written out by the tallies of its parts. -/
local macro "flat" : tactic => `(tactic| ((first | rw [leaf_le rfl] | rw [stmt_le]) <;> (simp [leaf_le, hoist_level,
  stmt_le (s := .ite _ _ _), stmt_le (s := .whileLoop _ _ _), top,
  RawStmt.blocks, RawStmt.exprs, RawLoopSpec.exprs, tally, tallies, *] <;> omega)))
private theorem lit_tally (bs : List Nat) : tally C M (.bytesLit bs) = 0 := by
  have : tallies C M (bs.map .num) = 0 := Nat.le_zero.mp (list_le.2 (by simp [tally]))
  simp only [RawExpr.bytesLit, tally, this, free (.fixed (by decide : bytesLitName ∈ TryPushCodings.fixedNames))]
private theorem names_tally (h : DispatchNames as) : tallies C M as = 0 :=
  Nat.le_zero.mp (list_le.2 fun a ha => by obtain ⟨x, rfl⟩ := h a ha; exact Nat.le_refl _)
private theorem atom_tally (h : CaptureAtom a) : tally C M a = 0 := by
  rcases captureAtom_cases a h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    first | exact lit_tally _ | rfl
private theorem bound_tally (h : ElabSliceOpen.BoundAtom a) : tally C M a = 0 := by
  unfold ElabSliceOpen.BoundAtom at h; split at h <;> first | contradiction | rfl
private theorem add_tally (a b : RawExpr) : tally C M (sliceAdd a b) ≤ max (tally C M a) (tally C M b) := by
  unfold sliceAdd; split <;> simp only [tally] <;> omega
private theorem sub_tally (a b : RawExpr) : tally C M (sliceSub a b) ≤ max (tally C M a) (tally C M b) := by
  unfold sliceSub; split <;> simp only [tally] <;> omega
/-- Words over inputs of bounded tally. -/
theorem word_le (h : Word V e) (low : ∀ v, V v → tally C M v ≤ n) : tally C M e ≤ n := by
  induction h with
  | input h => exact low _ h
  | _ => simp only [tally] at *; omega
private theorem uint8 (n : Nat) : count "uint8" n = 0 := free (.fixed (by decide)) n
theorem encoded_le (h : Encoded V s) (low : ∀ v, V v → tally C M v ≤ n) : level C M (.stmt s) ≤ 2 * n := by
  induction h with
  | word T x k h => have := word_le h low; cases k <;> simp only [AbiKind.word] <;> flat
  | memory _ _ h => have := word_le h low; flat
  | assign h h' => have := word_le h low; have := word_le h' low; flat
  | byte _ h h' => have := word_le h low; have := word_le (n := 0) (C := C) (M := M) h' nofun; have := uint8 1; flat
  | loop h _ ih =>
    have := word_le h low
    exact stmt_le.2 ⟨by simp [top, RawStmt.exprs, RawLoopSpec.exprs, tallies]; omega, by simpa [RawStmt.blocks] using ih⟩
theorem decoded_le (h : Decoded V s) (low : ∀ v, V v → tally C M v ≤ n) : level C M (.stmt s) ≤ 2 * n := by
  induction h with
  | decl _ _ h | memory _ _ h | require h => have := word_le h low; flat
  | assign h h' | sign h h' => have := word_le h low; have := word_le h' low; flat
  | allocate | revert => flat
  | loop h _ ih =>
    have := word_le h low
    exact stmt_le.2 ⟨by simp [top, RawStmt.exprs, RawLoopSpec.exprs, tallies]; omega, by simpa [RawStmt.blocks] using ih⟩
/-- **A chain of tests** is no higher than its tag, its candidates and its last branch. -/
theorem chain_le {tag : RawExpr} {dst : String} {fail : RawStmt} {cands : List (String × Nat)}
    (ht : 2 * tally C M tag ≤ n) (hf : level C M (.stmt fail) ≤ n)
    (hc : ∀ c ∈ cands, 2 * (count c.1 as.length + tallies C M as) ≤ n) :
    level C M (.stmt (CallArm.memoryChain tag dst as fail cands)) ≤ n := by
  induction cands with
  | nil => exact hf
  | cons c cs ih =>
    have := ih fun d hd => hc d (.tail _ hd); have := hc c (.head _)
    rw [CallArm.memoryChain, List.foldr_cons, ← CallArm.memoryChain]; flat
private theorem panic_le : level C M (.stmt panicRevert) ≤ n := by
  have := @lit_tally C M; unfold panicRevert; flat
private theorem revert_le : level C M (.stmt .revert) ≤ n := by flat

/-! ## The call tail -/
section Tail
variable (out : ∀ a b, R a b → tally C M b ≤ tally C M a)
include out
private theorem output_le (o : Output R a x) : tally C M x ≤ tally C M a :=
  o.elim (fun ⟨_, h⟩ => h ▸ Nat.zero_le _) (out _ _)
private theorem prepared_le (p : Prepared R as bs) : tallies C M bs ≤ tallies C M as :=
  list_le.2 fun b hb => (p b hb).elim mem_le fun ⟨_, ha, o⟩ => Nat.le_trans (output_le out o) (mem_le ha)
/-- **No request of the call tail is above the call**, but for the chain of tests of a dispatch through a name
that the passes may write. -/
theorem tail_level (r : TailRequest C R sc f args i) : level C M i ≤ level C M (.hoist (.call f args)) ∨
    Written f ∧ EntryTail.OpenTree C sc f args i := by
  have hoisted {a} (ha : a ∈ args) (h : Requests C R a i) : level C M i ≤ level C M (.hoist (.call f args)) :=
    Nat.le_trans (requests_level out h) (Nat.mul_le_mul_left 2 (Nat.le_trans (mem_le ha) (Nat.le_add_left _ _)))
  have own : level C M (.hoist (.call f args)) = 2 * (count f args.length + tallies C M args) := rfl
  have part {e h rest} (v : HoistCallTailDecreases.ValueCall C sc f args h rest)
      (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : tally C M e ≤ tallies C M args := by
    rcases v.callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | ⟨z, rfl⟩ <;>
      first | exact Nat.zero_le _ | exact mem_le (.head _) | exact mem_le (.tail _ he) | exact mem_le he
  cases r
  case conversion h => exact .inl (hoisted (.head _) h)
  case argument ha _ h => exact .inl (hoisted ha h)
  case lateCopy => left; flat
  case declaredResult p few _ =>
    left; have := prepared_le out p; have := count_mono (f := f) few; simp only [level, tally]; omega
  case valueResult => exact .inl (Nat.le_refl _)
  case structCapture hm =>
    left; rw [own]; have := mem_le (C := C) (M := M) (List.of_mem_zip hm).2; unfold StructLiterals.capture; split <;> flat
  case structWrite hs hv _ =>
    left; rw [own]
    rcases List.mem_cons.1 hs with rfl | hs
    · flat
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hs
    have hm := (List.of_mem_zip hm).2
    rcases hv with ⟨_, rfl⟩ | ⟨_, ys, rfl⟩
    · have := mem_le (C := C) (M := M) hm; flat
    · obtain ⟨y, _, eq⟩ := List.mem_map.1 hm; have : tally C M m.2 = 0 := eq ▸ rfl; flat
  case base h => left; refine Nat.le_trans (requests_level out h) ?_; simp only [hoist_level, tally, tallies]; omega
  case push h => left; have := out _ _ h; simp only [hoist_level, tally, tallies]; flat
  case redirect =>
    rename_i g rest _ _
    left; have := count_le g rest.length
    simp only [level, tally, tallies, count_self, List.length_cons]; omega
  case dispatchCapture he hs v =>
    left; rw [own]; have := part v he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl <;> flat
  case dispatchTree h rest tag dst ys cands ht len few known v =>
    refine (Classical.em (Written f)).elim (fun hf => .inr ⟨hf, .inl hf, h, rest, tag, dst, ys, cands, v, ht, len,
      few, known, rfl⟩) fun hf => .inl ?_
    rw [own]
    have := part v ht
    refine chain_le (by omega) (by split <;> first | exact panic_le | exact revert_le) fun c _ => ?_
    rw [names_tally fun a ha => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 ha; exact ⟨y, rfl⟩]
    have := count_le c.1 (ys.map RawExpr.name).length
    have : ys.length + 1 ≤ count f args.length := by
      rcases v.callee with ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩ <;> simp only [paid hf, List.length_cons] <;> omega
    simp only [List.length_map] at *; omega
end Tail
/-- **The transfer at the call tail.** `refined C` drops at every request, so no condition is left on `t`. -/
theorem tail_last (base : Follows C t) (out : Outputs C R sc) (r : TailRequest C R sc f args i)
    (closed : ¬ (Written f ∧ EntryTail.OpenTree C sc f args i)) :
    last C t i sc < last C t (.hoist (.call f args)) sc :=
  have low : refined C i sc < refined C (.hoist (.call f args)) sc := TailLexLift.boundsV2_iff_requests.mp
    (TailLexLift.boundsV2_mono out.within (RefinedPotential.refined_tailBoundsV2 C)) _ _ _ _ r
  transfer base (base _ _ _ _ low) (Nat.le_of_lt low) ((tail_level out.tally r).resolve_right closed)

/-! ## The routes of a hoist before the tail -/
private theorem opens_raw {ty : String} {rest : List RawExpr} {v : SliceView} {pre : List RawStmt}
    (opens : opensView f = true) (run : inlineSliceOpen ty e = .ok (v, pre)) (mem : s ∈ pre) :
    EntrySlices.OpensRaw (.call f (e :: rest)) s := by
  rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ run with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
  · cases mem
  · exact ⟨_, _, _, _, _, _, _, _, rfl, opens, run, mem⟩
/-- The requests of a hoist before the call tail, but for three: the internal call of `abi.decode`, the read
that `#sliceAt` asks for, and the statements that open a `#sliceRaw`. -/
inductive HoistRoute [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) : RawExpr → Call → Prop
  | member {e a} : MemberRequest C e a → HoistRoute C R e (.hoist a)
  | generated {e s} : HoistBuiltinDecreases.Generated R e s → HoistRoute C R e (.stmt s)
  | early {e a} : EarlyRequest e a → HoistRoute C R e (.hoist a)
  | bytePrefix {e s} : EarlyGenerated R e s → HoistRoute C R e (.stmt s)
  | input {e a} : EncodeInput e a → HoistRoute C R e (.hoist a)
  | encoder {e s} : EncodeGenerated R e s → HoistRoute C R e (.stmt s)
  | decoder {e s} : DecodeGenerated C R e s → HoistRoute C R e (.stmt s)
  | slice {e a} : SliceRequest R e a → (∀ view ix, e ≠ .call "#sliceAt" [view, ix]) → HoistRoute C R e (.hoist a)
  | sliced {e s} : SliceGenerated R e s → ¬ EntrySlices.OpensRaw e s → HoistRoute C R e (.stmt s)

private theorem input_tally (h : EncodeInput e a) : tally C M a ≤ tally C M e := by
  have sub {a as f} (h : a ∈ as) : tally C M a ≤ tally C M (.call f as) :=
    Nat.le_trans (mem_le h) (Nat.le_add_left _ _)
  cases h with
  | argument h => exact sub h
  | marked h => exact Nat.le_trans (sub (.head _)) (sub h)
  | member h => exact Nat.le_trans (mem_le h) (sub (a := .tuple _) (.tail _ (.head _)))
  | markedMember h =>
    exact Nat.le_trans (sub (.head _)) (Nat.le_trans (mem_le h) (sub (a := .tuple _) (.tail _ (.head _))))
  | number | functionValue => exact Nat.zero_le _
  | receiver => exact sub (a := .field _ _) (.head _)
  | signature s rest =>
    have := sub (f := "abi.encodeWithSignature") (List.mem_cons_self (a := s) (l := rest))
    simp only [tally, tallies, free (.fixed (by decide : "keccak256" ∈ TryPushCodings.fixedNames))] at *; omega
/-- The parts of an opened view, whose own call counts four. -/
private theorem open_tally {T : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
    (h : inlineSliceOpen T view = .ok (v, pre)) :
    tally C M v.off + 4 ≤ tally C M view ∧ tally C M v.len + 4 ≤ tally C M view := by
  have len := sub_tally (C := C) (M := M) v.fin v.off
  change tally C M v.len ≤ _ at len
  rcases ElabCallHeight.inlineSliceOpen_cases T view v pre h with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩
  · simp only [tally, tallies, paid (unwritten (f := "#sliceDesc") rfl (by decide)), List.length_cons, List.length_nil, Nat.reduceAdd]
    omega
  · have ⟨off, fin⟩ := ElabSliceOpen.inlineSliceOpen_raw_atoms T b i j v pre h
    have := bound_tally (C := C) (M := M) off; have := bound_tally (C := C) (M := M) fin
    simp only [tally, paid (unwritten (f := "#sliceRaw") rfl (by decide)), List.length_cons, List.length_nil, Nat.reduceAdd]; omega

private theorem coder : count "#abiDecode" 4 = 5 :=
  paid (fun h => PassCodings.coding_unwritten h (by decide)) 4
/-- **None of these requests is above the hoisted expression**, if outputs do not raise the tally. -/
theorem route_level [FreshNames] (out : ∀ a b, R a b → tally C M b ≤ tally C M a) (h : HoistRoute C R e i) :
    level C M i ≤ level C M (.hoist e) := by
  have lit := @lit_tally C M
  have paidE := paid (unwritten (f := "abi.encode") rfl (by decide))
  have paidR := paid (unwritten (f := "ecrecover") rfl (by decide))
  have byte (n) : count "uint8" n = 0 := free (.fixed (by decide)) n
  have held {a x} (h : Held R a x) : tally C M x ≤ tally C M a :=
    h.elim (out _ _) fun ⟨_, h⟩ => h ▸ Nat.zero_le _
  cases h with
  | member h =>
    refine Nat.mul_le_mul_left 2 ?_
    cases h with
    | @operand e a h =>
      cases e <;> simp only [operands, List.mem_cons, List.not_mem_nil, or_false] at h <;>
        first | (have := mem_le (C := C) (M := M) h; simp only [tally]; omega) | (simp only [tally]; grind)
    | named f ns args =>
      exact Nat.le_of_mul_le_mul_left (requests_level (C := C) (M := M) out (.named f ns args)) (by decide)
    | ecrecover args => simp only [tally, paidE, paidR]; exact Nat.le_refl _
  | input h => exact Nat.mul_le_mul_left 2 (input_tally h)
  | early h =>
    refine Nat.mul_le_mul_left 2 ?_
    cases h with
    | erc7201 a =>
      have k (n) : count "keccak256" n = 0 := free (.fixed (by decide)) n
      have u (n) : count "uint256" n = 0 := free (.primitive (.inr (.inl (by
        unfold castTy?; cases narrowTy? "uint256" <;> rfl)))) n
      simp only [erc7201Synth, tally, tallies, k, u, paidE,
        paid (unwritten (f := "erc7201") rfl (by decide)), List.length_cons, List.length_nil, Nat.reduceAdd]; omega
    | prefixWord => simp only [tally, tallies, free (.type _ _)]; omega
  | generated h =>
    cases h with
    | power hx hy body hs =>
      have := atom_tally (C := C) (M := M) hx; have := atom_tally (C := C) (M := M) hy; cases body
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl <;> flat
    | shortLeft _ _ _ h => have := out _ _ h; simp only [hoist_level, tally]; flat
    | shortRight => simp only [hoist_level, tally]; split <;> flat
    | conditional h body hs =>
      have := out _ _ h; simp only [hoist_level, tally]
      cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs <;>
        first | (rcases hs with rfl | rfl <;> flat) | (subst hs; flat)
    | assign l h kept =>
      have := out _ _ h; simp only [hoist_level, tally]
      rcases kept with rfl | kept
      · flat
      · have := atom_tally (C := C) (M := M) kept; flat
    | opAssign => simp only [hoist_level, tally]; flat
    | array hs =>
      rcases List.mem_cons.1 hs with rfl | hs
      · flat
      obtain ⟨⟨a, k⟩, ha, rfl⟩ := List.mem_map.1 hs
      have : tally C M a ≤ _ := mem_le (List.fst_mem_of_mem_zipIdx ha); simp only [hoist_level, tally]; flat
    | bytes _ hs =>
      rcases List.mem_cons.1 hs with rfl | hs
      · flat
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs; flat
    | hashBytes kind x h => have := out _ _ h; simp only [hoist_level, tally, tallies]; flat
    | recoverBytes x h =>
      have := out _ _ h; simp only [hoist_level, tally, paidE, paidR] at *; flat
    | hashWord => flat
  | bytePrefix h =>
    cases h with
    | @prefixBytes f a a' x _ h =>
      have := out _ _ h
      have : tally C M (HoistBytesPrefix.operand a) ≤ tally C M a := by
        unfold HoistBytesPrefix.operand; split <;>
          first | exact Nat.le_refl _ | (simp only [tally, tallies]; omega)
      simp only [hoist_level, tally, tallies]; flat
    | prefixStep a _ _ hs =>
      rcases List.mem_cons.1 hs with rfl | hs
      · flat
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs
      unfold HoistBytesPrefix.step; flat
  | encoder h =>
    obtain ⟨_, h⟩ := h
    refine encoded_le h fun v hv => ?_
    cases hv with
    | literal h _ => exact input_tally h
    | hoisted h r => exact Nat.le_trans (out _ _ r) (input_tally h)
    | name => exact Nat.zero_le _
  | decoder h =>
    obtain ⟨b, T, k, m, rfl, ⟨x, b', hb, rfl⟩ | h⟩ := generated_decoded h
    · have := out _ _ hb; simp only [hoist_level, tally, tallies]; flat
    · refine decoded_le h fun v hv => ?_
      simp only [tally, tallies, abiDecodeName, List.length_cons, List.length_nil, Nat.reduceAdd, coder]
      rcases hv with ⟨base, o, L, rfl, rfl | rfl⟩ | ⟨g, x, rfl⟩
      · simp only [tally, tallies]; omega
      · simp only [tally, tallies]; omega
      · have := count_le g 1; simp only [tally, tallies, List.length_cons, List.length_nil, Nat.reduceAdd]; omega
  | slice h other =>
    refine Nat.mul_le_mul_left 2 ?_
    cases h with
    | shifted n hb hi => have := held hb; have := held hi; simp only [tally, tallies]; omega
    | offset off len ix past h =>
      have := add_tally (C := C) (M := M) off
      rcases h with ⟨n, rfl⟩ | ⟨x, rfl⟩
      · have := this (.num n); simp only [tally, tallies] at *; omega
      · have := this (.name x); simp only [tally, tallies] at *; omega
    | element ix h => exact absurd rfl (other _ _)
    | length h => have := (open_tally (C := C) (M := M) h).2; simp only [tally, tallies]; omega
    | decode rest h =>
      have := open_tally (C := C) (M := M) h
      have := count_le sliceViewName 3
      simp only [tally, tallies, paid (unwritten (f := "abi.decode") rfl (by decide)),
        paid (unwritten (f := "#sliceDecode") rfl (by decide)), List.length_cons, List.length_nil, Nat.reduceAdd]
      omega
  | sliced h closed =>
    cases h with
    | held off len past x h => have := out _ _ h; simp only [hoist_level, tally, tallies]; flat
    | prelude rest opens run mem => exact absurd (opens_raw opens run mem) closed
    | @copy T view v pre cp s U L j r run hc hs =>
      have := open_tally (C := C) (M := M) run
      have := add_tally (C := C) (M := M) v.off (.name j)
      simp only [hoist_level, tally, tallies] at *
      simp only [sliceCopyBody, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · flat
      · flat
      · flat
      · cases hc <;> flat
/-- **The transfer before the tail**: a drop of `t` is kept where `refined C` does not rise. -/
theorem route_last [FreshNames] (base : Follows C t) (out : Outputs C R sc) (h : HoistRoute C R e i)
    (low : t i sc < t (.hoist e) sc) (cost : refined C i sc ≤ refined C (.hoist e) sc) :
    last C t i sc < last C t (.hoist e) sc :=
  transfer base low cost (route_level out.tally h)
/-- **That condition holds, with a drop**, but at an encoder and at the statements of `#abiDecode`. -/
theorem route_cost [FreshNames] (within : ∀ a b, R a b → Within C a b) (h : HoistRoute C R e i) :
    refined C i sc < refined C (.hoist e) sc ∨ (∃ a, i = .hoist a ∧ EncodeInput e a) ∨
      ∃ s, i = .stmt s ∧ (EncodeGenerated R e s ∨ DecodeGenerated C R e s) := by
  have tr := EntrySlices.transfers_of_refined (C := C) (R := R) fun _ _ _ low => low
  cases h with
  | member h => exact .inl ((RefinedPotential.refined_bounds C).request _ _ _ h)
  | generated h => exact .inl ((RefinedPotential.refined_bounds C).statement _ _ _ (LexLift.generated_mono within _ _ h))
  | early h => exact .inl ((RefinedPotential.refined_early C).request _ _ _ h)
  | bytePrefix h => exact .inl ((RefinedPotential.refined_early C).statement _ _ _ (LexLift.earlyGenerated_mono within _ _ h))
  | input h => exact .inr (.inl ⟨_, rfl, h⟩)
  | encoder h => exact .inr (.inr ⟨_, rfl, .inl h⟩)
  | decoder h => exact .inr (.inr ⟨_, rfl, .inr h⟩)
  | slice h => exact .inl (tr.request _ _ _ h (SliceCodings.request_strict within h))
  | sliced h closed =>
    cases h with
    | held off len past x h =>
      exact .inl (tr.statement _ _ _ (.held off len past x h) (SliceDecodeCosts.sliceIndex_held x (within _ _ h)))
    | copy T L j r run hc hs => exact .inl (EntrySlices.copy_last tr T run hc hs)
    | prelude rest opens run mem => exact absurd (opens_raw opens run mem) closed


/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.tail_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tail_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.route_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms route_level
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.route_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms route_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.route_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms route_cost
end Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist
