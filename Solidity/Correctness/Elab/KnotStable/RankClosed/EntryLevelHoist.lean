import Solidity.Correctness.Elab.KnotStable.RankClosed.CallTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTail
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntrySlices
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryEncodeDecode
import Solidity.Correctness.Elab.KnotStable.RankClosed.NestedCallValueOutside
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedDeclaredCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceOpenBoundsV2

/-!
# Where the level of the last component rises below a hoist

`CallTrailing.transfer` keeps a drop of the base `t` as one of `last C t`, where neither `refined C` nor `level`
rises. This file compares the level at the requests of a hoist and of a call-return request. `t` is any base with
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
  for undeclared names and under conditions on the charges; a raised enum can break the decoder's (`enum_fails`).
* `HoistRoute` leaves out **three requests**: the internal call of `abi.decode`, the read that `#sliceAt` asks for,
  and the statements that open a `#sliceRaw` (`EntrySlices.OpensRaw`).
* **Call-return requests**: no call of `#callValue(h, rest…)` is above it, undeclared (`reached_level`) or declared
  (`declared_level`), so `last C t` drops at each, from a parent that enters no body (`callValue_last`). For another
  name `f` the level does not rise at any shape of `NestedOrdinaryOutside.Shapes` that is not `Open`
  (`ordinary_level`), and `last C t` drops there if `f` is undeclared and the parent is no constructor
  (`ordinary_last`). `Open` has the candidate that is called for no result, if the arguments count nothing and the
  passes do not write its name; and, where they may write `f`, a candidate or chain of tests above the arguments.
  The statements of an entered body are not treated: there the scope pays (`callBody_cut_agree`).

**Where the level does rise.** "Raised" is `RaisedEntry.Raised`, which an undeclared name is, but for the names of
`Written` and `#sliceV`.

| request | the rise | the entry rank with `last C t` |
|---|---|---|
| `#abiDecode` of `abi.decode(x, T)` | by four (`decode_rises`) | no drop if both names are raised and no charge is above its reserve (`decode_fails`); an earlier drop if only `abi.decode` is, and `#abiDecode` costs less than the reserve (`decode_leads`); otherwise open |
| the read of `#sliceAt(view, ix)` | iff the tally of `view` is below that of `ix` plus two (`element_level`) | where it does not rise, `last C t` drops (`element_last`); where it does, no drop if `#sliceAt` and `#sliceIndex` are raised, no charge is above its reserve and `ix` costs at least as much as `view`, by weight and by each potential (`element_fails`); otherwise open |
| a candidate `g` for no result | by one, if `f` and `g` are not `Written` and the arguments of `f` count nothing (`candidate_rises`) | an earlier drop if `f` is raised, `g` is not and costs less than the reserve (`candidate_leads`); otherwise open |
| a chain of tests of `bool8()`, with a candidate `go` | from zero (`tree_fails`), also against `.callRet` | no drop for charges that are zero at `bool8` |
| an opening of `#sliceRaw` | at `nested`, for the total opener (`raw_rises`) | not compared here; the count of opened slices, put ahead, drops at an opening if its charges meet `EntryRawPrelude.Opens`, which charges `#sliceRaw`, and the two openers agree (`EntryRawPrelude.prelude_below`) |

By `rises` a rise of the level is one of `last C t`, unless the parent costs far more than the request. So
`last C t` itself rises in the first row, at `element_fails` and at `tree_fails`, and the residual obligation is that
a component before it drops there. The same is left where the table says open, and at the other candidates and chains of `Open` below a name of `Written`.

**Changes that might avoid it**, not examined here: a `count` with two more at `abi.decode`, `#sliceDecode` and
`#sliceAt` for the first two rows; for the next two, a level read above a floor that such a candidate costs, as
`EntryResidual.comp` reads the leading charge. For the last row, the count of opened slices, under the two
conditions in the table.

That production reaches the instances of the table is not proved. `raw_rises` is about `inlineSliceOpenV2`, as the
kernel cannot run `inlineSliceOpen`.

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
/-- **The transfer at the call tail**, but for the chain of tests at a name that the passes may write (`closed`).
`refined C` drops at every request, so `t` needs only `Follows C t`. -/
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

/-! ## The calls that a call-return request reaches -/
section Result
open NestedCallValueOutside (ReachedClauses parent)
open NestedCallLift (CallValueClauses)
open NestedOrdinaryOutside (Shapes)
variable [FreshNames] {h : RawExpr} {rest : List RawExpr} {u c rn' : Bool}
omit [FreshNames] in
private theorem held_tally (he : Operand args a) : tally C M a ≤ tallies C M args :=
  he.elim mem_le fun ⟨_, h⟩ => h ▸ Nat.zero_le _
omit [FreshNames] in
private theorem capture_le (hs : Capture (Operand args) s) : level C M (.stmt s) ≤ 2 * tallies C M args := by
  obtain ⟨a, T, y, he, rfl | rfl | rfl⟩ := hs <;> have := held_tally (C := C) (M := M) he <;> flat
omit [FreshNames] in
private theorem external_le (hs : GeneratedExtCall a g as s) (ha : tally C M a ≤ n) (has : tallies C M as ≤ n) :
    level C M (.stmt s) ≤ 2 * n := by cases hs <;> flat
omit [FreshNames] in
private theorem selector_le {r sl : String} {k : Nat} (hs : SelectorChain r sl as k s) (has : tallies C M as ≤ n) :
    level C M (.stmt s) ≤ 2 * n := by
  induction hs with
  | other h => exact external_le h (Nat.zero_le _) (by simp only [tallies, tally]; omega)
  | test _ _ _ h ih => have := external_le (C := C) (M := M) h (Nat.zero_le _) has; flat
omit [FreshNames] in
private theorem own (res : Option (Var × PrimTy)) : level C M (.callRet callValueName (h :: rest) res w u c rn sf) =
    2 * (rest.length + 2 + tallies C M (h :: rest)) := by simp only [level, tally, count_self, List.length_cons]
omit [FreshNames] in
private theorem member_le {r r' : RawExpr} (eq : h = .field r g) (hr : r' = r ∨ r' = .env .selfAddress)
    (hs : GeneratedExtCall r' g rest s) : level C M (.stmt s) ≤ 2 * tallies C M (h :: rest) := by
  subst eq; refine external_le hs ?_ (by simp only [tallies]; omega)
  rcases hr with rfl | rfl <;> simp only [tallies, tally] <;> omega
omit [FreshNames] in
private theorem names_chain {tag : RawExpr} {dst : String} {fail : RawStmt} {cands : List (String × Nat)}
    (ht : Operand args tag) (hn : DispatchNames as) (few : as.length + 1 ≤ n) (hf : fail = .revert ∨ fail = panicRevert) :
    level C M (.stmt (CallArm.memoryChain tag dst as fail cands)) ≤ 2 * (n + tallies C M args) := by
  have := held_tally (C := C) (M := M) ht
  refine chain_le (by omega) (by rcases hf with rfl | rfl <;> first | exact panic_le | exact revert_le) fun c _ => ?_
  have := count_le c.1 as.length; rw [names_tally hn]; omega
/-- **No call of a dispatch through `#callValue` is above it**: here the calls of an undeclared `#callValue`, -/
theorem reached_level : ReachedClauses C sc h rest res w rn fun i =>
    level C M i ≤ level C M (.callRet callValueName (h :: rest) res w u c rn' sf) where
  capture _ _ s _ hs := by rw [own]; have := capture_le (C := C) (M := M) hs; omega
  destination _ _ := by rw [own]; flat
  memoryChain d _ ht hn len _ := by
    rw [own]; exact names_chain ht hn (by omega) (by unfold memoryFail; split <;> simp)
  named g _ _ := by rw [own]; have := count_le g rest.length; simp only [level, tally, tallies]; omega
  callee _ _ _ _ _ _ := by
    rw [own]; exact Nat.le_trans (capture_le (args := h :: rest) ⟨h, _, _, .inl (.head _), .inl rfl⟩) (by omega)
  member _ _ _ _ _ _ _ eq hr hs := by rw [own]; have := member_le (C := C) (M := M) eq hr hs; omega
  captured _ _ _ _ := candidate_level _ h rest rest (Nat.le_refl _) (Nat.le_refl _) _ _ _ _ _ _ _
  clash _ _ _ := candidate_level _ h rest rest (Nat.le_refl _) (Nat.le_refl _) _ _ _ _ _ _ _
/-- and here the calls of a declared one. -/
theorem declared_level : CallValueClauses C sc h rest res w rn fun i =>
    level C M i ≤ level C M (.callRet callValueName (h :: rest) res w u c rn' sf) where
  named g _ := by rw [own]; have := count_le g rest.length; simp only [level, tally, tallies]; omega
  callee ty y := by
    rw [own]; exact Nat.le_trans (capture_le (args := h :: rest) ⟨h, _, _, .inl (.head _), .inl rfl⟩) (by omega)
  captured _ := candidate_level _ h rest rest (Nat.le_refl _) (Nat.le_refl _) _ _ _ _ _ _ _
  member _ _ _ _ eq hr hs := by rw [own]; have := member_le (C := C) (M := M) eq hr hs; omega
  capture _ _ hs := by rw [own]; have := capture_le (C := C) (M := M) hs; omega
  destination _ _ _ := by rw [own]; flat
  memoryChain _ _ _ _ _ _ ht hn len _ _ hf := by rw [own]; exact names_chain ht hn (by omega) hf
/-- **The transfer at `#callValue`**, from a parent that is no constructor and has no targets. There is no condition
on the cost: `refined C` drops at each of these calls. -/
theorem callValue_last (base : Follows C t) :
    (FreshCallValue.Undeclared sc → ReachedClauses C sc h rest res w rn fun i =>
      last C t i sc < last C t (parent h rest res w rn sf) sc) ∧
    (sc.funs.all (·.1 != callValueName) = false → CallValueClauses C sc h rest res w rn fun i =>
      last C t i sc < last C t (parent h rest res w rn sf) sc) :=
  have keep {i} (lev : level C (params sc) i ≤ level C (params sc) (parent h rest res w rn sf))
      (low : refined C i sc < refined C (parent h rest res w rn sf) sc) := transfer base (base _ _ _ _ low) (Nat.le_of_lt low) lev
  ⟨fun free => reached_level.map₂ (NestedCallValueOutside.clauses_of_keeps (sf := sf) (FreshCallValue.refined_keeps C)
      (fun _ => FreshCallValue.refined_pays C) free) fun _ => keep,
    fun known => .map₂ (fun _ => keep) declared_level (NestedCallLift.callValueBounds_iff_clauses.mp
      (RaisedDeclaredCallValue.refined_bounds known h rest res w rn sf))⟩
/-- The statements of a dispatch through `f` that are above it: a candidate whose name the passes do not write,
called for no result where the arguments count nothing, and, at a name that the passes may write, a candidate or chain of tests above the arguments. -/
def Open (C : Contract) (M : Nat) (sc : ElabScope) (f : String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (i : Call) : Prop :=
  (tallies C M args = 0 ∧ res = none ∧ ∃ g as, ¬ Written g ∧ i = .stmt (candidateCall none as g)) ∨
    Written f ∧ 2 * tallies C M args < level C M i ∧ ((∃ g as, i = .stmt (candidateCall res as g)) ∨
      ∃ tag dst as cands, i = .stmt (CallArm.memoryChain tag dst as (memoryFail sc) cands))
/-- **No other statement of a dispatch through `f` is above it.** -/
theorem ordinary_level : Shapes C sc f args res fun i =>
    level C M i ≤ level C M (.callRet f args res w u c rn sf) ∨ Open C M sc f args res i := by
  have own : level C M (.callRet f args res w u c rn sf) = 2 * (count f args.length + tallies C M args) := rfl
  rw [own]
  refine ⟨fun s hs => ?_, fun _ _ => ?_, fun tag dst as cands ht hn few _ => ?_, fun _ g as _ hn len => ?_,
    fun _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ r sl as n s ha _ _ hs => ?_⟩
  · have := capture_le (C := C) (M := M) hs; omega
  · left; flat
  · refine (Classical.em (Written f)).elim (fun hf => (Nat.lt_or_ge _ _).elim
      (fun up => .inr (.inr ⟨hf, up, .inr ⟨_, _, _, _, rfl⟩⟩)) fun le => .inl (by rw [free hf]; omega)) fun hf => .inl ?_
    rw [paid hf]; exact names_chain ht hn (by omega) (by unfold memoryFail; split <;> simp)
  · refine (Classical.em (Written f)).elim (fun hf => (Nat.lt_or_ge _ _).elim
      (fun up => .inr (.inr ⟨hf, up, .inl ⟨_, _, rfl⟩⟩)) fun le => .inl (by rw [free hf]; omega)) fun hf => ?_
    have none := names_tally (C := C) (M := M) hn; have le := count_le g args.length
    rw [paid hf]
    rcases res with _ | ⟨x, q⟩
    · by_cases rise : tallies C M args = 0 ∧ ¬ Written g
      · exact .inr (.inl ⟨rise.1, rfl, g, as, rise.2, rfl⟩)
      · left; change level C M (.stmt (.call _ as)) ≤ _
        rw [level_call]; simp only [called, tally, none, len]
        by_cases hg : Written g
        · rw [free hg]; omega
        · have : tallies C M args ≠ 0 := fun h => rise ⟨h, hg⟩
          omega
    · left; unfold candidateCall; flat
  · left; flat
  · left; flat
  · have : count "address" 1 = 0 := free (.primitive (by simp)) 1
    left; flat
  · have := selector_le (C := C) (M := M) hs (list_le.2 fun a h => held_tally (ha a h)); omega
/-- **The transfer there**, for an undeclared `f` and a parent that is no constructor. -/
theorem ordinary_last (base : Follows C t) (free : RankCompose.Outside sc f false) :
    Shapes C sc f args res fun i => last C t i sc < last C t (.callRet f args res w u false rn sf) sc ∨
      Open C (params sc) sc f args res i := by
  have room := room_outside (C := C) free args
  have low : Shapes C sc f args res fun i => potential C i sc < potential C (.callRet f args res w u false rn sf) sc :=
    ⟨fun _ hs => capture room hs, destination room, fun _ dst _ _ ht hn _ hc => RankClosed.memoryChain room dst ht hn
        hc.1 hc.2 (by unfold memoryFail; split <;> simp), fun _ _ _ hg hn _ => candidate room res hg hn,
      fun _ => address room f, fun _ T y a => selector room f a T y, fun _ T y a => receiver room a T y,
      fun _ _ _ _ _ _ ha _ hl hs => selectorChain room ha hl hs⟩
  refine (ordinary_level (M := params sc) (w := w) (u := u) (c := false) (rn := rn) (sf := sf)).map₂ low
    fun i lev low => lev.imp_left fun lev => ?_
  have low := RefinedPotential.transfer (fun ⟨_, _, e⟩ => by simp_all) low
  exact transfer base (base _ _ _ _ low) (Nat.le_of_lt low) lev
/-- **At the first of these the level does rise**, by one, if the passes write neither `f` nor `g`; -/
theorem candidate_rises (hf : ¬ Written f) (hg : ¬ Written g) (hs : tallies C M args = 0) (hn : DispatchNames as)
    (len : as.length = args.length) : level C M (.stmt (candidateCall none as g)) =
      level C M (.callRet f args none w u c rn sf) + 1 := by
  have := names_tally (C := C) (M := M) hn
  show level C M (.stmt (.call _ as)) = 2 * _ + 1
  simp [level_call, called, tally, paid hf, paid hg, *]
/-- **there an earlier component drops**, if `f` is raised, `g` is not and the charge of `g` is below the reserve. -/
theorem candidate_leads {r : Nat} {b : ElabScope → String → Nat} {p : DispatchReserve.Part}
    (hf : RaisedEntry.Raised sc f) (hg : ¬ RaisedEntry.Raised sc g) (calm : b sc g < r) (hn : DispatchNames as) :
    DispatchReserve.value (RaisedEntry.entry r b p) (.stmt (candidateCall none as g)) sc <
      DispatchReserve.value (RaisedEntry.entry r b p) (.callRet f args none w u c rn sf) sc := by
  have light : DispatchReserve.Light (RaisedEntry.entry r b p sc) := DispatchReserve.scheme_light ..
  have none : exprPotentials (RaisedEntry.entry r b p sc).w as ≤ 0 := potentials_le _ _ _ fun a ha => by
    obtain ⟨y, rfl⟩ := hn a ha; exact Nat.le_of_eq light.atom
  rw [DispatchReserve.candidate_value light]
  simp only [DispatchReserve.value, RaisedEntry.entry, DispatchReserve.scheme_call,
    DispatchReserve.charge, if_pos hf, if_neg hg, Option.isSome_none, Bool.false_eq_true, if_false] at *
  omega
end Result

/-! ## Where the level rises -/
/-- **A rise of the level is one of `last C t`**, unless the parent `j` costs far more than the request (`grown`). -/
theorem rises {i j : Call} (base : Follows C t) (up : level C (params sc) j < level C (params sc) i)
    (near : refined C j sc ≤ grown C (level C (params sc) j) (refined C i sc)) : last C t j sc < last C t i sc := by
  have high (n) : 4 * (n + 1) ≤ refined C (.hoist (tower n)) { funs := [] } := by
    have w : n + 1 ≤ weight C (tower n) := by
      induction n <;> simp only [tower, Nat.repeat, weight] at * <;> omega
    cases n <;> simp only [refined, tower, Nat.repeat, hoistCost] at w ⊢ <;> omega
  have := base j (.hoist (tower (grown C (level C (params sc) j) (refined C i sc)))) sc { funs := [] }
    (Nat.lt_of_le_of_lt near (Nat.lt_of_lt_of_le (by omega) (high _)))
  have := charge_mono base (Nat.le_refl (level C (params sc) j)) near
  have : CallTrailing.charge C t (level C (params sc) j + 1) (refined C i sc) ≤
      CallTrailing.charge C t (level C (params sc) i) (refined C i sc) :=
    charge_mono base up (Nat.le_refl _)
  unfold last; rw [CallTrailing.charge] at this; omega
/-- So it is where the parent costs at most nine units more than the request. -/
theorem near_rises {i j : Call} (base : Follows C t) (up : level C (params sc) j < level C (params sc) i)
    (near : potential C j sc ≤ 9 * unit C + 9 + potential C i sc) : last C t j sc < last C t i sc := by
  refine rises base up ?_
  have := RefinedPotential.refined_eq (C := C) i sc; have := RefinedPotential.refined_eq (C := C) j sc
  have a := Nat.mul_le_mul_left (3 * unit C + 28 + level C (params sc) j)
    (show 18 ≤ 2112 * (refined C i sc + 18) by omega)
  have b := Nat.mul_le_mul_right (2112 * (refined C i sc + 18))
    (show 28 ≤ 3 * unit C + 28 + level C (params sc) j by omega)
  unfold grown; omega

section Entry
variable {r r' : Nat} {b b' : ElabScope → String → Nat} {p : DispatchReserve.Part}
/-- The rank of the entry route, with `last C t` as its last component. -/
noncomputable abbrev entryRank (C : Contract) (t : Call → ElabScope → Nat) (r r' : Nat)
    (b b' : ElabScope → String → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  EntryTail.rank (RaisedEntry.entry r b .leading) (RaisedEntry.entry r' b' .payment) (last C t)
private theorem no_drop {i j : Call} (up : last C t j sc < last C t i sc)
    (first : DispatchReserve.value (RaisedEntry.entry r b .leading) j sc ≤ DispatchReserve.value (RaisedEntry.entry r b .leading) i sc)
    (second : DispatchReserve.value (RaisedEntry.entry r' b' .payment) j sc ≤ DispatchReserve.value (RaisedEntry.entry r' b' .payment) i sc) :
    ¬ WellFoundedRelation.rel (entryRank C t r r' b b' i sc) (entryRank C t r r' b b' j sc) := fun low => by
  rcases StatementLexLift.rel_iff.mp low with low | ⟨_, low⟩
  · rcases StatementLexLift.rel_iff.mp low with low | ⟨_, low⟩ <;> exact Nat.not_lt.mpr ‹_› low
  · exact Nat.lt_asymm up low
private theorem call_value : DispatchReserve.value (RaisedEntry.entry r b p) (.hoist (.call f args)) sc =
    DispatchReserve.charge (RaisedEntry.Raised sc) r (b sc) f + exprPotentials (RaisedEntry.entry r b p sc).w args := by
  simp only [DispatchReserve.value, exprPotential, RaisedEntry.entry, DispatchReserve.scheme_call]

/-- **`abi.decode(x, T)` is below its one request** by four levels, so `last C t` rises at it. -/
theorem decode_rises (base : Follows C t) (h : Decode.DecodeRequest C e a) :
    level C M (.hoist a) = level C M (.hoist e) + 4 ∧ last C t (.hoist e) sc < last C t (.hoist a) sc := by
  cases h with
  | internal x T _ =>
    generalize decodeHeadWords C T = k
    have lev (M) : level C M (.hoist (.call abiDecodeName [x, T, .num 0, .num k])) =
        level C M (.hoist (.call "abi.decode" [x, T])) + 4 := by
      simp only [level, tally, tallies, abiDecodeName, List.length_cons, List.length_nil, Nat.reduceAdd, coder,
        paid (unwritten (f := "abi.decode") rfl (by decide))]; omega
    have := lev (params sc)
    refine ⟨lev M, near_rises base (by omega) ?_⟩
    simp only [potential]
    rw [SliceDecodeCosts.call_cost (k := 2) rfl (by decide) (by decide) (by decide),
      SliceDecodeCosts.call_cost (k := 1) rfl (by decide) (by decide) (by decide)]
    simp only [weights]; omega
/-- **The rank with `last C t` does not drop there** if both names are raised and no charge is above its reserve
(`low`): then neither earlier component drops. A charge of `abi.decode` above the reserve can make one drop. -/
theorem decode_fails (base : Follows C t) (h : Decode.DecodeRequest C e a) (hr : RaisedEntry.Raised sc abiDecodeName)
    (hd : RaisedEntry.Raised sc "abi.decode") (low : ∀ f, b sc f ≤ r ∧ b' sc f ≤ r') :
    ¬ WellFoundedRelation.rel (entryRank C t r r' b b' (.hoist a) sc) (entryRank C t r r' b b' (.hoist e) sc) := by
  refine no_drop (decode_rises (M := 0) base h).2 ?_ ?_ <;> cases h <;> rw [call_value, call_value] <;>
    simp only [DispatchReserve.charge, if_pos hr, if_pos hd, exprPotentials] <;>
    have := low abiDecodeName <;> have := low "abi.decode" <;> omega
/-- **An earlier component drops there instead**, if `abi.decode` is raised, `#abiDecode` is not, as where it is
declared, and the charge of `#abiDecode` in that component is below its reserve. -/
theorem decode_leads (h : Decode.DecodeRequest C e a) (hr : ¬ RaisedEntry.Raised sc abiDecodeName)
    (hd : RaisedEntry.Raised sc "abi.decode") (low : b sc abiDecodeName < r) :
    DispatchReserve.value (RaisedEntry.entry r b p) (.hoist a) sc <
      DispatchReserve.value (RaisedEntry.entry r b p) (.hoist e) sc := by
  have light : DispatchReserve.Light (RaisedEntry.entry r b p sc) := DispatchReserve.scheme_light ..
  cases h; rw [call_value, call_value]
  simp only [DispatchReserve.charge, if_neg hr, if_pos hd, exprPotentials, exprPotential, light.atom]; omega
/-- **`#sliceAt(view, ix)` is below its request** exactly where the tally of `view` is below that of `ix` plus two. -/
theorem element_level {T : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt} (ix : RawExpr)
    (h : inlineSliceOpen T view = .ok (v, pre)) :
    level C M (.hoist (.call "#sliceAt" [view, ix])) < level C M (.hoist (.index (.name v.base)
      (.call "#sliceIndex" [v.off, v.len, ix, .field (.name v.base) "length"]))) ↔ tally C M view < tally C M ix + 2 := by
  have := open_tally (C := C) (M := M) h
  simp only [level, tally, tallies, List.length_cons, List.length_nil, Nat.reduceAdd,
    paid (unwritten (f := "#sliceAt") rfl (by decide)), paid (unwritten (f := "#sliceIndex") rfl (by decide))]; omega
/-- **The transfer at the other side**: where the level does not rise, `last C t` drops at the read. -/
theorem element_last [FreshNames] (base : Follows C t) {T : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
    (ix : RawExpr) (h : inlineSliceOpen T view = .ok (v, pre)) (tal : tally C (params sc) ix + 2 ≤ tally C (params sc) view) :
    last C t (.hoist (.index (.name v.base) (.call "#sliceIndex" [v.off, v.len, ix, .field (.name v.base) "length"]))) sc <
      last C t (.hoist (.call "#sliceAt" [view, ix])) sc := by
  have r : SliceRequest (fun _ _ => False) _ _ := .element ix h
  have low := (EntrySlices.transfers_of_refined (C := C) fun _ _ _ low => low).request sc _ _ r
    (SliceCodings.request_strict (fun _ _ => False.elim) r)
  exact transfer base (base _ _ _ _ low) (Nat.le_of_lt low)
    (Nat.not_lt.mp fun up => Nat.not_lt.mpr tal ((element_level ix h).1 up))
/-- **Where the level rises the rank does not drop either**, if both names are raised, no charge is above its reserve
(`low`), and the index is at least as costly as the view by weight and by each potential, as at `#sliceAt(view, view)`. -/
theorem element_fails (base : Follows C t) {T : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt} (ix : RawExpr)
    (h : inlineSliceOpen T view = .ok (v, pre)) (tal : tally C (params sc) view < tally C (params sc) ix + 2)
    (heavy : weight C view ≤ weight C ix) (pot : ∀ r b p, exprPotential (RaisedEntry.entry r b p sc).w view ≤
      exprPotential (RaisedEntry.entry r b p sc).w ix) (hi : RaisedEntry.Raised sc "#sliceIndex")
    (hd : RaisedEntry.Raised sc "#sliceAt") (low : ∀ f, b sc f ≤ r ∧ b' sc f ≤ r') :
    ¬ WellFoundedRelation.rel (entryRank C t r r' b b' (.hoist (.index (.name v.base)
        (.call "#sliceIndex" [v.off, v.len, ix, .field (.name v.base) "length"]))) sc)
      (entryRank C t r r' b b' (.hoist (.call "#sliceAt" [view, ix])) sc) := by
  have le (r b p) (low : ∀ f, b sc f ≤ r) : DispatchReserve.value (RaisedEntry.entry r b p) (.hoist (.call "#sliceAt" [view, ix])) sc ≤
      DispatchReserve.value (RaisedEntry.entry r b p) (.hoist (.index (.name v.base)
        (.call "#sliceIndex" [v.off, v.len, ix, .field (.name v.base) "length"]))) sc := by
    refine Nat.le_trans ?_ (part_potential_le _ (.index _ _) _ (.tail _ (.head _)))
    refine Nat.le_trans ?_ (Nat.le_of_eq call_value.symm)
    have := pot r b p; have := low "#sliceIndex"; have := low "#sliceAt"
    rw [call_value]; simp only [DispatchReserve.charge, if_pos hi, if_pos hd, exprPotentials]; omega
  refine no_drop (near_rises base ((element_level ix h).2 tal) ?_) (le _ _ _ fun f => (low f).1) (le _ _ _ fun f => (low f).2)
  simp only [potential]; rw [SliceDecodeCosts.call_cost (k := 6) rfl (by decide) (by decide) (by decide)]
  simp only [hoistCost, weights, weight]; omega
end Entry

/-- **A chain of tests of `bool8()`**, in one contract and scope with a candidate `go`. It is a request of the call
tail. Against the hoist and against each call-return request of `bool8()` the level rises from zero, `last C t`
rises, and the rank does not drop for charges that are zero at `bool8`. -/
theorem tree_fails : ∃ (C : Contract) (sc : ElabScope) (i : Call), TailRequest C R sc "bool8" [] i ∧
    ∀ t, Follows C t → ∀ j, (j = .hoist (.call "bool8" []) ∨ ∃ res w u c rn sf, j = .callRet "bool8" [] res w u c rn sf) →
      (level C (params sc) j = 0 ∧ 0 < level C (params sc) i) ∧ last C t j sc < last C t i sc ∧ ∀ r r' b b', b sc "bool8" = 0 → b' sc "bool8" = 0 →
        ¬ WellFoundedRelation.rel (entryRank C t r r' b b' i sc) (entryRank C t r r' b b' j sc) := by
  have first {s : String} (hs : 0 < s.endPos.byteIdx) (ne : "bool8".get 0 ≠ s.get 0) :=
    HoistConditional.prefix_first_ne_export "bool8" s hs ne
  have cast : castTy? "bool8" = none := by
    unfold castTy? narrowTy?; rw [first (by decide) (by decide), first (by decide) (by decide)]; rfl
  have early : Conversion.earlierBuiltin "bool8" = false := by
    unfold Conversion.earlierBuiltin; rw [first (by decide) (by decide)]; decide
  let sc := LeadingCount.declares "go"
  let C : Contract := { vars := [], funs := sc.funs }
  have v : HoistCallTailDecreases.ValueCall C sc "bool8" [] (.name "bool8") [] := by
    refine ⟨⟨⟨by decide, by decide, by rw [early, Bool.and_false]⟩, ?_, by decide⟩, .inr ⟨by decide, rfl, rfl⟩, by rintro _ ⟨⟩; decide⟩
    simp only [Conversion.select, early, cast]; decide
  have w : Written "bool8" := .type .bool 8
  refine ⟨C, sc, _, .dispatchTree (cands := [("go", 1)]) "x" (ys := []) v (.inl rfl) rfl (Nat.le_refl _) (by decide),
    fun t base j hj => ?_⟩
  have zero : level C (params sc) j = 0 := by
    rcases hj with rfl | ⟨_, _, _, _, _, _, rfl⟩ <;>
      simp only [level, tally, tallies, free w, Nat.add_zero, Nat.mul_zero]
  have one : count "go" 0 = 1 := paid (unwritten rfl (by decide)) 0
  have calm (r b p) (h : b sc "bool8" = 0) (i) : DispatchReserve.value (RaisedEntry.entry r b p) j sc ≤
      DispatchReserve.value (RaisedEntry.entry r b p) i sc := by
    have same : DispatchReserve.value (RaisedEntry.entry r b p) j sc =
        DispatchReserve.value (RaisedEntry.entry r b p) (.hoist (.call "bool8" [])) sc := by
      rcases hj with rfl | ⟨_, _, _, _, _, _, rfl⟩
      · rfl
      · simp only [DispatchReserve.value, exprPotential, RaisedEntry.enter]
    rw [same, call_value, DispatchReserve.charge, if_neg (RaisedEntry.raised_written w), h]; exact Nat.zero_le _
  let chain := CallArm.memoryChain (.name "bool8") "x" []
    (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) [("go", 1)]
  have high : 0 < level C (params sc) (.stmt chain) := by
    have := (leaf_le rfl).1 ((stmt_le.1 (Nat.le_refl (level C (params sc) (.stmt (.ite (.binop .eqB (.name "bool8") (.num 1))
      [.assign (.name "x") (.call "go" [])] [if sc.selfFrame || sc.retainFailureData then panicRevert else .revert]))))).2
        _ (.head _) _ (.head _))
    simp only [top, RawStmt.exprs, tally, tallies, List.length_nil, one] at this
    exact Nat.lt_of_lt_of_le (by decide) this
  have up := near_rises (sc := sc) base (j := j) (i := .stmt chain) (by rw [zero]; exact high) ?_
  · exact ⟨⟨zero, high⟩, up, fun r r' b b' h h' => no_drop up (calm _ _ _ h _) (calm _ _ _ h' _)⟩
  · have cost : ElabCallHeight.cost "bool8" = 1 := by
      change (if "bool8".startsWith "#bytesPrefix" then 2 else 1) = 1; rw [first (by decide) (by decide)]; rfl
    have hoist := SliceDecodeCosts.call_cost (C := C) cost (by decide) (by decide) (by decide) []
    have whole := call_weight_of_cost (C := C) cost (by decide) []
    rcases hj with rfl | ⟨_, _, _, _, _, _, rfl⟩ <;> simp only [potential, callCost, hoist, whole, weights] <;>
      (try split) <;> omega
/-- A view whose bound adds to `b[0:0]` three reads through it, one inside the other. -/
def nested : RawExpr :=
  let z : RawExpr := .call "#slice" [.name "b", .num 0, .num 0]
  SlicePayment.startAt (.binop .add z (.index z (.index z (.index z (.num 0)))))
/-- **A statement that opens a `#sliceRaw` can be above the call that opens it**, at the total opener: three
reads through a slice, one inside the other, each become a `#sliceAt`. -/
theorem raw_rises (C : Contract) (M : Nat) (f : String) : ∃ v pre s,
    SliceOpenDepth.inlineSliceOpenV2 "t" nested = .ok (v, pre) ∧ s ∈ pre ∧
      level C M (.hoist (.call f [nested])) < level C M (.stmt s) := by
  refine ⟨_, _, _, rfl, .head _, ?_⟩
  have := count_le f 1
  have paid {f} (h : f ∈ ["#sliceAt", "#sliceRaw", "#slice", "#sliceDesc", "#sliceEnd"]) (n) : count f n = n + 1 :=
    paid (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h
             rcases h with rfl | rfl | rfl | rfl | rfl <;> exact unwritten rfl (by decide)) n
  simp only [List.forall_mem_cons] at paid
  simp [level, RawStmt.flatMapDeep_eq, RawStmt.blocks, RawStmt.exprs, top, nested, SlicePayment.startAt, tally,
    tallies, paid]
  omega

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.tail_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tail_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.route_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms route_level
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.route_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms route_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.route_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms route_cost
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.callValue_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.ordinary_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ordinary_level
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.ordinary_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ordinary_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.candidate_leads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms candidate_leads
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.decode_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.decode_leads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_leads
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.element_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms element_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.element_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms element_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.tree_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tree_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist.raw_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raw_rises
end Solidity.ElabKnotLaws.RankClosed.EntryLevelHoist
