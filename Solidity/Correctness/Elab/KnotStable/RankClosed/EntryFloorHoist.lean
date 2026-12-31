import Solidity.Correctness.Elab.KnotStable.RankClosed.BuiltinLoopPaymentCharges
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Encodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.EncodingRoute
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTailDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryScoped
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryEnumNames
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRawPrelude

/-! # The hoist outside the call tail, at the repaired components

The components `leading`, `calls` and `loops` of `EntryTailDispatch` at what a hoist asks for (`Asks`) and
elaborates (`Writes`) outside the call tail, first for any measure. Outputs `R` may not raise the component. The called
encoder, decoder, `ecrecover`, `erc7201` or hash is undeclared in the scope, as `EncodingRoute` and `DecodeLexLift` ask.

| family | `leading` | `calls` | `loops` |
|---|---|---|---|
| all requests | level, `leading_asks` | level, `calls_asks` | level, `loops_asks` |
| encoder inputs | dropping, `leading_encode` | level | level |
| encoder statements | dropping, `leading_encode` | level, `calls_writes` | **rises**, `loops_rise` |
| decoder statements | dropping if `#sliceDecode` is undeclared, `leading_decode` | level | **rises**, `loops_rise` |
| `ecrecover`, `erc7201`, hashes, `**`, conditionals, prefixes | level, `leading_writes` | level | level, `loops_writes` |
| held index of a slice | level | level | level, `loops_held` |
| slice copy | level | dropping, `calls_copy` | **rises**, `loops_rise` |

For statements, `leading` and `calls` ask that no enum has a charged name. A rise of `loops` behind a drop is harmless.
At members and early entries `loops` only collects what `BuiltinLoopPaymentCharges` has.

* **Any measure.** `asks_low` and `writes_low`: `Mild g`, less than `Conditions`, and `Trades g k sc`, one
  comparison for each name that is traded. `due_trades` reduces the trades of a due to conditions on the charges.
* **A lost drop.** In a scope that declares `#sliceDecode` but not `#abiDecode`, the first two components tie at
  `#abiDecode(b, bytes, 0, 1)` and the third rises, so `rank q` does not drop, for every `q` (`decode_fails`;
  `DecodeDeclaredSlice.landed_rises` is this at the landed charges).
* **Enums.** `leading` does not drop at an enum with a charged name (`enum_ties`). At one
  named `abi.decode` or `#abiDecode` no `comp G k` drops if `G` meets `Conditions` and the request of `abi.decode` for
  `#abiDecode` is level (`decoder_enum`; `EntryEnumNames.decoders_fail` is for charges by name). Production asks for that
  conversion (`EntryEnumNames.enum_reached`). `EntryEnumNames.spread` drops there, but misses `Conditions.call`.

**What is open**: what opens a `#sliceRaw`, which `Writes` leaves out, and a repair where the rank fails. That a checked
source declares `#sliceDecode` is not established.
No final rank is chosen, and `Solidity.Goals.elabKernelTotal` is not proved here. -/
namespace Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases ElabAgree.HoistBuiltinDecreases.Decode
open ElabAgree.HoistBuiltinDecreases.Encodings ElabAgree.HoistBuiltinDecreases.CallEntry ElabCaptureProof EntryTailDispatch
open DispatchReserve (roots charge) open LoopCodings (most most_le) open SliceDecodeCosts (Converts) open TailCodings (Declared)
open TryPushCodings (Conditions Written le_most) open OutputCodings (count) open ScopedEntryRoute (ScopedRequest ScopedGenerated)
variable {C : Contract} {R : RawExpr → RawExpr → Prop} {g : RawExpr → Nat} {k n : Nat} {sc : ElabScope}
  {f h : String} {args : List RawExpr} {e a : RawExpr} {s : RawStmt} {G : ElabScope → RawExpr → Nat}
/-! ## Any measure -/
/-- `h` costs no more than `f` on arguments that cost no more, down to the floor. -/
def Yields (g : RawExpr → Nat) (k : Nat) (f h : String) : Prop :=
  ∀ as bs, most g bs ≤ most g as → g (.call h bs) ≤ max k (g (.call f as))
/-- An atom, a tuple or an operator other than `**`. -/
def plain : RawExpr → Bool
  | .call .. | .named .. | .binop .pow .. => false
  | _ => true
/-- **What the hoist uses of a measure itself**: less than `Conditions`, which also frees `**`. -/
structure Mild (g : RawExpr → Nat) : Prop where
  part : ∀ e, most g e.parts ≤ g e
  free : ∀ e, plain e = true → g e ≤ most g e.parts
  written : ∀ f as, Written f → g (.call f as) ≤ most g as
  named : ∀ f ns as bs, most g bs ≤ most g as → g (.call f bs) ≤ g (.named f ns as)
theorem Mild.of_conditions (L : Conditions g) : Mild g where
  part := L.part
  free e h := L.plain e (by cases e <;> first | rfl | cases h)
  written := L.written
  named f ns as bs h := (L.named f ns as bs h).1
/-- **What the requests use beside that**: one comparison for each name that a hoist trades for
another, asked only where production reads the scope before it makes the trade. -/
structure Trades (g : RawExpr → Nat) (k : Nat) (sc : ElabScope) : Prop where
  element : Yields g k "#sliceAt" "#sliceIndex"
  decode : ∀ v ∈ ["#sliceDesc", "#sliceRaw"], ∀ as bs rest, most g bs ≤ most g as →
    g (.call "abi.decode" (.call sliceViewName bs :: rest)) ≤ max k (g (.call "#sliceDecode" (.call v as :: rest)))
  internal : ¬ Declared sc "abi.decode" → Yields g k "abi.decode" abiDecodeName
  recover : ¬ Declared sc "ecrecover" → Yields g k "ecrecover" "abi.encode"
  slot : ¬ Declared sc "erc7201" → Yields g k "erc7201" "abi.encode"
/-- **A strict drop** below a call that costs more than a bound `n` and the floor. -/
theorem hoist_drops (pays : max k n < G sc e) (low : G sc a ≤ n) :
    comp G k (.hoist a) sc < comp G k (.hoist e) sc := by simp only [comp]; omega
theorem stmt_drops (pays : max k n < G sc e) (low : weigh (G sc) s ≤ n) :
    comp G k (.stmt s) sc < comp G k (.hoist e) sc := by simp only [comp]; omega
private theorem undeclared (h : sc.funs.all (·.1 != f) = true) : ¬ Declared sc f := fun d => by
  obtain ⟨x, hx, e⟩ := List.any_eq_true.mp d
  simpa [bne, e] using List.all_eq_true.mp h x hx
/-- No marker of a slice is a name that the passes write. -/
private theorem marker (h : f ∈ ["#sliceDesc", "#sliceRaw", "#sliceCopy"]) : ¬ Written f := fun w => by
  obtain ⟨first, lit, marks, fixed, bool, address⟩ := (by decide : ∀ f ∈ ["#sliceDesc", "#sliceRaw", "#sliceCopy"],
    f.get 0 = '#' ∧ f ≠ bytesLitName ∧ f.data.take 5 ∉ ["#abiB".data, "#byte".data] ∧ f ∉ TryPushCodings.fixedNames ∧
      f ≠ "bool" ∧ f ≠ "address") f h
  have loud := OutputsPaymentCharges.marker_not_silent first lit
  cases w with
  | primitive w =>
    rcases w with w | w | w | w
    · exact loud (.inr (.inr w))
    · exact loud (.inl w)
    · exact bool w
    · exact address w
  | fixed w => exact fixed w
  | type p n =>
    revert h; unfold tyName; split <;> cases p <;> simp [String.ext_iff, PrimTy.toStr, toString]
  | bytePrefix n => simp at marks
  | mark n => simp [abiBytesMark, toString] at marks
section Any
theorem Mild.mem (L : Mild g) (ha : a ∈ e.parts) : g a ≤ g e := Nat.le_trans (le_most ha) (L.part e)
theorem Mild.node_le (L : Mild g) (h : plain e = true) (all : ∀ a ∈ e.parts, g a ≤ n) : g e ≤ n :=
  Nat.le_trans (L.free e h) (most_le.mpr all)
theorem Mild.written_le (L : Mild g) (h : Written f) (all : ∀ a ∈ args, g a ≤ n) : g (.call f args) ≤ n :=
  Nat.le_trans (L.written f args h) (most_le.mpr all)
variable (L : Mild g) (keep : ∀ e a, R e a → g a ≤ g e)
include L
private theorem num_le (z : Nat) : g (.num z) ≤ n := L.node_le rfl nofun
private theorem name_le (z : String) : g (.name z) ≤ n := L.node_le rfl nofun
private theorem arg_le (h : a ∈ args) : g a ≤ g (.call f args) := L.mem (e := .call f args) h
private theorem bytes_le (bs : List Nat) : g (.bytesLit bs) ≤ n := L.written_le (.fixed (by decide)) fun _ h => by
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp h; exact num_le L z
omit L in
private theorem word_type (f : String) (hf : f ∈ ["uint8", "uint256", "keccak256"]) : Written f := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact .type .uint 8
  · exact .primitive (.inr (.inl (by unfold castTy?; cases narrowTy? "uint256" <;> rfl)))
  · exact .fixed (by decide)
/-- Bound an expression by what it is made of. -/
local macro "made" : tactic => `(tactic| (
  repeat' first
    | assumption
    | exact num_le L _
    | exact name_le L _
    | exact bytes_le L _
    | exact L.written_le (.type _ _) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; first | assumption | exact name_le L _)
    | (refine L.written_le (word_type _ (by decide)) ?_)
    | (refine L.node_le rfl ?_)
    | (simp only [RawExpr.parts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true])
    | apply And.intro))
/-- Bound a written statement by its expressions. -/
local macro "wrote" : tactic => `(tactic| (
  repeat' first
    | (refine weigh_le.mpr ⟨?_, ?_, ?_⟩)
    | (simp only [RawStmt.exprs, RawStmt.blocks, RawLoopSpec.exprs, roots, Option.toList, List.nil_append,
        List.flatMap_nil, List.append_nil, List.cons_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true])
    | apply And.intro
    | (made; done)))
private theorem atom_le {x : RawExpr} (h : CaptureAtom x) : g x ≤ n := by
  rcases captureAtom_cases x h with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨x, rfl⟩ | ⟨bs, rfl⟩
  all_goals made
private theorem add_le {x y : RawExpr} (hx : g x ≤ n) (hy : g y ≤ n) : g (sliceAdd x y) ≤ n := by
  unfold sliceAdd; split <;> made
private theorem sub_le {x y : RawExpr} (hx : g x ≤ n) (hy : g y ≤ n) : g (sliceSub x y) ≤ n := by
  unfold sliceSub; split <;> made
/-- An opened view is a marked call, and its bounds cost no more than the arguments of that call. -/
private theorem opened {t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
    (h : inlineSliceOpen t view = .ok (v, pre)) : ∃ m ∈ ["#sliceDesc", "#sliceRaw"], ∃ as, view = .call m as ∧
      g v.off ≤ most g as ∧ g v.len ≤ most g as := by
  suffices ∃ m ∈ ["#sliceDesc", "#sliceRaw"], ∃ as, view = .call m as ∧ g v.off ≤ most g as ∧ g v.fin ≤ most g as by
    obtain ⟨m, hm, as, eq, off, fin⟩ := this
    exact ⟨m, hm, as, eq, off, sub_le L fin off⟩
  rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ h with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩
  · exact ⟨_, .head _, _, rfl, le_most (by simp), le_most (by simp)⟩
  · have atom {x n} (h : ElabSliceOpen.BoundAtom x) : g x ≤ n := by
      unfold ElabSliceOpen.BoundAtom at h; split at h <;> first | exact h.elim | made
    have ⟨off, fin⟩ := ElabSliceOpen.inlineSliceOpen_raw_atoms t b i j v pre h
    exact ⟨_, .tail _ (.head _), _, rfl, atom off, atom fin⟩
include keep in
/-- **A slice request is level.** `shifted`, `offset` and `length` use no trade. -/
theorem slice_request (T : Trades g k sc) (h : SliceRequest R e a) : g a ≤ max k (g e) := by
  have held {a a' n} (h : Held R a a') (le : g a ≤ n) : g a' ≤ n := by
    rcases h with h | ⟨x, rfl⟩ <;> first | exact Nat.le_trans (keep _ _ h) le | exact name_le L _
  cases h with
  | @shifted b _ i _ z hb hi =>
    have := held hb (arg_le L (f := "#bytesIndex") (args := [b, i, .num z]) (.head _))
    have := held hi (arg_le L (f := "#bytesIndex") (args := [b, i, .num z]) (.tail _ (.head _)))
    exact Nat.le_trans (by made) (Nat.le_max_right _ _)
  | offset off len ix past h =>
    refine Nat.le_trans (add_le L (arg_le L (.head _)) ?_) (Nat.le_max_right _ _)
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> made
  | @element _ _ v _ ix h =>
    obtain ⟨m, hm, as, rfl, off, len⟩ := opened L h
    have up : most g as ≤ max (g (.call m as)) (g ix) := Nat.le_trans (L.part (.call m as)) (Nat.le_max_left _ _)
    refine L.node_le rfl ?_
    simp only [RawExpr.parts, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨name_le L _, T.element _ _ ?_⟩
    have : g (.field (.name v.base) "length") ≤ 0 := by made
    simp only [most]; omega
  | length h =>
    obtain ⟨m, hm, as, rfl, off, len⟩ := opened L h
    exact Nat.le_trans (Nat.le_trans len (Nat.le_trans (L.part (.call m as)) (arg_le L (.head _)))) (Nat.le_max_right _ _)
  | @decode _ _ v _ rest h =>
    obtain ⟨m, hm, as, rfl, off, len⟩ := opened L h
    have : g (.name v.base) ≤ 0 := name_le L _
    exact T.decode m hm as _ rest (by simp only [most]; omega)
/-- **An operand and a construction with named members are level**; `ecrecover` by its trade. -/
theorem member_request (T : Trades g k sc) (h : ScopedRequest C sc e a) : g a ≤ max k (g e) := by
  cases h with
  | operand h =>
    refine Nat.le_trans (L.mem ?_) (Nat.le_max_right _ _)
    cases e <;> simp_all [operands, RawExpr.parts]
  | named f ns args =>
    refine Nat.le_trans (L.named _ _ _ _ (most_le.mpr fun a ha => ?_)) (Nat.le_max_right _ _)
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    cases hl : lookupBy p (ns.zip args) with
    | none => exact num_le L 0
    | some e => exact le_most (List.of_mem_zip (lookupBy_eq_some_mem hl)).2
  | ecrecover args free => exact T.recover (undeclared free) _ _ (Nat.le_refl _)
/-- **The word of a byte prefix is level**; the masking expression of `erc7201` by its trade. -/
theorem early_request (T : Trades g k sc) (free : ScopedEntryRoute.Undeclared (fun _ => true) sc e)
    (h : EarlyRequest e a) : g a ≤ max k (g e) := by
  cases h with
  | erc7201 a =>
    have : g (.binop .subW (.call "uint256" [.call "keccak256" [a]]) (.num 1)) ≤ g a := by
      have := Nat.le_refl (g a); made
    have := T.slot (undeclared (free rfl)) [a]
      [.binop .subW (.call "uint256" [.call "keccak256" [a]]) (.num 1)] (by simpa [most] using this)
    unfold erc7201Synth; made
  | prefixWord a w hf hn => made
include keep in
/-- **What `ecrecover`, the hashes, `**`, conditionals and assignments write is level.** -/
theorem member_statement (T : Trades g k sc) (h : ScopedGenerated R sc e s) : weigh g s ≤ max k (g e) := by
  obtain ⟨free, h⟩ := h
  have top := Nat.le_trans (L.part e) (Nat.le_max_right k _)
  cases h with
  | @power a b _ _ _ _ hx hy body hs =>
    cases body
    have hx := atom_le L (n := max k (g (.binop .pow a b))) hx
    have hy := atom_le L (n := max k (g (.binop .pow a b))) hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> wrote
  | shortLeft b x short h =>
    simp only [RawExpr.parts, most, Nat.max_le] at top
    have := Nat.le_trans (keep _ _ h) top.1; wrote
  | shortRight a b x short =>
    simp only [RawExpr.parts, most, Nat.max_le] at top
    have := top.2.1; split <;> wrote
  | conditional h body hs =>
    simp only [RawExpr.parts, most, Nat.max_le] at top
    have := Nat.le_trans (keep _ _ h) top.1; have := top.2.1; have := top.2.2.1
    cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    all_goals first | (rcases hs with rfl | rfl <;> wrote; done) | (subst hs; wrote)
  | @assign r _ _ l h held =>
    simp only [RawExpr.parts, most, Nat.max_le] at top
    have := top.1
    rcases held with rfl | atom
    · have := Nat.le_trans (keep _ _ h) top.2.1; wrote
    · have := atom_le L (n := max k (g (.assign l r))) atom; wrote
  | opAssign op l r =>
    simp only [RawExpr.parts, most, Nat.max_le] at top
    have := top.1; have := top.2.1; wrote
  | array hs =>
    simp only [inlineArrayBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩
    · wrote
    · have := Nat.le_trans (le_most (g := g) (List.fst_mem_of_mem_zipIdx hm)) top; wrote
  | bytes _ hs =>
    simp only [bytesLiteralBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨a, i⟩, _, rfl⟩ <;> wrote
  | hashBytes _ _ h =>
    simp only [RawExpr.parts, most, Nat.max_le] at top
    have := Nat.le_trans (keep _ _ h) top.1; wrote
  | recoverBytes _ h =>
    have := Nat.le_trans (keep _ _ h) (T.recover (undeclared (free (by decide))) _ _ (Nat.le_refl _)); wrote
  | hashWord => wrote
include keep in
/-- **What a byte prefix writes is level.** -/
theorem early_statement (h : EarlyGenerated R e s) : weigh g s ≤ g e := by
  cases h with
  | @prefixBytes f a _ _ _ h =>
    have : g (HoistBytesPrefix.operand a) ≤ g a := by
      unfold HoistBytesPrefix.operand
      split
      · exact arg_le L (.head _)
      · exact Nat.le_refl _
    have := Nat.le_trans (keep _ _ h) (Nat.le_trans this (arg_le L (f := f) (args := [a]) (.head _))); wrote
  | prefixStep a _ _ hs =>
    simp only [HoistBytesPrefix.stmts, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨i, _, rfl⟩
    · wrote
    · unfold HoistBytesPrefix.step; wrote
include keep in
/-- **The held index and the copy cost no more than the arguments of the call**, a copy of rows included. What
opens a `#sliceRaw` is left out, as the second case. -/
theorem slice_statement (h : SliceGenerated R (.call f args) s) :
    weigh g s ≤ most g args ∨ EntryRawPrelude.FromRaw (.call f args) s := by
  cases h with
  | held off len past x h =>
    have := Nat.le_trans (keep _ _ h) (le_most (g := g) (es := [off, len, _, past]) (.tail _ (.tail _ (.head _))))
    exact .inl (by wrote)
  | prelude rest hf h hs =>
    rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ h with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
    · cases hs
    · exact .inr ⟨_, _, _, _, _, _, _, _, rfl, h, hs⟩
  | @copy _ view v _ _ _ T len' j r h hc hs =>
    obtain ⟨m, _, as, rfl, off, len⟩ := opened L h
    have up := Nat.le_trans (L.part (.call m as)) (le_most (g := g) (es := [.call m as]) (.head _))
    have len := Nat.le_trans len up
    have cell := add_le L (Nat.le_trans off up) (name_le L (n := most g [.call m as]) j)
    cases hc <;> simp only [sliceCopyBody, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs <;>
      rcases hs with rfl | rfl | rfl | rfl <;> exact .inl (by wrote)
/-- An input of an encoder costs no more than the arguments. -/
theorem encode_input (h : EncodeInput (.call f args) a) : g a ≤ most g args := by
  have tuple {as : List RawExpr} {t} : most g as ≤ most g [t, .tuple as] :=
    Nat.le_trans (L.part (.tuple as)) (le_most (.tail _ (.head _)))
  cases h with
  | argument h => exact le_most h
  | marked h => exact Nat.le_trans (arg_le L (.head _)) (le_most h)
  | member h => exact Nat.le_trans (le_most h) tuple
  | markedMember h => exact Nat.le_trans (arg_le L (.head _)) (Nat.le_trans (le_most h) tuple)
  | receiver _ m _ _ => exact Nat.le_trans (L.mem (e := .field a m) (.head _)) (le_most (.head _))
  | signature s rest =>
    have := le_most (g := g) (List.mem_cons_self (a := s) (l := rest))
    refine L.node_le rfl ?_
    made
  | number | functionValue => made
/-- Plain arithmetic, member and element reads cost no more than their inputs. -/
theorem word_le {V : RawExpr → Prop} (low : ∀ v, V v → g v ≤ n) (h : Word V e) : g e ≤ n := by
  induction h with
  | input h => exact low _ h
  | @arith op a b h =>
    have : plain (.binop op a b) = true := by cases op <;> first | rfl | cases h
    exact L.node_le this (by simpa [RawExpr.parts] using And.intro ‹_› ‹_›)
  | _ => made
include keep in
/-- **What an encoder writes costs no more than its arguments.** -/
theorem encode_statement (h : EncodeGenerated R (.call f args) s) : weigh g s ≤ most g args := by
  cases h with | intro _ h =>
  have low (v) (h : EncodeValue R (.call f args) v) : g v ≤ most g args := by
    cases h with
    | literal h => exact encode_input L h
    | hoisted h r => exact Nat.le_trans (keep _ _ r) (encode_input L h)
    | name x => exact name_le L x
  induction h with
  | word T x k h => have := word_le L low h; cases k <;> simp only [AbiKind.word] <;> wrote
  | loop h _ ih =>
    exact weigh_le.mpr ⟨by simpa [RawStmt.exprs, RawLoopSpec.exprs] using word_le L low h, by simp [roots],
      by simpa [RawStmt.blocks] using ih⟩
  | byte z h h' =>
    have := word_le L low h; have := word_le L (n := most g args) (fun _ h => h.elim) h'; wrote
  | memory T x h => have := word_le L low h; wrote
  | assign h h' => have := word_le L low h; have := word_le L low h'; wrote
/-- **The call of the internal decoder is level**, by its trade. -/
theorem decode_request (T : Trades g k sc) (free : ¬ Declared sc "abi.decode") (h : DecodeRequest C e a) :
    g a ≤ max k (g e) := by
  cases h with | internal b T' _ =>
  exact T.internal free _ _ (by have := num_le L (n := 0) 0; have := num_le L (n := 0) (decodeHeadWords C T'); simp only [most]; omega)
include keep in
/-- **What the decoder writes costs no more than its arguments and its conversions.** Only an enum is a
conversion with a condition. -/
theorem decode_statement [FreshNames] (enums : ∀ E x, (lookupBy E C.enums).isSome = true → g (.call E [.name x]) ≤ k)
    (made : DecodeGenerated C R (.call abiDecodeName args) s) : weigh g s ≤ max k (most g args) := by
  obtain ⟨b, T, i, m, eq, h⟩ := DecodeCodings.generated_named made
  clear made; subst eq
  have own : g b ≤ max k (most g [b, T, .num i, .num m]) := Nat.le_trans (le_most (.head _)) (Nat.le_max_right _ _)
  rcases h with ⟨x, b', h, rfl⟩ | gen
  · have := Nat.le_trans (keep _ _ h) own; wrote
  have low (v) (h : DecodeCodings.Part C b v) : g v ≤ max k (most g [b, T, .num i, .num m]) := by
    rcases h with ⟨base, o, L', rfl, h⟩ | ⟨f, x, h, rfl⟩
    · have mem : v ∈ [.name base, o, L'] := by rcases h with e | e <;> simp [e]
      exact Nat.le_trans (arg_le L mem) own
    · have written (h : Written f) := L.written_le (args := [.name x]) (n := max k (most g [b, T, .num i, .num m])) h (by simpa using name_le L x)
      rcases h with rfl | h | h | h
      · exact written (.primitive (.inr (.inl (by unfold castTy?; cases narrowTy? "int256" <;> rfl))))
      · obtain ⟨t, h⟩ := Option.isSome_iff_exists.mp h
        exact written (.primitive (.inr (.inl (by unfold castTy?; rw [h]; rfl))))
      · exact written (.primitive (.inl h))
      · exact Nat.le_trans (enums f x h) (Nat.le_max_left _ _)
  induction gen with
  | loop h _ ih =>
    exact weigh_le.mpr ⟨by simpa [RawStmt.exprs, RawLoopSpec.exprs] using word_le L low h, by simp [roots],
      by simpa [RawStmt.blocks] using ih⟩
  | decl _ _ h | memory _ _ h | require h => have := word_le L low h; wrote
  | assign h h' | sign h h' => have := word_le L low h; have := word_le L low h'; wrote
  | allocate | revert => wrote
end Any
/-! ## Every request, and every statement but what opens a raw slice -/
/-- **What a hoist outside the call tail asks for**, where production reads the scope before it does. -/
inductive Asks (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) (e a : RawExpr) : Prop
  | slice (h : SliceRequest R e a)
  | member (h : ScopedRequest C sc e a)
  | early (free : ScopedEntryRoute.Undeclared (fun _ => true) sc e) (h : EarlyRequest e a)
  | encode (h : EncodeInput e a)
  | decode (free : ¬ Declared sc "abi.decode") (h : DecodeRequest C e a)
/-- **What it elaborates**, but for the statements that open a `#sliceRaw`. -/
inductive Writes [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) (e : RawExpr) (s : RawStmt) : Prop
  | slice (h : SliceGenerated R e s) (other : ¬ EntryRawPrelude.FromRaw e s)
  | member (h : ScopedGenerated R sc e s)
  | early (h : EarlyGenerated R e s)
  | encode (h : EncodeGenerated R e s)
  | decode (free : ¬ Declared sc abiDecodeName) (h : DecodeGenerated C R e s)
theorem asks_low (L : Mild g) (T : Trades g k sc) (keep : ∀ e a, R e a → g a ≤ g e) (h : Asks C R sc e a) :
    g a ≤ max k (g e) := by
  cases h with
  | slice h => exact slice_request L keep T h
  | member h => exact member_request L T h
  | early free h => exact early_request L T free h
  | encode h =>
    obtain ⟨f, args, rfl⟩ : ∃ f args, e = .call f args := by cases h <;> exact ⟨_, _, rfl⟩
    have := encode_input L h; have := L.part (.call f args); simp only [RawExpr.parts] at this; omega
  | decode free h => exact decode_request L T free h
theorem writes_low [FreshNames] (L : Mild g) (T : Trades g k sc) (keep : ∀ e a, R e a → g a ≤ g e)
    (enums : ∀ args E x, ¬ Declared sc abiDecodeName → e = .call abiDecodeName args → (lookupBy E C.enums).isSome = true →
      g (.call E [.name x]) ≤ max k (g e)) (h : Writes C R sc e s) :
    weigh g s ≤ max k (g e) := by
  have up {f args} := L.part (.call f args)
  simp only [RawExpr.parts] at up
  cases h with
  | slice h other =>
    obtain ⟨f, args, rfl⟩ : ∃ f args, e = .call f args := by cases h <;> exact ⟨_, _, rfl⟩
    have := (slice_statement L keep h).resolve_right other; have := up (f := f) (args := args); omega
  | member h => exact member_statement L keep T h
  | early h => exact Nat.le_trans (early_statement L keep h) (Nat.le_max_right _ _)
  | encode h =>
    obtain ⟨f, args, rfl⟩ : ∃ f args, e = .call f args := by cases h; exact ⟨_, _, rfl⟩
    have := encode_statement L keep h; have := up (f := f) (args := args); omega
  | decode free h =>
    obtain ⟨args, rfl⟩ : ∃ args, e = .call abiDecodeName args := by cases h <;> exact ⟨_, rfl⟩
    have := decode_statement L keep (fun E x => enums args E x free rfl) h; have := up (f := abiDecodeName) (args := args); omega
/-! ## The charges by name -/
section Due
variable {D : String → Prop} {u : String → Nat}
private theorem due_call : due D u (.call f args) = owed D u f (most (due D u) args) := by rw [due, dues_most]
theorem due_yields (charge : u h ≤ u f ∧ ¬ D f ∧ ¬ Written f ∨ u h = 0) : Yields (due D u) 1 f h := by
  intro as bs low; rw [due_call, due_call]; unfold owed; repeat' split
  all_goals first | omega | (simp_all; done) | (simp_all; omega)
/-- **The trades of a due are conditions on the charges.** -/
theorem due_trades (index : u "#sliceIndex" = 0) (view : u sliceViewName = 0) (decode : u "abi.decode" ≤ u "#sliceDecode")
    (internal : ¬ Declared sc "abi.decode" → u abiDecodeName ≤ u "abi.decode" ∧ ¬ D "abi.decode" ∨ u abiDecodeName = 0)
    (recover : ¬ Declared sc "ecrecover" → u "abi.encode" ≤ u "ecrecover" ∧ ¬ D "ecrecover" ∨ u "abi.encode" = 0)
    (slot : ¬ Declared sc "erc7201" → u "abi.encode" ≤ u "erc7201" ∧ ¬ D "erc7201" ∨ u "abi.encode" = 0) :
    Trades (due D u) 1 sc := by
  have coder (f) (h : f ∈ CallCodings.coders) : ¬ Written f := fun w => PassCodings.coding_unwritten w h
  have pass {f h} (hf : f ∈ CallCodings.coders) (low : u h ≤ u f ∧ ¬ D f ∨ u h = 0) := due_yields (D := D) (u := u)
    (low.imp_left fun l => ⟨l.1, l.2, coder f hf⟩)
  refine ⟨due_yields (.inr index), fun m hm as bs rest low => ?_, fun h => pass (by decide) (internal h),
    fun h => pass (by decide) (recover h), fun h => pass (by decide) (slot h)⟩
  have desc : 1 ≤ due D u (.call m as) ∧ most (due D u) as ≤ due D u (.call m as) := by
    rw [due_call, owed, if_neg (marker (List.mem_append_left [_] hm))]; split <;> omega
  have view : due D u (.call sliceViewName bs) ≤ max 1 (most (due D u) bs) := by
    rw [due_call]; unfold owed; repeat' split
    all_goals omega
  rw [due_call, due_call (f := "#sliceDecode")]
  simp only [most, owed, if_neg (coder "#sliceDecode" (by decide))]
  repeat' split
  all_goals omega
/-- A call costs more than its arguments and the floor if its name is charged, is not one that the passes write, and is
not spared on arguments that are free. -/
theorem due_pays (paid : 0 < u f) (unwritten : ¬ Written f) (spared : D f → 0 < most (due D u) args) :
    max 1 (most (due D u) args) < due D u (.call f args) := by
  rw [due_call, owed, if_neg unwritten]; split
  · next h => have := spared h.2; omega
  · omega
end Due
/-! ## Strict drops -/
section Drops
variable {D : ElabScope → String → Prop} {u : ElabScope → String → Nat}
  (keep : ∀ e a, R e a → due (D sc) (u sc) a ≤ due (D sc) (u sc) e)
include keep
omit keep in
private theorem mild {D u} : Mild (due D u) := .of_conditions conditions
/-- **Below an encoder** that is charged and not spared, every input and every statement drops, if outputs do not cost
more. A spared encoder can tie, on arguments that are free. -/
theorem encode_drops (hf : isEncoder f = true) (paid : 0 < u sc f) (unspared : ¬ D sc f) :
    let p := comp (fun sc => due (D sc) (u sc)) 1
    (∀ a, EncodeInput (.call f args) a → p (.hoist a) sc < p (.hoist (.call f args)) sc) ∧
      ∀ s, EncodeGenerated R (.call f args) s → p (.stmt s) sc < p (.hoist (.call f args)) sc := by
  have pays := due_pays (args := args) paid (fun w => PassCodings.coding_unwritten w (.tail _ (.tail _ (EncodingRoute.encoder_coder hf)))) fun h => absurd h unspared
  exact ⟨fun a h => hoist_drops pays (encode_input mild h), fun s h => stmt_drops pays (encode_statement mild keep h)⟩
/-- **Below the internal decoder**, if it is charged, not spared, and charged at least what an enum of the contract is
due, every statement drops, if outputs do not cost more. -/
theorem decode_drops [FreshNames] (paid : 0 < u sc abiDecodeName) (unspared : ¬ D sc abiDecodeName)
    (enums : ∀ E x, (lookupBy E C.enums).isSome = true → due (D sc) (u sc) (.call E [.name x]) ≤ u sc abiDecodeName)
    (h : DecodeGenerated C R (.call abiDecodeName args) s) : let p := comp (fun sc => due (D sc) (u sc)) 1
    p (.stmt s) sc < p (.hoist (.call abiDecodeName args)) sc := by
  refine stmt_drops (n := max (u sc abiDecodeName) (most (due (D sc) (u sc)) args)) ?_
    (decode_statement mild keep enums h)
  rw [due_call, owed, if_neg fun w => PassCodings.coding_unwritten w (by decide), if_neg fun h => unspared h.2]; omega
/-- **Below a slice copy** that is charged, every statement but what opens a `#sliceRaw` drops, if outputs do not cost
more. The name may be spared, since an opened view is never free. -/
theorem copy_drops {view : RawExpr} (paid : 0 < u sc "#sliceCopy")
    (h : SliceGenerated R (.call "#sliceCopy" [view]) s) (other : ¬ EntryRawPrelude.FromRaw (.call "#sliceCopy" [view]) s) :
    let p := comp (fun sc => due (D sc) (u sc)) 1
    p (.stmt s) sc < p (.hoist (.call "#sliceCopy" [view])) sc := by
  refine stmt_drops (due_pays paid (marker (by decide)) fun _ => ?_) ((slice_statement mild keep h).resolve_right other)
  have opened : ∃ m ∈ ["#sliceDesc", "#sliceRaw", "#sliceCopy"], ∃ as, view = .call m as := by
    generalize eq : RawExpr.call "#sliceCopy" [view] = c at h
    cases h with
    | held => simp at eq
    | prelude _ _ h | copy _ _ _ _ h =>
      simp only [RawExpr.call.injEq, List.cons.injEq] at eq; rw [eq.2.1]
      rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ h with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩ <;> simp
  obtain ⟨m, hm, as, rfl⟩ := opened
  simp only [most]; rw [due_call, owed, if_neg (marker hm)]; split <;> omega
end Drops
/-! ## Level bounds -/
/-- An encoder is neither a decoder nor `#callValue`. -/
private theorem encoder_name (h : isEncoder f = true) : encodeBuiltin f = true ∧
    f ∉ [callValueName, "abi.decode", abiDecodeName, "#sliceDecode"] :=
  (by decide : ∀ f ∈ CallCodings.coders, isEncoder f = true → encodeBuiltin f = true ∧
    f ∉ [callValueName, "abi.decode", abiDecodeName, "#sliceDecode"]) f (.tail _ (.tail _ (EncodingRoute.encoder_coder h))) h
/-- A bound down to the floor is one of the component. -/
theorem hoist_stays (low : G sc a ≤ max k (G sc e)) : comp G k (.hoist a) sc ≤ comp G k (.hoist e) sc := by
  simp only [comp]; omega
theorem stmt_stays (low : weigh (G sc) s ≤ max k (G sc e)) : comp G k (.stmt s) sc ≤ comp G k (.hoist e) sc := by
  simp only [comp]; omega
/-- An enum costs the floor if its name is free or spared. -/
theorem due_enum {D : String → Prop} {u : String → Nat} (h : u f = 0 ∨ D f) (x : String) : due D u (.call f [.name x]) ≤ 1 := by
  rw [due_call, owed]; simp only [most, due]; repeat' split
  all_goals first | omega | simp_all
/-! ## `leading` -/
section Leading
private theorem coders_eq (h : f ≠ callValueName) : coders sc f = LeadingCount.lead sc f := if_neg fun k => h k.1
private theorem uncoded (h : f ∉ callValueName :: CallCodings.coders) : coders sc f = 0 := by
  simp only [List.mem_cons, not_or] at h
  rw [coders_eq h.1, LeadingCount.lead_other h.2]
private theorem all_free (h : ¬ Declared sc f) : sc.funs.all (·.1 != f) = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  simpa using fun e : x.1 = f => h (List.any_eq_true.mpr ⟨x, hx, by simpa using e⟩)
theorem leading_trades : Trades (due (fun _ => False) (coders sc)) 1 sc := by
  refine due_trades (uncoded (by decide)) (uncoded (by decide)) ?_ (fun free => .inl ⟨?_, nofun⟩)
    (fun free => .inl ⟨?_, nofun⟩) (fun free => .inl ⟨?_, nofun⟩) <;>
    rw [coders_eq (by decide), coders_eq (by decide)]
  · exact Nat.le_of_eq (LeadingCount.decode_same sc).symm
  · have := all_free free
    simp only [LeadingCount.lead, LeadingCount.counted, CallCodings.coding, this, abiDecodeName, LeadingCount.shares]
    simp [CallCodings.coders, OutputCodings.coders]
    exact (by decide : ∀ a b : Bool, (a && b).toNat ≤ b.toNat) _ _
  · exact LeadingCount.recover (all_free free)
  · have := LeadingCount.slot (all_free free); omega
/-- **`leading` rises at no request.** -/
theorem leading_asks (keep : ∀ e a, R e a → due (fun _ => False) (coders sc) a ≤ due (fun _ => False) (coders sc) e)
    (h : Asks C R sc e a) : leading (.hoist a) sc ≤ leading (.hoist e) sc :=
  hoist_stays (G := fun sc => due (fun _ => False) (coders sc)) (asks_low mild leading_trades keep h)
/-- **Nor at a statement**, if no enum of the contract is named like `#callValue`, an encoder or a decoder. -/
theorem leading_writes [FreshNames] (keep : ∀ e a, R e a → due (fun _ => False) (coders sc) a ≤ due (fun _ => False) (coders sc) e)
    (enums : ∀ E, (lookupBy E C.enums).isSome = true → E ∉ callValueName :: CallCodings.coders)
    (h : Writes C R sc e s) : leading (.stmt s) sc ≤ leading (.hoist e) sc :=
  stmt_stays (G := fun sc => due (fun _ => False) (coders sc))
    (writes_low mild leading_trades keep (fun _ E x _ _ hE =>
      Nat.le_trans (due_enum (.inl (uncoded (enums E hE))) x) (Nat.le_max_left _ _)) h)
/-- **`leading` drops below an encoder that the scope does not declare**: the drop that the encoder route needs. -/
theorem leading_encode (keep : ∀ e a, R e a → due (fun _ => False) (coders sc) a ≤ due (fun _ => False) (coders sc) e)
    (hf : isEncoder f = true) (free : ¬ Declared sc f) :
    (∀ a, EncodeInput (.call f args) a → leading (.hoist a) sc < leading (.hoist (.call f args)) sc) ∧
      ∀ s, EncodeGenerated R (.call f args) s → leading (.stmt s) sc < leading (.hoist (.call f args)) sc := by
  obtain ⟨builtin, other⟩ := encoder_name hf
  simp only [List.mem_cons, not_or] at other
  refine encode_drops (D := fun _ _ => False) (u := coders) keep hf ?_ id
  rw [coders_eq other.1, LeadingCount.lead_encoder builtin (all_free free)]; exact Nat.one_pos
/-- **It drops below the internal decoder** where the scope declares neither that name nor `#sliceDecode`. -/
theorem leading_decode [FreshNames] (keep : ∀ e a, R e a → due (fun _ => False) (coders sc) a ≤ due (fun _ => False) (coders sc) e)
    (enums : ∀ E, (lookupBy E C.enums).isSome = true → E ∉ callValueName :: CallCodings.coders)
    (free : ¬ Declared sc abiDecodeName) (slice : ¬ Declared sc "#sliceDecode")
    (h : DecodeGenerated C R (.call abiDecodeName args) s) :
    leading (.stmt s) sc < leading (.hoist (.call abiDecodeName args)) sc := by
  have paid : coders sc abiDecodeName = 1 := by
    rw [coders_eq (by decide)]
    exact LeadingCount.lead_one (by decide) (all_free free) (by
      simpa [LeadingCount.shares, abiDecodeName, CallCodings.coding, CallCodings.coders, OutputCodings.coders] using all_free slice)
  exact decode_drops (D := fun _ _ => False) (u := coders) keep (paid ▸ Nat.one_pos) id
    (fun E x hE => paid ▸ due_enum (.inl (uncoded (enums E hE))) x) h
end Leading
/-! ## `calls` -/
section Calls
/-- The charges of `calls`. -/
noncomputable abbrev callCharges : String → Nat :=
  charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call)
theorem calls_trades : Trades (due (Spared sc) callCharges) 1 sc := by
  have zero (f) (h : f ∈ ["#sliceIndex", sliceViewName, "abi.decode", abiDecodeName, "abi.encode"]) : callCharges f = 0 :=
    (if_neg (by revert f; decide)).trans (by revert f; decide)
  exact due_trades (zero _ (by simp)) (zero _ (by simp)) (by rw [zero "abi.decode" (by simp)]; exact Nat.zero_le _)
    (fun _ => .inr (zero _ (by simp))) (fun _ => .inr (zero _ (by simp))) (fun _ => .inr (zero _ (by simp)))
/-- **`calls` rises at no request.** -/
theorem calls_asks (keep : ∀ e a, R e a → due (Spared sc) callCharges a ≤ due (Spared sc) callCharges e)
    (h : Asks C R sc e a) : calls (.hoist a) sc ≤ calls (.hoist e) sc :=
  hoist_stays (G := fun sc => due (Spared sc) callCharges) (asks_low mild calls_trades keep h)
/-- **Nor at a statement**, if no enum of the contract is named `#callValue` or `#slice`. -/
theorem calls_writes [FreshNames] (keep : ∀ e a, R e a → due (Spared sc) callCharges a ≤ due (Spared sc) callCharges e)
    (enums : ∀ E, (lookupBy E C.enums).isSome = true → E ≠ callValueName ∧ E ≠ "#slice")
    (h : Writes C R sc e s) : calls (.stmt s) sc ≤ calls (.hoist e) sc :=
  stmt_stays (G := fun sc => due (Spared sc) callCharges)
    (writes_low mild calls_trades keep (fun _ E x _ _ hE =>
      Nat.le_trans (due_enum (.inr (.inr (.inr (enums E hE)))) x) (Nat.le_max_left _ _)) h)
/-- **`calls` drops at a slice copy**, in every scope: it pays for the loops of the copy. -/
theorem calls_copy {view : RawExpr} (keep : ∀ e a, R e a → due (Spared sc) callCharges a ≤ due (Spared sc) callCharges e)
    (h : SliceGenerated R (.call "#sliceCopy" [view]) s) (other : ¬ EntryRawPrelude.FromRaw (.call "#sliceCopy" [view]) s) :
    calls (.stmt s) sc < calls (.hoist (.call "#sliceCopy" [view])) sc :=
  copy_drops (D := Spared) (u := fun _ => callCharges) keep
    (Nat.lt_of_lt_of_eq (by decide : 0 < 3) ((if_neg (by decide)).trans (by decide)).symm) h other
end Calls
/-! ## `loops` -/
section Loops
open SlicePayment (cost paymentAt)
private theorem cost_most (as : List RawExpr) : exprPotentials (SlicePayment.withCalls fun _ => 0) as = most (cost fun _ => 0) as := by
  induction as <;> simp_all [exprPotentials, most]
private theorem cost_call (f : String) (as : List RawExpr) : cost (fun _ => 0) (.call f as) = most (cost fun _ => 0) as := by
  simp only [exprPotential, cost_most]; exact Nat.zero_add _
/-- The payment of an expression is a mild measure, though `**` pays. -/
theorem loops_mild : Mild (cost fun _ => 0) where
  part e := by
    cases e <;> simp only [RawExpr.parts, ← cost_most, exprPotential, exprPotentials] <;> omega
  free e h := by
    cases e <;> first
      | (cases h; done)
      | (simp only [RawExpr.parts, ← cost_most, exprPotential, exprPotentials, SlicePayment.withCalls, LoopPayment.hoistWeights]; omega)
      | (rename_i op _ _; cases op <;> first
          | (cases h; done)
          | (simp only [RawExpr.parts, ← cost_most, exprPotential, exprPotentials, SlicePayment.withCalls, LoopPayment.hoistWeights]; omega))
  written f as _ := Nat.le_of_eq (cost_call f as)
  named f ns as bs h := by
    rw [cost_call]; exact Nat.le_trans h (Nat.le_trans (Nat.le_of_eq (cost_most as).symm) (Nat.le_add_left _ _))
theorem loops_trades : Trades (cost fun _ => 0) 0 sc := by
  have yields {f h} : Yields (cost fun _ => 0) 0 f h := fun as bs low => by
    rw [cost_call, cost_call]; omega
  refine ⟨yields, fun v _ as bs rest low => ?_, fun _ => yields, fun _ => yields, fun _ => yields⟩
  simp only [cost_call, most]; omega
/-- **`loops` rises at no request.** -/
theorem loops_asks (keep : ∀ e a, R e a → cost (fun _ => 0) a ≤ cost (fun _ => 0) e) (h : Asks C R sc e a) :
    loops (.hoist a) sc ≤ loops (.hoist e) sc :=
  Nat.le_trans (asks_low loops_mild loops_trades keep h) (Nat.le_of_eq (Nat.zero_max _))
/-- **Nor at what the member and early built-ins write**: `**` pays for the loop of its block. -/
theorem loops_writes (keep : ∀ e a, R e a → cost (fun _ => 0) a ≤ cost (fun _ => 0) e)
    (h : ScopedGenerated R sc e s ∨ EarlyGenerated R e s) : loops (.stmt s) sc ≤ loops (.hoist e) sc :=
  have low := BuiltinLoopPaymentCharges.noRise_of_charges (C := { vars := [], funs := [] }) (u := fun _ => 0)
    ⟨rfl, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _⟩ keep
  h.elim (fun h => low.1.statement sc e s h.2) (low.2.statement sc e s)
/-- **Nor at the held index of a slice.** -/
theorem loops_held (keep : ∀ e a, R e a → cost (fun _ => 0) a ≤ cost (fun _ => 0) e) {ix ix' : RawExpr}
    (off len past : RawExpr) (x : String) (h : R ix ix') : loops (.stmt (.decl (.named "uint") x (some ix'))) sc ≤
      loops (.hoist (.call "#sliceIndex" [off, len, ix, past])) sc := by
  have low := Nat.le_trans (keep _ _ h) (loops_mild.mem (e := .call "#sliceIndex" [off, len, ix, past]) (.tail _ (.tail _ (.head _))))
  simpa [paymentAt, SlicePayment.stmtCost, LoopCodings.peak, LoopCodings.peaks, RawStmt.exprs, RawStmt.blocks, most,
    ElabLoopMeasure.stmtCount] using low
end Loops
/-! ## Where the repair fails -/
section Fails
variable {β : Type} [WellFoundedRelation β] {q : Call → ElabScope → β}
private theorem loop_pays {c b} : 0 < loops (.stmt (.whileLoop {} c b)) sc := by
  simp only [SlicePayment.paymentAt, SlicePayment.stmtCost, ElabLoopMeasure.stmtCount]; omega
private theorem bytes_loop [FreshNames] : DecodeGenerated C R (.call abiDecodeName [.name "b", .name "bytes", .num 0, .num 1])
    (DecodeDeclaredSlice.bytesLoop "b" "o" "L" "x" "j") :=
  .bytes "o" "L" "x" "j" (.memory "b" nofun) (by decide) (DecodeDeclaredSlice.bytesLoop_mem ..)
/-- **`loops` rises at the loop of a slice copy**, of an encoder and of a decoder, whose calls it does not charge. -/
theorem loops_rise [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) :
    ∀ e ∈ [RawExpr.call "#sliceCopy" [.call "#sliceDesc" [.name "b", .num 0, .num 0]], .call "abi.encode" [.name "b"],
        .call abiDecodeName [.name "b", .name "bytes", .num 0, .num 1]],
      ∃ s, (SliceGenerated R e s ∧ ¬ EntryRawPrelude.FromRaw e s ∨ EncodeGenerated R e s ∨ DecodeGenerated C R e s) ∧
        loops (.hoist e) sc < loops (.stmt s) sc := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨_, .inl ⟨.copy (.named "uint") "L" "j" "r" (ElabCallHeight.inlineSliceOpen_desc "t" "b" (.num 0) (.num 0)) .word
    (.tail _ (.tail _ (.tail _ (.head _)))), ?_⟩, loop_pays⟩,
    ⟨.whileLoop {} (.num 0) [], .inr (.inl (.intro rfl (.loop (.num 0) nofun))), loop_pays⟩,
    ⟨_, .inr (.inr bytes_loop), loop_pays⟩⟩
  rintro ⟨f, t, b, i, j, v, pre, rest, eq, -⟩; simp at eq
/-- A statement that ties at zero in the first two components and pays for a loop is not below its call. -/
private theorem not_below {i j : Call} (first : leading j sc = 0) (second : calls j sc = 0) (third : loops j sc < loops i sc) :
    ¬ WellFoundedRelation.rel (rank q i sc) (rank q j sc) := fun low => by
  rcases Prod.lex_def.mp low with h | ⟨-, h⟩
  · exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq h first)
  rcases Prod.lex_def.mp h with h | ⟨-, h⟩
  · exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq h second)
  rcases Prod.lex_def.mp h with h | ⟨h, -⟩
  · exact Nat.lt_asymm h third
  · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq third h)
/-- **So the rank rises below `#abiDecode` where the scope declares `#sliceDecode`**, whatever comes after `loops`. -/
theorem decode_fails [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (declared : Declared sc "#sliceDecode") :
    let e := RawExpr.call abiDecodeName [.name "b", .name "bytes", .num 0, .num 1]
    ∃ s, DecodeGenerated C R e s ∧ ¬ WellFoundedRelation.rel (rank q (.stmt s) sc) (rank q (.hoist e) sc) := by
  have free {D u} (h : u abiDecodeName = 0) : due D u (.call abiDecodeName [.name "b", .name "bytes", .num 0, .num 1]) - 1 = 0 := by
    rw [due_call, owed]; simp only [most, due, h]; repeat' split
    all_goals rfl
  refine ⟨_, bytes_loop, not_below (free ?_) (free ((if_neg (by decide)).trans (by decide))) loop_pays⟩
  rw [coders_eq (by decide), LeadingCount.lead_zero_iff, LeadingCount.counted, show LeadingCount.shares abiDecodeName = ["#sliceDecode"] from rfl,
    List.all_cons, CallCodings.coding, CallCodings.coding, show sc.funs.all (·.1 != "#sliceDecode") = false by simpa using declared]
  simp
/-- **`leading` does not drop at an enum named like `#callValue` or like a charged encoder or decoder.** -/
theorem enum_ties [FreshNames] (R : RawExpr → RawExpr → Prop) {E : String} (enum : (lookupBy E C.enums).isSome = true)
    (coder : E ∈ callValueName :: CallCodings.coders) (charged : coders sc E = 1) :
    ∃ s, DecodeGenerated C R (EntryEnumNames.request E 0 1) s ∧
      leading (.hoist (EntryEnumNames.request E 0 1)) sc ≤ leading (.stmt s) sc := by
  obtain ⟨w, x, gen⟩ := EntryEnumNames.convert_generated (C := C) R enum
    ((by decide : ∀ f ∈ callValueName :: CallCodings.coders, dynBytesTy f = false) E coder)
  refine ⟨_, gen, Nat.sub_le_sub_right (Nat.le_trans ?_ ((weigh_le.mp (Nat.le_refl _)).1 _ (.head _))) 1⟩
  have unwritten : ¬ Written E := by
    rcases List.mem_cons.mp coder with rfl | h
    · exact fun w => DispatchReserve.callable_written _ w (.inl rfl)
    · exact fun w => PassCodings.coding_unwritten w h
  have : coders sc abiDecodeName ≤ 1 := by rw [coders_eq (by decide)]; exact Bool.toNat_le _
  change due _ (coders sc) (.call abiDecodeName _) ≤ due _ (coders sc) (.call E _)
  rw [due_call, due_call]; simp only [owed, if_neg unwritten, charged, most, due, and_false, if_false]
  split <;> omega
/-- **No measure with the landed conditions drops at an enum named like the public or the internal decoder**, if the
request of the one for the other is level: the conversion costs what the call does. -/
theorem decoder_enum [FreshNames] (R : RawExpr → RawExpr → Prop) (L : Conditions (G sc)) {E : String}
    (enum : (lookupBy E C.enums).isSome = true) (decoder : E ∈ ["abi.decode", abiDecodeName])
    (request : ∀ a, DecodeRequest C (.call "abi.decode" [.name "b", .name E]) a →
      comp G k (.hoist a) sc ≤ comp G k (.hoist (.call "abi.decode" [.name "b", .name E])) sc) :
    ∃ s, DecodeGenerated C R (EntryEnumNames.request E 0 1) s ∧
      comp G k (.hoist (EntryEnumNames.request E 0 1)) sc ≤ comp G k (.stmt s) sc := by
  have zero (as : List RawExpr) (h : ∀ a ∈ as, (∃ x, a = .name x) ∨ ∃ n, a = .num n) : most (G sc) as ≤ 0 :=
    most_le.mpr fun a ha => by rcases h a ha with ⟨x, rfl⟩ | ⟨n, rfl⟩ <;> exact L.node_le rfl nofun
  obtain ⟨w, x, gen⟩ := EntryEnumNames.convert_generated (C := C) R enum ((by decide : ∀ f ∈ ["abi.decode", abiDecodeName], dynBytesTy f = false) E decoder)
  refine ⟨_, gen, Nat.le_trans ?_ (Nat.sub_le_sub_right (n := G sc (.call E [.name w]))
    (Nat.le_trans ((weigh_le.mp (Nat.le_refl _)).1 _ (.head _)) (Nat.le_refl _)) k)⟩
  have same {f as bs} (h : ∀ a ∈ bs, (∃ x, a = .name x) ∨ ∃ n, a = .num n) : G sc (.call f bs) ≤ G sc (.call f as) :=
    L.call f as bs (Nat.le_trans (zero bs h) (Nat.zero_le _))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at decoder
  rcases decoder with rfl | rfl
  · refine Nat.le_trans (Nat.sub_le_sub_right (same (by simp)) k) (Nat.le_trans (request _ (.internal _ _ rfl))
      (Nat.sub_le_sub_right (same (by simp)) k))
  · exact Nat.sub_le_sub_right (same (by simp)) k
end Fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.asks_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms asks_low
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.writes_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms writes_low
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.due_trades' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms due_trades
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.encode_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encode_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.decode_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.copy_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms copy_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.leading_asks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_asks
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.leading_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_writes
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.leading_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_encode
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.leading_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_decode
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.calls_asks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calls_asks
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.calls_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calls_writes
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.calls_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calls_copy
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.loops_asks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loops_asks
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.loops_writes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loops_writes
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.loops_held' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loops_held
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.loops_rise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loops_rise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.decode_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.enum_ties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms enum_ties
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist.decoder_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decoder_enum
end Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist
