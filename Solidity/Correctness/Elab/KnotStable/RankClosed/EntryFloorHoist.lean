import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Encodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTailDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryScoped
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryEnumNames
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRawPrelude

/-! # The hoist outside the call tail, at any measure

What a hoist asks for and what it elaborates, outside the call tail, costs at most the call or the floor `k`,
at every measure of expressions that meets a few comparisons.

* **What is asked.** `Mild g`: an expression costs at least its parts, and atoms, tuples, operators other than
  `**`, the names that the passes write and named constructions cost no more than theirs. `Conditions` gives it
  (`Mild.of_conditions`). `Trades g k sc`: one comparison for each name that a hoist trades for another, asked
  for `abi.decode`, `ecrecover` and `erc7201` only where `sc` does not declare the name.
* **Requests**: `slice_request`, `member_request`, `early_request`, `encode_input`, `decode_request`; all in
  `asks_low`, for the relation `Asks`.
* **Statements**: `slice_statement`, `member_statement`, `early_statement`, `encode_statement`,
  `decode_statement`; all in `writes_low`, for `Writes`. An enum conversion `E(x)` is a hypothesis, and what opens
  a `#sliceRaw` (`EntryRawPrelude.FromRaw`) is left out. The outputs `R` may not raise the measure.
* **To components**: `hoist_stays` and `stmt_stays` for a level bound, `hoist_drops` and `stmt_drops` for a drop.
* **At a due** (`EntryTailDispatch.due`): `due_trades` reduces `Trades` to conditions on the charges, and
  `due_pays` is the drop at a charged name: of an encoder (`encode_drops`), of the internal decoder
  (`decode_drops`) and of a slice copy (`copy_drops`).

The conditions are sufficient; that each is necessary is not claimed. `Solidity.Goals.elabKernelTotal` is not
proved here. -/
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
/-- A bound down to the floor is one of the component. -/
theorem hoist_stays (low : G sc a ≤ max k (G sc e)) : comp G k (.hoist a) sc ≤ comp G k (.hoist e) sc := by
  simp only [comp]; omega
theorem stmt_stays (low : weigh (G sc) s ≤ max k (G sc e)) : comp G k (.stmt s) sc ≤ comp G k (.hoist e) sc := by
  simp only [comp]; omega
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
opens a `#sliceRaw` is left: see `Raw slices`. -/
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
/-- A charged name costs more than its arguments and the floor, unless it is spared on free arguments. -/
theorem due_pays (paid : 0 < u f) (unwritten : ¬ Written f) (spared : D f → 0 < most (due D u) args) :
    max 1 (most (due D u) args) < due D u (.call f args) := by
  rw [due_call, owed, if_neg unwritten]; split
  · next h => have := spared h.2; omega
  · omega
/-- An enum costs the floor if its name is free or spared. -/
theorem due_enum (h : u f = 0 ∨ D f) (x : String) : due D u (.call f [.name x]) ≤ 1 := by
  rw [due_call, owed]; simp only [most, due]; repeat' split
  all_goals first | omega | simp_all
end Due
/-! ## Strict drops -/
section Drops
private theorem encoder_name (h : isEncoder f = true) : f ∈ CallCodings.coders ∧ encodeBuiltin f = true ∧
    f ∉ [callValueName, "abi.decode", abiDecodeName, "#sliceDecode"] := by
  simp only [isEncoder, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide
variable {D : ElabScope → String → Prop} {u : ElabScope → String → Nat}
  (keep : ∀ e a, R e a → due (D sc) (u sc) a ≤ due (D sc) (u sc) e)
include keep
omit keep in
private theorem mild {D u} : Mild (due D u) := .of_conditions conditions
/-- **Below an encoder** that is charged and not spared, every input and every statement drops. -/
theorem encode_drops (hf : isEncoder f = true) (paid : 0 < u sc f) (unspared : ¬ D sc f) :
    let p := comp (fun sc => due (D sc) (u sc)) 1
    (∀ a, EncodeInput (.call f args) a → p (.hoist a) sc < p (.hoist (.call f args)) sc) ∧
      ∀ s, EncodeGenerated R (.call f args) s → p (.stmt s) sc < p (.hoist (.call f args)) sc := by
  have pays := due_pays (args := args) paid (fun w => PassCodings.coding_unwritten w (encoder_name hf).1) fun h => absurd h unspared
  exact ⟨fun a h => hoist_drops pays (encode_input mild h), fun s h => stmt_drops pays (encode_statement mild keep h)⟩
/-- **Below the internal decoder**, charged at least what an enum of the contract is due, every statement drops. -/
theorem decode_drops [FreshNames] (paid : 0 < u sc abiDecodeName) (unspared : ¬ D sc abiDecodeName)
    (enums : ∀ E x, (lookupBy E C.enums).isSome = true → due (D sc) (u sc) (.call E [.name x]) ≤ u sc abiDecodeName)
    (h : DecodeGenerated C R (.call abiDecodeName args) s) : let p := comp (fun sc => due (D sc) (u sc)) 1
    p (.stmt s) sc < p (.hoist (.call abiDecodeName args)) sc := by
  refine stmt_drops (n := max (u sc abiDecodeName) (most (due (D sc) (u sc)) args)) ?_
    (decode_statement mild keep enums h)
  rw [due_call, owed, if_neg fun w => PassCodings.coding_unwritten w (by decide), if_neg fun h => unspared h.2]; omega
/-- **Below a slice copy** that is charged, every statement of the copy drops, though the name may be spared. -/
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
end Solidity.ElabKnotLaws.RankClosed.EntryFloorHoist
