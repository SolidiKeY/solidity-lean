import Solidity.Correctness.Elab.KnotStable.RankClosed.DeclaredCallValueReserved
import Solidity.Correctness.Elab.KnotStable.RankClosed.EncodingRoute
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryEnumNames
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRawPrelude
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryScoped
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntrySlices
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTail

/-!
# The count of wide calls at the hoist routes

`EntryEnumNames.repaired` puts `spread`, the count of calls with two arguments or more, between the leading count
and the payment. By `EntryEnumNames.insert` an old comparison passes where `spread` does not rise or the leading
count drops. This file compares `spread` at requests and statements whose parent is a `.hoist` or a `.callRet`.

* **Level** (`spread` does not rise), under `Meets`, six facts about the charge, and `Keeps`, that hoisting returns
  nothing costlier: the slice requests and the held and copy statements (`slice_request`, `slice_statement`), the
  member and early routes (`member_request`, `early_request`, `member_statement`), the calls below a `.callRet` of
  `#callValue`, declared or not (`callValue_clauses`), and, if the callee `Pays`, the call tail (`tail_request`) and
  the shapes of an ordinary Outside call (`outside_shapes`). `Pays`: it costs what each declared function does.
* **Leading drop**, where `insert` asks nothing of `spread`: the encoders, where the encoder is charged
  (`EncodingRoute.input_count`, `encoding_statement`).
* **The dispatch**: a hoist `go(a, b)` becomes a chain that calls each candidate with the same arguments. At
  `reservedV2` every callee pays outside `Clash`, the scopes that declare `#callValue` or `#sliceDecode`
  (`reserved_pays`). In a scope that declares `#callValue` alone it rises at a tie (`dispatch_rises`).
* **The repair** (`raised`) is `reservedV2` outside `Clash` and the charge of the leading component inside. `Meets`
  holds (`raised_meets`), every undeclared callee pays but those of `EntryTail.Unpaid` in `Clash` (`raised_pays`,
  `raised_tail`), and the decoder bounds stay (`raised_decoder`), for outputs that count nothing (`raised_outputs`).

Open, and false at the repaired charge where `#callValue` is declared, each with an exact request that rises at a
tie of the leading count: the dispatch of an undeclared `Unpaid` callee (`unpaid_rises`), and a statement that opens a `#sliceRaw`
(`prelude_rises`, under `RawOpenAgrees`). Outside `Clash` the first is level and the second is not compared. The
second drops in the count `EntryRawPrelude.depth` put in front (`depth_hoist`), at a third charge that meets
`EntryRawPrelude.Opens` and under `RawOpenAgrees`. The statement arm is not treated. Nothing here assembles the
rank or proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist
open Semantics ElabV2 ElabV3 ElabV3.StructLiterals ElabAgree ElabAgree.HoistBuiltinDecreases
open ElabAgree.CallDispatchConditional CallArm
open DecodeDeclaredSlice (reservedV2 leadV2)
open DispatchReserve (charge scheme value roots charged)
open EntryEnumNames (wide wides wide_le wides_count call_le spread repaired insert)
open ElabCaptureProof (CaptureAtom captureAtom_cases)
open EntryRawPrelude (FromRaw)
open Encodings (EncodeInput EncodeGenerated)
open LoopCodings (most most_le peak peaks_le)
open NestedOrdinaryOutside (Shapes)
open NestedCallLift (CallValueClauses)
open OutputCodings (count callWeights)
open ScopedEntryRoute (ScopedRequest ScopedGenerated)
open TailLexLift (TailRequest)

abbrev Declared (sc : ElabScope) (f : String) : Prop := sc.funs.any (·.1 == f) = true
abbrev Undeclared (sc : ElabScope) (f : String) : Prop := sc.funs.all (·.1 != f) = true

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {c : String → Nat}
  {d : ElabScope → String → Nat} {sc : ElabScope} {n : Nat} {e a : RawExpr} {s : RawStmt}
  {f : String} {args : List RawExpr} {i : Call}

/-! ## What a statement charges -/

theorem charged_iff {P : RawExpr → Prop} : (∀ e ∈ charged (.stmt s), P e) ↔
    (∀ e ∈ s.exprs, P e) ∧ (∀ e ∈ roots s, P e) ∧
      ∀ b ∈ s.blocks, ∀ t ∈ b, ∀ e ∈ charged (.stmt t), P e := by
  rw [charged, RawStmt.flatMapDeep_eq]
  simp only [List.mem_append, List.mem_flatMap, charged]
  grind

theorem wides_le : wides c args ≤ n ↔ ∀ a ∈ args, wide c a ≤ n := by
  induction args <;> simp_all [wides, Nat.max_le]

theorem wide_mem (h : a ∈ args) : wide c a ≤ wides c args := wides_le.mp (Nat.le_refl _) a h

theorem args_le : wides c args ≤ wide c (.call f args) := Nat.le_add_left _ _

/-- The charged expressions of `s` cost at most `n`. -/
abbrev Low (c : String → Nat) (n : Nat) (s : RawStmt) : Prop := ∀ e ∈ charged (.stmt s), wide c e ≤ n

theorem spread_hoist : spread d (.hoist e) sc = wide (d sc) e := Nat.max_zero _

theorem spread_callRet {res w t k r x} :
    spread d (.callRet f args res w t k r x) sc = wide (d sc) (.call f args) := Nat.max_zero _

set_option hygiene false in
local macro "low" : tactic => `(tactic| (
  try clear keep
  try clear out
  simp [Low, charged, RawStmt.flatMapDeep, RawStmt.exprs, RawLoopSpec.exprs, roots, wide, wides] at *
  <;> try omega))
set_option hygiene false in
/-- `low` at each statement of the list that `hs` reads. -/
local macro "each" : tactic => `(tactic| (
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  repeat' first | subst hs | rcases hs with rfl | hs
  all_goals low))

/-- **What the comparisons use of the charge** in one scope. -/
structure Meets (c : String → Nat) (sc : ElabScope) : Prop where
  literal : c bytesLitName = 0
  view : c sliceViewName = 0
  element : c "#sliceIndex" ≤ c "#sliceAt"
  decode : c "abi.decode" ≤ c "#sliceDecode"
  recover : Undeclared sc "ecrecover" → c "abi.encode" ≤ c "ecrecover"
  callValue : ∀ g, c g ≤ c callValueName

/-- What `R` returns costs no more than what was asked. -/
abbrev Keeps (c : String → Nat) (R : RawExpr → RawExpr → Prop) : Prop :=
  ∀ e a, R e a → wide c a ≤ wide c e

/-- Outputs that count nothing (`EntryEnumNames.outputs`) are kept. -/
theorem keeps_of_zero (zero : ∀ e a, R e a → count c a = 0) : Keeps c R := fun e a r =>
  Nat.le_trans (Nat.le_trans (wide_le a) (Nat.le_of_eq (zero e a r))) (Nat.zero_le _)

theorem literal_free (z : c bytesLitName = 0) (bs : List Nat) : wide c (.bytesLit bs) = 0 := by
  have : wides c (bs.map .num) ≤ 0 := wides_le.mpr fun e he => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; exact Nat.le_refl _
  simp only [RawExpr.bytesLit, wide, z]; split <;> omega

/-! ## Slices -/

theorem slice_ops (x y : RawExpr) : wide c (sliceAdd x y) ≤ max (wide c x) (wide c y) ∧
    wide c (sliceSub x y) ≤ max (wide c x) (wide c y) := by
  unfold sliceAdd sliceSub
  constructor <;> split <;> simp only [wide] <;> omega

theorem view_le {t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
    (run : inlineSliceOpen t view = .ok (v, pre)) :
    wide c v.off ≤ wides c [view] ∧ wide c v.fin ≤ wides c [view] ∧ wide c v.len ≤ wides c [view] := by
  have two : wide c v.off ≤ wides c [view] ∧ wide c v.fin ≤ wides c [view] := by
    rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ run with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩
    · simp only [wide, wides]; omega
    · have atom {x} (h : ElabSliceOpen.BoundAtom x) : wide c x = 0 := by
        unfold ElabSliceOpen.BoundAtom at h; split at h <;> first | rfl | cases h
      obtain ⟨h, k⟩ := ElabSliceOpen.inlineSliceOpen_raw_atoms _ _ _ _ _ _ run
      rw [atom h, atom k]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  exact ⟨two.1, two.2, Nat.le_trans (slice_ops ..).2 (Nat.max_le.mpr ⟨two.2, two.1⟩)⟩

theorem held_le (keep : Keeps c R) {a b : RawExpr} (h : Held R a b) : wide c b ≤ wide c a := by
  rcases h with h | ⟨x, rfl⟩
  · exact keep _ _ h
  · exact Nat.zero_le _

/-- **No slice request rises.** -/
theorem slice_request (M : Meets (d sc) sc) (keep : Keeps (d sc) R) (h : SliceRequest R e a) :
    spread d (.hoist a) sc ≤ spread d (.hoist e) sc := by
  rw [spread_hoist, spread_hoist]
  have := M.element; have := M.decode; have := M.view
  cases h with
  | shifted n hb hi =>
    have := held_le keep hb; have := held_le keep hi; simp only [wide, wides]; omega
  | offset off len ix past h =>
    rename_i xv
    have := (slice_ops (c := d sc) off xv).1
    have : wide (d sc) xv = 0 := by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    simp only [wide, wides]; omega
  | element ix run => have := view_le (c := d sc) run; simp [wide, wides] at *; omega
  | length run => have := view_le (c := d sc) run; simp [wide, wides] at *; omega
  | decode rest run =>
    have := view_le (c := d sc) run; simp [wide, wides] at *; grind

/-- **A slice statement does not rise, or opens a `#sliceRaw`.** -/
theorem slice_statement (keep : Keeps (d sc) R) (h : SliceGenerated R e s) :
    spread d (.stmt s) sc ≤ spread d (.hoist e) sc ∨ FromRaw e s := by
  rw [spread_hoist]
  cases h with
  | held off len past x out =>
    have := keep _ _ out
    exact .inl (most_le.mpr (by low))
  | prelude rest hf run hs =>
    rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ run with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
    · cases hs
    · exact .inr ⟨_, _, _, _, _, _, _, _, rfl, run, hs⟩
  | @copy _ view v _ _ _ T L j r run hc hs =>
    have := view_le (c := d sc) run
    have := (slice_ops (c := d sc) v.off (.name j)).1
    refine .inl (most_le.mpr ?_)
    unfold sliceCopyBody at hs
    cases hc <;> each

/-! ## Members, early builtins -/

theorem named_le (ps : List String) (ns : List String) (args : List RawExpr) :
    wides c (ps.map fun g => (lookupBy g (ns.zip args)).getD (.num 0)) ≤ wides c args :=
  wides_le.mpr fun a ha => by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
    cases h : lookupBy g (ns.zip args) with
    | none => exact Nat.zero_le _
    | some e => exact wide_mem (List.of_mem_zip (lookupBy_eq_some_mem h)).2

theorem operand_le (h : a ∈ operands e) : wide c a ≤ wide c e := by
  cases e <;> simp only [operands, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals first
    | exact Nat.le_trans (wide_mem h) (Nat.le_add_left _ _)
    | exact wide_mem h
    | (rcases h with rfl | rfl | rfl <;> simp only [wide] <;> omega)

/-- **No request of the member routes rises** at the names the scope reads. -/
theorem member_request (recover : Undeclared sc "ecrecover" → d sc "abi.encode" ≤ d sc "ecrecover")
    (h : ScopedRequest C sc e a) : spread d (.hoist a) sc ≤ spread d (.hoist e) sc := by
  rw [spread_hoist, spread_hoist]
  cases h with
  | operand h => exact operand_le h
  | named f ns args =>
    have := named_le (c := d sc) ((C.structFields f).map (·.1)) ns args
    simp only [namedCall, wide]; split <;> omega
  | ecrecover args free => exact call_le (recover free) (Nat.le_refl _) (Nat.le_refl _)

/-- **No request of the early builtins rises**, at any charge. -/
theorem early_request (h : EarlyRequest e a) : spread d (.hoist a) sc ≤ spread d (.hoist e) sc := by
  rw [spread_hoist, spread_hoist]
  cases h with
  | erc7201 a => simp [erc7201Synth, wide, wides]
  | prefixWord a w hf hn => simp [wide, wides]

theorem atom_free (z : c bytesLitName = 0) (h : CaptureAtom a) : wide c a = 0 := by
  rcases captureAtom_cases a h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨bs, rfl⟩
  case inr.inr.inr.inr => exact literal_free z bs
  all_goals rfl

/-- **No statement of the member routes or of the early builtins rises.** -/
theorem member_statement (literal : d sc bytesLitName = 0)
    (recover : Undeclared sc "ecrecover" → d sc "abi.encode" ≤ d sc "ecrecover")
    (keep : Keeps (d sc) R) (h : ScopedGenerated R sc e s ∨ EarlyGenerated R e s) :
    spread d (.stmt s) sc ≤ spread d (.hoist e) sc := by
  rw [spread_hoist]
  refine most_le.mpr ?_
  rcases h with ⟨free, h⟩ | h
  · cases h with
    | power hx hy body hs =>
      have := atom_free literal hx; have := atom_free literal hy
      have := literal_free literal ((encodePanic 0x11).map UInt8.toNat)
      cases body
      generalize RawExpr.bytesLit ((encodePanic 0x11).map UInt8.toNat) = panic at *
      each
    | shortLeft b x short h => have := keep _ _ h; low
    | shortRight a b x short => split <;> low
    | conditional h body hs =>
      have := keep _ _ h
      cases body <;> each
    | assign l h held =>
      have := keep _ _ h
      rcases held with rfl | atom
      · low
      · have := atom_free literal atom; low
    | opAssign => low
    | array hs =>
      simp only [inlineArrayBody, List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩
      · low
      · have := wide_mem (c := d sc) (List.fst_mem_of_mem_zipIdx hm); low
    | bytes _ hs =>
      simp only [bytesLiteralBody, List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨⟨a, i⟩, _, rfl⟩ <;> low
    | hashBytes _ _ h => have := keep _ _ h; low
    | recoverBytes _ h =>
      have := keep _ _ h; have := recover (free (by decide)); low
      grind
    | hashWord => low
  · cases h with
    | @prefixBytes _ a _ _ _ h =>
      have := keep _ _ h
      have : wide (d sc) (HoistBytesPrefix.operand a) ≤ wide (d sc) a := by
        unfold HoistBytesPrefix.operand; split <;> simp [wide, wides]
      low
    | prefixStep a _ _ hs =>
      simp only [HoistBytesPrefix.stmts, List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨i, _, rfl⟩
      · low
      · unfold HoistBytesPrefix.step; low

/-! ## Dispatches -/

/-- `f` costs at least what each function in scope does. -/
def Pays (c : String → Nat) (sc : ElabScope) (f : String) : Prop := ∀ g, Declared sc g → c g ≤ c f

theorem names_free {as : List RawExpr} (h : DispatchNames as) : wides c as = 0 :=
  Nat.le_zero.mp <| wides_le.mpr fun a ha => by obtain ⟨x, rfl⟩ := h a ha; exact Nat.le_refl _

theorem target_le (h : Operand args e) : wide c e ≤ wides c args := by
  rcases h with h | ⟨z, rfl⟩
  · exact wide_mem h
  · exact Nat.zero_le _

theorem capture_low (h : Capture (Operand args) s) : Low c (wides c args) s := by
  obtain ⟨e, T, y, he, rfl | rfl | rfl⟩ := h <;> (have := target_le (c := c) he; low)

theorem candidate_low [FreshNames] {as : List RawExpr} {res : Option (Var × PrimTy)} {g : String} (h : wide c (.call g as) ≤ n) :
    Low c n (candidateCall res as g) := by
  have : ∀ e ∈ as, wide c e ≤ n := fun e he => Nat.le_trans (wide_mem he) (Nat.le_trans args_le h)
  rcases res with _ | ⟨x, p⟩ <;> simp [candidateCall, Low, charged, RawStmt.flatMapDeep, RawStmt.exprs, roots, h] <;>
    grind [wide]

theorem chain_low (z : c bytesLitName = 0) {tag : RawExpr} {dst : String} {as : List RawExpr}
    {fail : RawStmt} (ht : wide c tag ≤ n) (hf : fail = .revert ∨ fail = panicRevert) :
    ∀ cands : List (String × Nat), (∀ x ∈ cands, wide c (.call x.1 as) ≤ n) →
      Low c n (CallArm.memoryChain tag dst as fail cands)
  | [], _ => by
    have := literal_free z ((encodePanic 0x51).map UInt8.toNat)
    rcases hf with rfl | rfl <;> simp [CallArm.memoryChain, panicRevert, Low, charged, RawStmt.flatMapDeep, RawStmt.exprs, roots, this]
  | x :: xs, h => by
    have ih := chain_low z (dst := dst) ht hf xs fun y hy => h y (.tail _ hy)
    have := h x (.head _)
    simp only [Low, CallArm.memoryChain, List.foldr_cons] at *
    rw [charged_iff]
    refine ⟨by simpa [RawStmt.exprs, wide] using ht, nofun, ?_⟩
    simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by simp [charged, RawStmt.flatMapDeep, RawStmt.exprs, roots, this]; simp [wide], ih⟩

theorem external_low {r : RawExpr} {g : String} {as : List RawExpr} (h : GeneratedExtCall r g as s)
    (hr : wide c r ≤ n) (ha : wides c as ≤ n) : Low c n s := by
  have := wides_le.mp ha
  cases h <;> simp [Low, charged, RawStmt.flatMapDeep, RawStmt.exprs, roots, hr] <;> grind [wide]

theorem selector_low {r sl : String} {as : List RawExpr} {k : Nat} (h : SelectorChain r sl as k s)
    (ha : wides c as ≤ n) : Low c n s := by
  induction h with
  | other e => exact external_low e (Nat.zero_le _) (by simpa [wides, wide] using ha)
  | test g sel _ e ih =>
    have := external_low (c := c) (n := n) e (Nat.zero_le _) ha
    simp only [Low] at *
    rw [charged_iff]; simp only [RawStmt.exprs, RawStmt.blocks, roots]; simp_all [wide]

/-! ## The call tail -/

/-- No request of a conversion's argument, at any depth, costs more than the argument. -/
theorem requests_le (z : d sc bytesLitName = 0) (keep : Keeps (d sc) R)
    (h : HoistCallTailDecreases.Requests C R a i) : spread d i sc ≤ wide (d sc) a := by
  induction h with
  | call f args => rw [spread_hoist]; exact Nat.le_refl _
  | named f ns args =>
    have := named_le (c := d sc) ((C.structFields f).map (·.1)) ns args
    rw [spread_hoist]; simp only [wide]; split <;> omega
  | @operand e a i h _ ih =>
    refine Nat.le_trans ih ?_
    cases e <;> simp only [HoistCallTailDecreases.operands, List.mem_cons, List.not_mem_nil, or_false] at h
    all_goals first | (rcases h with rfl | rfl | rfl <;> simp only [wide] <;> omega) | cases h
  | @generated e s g =>
    have out {a b} (h : HoistCallTailDecreases.Output R a b) : wide (d sc) b ≤ wide (d sc) a := by
      rcases h with ⟨x, rfl⟩ | h
      · exact Nat.zero_le _
      · exact keep _ _ h
    refine most_le.mpr ?_
    cases g with
    | power T r i ha hb hs =>
      have := out ha; have := out hb
      have := literal_free z ((encodePanic 0x11).map UInt8.toNat)
      unfold HoistCallTailDecreases.powerBlock at hs
      generalize RawExpr.bytesLit ((encodePanic 0x11).map UInt8.toNat) = panic at *
      each
    | shortCircuit x short h hs =>
      have := keep _ _ h
      split at hs <;> each
    | ternary T x h hs =>
      have := keep _ _ h
      each
    | assign h => have := out h; low
    | opAssign => low

theorem call_paid {g : String} {as : List RawExpr} (pays : c g ≤ c f) (names : DispatchNames as)
    (len : as.length ≤ args.length) : wide c (.call g as) ≤ wide c (.call f args) :=
  call_le pays len (by rw [names_free names]; exact Nat.zero_le _)

/-- **No request of the call tail rises**, if an undeclared callee pays. -/
theorem tail_request (z : d sc bytesLitName = 0) (callValue : ∀ g, d sc g ≤ d sc callValueName)
    (keep : Keeps (d sc) R) (pays : Undeclared sc f → Pays (d sc) sc f)
    (r : TailRequest C R sc f args i) : spread d i sc ≤ spread d (.hoist (.call f args)) sc := by
  rw [spread_hoist]
  have up {n} (h : n ≤ wides (d sc) args) : n ≤ wide (d sc) (.call f args) := Nat.le_trans h args_le
  cases r with
  | conversion _ _ r => exact up (Nat.le_trans (requests_le z keep r) (wide_mem (.head _)))
  | argument _ _ ha r => exact up (Nat.le_trans (requests_le z keep r) (wide_mem ha))
  | lateCopy T y x => exact most_le.mpr (by low)
  | declaredResult _ _ _ prepared len =>
    rw [spread_callRet]
    refine call_le (Nat.le_refl _) len (wides_le.mpr fun b hb => ?_)
    rcases prepared b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | h⟩
    · exact wide_mem hb
    · exact Nat.zero_le _
    · exact Nat.le_trans (keep _ _ h) (wide_mem ha)
  | valueResult => rw [spread_callRet]; exact Nat.le_refl _
  | structCapture y _ _ _ hm =>
    have own := up (wide_mem (List.of_mem_zip hm).2)
    refine most_le.mpr ?_
    unfold StructLiterals.capture; split <;> low
  | structWrite _ order hs =>
    refine most_le.mpr ?_
    simp only [writes, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨m, a⟩, hm, rfl⟩
    · low
    have own : wide (d sc) a ≤ wide (d sc) (.call f args) := by
      have ha := (List.of_mem_zip hm).2
      rcases order with ⟨_, rfl⟩ | ⟨_, ys, rfl⟩
      · exact up (wide_mem ha)
      · obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha; exact Nat.zero_le _
    low
  | base _ r =>
    exact up (Nat.le_trans (requests_le z keep r) (by simp only [wide, wides]; omega))
  | push T x _ out =>
    have := keep _ _ out
    clear pays callValue
    exact most_le.mpr (by low)
  | redirect _ known =>
    rw [spread_hoist]
    exact call_le (callValue _) (Nat.le_succ _) (Nat.le_max_right _ _)
  | @dispatchCapture _ _ h rest T y e s v he hs =>
    have held : Operand args e := by
      rcases v.callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | he <;>
        simp_all [Operand]
    refine most_le.mpr ?_
    have := up (target_le held)
    each
  | @dispatchTree _ _ h rest tag dst ys cands v ht length size known =>
    have held : Operand args tag := by
      rcases v.callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases ht with rfl | he | he <;>
        simp_all [Operand]
    have few : rest.length ≤ args.length := by
      rcases v.callee with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    have paid : Pays (d sc) sc f := by
      rcases v.callee with ⟨rfl, _⟩ | ⟨free, _⟩
      · exact fun g _ => callValue g
      · exact pays free
    refine most_le.mpr (chain_low z (up (target_le held)) (by split <;> simp) cands fun x hx => ?_)
    exact call_paid (paid _ (known x hx)) (fun a ha => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha; exact ⟨y, rfl⟩) (by simpa [length] using few)

/-! ## Calls at a `.callRet` -/

variable {res : Option (Var × PrimTy)} {w : Nat} {t rn sf : Bool}

/-- **No shape of an ordinary Outside call rises**, if its name pays. -/
theorem outside_shapes [FreshNames] (z : d sc bytesLitName = 0) (pays : Pays (d sc) sc f) :
    Shapes C sc f args res fun i =>
      spread d i sc ≤ spread d (.callRet f args res w t false rn sf) sc := by
  simp only [spread_callRet]
  constructor
  case capture => exact fun s hs => Nat.le_trans (most_le.mpr (capture_low hs)) args_le
  case destination => exact fun T y => most_le.mpr (by low)
  case memoryChain =>
    exact fun tag dst as cands ht hn hl hc =>
      most_le.mpr (chain_low z (Nat.le_trans (target_le ht) args_le) (by unfold memoryFail; split <;> simp)
        cands fun x hx => call_paid (pays _ (hc.2 x hx)) hn hl)
  case candidate =>
    exact fun _ g as hg hn hl =>
      most_le.mpr (candidate_low (call_paid (pays _ hg) hn (Nat.le_of_eq hl)))
  case selectorChain =>
    exact fun _ r sl as n s ha _ _ chain =>
      most_le.mpr (selector_low chain (Nat.le_trans (wides_le.mpr fun a h => target_le (ha a h)) args_le))
  all_goals exact fun _ => by intros; exact most_le.mpr (by low)

/-- **No request below a call of `#callValue` rises**, declared or not. -/
theorem callValue_clauses [FreshNames] (z : d sc bytesLitName = 0)
    (callValue : ∀ g, d sc g ≤ d sc callValueName) {h : RawExpr} {rest : List RawExpr} :
    CallValueClauses C sc h rest res w rn fun i =>
      spread d i sc ≤ spread d (.callRet callValueName (h :: rest) res w t false rn sf) sc := by
  simp only [spread_callRet]
  have go (g) : wide (d sc) (.call g rest) ≤ wide (d sc) (.call callValueName (h :: rest)) :=
    call_le (callValue g) (Nat.le_succ _) (Nat.le_max_right _ _)
  have own : wide (d sc) h ≤ wide (d sc) (.call callValueName (h :: rest)) :=
    Nat.le_trans (wide_mem (.head _)) args_le
  constructor
  case named => exact fun g _ => by rw [spread_callRet]; exact go g
  case callee => exact fun ty y => most_le.mpr (by low)
  case captured => exact fun k => most_le.mpr (candidate_low (go (seName k)))
  case member =>
    rintro r r' g s rfl hr hs
    refine most_le.mpr (external_low hs ?_ (Nat.le_trans args_le (go g)))
    rcases hr with rfl | rfl
    · exact own
    · exact Nat.zero_le _
  case capture => exact fun _ s hs => Nat.le_trans (most_le.mpr (capture_low hs)) args_le
  case destination => exact fun _ T y => most_le.mpr (by low)
  case memoryChain =>
    exact fun _ tag dst as cands fail ht hn hl _ hc hf =>
      most_le.mpr (chain_low z (Nat.le_trans (target_le ht) args_le) hf cands fun x hx =>
        call_paid (callValue _) hn (Nat.le_trans (Nat.le_of_eq hl) (Nat.le_succ _)))

/-! ## Where the leading count drops -/

/-- **Every statement that a charged encoder generates drops in the leading count**, so `insert` asks nothing of
`spread`. Its inputs drop by `EncodingRoute.input_count`. -/
theorem encoding_statement {h : ElabScope → String → Nat} (paid : EncoderCodings.Charges (d sc) f)
    (keep : ∀ e a, R e a → count (d sc) a ≤ count (d sc) e) (g : EncodeGenerated R (.call f args) s) :
    value (fun sc => scheme (d sc) (h sc) .leading) (.stmt s) sc <
      value (fun sc => scheme (d sc) (h sc) .leading) (.hoist (.call f args)) sc := by
  cases g with
  | intro _ g =>
    have pos {a} := EncodingRoute.input_count (u := d sc) (args := args) (a := a) paid
    have least : 0 < count (d sc) (.call f args) := Nat.lt_of_lt_of_le paid.call (Nat.le_add_right _ _)
    have low := EncoderCodings.encoded_le (n := count (d sc) (.call f args) - 1) paid.byte (fun v hv => by
      cases hv with
      | literal h _ => have := pos h; omega
      | hoisted h r => have := pos h; have := keep _ _ r; omega
      | name x => exact Nat.zero_le _) g
    have none : s.flatMapDeep roots = [] := by
      clear low
      induction g with
      | loop _ _ ih => rw [RawStmt.flatMapDeep_eq]; simpa [roots, RawStmt.blocks] using ih
      | _ => rw [RawStmt.flatMapDeep_eq] <;> rfl
    have := LeadingCount.peak_le_stmtCount (d sc) s
    rw [SliceGeneratedReserve.leading_eq none]
    change _ < count (d sc) (.call f args)
    omega

/-! ## The two charges -/

/-- The scopes that declare a function whose name `reservedV2` charges. -/
def Clash (sc : ElabScope) : Prop := Declared sc callValueName ∨ Declared sc "#sliceDecode"

/-- The names that the repaired charge raises: those of `RaisedEntry.Raised`, but only in a scope of `Clash`. -/
def Kept (sc : ElabScope) (f : String) : Prop := f = callValueName ∨ Clash sc ∧ RaisedEntry.Raised sc f

/-- **The repaired charge of `spread`**: `reservedV2`, but in a scope of `Clash` the charge of the leading
component `RaisedEntry.entry 1 leadV2 .leading`. -/
noncomputable abbrev raised : ElabScope → String → Nat := EntrySlices.lead Kept

theorem kept_raised (h : Kept sc f) : RaisedEntry.Raised sc f := h.elim .inl (·.2)

/-- **`leadV2` with a reserve of one at `K` meets the conditions.** -/
theorem lead_meets {K : ElabScope → String → Prop} (names : EntryScoped.Names K)
    (reserves : ∀ sc, EntrySlices.Reserves (K sc)) (own : K sc callValueName) :
    Meets (EntrySlices.lead K sc) sc := by
  have M := EntryScoped.leading_meets names sc
  have S := (EntrySlices.reserved_charges reserves sc).1
  have view : EntrySlices.lead K sc sliceViewName = 0 := (if_neg (reserves sc).view).trans
    ((DecodeDeclaredSlice.leadV2_other (by decide)).trans (LeadingCount.lead_other (by decide)))
  refine ⟨M.free _ (.fixed (by decide)), view, S.element, by have := S.decode; omega, M.recover, fun g => ?_⟩
  have := DecodeDeclaredSlice.leadV2_le_one sc g
  simp only [charge, if_pos own]; split <;> omega

/-- The repaired charge meets the conditions. -/
theorem raised_meets (sc : ElabScope) : Meets (raised sc) sc := by
  have N := EntryScoped.raised_names
  have S sc := (EntrySlices.raised_reserves sc).1
  have up {sc f g} (ne : f ≠ callValueName) (h : RaisedEntry.Raised sc f → RaisedEntry.Raised sc g)
      (k : Kept sc f) : Kept sc g := .inr ((k.resolve_left ne).imp_right h)
  exact lead_meets ⟨fun _ _ h => N.written _ _ (kept_raised h), fun _ free => up (by decide) (N.recover _ free),
    fun _ free => up (by decide) (N.slot _ free)⟩ (fun sc => ⟨up (by decide) (S sc).index, up (by decide) (S sc).decode,
      fun h => (S sc).view (kept_raised h)⟩) (.inl rfl)

/-- `reservedV2` meets the conditions. -/
theorem reserved_meets (sc : ElabScope) : Meets (reservedV2 sc) sc :=
  lead_meets (K := fun _ => (· = callValueName))
    ⟨fun _ _ e w => DispatchReserve.callable_written _ w (.inl e), fun _ _ => (absurd · (by decide)),
      fun _ _ => (absurd · (by decide))⟩ (fun _ => by constructor <;> (simp only []; decide)) rfl

/-- **At `reservedV2`** every name pays outside `Clash`: no declared function is charged. -/
theorem reserved_pays (free : ¬ Clash sc) : Pays (reservedV2 sc) sc f := fun g hg => by
  have : reservedV2 sc g = 0 := by
    rw [reservedV2, charge, if_neg (by rintro rfl; exact free (.inl hg)), leadV2, SliceCodings.settled,
      if_neg (by rintro rfl; exact free (.inr hg)), PassCodings.codingIn, CallCodings.coding,
      show sc.funs.all (·.1 != g) = false by simpa [Declared] using hg, Bool.and_false]
    rfl
  omega

/-- **At the repaired charge** every undeclared name pays, but those of `EntryTail.Unpaid` in a scope of `Clash`. -/
theorem raised_pays (free : Undeclared sc f) (paid : Clash sc → ¬ EntryTail.Unpaid f) : Pays (raised sc) sc f := by
  by_cases clash : Clash sc
  · intro g _
    have := DecodeDeclaredSlice.leadV2_le_one sc g
    have mem : Kept sc f := .inr ⟨clash, (RaisedEntry.raised_undeclared free).resolve_right (paid clash)⟩
    simp only [charge, if_pos mem]; split <;> omega
  · have same : raised sc = reservedV2 sc := funext fun g => by
      simp only [charge, Kept, clash, false_and, or_false]; split <;> rfl
    rw [same]; exact reserved_pays clash

/-- **At the repaired charge no request of the call tail rises**, for a callee that is declared or that pays. -/
theorem raised_tail (keep : Keeps (raised sc) R) (paid : Undeclared sc f → Clash sc → ¬ EntryTail.Unpaid f)
    (r : TailRequest C R sc f args i) : spread raised i sc ≤ spread raised (.hoist (.call f args)) sc :=
  tail_request (raised_meets sc).literal (raised_meets sc).callValue keep (fun free => raised_pays free (paid free)) r

/-! ## Where it rises at a tie -/

/-- From `j` to `i` the leading count of the entry charges ties and `spread c` rises, so the rank with `spread c`
has no drop there, whatever comes after it. -/
structure RisesAt (c : ElabScope → String → Nat) (sc : ElabScope) (i j : Call) : Prop where
  tie : value (RaisedEntry.entry 1 leadV2 .leading) i sc = value (RaisedEntry.entry 1 leadV2 .leading) j sc
  rise : spread c j sc < spread c i sc

theorem RisesAt.stays {c : ElabScope → String → Nat} {i j : Call} (h : RisesAt c sc i j) (B : ElabScope → DispatchReserve.Scheme)
    (q : Call → ElabScope → Nat) : ¬ WellFoundedRelation.rel
      (repaired (RaisedEntry.entry 1 leadV2 .leading) (spread c) B q i sc)
      (repaired (RaisedEntry.entry 1 leadV2 .leading) (spread c) B q j sc) := fun drop => by
  have ⟨tie, rise⟩ := h
  rcases StatementLexLift.rel_iff.mp drop with drop | ⟨eq, _⟩
  · rcases StatementLexLift.rel_iff.mp drop with drop | ⟨eq, _⟩
    · have := StatementLexLift.falls_nat_iff.mp (StatementLexLift.rel_iff.mp drop); omega
    · have := congrArg (·.2) eq; simp only at this; omega
  · have := congrArg (·.1.2) eq; simp only at this; omega

/-- A scope that declares `#callValue` alone. -/
private abbrev one : ElabScope := LeadingCount.declares callValueName

private theorem entry_one (free : Undeclared one f) (word : ¬ EntryTail.Unpaid f) :
    charge (RaisedEntry.Raised one) 1 (leadV2 one) f = 1 ∧ raised one f = 1 := by
  have := DecodeDeclaredSlice.leadV2_le_one one f
  have mem := (RaisedEntry.raised_undeclared free).resolve_right word
  simp only [charge, if_pos mem, if_pos (show Kept one f from .inr ⟨.inl (by decide), mem⟩)]; omega

private theorem own_one : charge (RaisedEntry.Raised one) 1 (leadV2 one) callValueName = 1 ∧
    raised one callValueName = 1 ∧ reservedV2 one callValueName = 1 := by
  have := DecodeDeclaredSlice.leadV2_le_one one callValueName
  simp only [reservedV2, charge, if_pos (show RaisedEntry.Raised one callValueName from .inl rfl),
    if_pos (show Kept one callValueName from .inl rfl), if_true]
  omega

private theorem go_paid : ¬ EntryTail.Unpaid "go" := (·.elim (RaisedEntry.unwritten rfl (by decide)) (by decide))

private theorem two_request {R} (hf : f ∈ ["go", sliceViewName]) (e e' : RawExpr) :
    TailRequest { vars := [], funs := one.funs } R one f [e, e']
      (TailDispatchAssembly.tree one (.name f) "x" ["y", "z"] [(callValueName, 1)]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  have cast : castTy? f = none := by
    have word : ¬ TryPushCodings.Written f := by rcases hf with rfl | rfl <;> exact RaisedEntry.unwritten rfl (by decide)
    cases h : castTy? f with
    | none => rfl
    | some _ => exact (word (.primitive (.inr (.inl (by rw [h]; rfl))))).elim
  have early : Conversion.earlierBuiltin f = false := by rcases hf with rfl | rfl <;> decide
  refine .dispatchTree "x" (ys := ["y", "z"]) (h := .name f) (rest := [e, e']) ?_ (.inl rfl) rfl (Nat.le_refl _) (by decide)
  refine ⟨⟨⟨?_, ?_, by rw [early, Bool.and_false]⟩, ?_, ?_⟩, .inr ⟨?_, rfl, rfl⟩, ?_⟩
  case refine_3 => simp only [Conversion.select, early, cast]; rcases hf with rfl | rfl <;> rfl
  case refine_6 => rintro _ ⟨⟩; rcases hf with rfl | rfl <;> decide
  all_goals rcases hf with rfl | rfl <;> first | rfl | decide

local macro "count_out" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [value, spread, charged, wide, wides, RaisedEntry.entry, scheme, DispatchReserve.Scheme.weight,
    CallArm.memoryChain, RawStmt.flatMapDeep, RawStmt.exprs, roots, exprPotential, exprPotentials, callWeights, peak,
    LoopCodings.peaks, most, show (one.selfFrame || one.retainFailureData) = false from rfl, $ts,*])

/-- **At `reservedV2`** the hoist of `go(a, b)`, for the undeclared name `go`, rises to the test chain of its
dispatch, in a contract and scope with the one function `#callValue`. -/
theorem dispatch_rises (R : RawExpr → RawExpr → Prop) : ∃ (C : Contract) (sc : ElabScope) (i : Call),
    TailRequest C R sc "go" [.name "a", .name "b"] i ∧
      RisesAt reservedV2 sc i (.hoist (.call "go" [.name "a", .name "b"])) := by
  have go : reservedV2 one "go" = 0 := (if_neg (by decide)).trans
    ((DecodeDeclaredSlice.leadV2_other (by decide)).trans (LeadingCount.lead_other (by decide)))
  have ⟨go', _⟩ := entry_one (by decide) go_paid
  have ⟨own, _, own'⟩ := own_one
  exact ⟨_, one, _, two_request (.head _) _ _, by count_out [go', own], by count_out [go, own']⟩

/-- **At the repaired charge an `Unpaid` callee is still open to it**: `#sliceV(go(0), b)` rises in that contract
and scope. The leading count ties, so its comparison does not settle this one. -/
theorem unpaid_rises (R : RawExpr → RawExpr → Prop) : ∃ (C : Contract) (sc : ElabScope) (i : Call),
    TailRequest C R sc sliceViewName [.call "go" [.num 0], .name "b"] i ∧
      RisesAt raised sc i (.hoist (.call sliceViewName [.call "go" [.num 0], .name "b"])) := by
  have view : charge (RaisedEntry.Raised one) 1 (leadV2 one) sliceViewName = 0 :=
    (if_neg (EntrySlices.raised_reserves one).1.view).trans
      ((DecodeDeclaredSlice.leadV2_other (by decide)).trans (LeadingCount.lead_other (by decide)))
  have ⟨go, _⟩ := entry_one (by decide) go_paid
  have ⟨own, own', _⟩ := own_one
  exact ⟨_, one, _, two_request (.tail _ (.head _)) _ _, by count_out [go, view, own],
    by count_out [(raised_meets one).view, own']⟩

/-- **At the repaired charge the prelude of a raw slice rises in that scope**: `#sliceLength` of the view
`SliceRawBoundsReserved.crossed`, for the opener that `RawOpenAgrees` describes. -/
theorem prelude_rises (agrees : SliceRawOpenTransfer.RawOpenAgrees) : ∃ s,
    FromRaw (.call "#sliceLength" [SliceRawBoundsReserved.crossed]) s ∧
      RisesAt raised one (.stmt s) (.hoist (.call "#sliceLength" [SliceRawBoundsReserved.crossed])) := by
  obtain ⟨v, pre, run⟩ := EntryRawPrelude.crossed_first agrees "t"
  have paid : ∀ f ∈ EntryRawPrelude.viewNames,
      charge (RaisedEntry.Raised one) 1 (leadV2 one) f = 1 ∧ raised one f = 1 := fun f hf => by
    refine entry_one (by revert f; decide) ?_
    simp only [EntryRawPrelude.viewNames, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (·.elim (RaisedEntry.unwritten rfl (by decide)) (by decide))
  simp only [EntryRawPrelude.viewNames, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at paid
  exact ⟨_, ⟨_, _, _, _, _, _, _, _, rfl, run, .head _⟩,
    by count_out [EntryRawPrelude.crossedAt, SliceRawBoundsReserved.crossed, SlicePayment.startAt, paid],
    by count_out [EntryRawPrelude.crossedAt, SliceRawBoundsReserved.crossed, SlicePayment.startAt, paid]⟩

/-! ## The repair keeps the decoder -/

/-- What every measured knot returns counts nothing at the entry charge and at the repaired one. -/
theorem raised_outputs [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract) :
    OutputsWithin (fun _ a => ∀ sc, count (EntrySlices.lead RaisedEntry.Raised sc) a = 0 ∧ count (raised sc) a = 0)
      (knotWith μ C) := fun e sc v run sc' => by
  have zero {K : ElabScope → String → Prop} (out : ∀ f, K sc' f → RaisedEntry.Raised sc' f) :=
    OutputCodings.outputs_count_zero (u := EntrySlices.lead K sc') μ C (fun f silent =>
      (if_neg fun h => (EntrySlices.raised_reserves sc').2 f silent (out f h)).trans <| Nat.le_zero.mp <|
        Nat.le_trans (DispatchReserve.charge_le _ f).1
          (Nat.le_of_eq (DecodeDeclaredSlice.reservedV2_silent sc' f silent))) e sc v run
  exact ⟨zero fun _ h => h, zero fun _ => kept_raised⟩

/-- **The decoder bounds hold with the repaired component**, in every contract and scope, for outputs that count
nothing. -/
theorem raised_decoder [FreshNames] (zero : ∀ e a, R e a → ∀ sc,
    count (EntrySlices.lead RaisedEntry.Raised sc) a = 0 ∧ count (raised sc) a = 0) :
    DecodeLexLift.DecodeBounds C R (repaired (RaisedEntry.entry 1 leadV2 .leading) (spread raised)
      RaisedEntry.payment (FreshCallValue.refined C)) := by
  have most (K : ElabScope → String → Prop) sc f : EntrySlices.lead K sc f ≤ 1 := by
    have := DecodeDeclaredSlice.leadV2_le_one sc f
    simp only [charge]; split <;> omega
  have up (K : ElabScope → String → Prop) sc f (two : f ∈ ["abi.decode", abiDecodeName]) (free : Undeclared sc f) :
      EntrySlices.lead K sc f = 1 := by
    have fact := (by decide : ∀ f ∈ ["abi.decode", abiDecodeName],
      f ∈ callValueName :: CallCodings.coders ∧ f ≠ "#sliceDecode" ∧ f ≠ callValueName) f two
    have base : reservedV2 sc f = 1 := EntryEnumNames.charged_one fact.1 (by rwa [if_neg fact.2.1])
    rw [reservedV2, charge, if_neg fact.2.2] at base
    have := most K sc f; have := (DispatchReserve.charge_le (K := K sc) (r := 1) (leadV2 sc) f).1
    exact Nat.le_antisymm ‹_› (Nat.le_trans (Nat.le_of_eq base.symm) this)
  refine EntryEnumNames.decodeBounds (fun sc free => ?_) (fun sc free => ?_) (fun e a r sc => ?_)
    fun sc e a r => RefinedPotential.transfer_hoist (DecodeCodings.request_potential r sc)
  · have at_ K := up K sc _ (.head _) free
    refine ⟨Nat.le_trans (most ..) (Nat.le_of_eq (at_ _).symm), Nat.le_trans (most ..) (Nat.le_of_eq (at_ _).symm), ?_⟩
    have zero := (by decide : ∀ f ∈ ["abi.decode", abiDecodeName],
      SlicePayment.sliced LoopPayment.hoistWeights.call f = 0)
    have mem : RaisedEntry.Raised sc "abi.decode" := (RaisedEntry.raised_undeclared free).resolve_right
      (·.elim (PassCodings.coding_unwritten · (by decide)) (by decide))
    simp only [charge, zero _ (.head _), zero _ (.tail _ (.head _)), if_pos mem]
    split <;> omega
  · have at_ K := up K sc _ (.tail _ (.head _)) free
    exact ⟨Nat.lt_of_lt_of_eq Nat.zero_lt_one (at_ _).symm, fun f _ => Nat.le_trans (most _ sc f) (Nat.le_of_eq (at_ _).symm)⟩
  · have ⟨first, second⟩ := zero e a r sc; have := wide_le (c := raised sc) a
    exact ⟨Nat.le_trans (Nat.le_of_eq first) (Nat.zero_le _), by omega⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.slice_request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_request
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.slice_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_statement
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.member_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_statement
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.tail_request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tail_request
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.outside_shapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outside_shapes
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.callValue_clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue_clauses
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.keeps_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms keeps_of_zero
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.member_request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_request
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.early_request' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early_request
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.encoding_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoding_statement
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.raised_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_tail
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.dispatch_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.unpaid_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unpaid_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.prelude_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prelude_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.raised_decoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_decoder
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.reserved_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_meets
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.RisesAt.stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RisesAt.stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist.raised_outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_outputs
end Solidity.ElabKnotLaws.RankClosed.EntrySpreadHoist
