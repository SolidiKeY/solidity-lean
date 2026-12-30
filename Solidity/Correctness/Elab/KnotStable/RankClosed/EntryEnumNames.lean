import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.DecoderReservedComparisons
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry

/-!
# The decoder drop for an enum named like a coder

An enum block of the decoder ends with `E x = E(w);`. The bounds of `DecodeDeclaredSlice` ask that no enum
`E` is named `#callValue` or like a coder. This file drops that condition.

* **Reached**, for each of the 13 names (`enum_reached`, two `#guard`s): the type is read before `E(w)` is hoisted.
* **At the old rank it fails** (`rankV2_fails`) where `E` is charged (`charged_one`): neither the payment nor
  `refined C` drops if `#abiDecode` is not declared. The other statements of the block drop (`others_drop`), and a loop that holds the
  conversion, as for an array of enums, rises (`loop_rises`). At an enum named `abi.decode` or `#abiDecode`
  no two charges by name do better (`decoders_fail`).
* **The repair** (`repaired`): between the leading count and the payment stands `spread`, a count of calls with
  two arguments or more. A conversion has one, `#abiDecode` four. The leading charge changes at no name.
  `reserved_bounds` is `DecodeBounds` there in every contract and scope and at every charge of heads, with
  the charges of `rankV2` (`decodeBounds_refined`) and of `RaisedEntry` (`entry_bounds`) as cases.
* **What it keeps**: the charge is `reservedV2`, so the facts about that charge stand. An old comparison passes
  where the component does not rise or the leading count drops (`insert`); `callValue_pays` is the step from
  `#callValue`. The field `call` of `TryPushCodings.Conditions` breaks (`call_fails`).

Not shown: that the component does not rise at the steps of the other routes that tie in the leading count, the
slice requests among them. Nothing here proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryEnumNames
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases
open ElabAgree.HoistBuiltinDecreases.Decode ElabAgree.HoistBuiltinDecreases.CallEntry
open CallCodings (coders) open DecodeCodings (Part generated_named generated_le request_charge)
open DecodeDeclaredSlice (rankV2 reservedV2 leadV2 leadingV2)
open DecodeLexLift (DecodeBounds Undeclared) open OutputCodings (count callWeights)
open StatementLexLift (rel_iff) open DispatchReserve (Scheme charge scheme value roots) open FreshCallValue (refined)
open ElabLoopMeasure (stmtCount) open LoopCodings (most most_le) open LoopPayment (hoistWeights)
open SliceDecodeCosts (Converts) open SlicePayment (sliced) open StatementLexLift renaming pair → lex

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {q : Call → ElabScope → Nat} {c d : String → Nat} {n : Nat}

mutual
/-- **The count of wide calls**: a call `f(as)` adds `c f` to its costliest argument only if it has two
arguments or more. A construction with named members always adds it. -/
def wide (c : String → Nat) : RawExpr → Nat
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => wide c a
  | .index a b | .binop _ a b | .assign a b | .opAssign _ a b => max (wide c a) (wide c b)
  | .ternary t a b | .modular _ t a b => max (wide c t) (max (wide c a) (wide c b))
  | .call f as => (if 2 ≤ as.length then c f else 0) + wides c as
  | .named f _ as => c f + wides c as
  | .tuple as => wides c as
  | .num _ | .name _ | .bool _ | .env _ => 0
/-- The largest `wide` of a list. -/
def wides (c : String → Nat) : List RawExpr → Nat
  | [] => 0 | a :: as => max (wide c a) (wides c as)
end

mutual
/-- It is at most the count, so it is zero wherever the count is. -/
theorem wide_le : ∀ e : RawExpr, wide c e ≤ count c e
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => by
    have := wide_le a; simp_all [wide, count, exprPotential, callWeights]
  | .index a b | .binop _ a b | .assign a b | .opAssign _ a b => by
    have := wide_le a; have := wide_le b; simp only [wide, count, exprPotential, callWeights] at *; omega
  | .ternary t a b | .modular _ t a b => by
    have := wide_le t; have := wide_le a; have := wide_le b
    simp only [wide, count, exprPotential, callWeights] at *; omega
  | .call f as | .named f _ as | .tuple as => by
    have := wides_count as; simp only [wide, count, exprPotential, callWeights] at *; grind
  | .num _ | .name _ | .bool _ | .env _ => Nat.zero_le _
theorem wides_count : ∀ as : List RawExpr, wides c as ≤ exprPotentials (callWeights c) as
  | [] => Nat.le_refl _
  | a :: as => by
    have := wide_le a; have := wides_count as; simp only [wides, exprPotentials, count] at *; omega
end

/-- **From a call to another**: no costlier name, no more arguments, none of them costlier. -/
theorem call_le {f g : String} {as bs : List RawExpr} (name : c g ≤ c f)
    (fewer : bs.length ≤ as.length) (low : wides c bs ≤ wides c as) :
    wide c (.call g bs) ≤ wide c (.call f as) := by
  simp only [wide]; grind

/-- **The new component**, over the expressions that an entry charges (`DispatchReserve.charged`): those of
a statement at every depth, with the calls that its call statements become. -/
def spread (d : ElabScope → String → Nat) (i : Call) (sc : ElabScope) : Nat :=
  most (wide (d sc)) (DispatchReserve.charged i)

/-- **The repaired rank**: `D` stands between the leading count and the payment. -/
abbrev repaired (S : ElabScope → Scheme) (D : Call → ElabScope → Nat) (B : ElabScope → Scheme)
    (q : Call → ElabScope → Nat) : Call → ElabScope → ((Nat × Nat) × Nat) × Nat :=
  lex (lex (lex (value S) D) (value B)) q

private theorem word_wide {V : RawExpr → Prop} (hV : ∀ v, V v → wide d v ≤ n) {e : RawExpr}
    (h : Word V e) : wide d e ≤ n := by
  induction h <;> simp_all [wide, Nat.max_le]

private theorem decoded_wide {V : RawExpr → Prop} (hV : ∀ v, V v → wide d v ≤ n) {s : RawStmt}
    (h : Decoded V s) : ∀ e ∈ DispatchReserve.charged (.stmt s), wide d e ≤ n := by
  have word {e} (h : Word V e) := word_wide hV h
  induction h <;> rw [DispatchReserve.charged, RawStmt.flatMapDeep_eq] <;>
    simp_all [RawStmt.exprs, RawLoopSpec.exprs, RawStmt.blocks, roots, wide, Nat.max_le, DispatchReserve.charged]
  grind

/-- **A generated statement costs no more than an argument**, whatever the enums of `C` are named: a
conversion has one argument. -/
theorem generated_wide [FreshNames] (keep : ∀ e a, R e a → wide d a ≤ wide d e) {as : List RawExpr}
    {s : RawStmt} (g : DecodeGenerated C R (.call abiDecodeName as) s) :
    ∀ e ∈ DispatchReserve.charged (.stmt s), wide d e ≤ wides d as := by
  obtain ⟨b, T, i, m, rfl, ⟨x, b', r, rfl⟩ | h⟩ := generated_named g
  · have := keep _ _ r
    rw [DispatchReserve.charged, RawStmt.flatMapDeep_eq]; simp [RawStmt.exprs, RawStmt.blocks, roots, wides]; omega
  · refine decoded_wide (fun v hv => ?_) h
    rcases hv with ⟨base, o, L, rfl, rfl | rfl⟩ | ⟨f, x, _, rfl⟩ <;> simp only [wides, wide] <;> grind

/-- **From the hoist of `#abiDecode` the component drops to every generated statement.** -/
theorem generated_drops [FreshNames] {D : ElabScope → String → Nat} (paid : 0 < D sc abiDecodeName)
    (keep : ∀ e a, R e a → wide (D sc) a ≤ wide (D sc) e) {e : RawExpr} {s : RawStmt}
    (g : DecodeGenerated C R e s) : spread D (.stmt s) sc < spread D (.hoist e) sc := by
  obtain ⟨as, rfl⟩ : ∃ as, e = .call abiDecodeName as := by cases g <;> exact ⟨_, rfl⟩
  obtain ⟨_, _, _, _, rfl, _⟩ := generated_named g
  refine Nat.lt_of_le_of_lt (most_le.mpr (generated_wide keep g)) ?_
  simp [spread, DispatchReserve.charged, most, wide, paid]

private theorem deep_sub (f : RawStmt → List RawExpr) {s t : RawStmt}
    (h : t ∈ s.flatMapDeep fun s => [s]) {e : RawExpr} (he : e ∈ t.flatMapDeep f) : e ∈ s.flatMapDeep f := by
  rw [RawStmt.flatMapDeep_eq] at h ⊢
  simp only [List.singleton_append, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨b, hb, r, hr, h⟩
  · rwa [RawStmt.flatMapDeep_eq] at he
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨r, hr, deep_sub f h he⟩⟩)
termination_by sizeOf s
decreasing_by exact SurfacePlainRun.sizeOf_blocks hb hr

/-- **The leading count does not rise to a generated statement** if no conversion, one to an enum included,
costs more than `#abiDecode`. -/
theorem generated_lead [FreshNames] {c h : ElabScope → String → Nat}
    (names : ∀ f, Converts C f → c sc f ≤ c sc abiDecodeName)
    (keep : ∀ e a, R e a → count (c sc) a ≤ count (c sc) e) {e : RawExpr} {s : RawStmt}
    (g : DecodeGenerated C R e s) : value (fun sc => scheme (c sc) (h sc) .leading) (.stmt s) sc ≤
      value (fun sc => scheme (c sc) (h sc) .leading) (.hoist e) sc := by
  have := LeadingCount.peak_le_stmtCount (c sc) s
  obtain ⟨as, rfl⟩ : ∃ as, e = .call abiDecodeName as := by cases g <;> exact ⟨_, rfl⟩
  have := generated_le (n := c sc abiDecodeName + exprPotentials (callWeights (c sc)) as)
    (fun f hf => Nat.le_trans (names f hf) (Nat.le_add_right _ _)) keep (Nat.le_add_left _ _) g
  simp only [value, Scheme.weight, DecoderReservedComparisons.generated_roots g, most, scheme, exprPotential,
    count] at *; simp only [callWeights] at *; omega

/-- **Every statement nested in a generated one is below the call**, itself and loop bodies included. -/
theorem nested_drops [FreshNames] {c d h : ElabScope → String → Nat} {B : ElabScope → Scheme}
    (paid : 0 < d sc abiDecodeName) (names : ∀ f, Converts C f → c sc f ≤ c sc abiDecodeName)
    (keep : ∀ e a, R e a → count (c sc) a ≤ count (c sc) e ∧ wide (d sc) a ≤ wide (d sc) e)
    {e : RawExpr} {s t : RawStmt} (g : DecodeGenerated C R e s) (inside : t ∈ s.flatMapDeep fun s => [s]) :
    WellFoundedRelation.rel (repaired (fun sc => scheme (c sc) (h sc) .leading) (spread d) B q (.stmt t) sc)
      (repaired (fun sc => scheme (c sc) (h sc) .leading) (spread d) B q (.hoist e) sc) :=
  rel_iff.mpr <| .first <| rel_iff.mpr <| .first <| rel_iff.mpr <| .of_le
    (Nat.le_trans (DecodeDeclaredSlice.nested_le inside)
      (generated_lead names (fun e a r => (keep e a r).1) g))
    (Nat.lt_of_le_of_lt (most_le.mpr fun _ he => most_le.mp (Nat.le_refl _) _ (deep_sub _ inside he))
      (generated_drops paid (fun e a r => (keep e a r).2) g))

private theorem nat_rel (a b : Nat) : InvImage WellFoundedRelation.rel sizeOf a b ↔ a < b := Iff.rfl
local macro "lexical" : tactic => `(tactic| (
  simp only [WellFoundedRelation.rel, Prod.lex_def, Prod.mk.injEq, nat_rel] at *; omega))

private theorem lex_le {A P : Call → ElabScope → Nat} {i j : Call} (a : A i sc ≤ A j sc)
    (p : P i sc ≤ P j sc) (low : q i sc < q j sc) :
    WellFoundedRelation.rel (lex (lex A P) q i sc) (lex (lex A P) q j sc) := by lexical

/-- **A comparison of the old rank passes to the repaired one** where the component does not rise, or where
the leading count drops. So a strict drop of the count, as the encoders have, needs nothing of `D`. -/
theorem insert {A P D : Call → ElabScope → Nat} {i j : Call} {sc sc' : ElabScope}
    (old : WellFoundedRelation.rel (lex (lex A P) q i sc) (lex (lex A P) q j sc'))
    (keep : A i sc < A j sc' ∨ D i sc ≤ D j sc') :
    WellFoundedRelation.rel (lex (lex (lex A D) P) q i sc) (lex (lex (lex A D) P) q j sc') := by lexical

/-- **The decoder bounds at the repaired rank, in every contract and scope**, for any charges `h`, `h'` of
heads. The leading charge `c` may tie at an enum's name; nothing is asked of the names in `C`. -/
theorem decodeBounds [FreshNames] {c d v h h' : ElabScope → String → Nat}
    (decoder : ∀ sc, Undeclared sc "abi.decode" → c sc abiDecodeName ≤ c sc "abi.decode" ∧
      d sc abiDecodeName ≤ d sc "abi.decode" ∧ v sc abiDecodeName ≤ v sc "abi.decode")
    (inner : ∀ sc, Undeclared sc abiDecodeName →
      0 < d sc abiDecodeName ∧ ∀ f, Converts C f → c sc f ≤ c sc abiDecodeName)
    (keep : ∀ e a, R e a → ∀ sc, count (c sc) a ≤ count (c sc) e ∧ wide (d sc) a ≤ wide (d sc) e)
    (last : ∀ sc e a, DecodeRequest C e a → q (.hoist a) sc < q (.hoist e) sc) :
    DecodeBounds C R (repaired (fun sc => scheme (c sc) (h sc) .leading) (spread d)
      (fun sc => scheme (v sc) (h' sc) .payment) q) where
  request sc e a free r := by
    obtain ⟨lead, new, pay⟩ := decoder sc free
    have le {S : ElabScope → Scheme} (atom : (S sc).w.atom = 0)
        (h : (S sc).w.call abiDecodeName ≤ (S sc).w.call "abi.decode") :
        value S (.hoist a) sc ≤ value S (.hoist e) sc := by
      obtain ⟨m, ha, he⟩ := request_charge r (S sc).w atom
      simp only [value, ha, he]; exact Nat.add_le_add_right h m
    have one := le (S := fun sc => scheme (c sc) (h sc) .leading) rfl lead
    have two := le (S := fun sc => scheme (v sc) (h' sc) .payment) rfl pay
    refine insert (lex_le one two (last sc e a r)) (.inr ?_)
    cases r with
    | internal b T => simp [spread, DispatchReserve.charged, most, wide, wides]; omega
  statement sc _ _ free g :=
    nested_drops (inner sc free).1 (inner sc free).2 (fun e a r => keep e a r sc) g
      (by rw [RawStmt.flatMapDeep_eq]; exact .head _)

theorem reservedV2_le_one (sc : ElabScope) (f : String) : reservedV2 sc f ≤ 1 := by
  have := DecodeDeclaredSlice.leadV2_le_one sc f
  rw [reservedV2, charge]; split <;> omega

/-- **Where the reserved charge is one**: at each of the 13 names that `sc` does not declare, and at
`#sliceDecode`, which production opens before it reads the scope, if `sc` does not declare `abi.decode`. -/
theorem charged_one {f : String} (coder : f ∈ callValueName :: coders)
    (free : Undeclared sc (if f = "#sliceDecode" then "abi.decode" else f)) : reservedV2 sc f = 1 := by
  refine Nat.le_antisymm (reservedV2_le_one sc f) ?_
  rw [reservedV2, charge]; split
  · exact Nat.le_max_right _ _
  · have mem : (if f = "#sliceDecode" then "abi.decode" else f) ∈ coders := by
      split <;> first | decide | exact (List.mem_cons.mp coder).resolve_left ‹_›
    have one : PassCodings.codingIn sc (if f = "#sliceDecode" then "abi.decode" else f) = 1 := by
      rw [PassCodings.codingIn, CallCodings.coding, List.contains_iff_mem.mpr mem,
        show List.all _ _ = true from free]; rfl
    rw [leadV2, SliceCodings.settled]; split at one <;> simp_all

/-- **`DecodeBounds` in every contract and scope at both reserves**, with no condition on the names of the
enums: for any raised names `K` with the decoders among the charged, and any charges `h`, `h'` of heads. -/
theorem reserved_bounds [FreshNames] {K : ElabScope → String → Prop} {u h h' : ElabScope → String → Nat}
    (low : ∀ sc f, u sc f ≤ 1)
    (one : ∀ sc, ∀ f ∈ ["abi.decode", abiDecodeName], Undeclared sc f → charge (K sc) 1 (u sc) f = 1)
    (pay : ∀ sc, Undeclared sc "abi.decode" → K sc abiDecodeName → K sc "abi.decode")
    (keep : ∀ e a, R e a → ∀ sc, count (charge (K sc) 1 (u sc)) a ≤ count (charge (K sc) 1 (u sc)) e ∧
      count (reservedV2 sc) a = 0) :
    DecodeBounds C R (repaired (fun sc => scheme (charge (K sc) 1 (u sc)) (h sc) .leading) (spread reservedV2)
      (fun sc => scheme (charge (K sc) 3 (sliced hoistWeights.call)) (h' sc) .payment) (refined C)) := by
  have most sc f : charge (K sc) 1 (u sc) f ≤ 1 := by have := low sc f; rw [charge]; split <;> omega
  refine decodeBounds (fun sc free => ?_) (fun sc free => ?_) (fun e a r sc => ⟨(keep e a r sc).1, ?_⟩)
    fun sc e a r => RefinedPotential.transfer_hoist (DecodeCodings.request_potential r sc)
  · rw [one sc _ (by simp) free, charged_one (f := "abi.decode") (by decide) free]
    refine ⟨most .., reservedV2_le_one .., ?_⟩
    have := (by decide : ∀ f ∈ ["abi.decode", abiDecodeName], sliced hoistWeights.call f = 0)
    rw [charge, charge, this _ (by simp), this _ (by simp)]; have := pay sc free; split <;> simp_all
  · rw [one sc _ (by simp) free, charged_one (f := abiDecodeName) (by decide) free]
    exact ⟨Nat.zero_lt_one, fun f _ => most sc f⟩
  · have := (keep e a r sc).2; have := wide_le (c := reservedV2 sc) a; omega

/-- **At the charges of `rankV2`**, for outputs that count nothing (`outputs`). -/
theorem decodeBounds_refined [FreshNames] (zero : ∀ e a, R e a → ∀ sc, count (reservedV2 sc) a = 0) :
    DecodeBounds C R (repaired leadingV2 (spread reservedV2) DispatchReserve.payment (refined C)) :=
  reserved_bounds DecodeDeclaredSlice.leadV2_le_one (fun sc f two free => charged_one
      ((by decide : ∀ f ∈ ["abi.decode", abiDecodeName], f ∈ callValueName :: coders) f two)
      (by rwa [if_neg ((by decide : ∀ f ∈ ["abi.decode", abiDecodeName], f ≠ "#sliceDecode") f two)]))
    (fun _ _ => (absurd · (by decide))) fun e a r sc => ⟨zero e a r sc ▸ Nat.zero_le _, zero e a r sc⟩

/-- **At the entry charges** of `RaisedEntry`, which raise the undeclared names of enums too. -/
theorem entry_bounds [FreshNames] {u : ElabScope → String → Nat} (low : ∀ sc f, u sc f ≤ 1)
    (keep : ∀ e a, R e a → ∀ sc, count (charge (RaisedEntry.Raised sc) 1 (u sc)) a ≤
      count (charge (RaisedEntry.Raised sc) 1 (u sc)) e ∧ count (reservedV2 sc) a = 0) :
    DecodeBounds C R (repaired (RaisedEntry.entry 1 u .leading) (spread reservedV2) RaisedEntry.payment
      (refined C)) := by
  have raised sc f (two : f ∈ ["abi.decode", abiDecodeName]) (free : Undeclared sc f) :
      RaisedEntry.Raised sc f :=
    have fact := (by decide : ∀ f ∈ ["abi.decode", abiDecodeName], f ∈ coders ∧ f ≠ sliceViewName) f two
    (RaisedEntry.raised_undeclared free).resolve_right (·.elim (PassCodings.coding_unwritten · fact.1) fact.2)
  exact reserved_bounds low (fun sc f two free => (if_pos (raised sc f two free)).trans
    (Nat.max_eq_right (low sc f))) (fun sc free _ => raised sc _ (by simp) free) keep

/-- **The premise holds of what every measured knot returns.** -/
theorem outputs [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract) :
    OutputsWithin (fun _ a => ∀ sc, count (reservedV2 sc) a = 0) (knotWith μ C) :=
  fun e sc v run sc' => OutputCodings.outputs_count_zero μ C
    (DecodeDeclaredSlice.reservedV2_silent sc') e sc v run

/-- **The condition that breaks**: `TryPushCodings.Conditions.call`, at every charged name and whatever the
contract is, for a call that gains a second argument. `call_le` is what is left of it. -/
theorem call_fails {f : String} (paid : 0 < c f) : ¬ TryPushCodings.Conditions (wide c) := fun h => by
  have := h.call f [.num 0] [.num 0, .num 0] (by simp [most, wide])
  simp [wide, wides] at this; omega

/-- **What replaces `Pays` at `#callValue`**: a call `g(bs)` that it becomes costs no more, if `bs` has at
most the arguments of the call, none costlier. -/
theorem callValue_pays {h : RawExpr} {as bs : List RawExpr} (g : String)
    (fewer : bs.length ≤ as.length) (low : wides (reservedV2 sc) bs ≤ wides (reservedV2 sc) as)
    {res res' : Option (Var × PrimTy)} {w w' : Nat} {t t' k k' r r' s s' : Bool} :
    spread reservedV2 (.callRet g bs res w t k r s) sc ≤
      spread reservedV2 (.callRet callValueName (h :: as) res' w' t' k' r' s') sc := by
  have one : reservedV2 sc g ≤ reservedV2 sc callValueName := by
    have := reservedV2_le_one sc g
    rw [show reservedV2 sc callValueName = _ from if_pos rfl]; omega
  simp only [spread, DispatchReserve.charged, most, Nat.max_zero]
  exact call_le one (Nat.le_succ_of_le fewer) (Nat.le_trans low (Nat.le_max_right _ _))

/-- The declaration that ends the block of an enum `E`. -/
def convert (E w x : String) : RawStmt := .decl (.named E) x (some (.call E [.name w]))
/-- The hoist `#abiDecode(b, T, i, m)` that asks for the block. -/
abbrev request (T : String) (i m : Nat) : RawExpr := .call abiDecodeName [.name "b", .name T, .num i, .num m]

/-- **The block of every enum has it**, whatever `E` is named; `bytes` and `string` are read as byte
strings instead. -/
theorem convert_generated [FreshNames] (R : RawExpr → RawExpr → Prop) {E : String}
    (enum : (lookupBy E C.enums).isSome = true) (plain : dynBytesTy E = false) :
    ∃ w x, DecodeGenerated C R (request E 0 1) (convert E w x) := by
  obtain ⟨_, g, _⟩ := DecodeCodings.enum_written (fun _ _ => False) (fun _ => 0) enum plain "b" 0 1
  cases g with
  | copy _ _ _ _ _ h => cases h
  | bytes _ _ _ _ _ dyn => rw [plain] at dyn; cases dyn
  | block input other blocks _ =>
    have none (h : lookupBy E C.enums = none) : False := by rw [h] at enum; cases enum
    cases blocks with
    | enum ty w x ms reads v ht he hr fw fx =>
      cases ht; exact ⟨w, x, .block input other (.enum _ w x ms reads v rfl he hr fw fx) (by simp [convert])⟩
    | value _ _ _ _ _ ht he => cases ht; exact (none he).elim
    | nested _ _ _ _ hg | nestedDyn _ _ _ _ _ _ _ hg | struct _ _ _ _ hg | fixed _ _ _ _ _ _ hg
    | array _ _ _ _ _ _ _ hg => exact (none (hg E rfl).1).elim

/-- **The declaration is not below the call** if the first two components do not rise from `E` to
`#abiDecode`: `refined C` does not drop either, for the conversion costs what the call does. -/
theorem convert_stays {A B : ElabScope → Scheme} {E : String}
    (atom : (A sc).w.atom = 0 ∧ (B sc).w.atom = 0) (up : (A sc).w.call abiDecodeName < (A sc).w.call E ∨
      (A sc).w.call abiDecodeName = (A sc).w.call E ∧ (B sc).w.call abiDecodeName ≤ (B sc).w.call E)
    (address : E ≠ "address") (literal : E ≠ bytesLitName) (T w x : String) (i m : Nat) :
    ¬ WellFoundedRelation.rel (lex (lex (value A) (value B)) (refined C) (.stmt (convert E w x)) sc)
      (lex (lex (value A) (value B)) (refined C) (.hoist (request T i m)) sc) := fun low => by
  have call {S : ElabScope → Scheme} (atom : (S sc).w.atom = 0) :
      value S (.hoist (request T i m)) sc = (S sc).w.call abiDecodeName := by
    simp [value, exprPotential, exprPotentials, atom]
  have stmt (S : ElabScope → Scheme) : (S sc).w.call E ≤ value S (.stmt (convert E w x)) sc :=
    Nat.le_trans (Nat.le_add_right _ _) (DispatchReserve.statement_call (.head _))
  have := call atom.1; have := call atom.2; have := stmt A; have := stmt B
  rcases rel_iff.mp low with low | ⟨eq, low⟩
  · rcases StatementLexLift.falls_nat_iff.mp (rel_iff.mp low) with low | ⟨_, low⟩ <;> omega
  · simp only [refined, FreshCallValue.selfCall?, show abiDecodeName ≠ callValueName by decide,
      false_and, if_false] at low
    exact SliceDecodeCosts.conversion_fails "b" T E w x i m address literal _
      (Nat.le_refl _) (Nat.lt_of_mul_lt_mul_left low)

private theorem unpaid : charge (· = callValueName) 3 (sliced hoistWeights.call) abiDecodeName = 0 := by
  rw [charge, if_neg (by decide)]; decide

/-- **At `rankV2` neither the payment nor `refined C` gives the drop**, for each of the 13 names: where
`#abiDecode` is not declared and the name of the enum is charged (`charged_one`), the bounds fail. -/
theorem rankV2_fails [FreshNames] {E : String} (coder : E ∈ callValueName :: coders)
    (enum : (lookupBy E C.enums).isSome = true) (free : Undeclared sc abiDecodeName)
    (charged : reservedV2 sc E = 1) : ¬ DecodeBounds C R (rankV2 (refined C)) := fun D => by
  obtain ⟨plain, address, literal⟩ := (by decide : ∀ f ∈ callValueName :: coders,
    dynBytesTy f = false ∧ f ≠ "address" ∧ f ≠ bytesLitName) E coder
  obtain ⟨w, x, g⟩ := convert_generated R enum plain
  have one := charged_one (f := abiDecodeName) (by decide) free
  exact convert_stays (C := C) ⟨rfl, rfl⟩ (.inr ⟨one.trans charged.symm, Nat.le_trans (Nat.le_of_eq unpaid) (Nat.zero_le _)⟩) address literal E w x 0 1 (D.statement sc _ _ free g)

/-- **Each other statement of an enum's block drops in the leading count**, whatever the enum is named:
they convert to no enum. -/
theorem others_drop [FreshNames] {b T : RawExpr} {src : ByteSrc} (input : DecodeInput b src)
    (free : Undeclared sc abiDecodeName) {w : String} {o m l : Nat} {reads : List RawStmt} {v : RawExpr}
    (read : abiDecodeAt "uint8" src w (.num o) = some (reads, v)) {s : RawStmt}
    (mem : s ∈ [headCheck src m] ++ reads ++ [.require (.binop .lt (.name w) (.num l))]) (i n : Nat) :
    value leadingV2 (.stmt s) sc < value leadingV2 (.hoist (.call abiDecodeName [b, T, .num i, .num n])) sc := by
  have hd := DecodeCodings.input_source (C := { vars := [] }) input
  have dec : Decoded (Part { vars := [] } b) s := by
    simp only [List.mem_append, List.mem_singleton] at mem
    rcases mem with (rfl | mem) | rfl
    · unfold headCheck; repeat' split
      all_goals first | exact .revert | exact .require (.arith rfl hd.len (.num _))
    · exact (DecodeCodings.word_decoded hd (.num _) read).1 s mem
    · exact .require (.arith rfl (.name _) (.num _))
  have names f (h : Converts { vars := [] } f) : reservedV2 sc f = 0 := by
    refine DecodeDeclaredSlice.reservedV2_silent sc f ?_
    rcases h with rfl | h | h | h
    · exact .inl (by unfold castTy?; split <;> rfl)
    · exact .inl (by unfold castTy?; split <;> simp_all)
    all_goals first | exact .inr (.inr h) | cases h
  have one := charged_one (f := abiDecodeName) (by decide) free
  have low := DecodeCodings.decoded_le (u := reservedV2 sc) (n := count (reservedV2 sc) b) (fun v hv => by
    rcases hv with ⟨base, o, L, rfl, hv⟩ | ⟨f, x, hf, rfl⟩
    · exact Nat.le_trans (argument_le _ (by rcases hv with rfl | rfl <;> simp)) (Nat.le_add_left _ _)
    · exact Nat.le_trans (Nat.le_of_eq (names f hf)) (Nat.zero_le _)) dec
  change max _ (most _ (s.flatMapDeep roots)) + 0 * _ <
    reservedV2 sc abiDecodeName + max (count (reservedV2 sc) b) _
  rw [DecoderReservedComparisons.decoded_roots dec, one, Nat.zero_mul]
  have : max _ 0 ≤ _ := Nat.max_le.mpr ⟨Nat.le_trans (LeadingCount.peak_le_stmtCount _ s) low, Nat.zero_le _⟩
  exact Nat.one_add _ ▸ Nat.lt_succ_of_le (Nat.le_trans this (Nat.le_max_left _ _))

/-- **A loop that holds the conversion rises**, whatever the last component is, as in the decoder of an
array of enums: the leading counts tie and the payment counts the loop. -/
theorem loop_rises {E w : String} (charged : reservedV2 sc E = 1) {s t : RawStmt}
    (inside : t ∈ s.flatMapDeep fun s => [s]) (holds : .call E [.name w] ∈ t.exprs)
    (loops : 1 ≤ stmtCount s) (T : String) (i m : Nat) : ¬ WellFoundedRelation.rel (rankV2 q (.stmt s) sc)
      (rankV2 q (.hoist (request T i m)) sc) := fun low => by
  have lead : 1 ≤ value leadingV2 (.stmt s) sc :=
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq charged.symm) (Nat.le_trans (Nat.le_add_right _ _)
      (DispatchReserve.statement_call (S := leadingV2) holds))) (DecodeDeclaredSlice.nested_le inside)
  have pay : 1 ≤ value DispatchReserve.payment (.stmt s) sc :=
    Nat.le_trans loops (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.le_add_left _ _))
  have first : value leadingV2 (.hoist (request T i m)) sc ≤ 1 := reservedV2_le_one sc abiDecodeName
  have second : value DispatchReserve.payment (.hoist (request T i m)) sc = 0 := unpaid
  rcases rel_iff.mp low with low | ⟨eq, _⟩
  · rcases StatementLexLift.falls_nat_iff.mp (rel_iff.mp low) with low | ⟨_, low⟩ <;> omega
  · have := (Prod.mk.inj eq).2; omega

/-- **For two of the names no charge of names helps**: whatever two schemes charge by name, the bounds fail
with `refined C` last if an enum is named `abi.decode` or `#abiDecode`, for the request of `abi.decode`
leaves `#abiDecode` at most what `abi.decode` costs. -/
theorem decoders_fail [FreshNames] {A B : ElabScope → Scheme} {E : String}
    (atom : (A sc).w.atom = 0 ∧ (B sc).w.atom = 0) (decoder : E ∈ ["abi.decode", abiDecodeName])
    (enum : (lookupBy E C.enums).isSome = true) (free : Undeclared sc "abi.decode")
    (inner : Undeclared sc abiDecodeName) :
    ¬ DecodeBounds C R (lex (lex (value A) (value B)) (refined C)) := fun D => by
  obtain ⟨plain, address, literal⟩ := (by decide : ∀ f ∈ ["abi.decode", abiDecodeName],
    dynBytesTy f = false ∧ f ≠ "address" ∧ f ≠ bytesLitName) E decoder
  obtain ⟨w, x, g⟩ := convert_generated R enum plain
  refine convert_stays (C := C) atom ?_ address literal E w x 0 1 (D.statement sc _ _ inner g)
  have up : (A sc).w.call abiDecodeName < (A sc).w.call "abi.decode" ∨
      (A sc).w.call abiDecodeName = (A sc).w.call "abi.decode" ∧
        (B sc).w.call abiDecodeName ≤ (B sc).w.call "abi.decode" := by
    have low := D.request sc _ _ free (.internal (.name "b") (.name "bytes") rfl)
    simp only [WellFoundedRelation.rel, Prod.lex_def, Prod.mk.injEq, nat_rel, value, exprPotential,
      exprPotentials, atom.1, atom.2, Nat.max_self, Nat.add_zero] at low
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at decoder
  exact decoder.elim (· ▸ up) (· ▸ .inr ⟨rfl, Nat.le_refl _⟩)

/-- The declaration of a value converted to the enum `E`, in the scope `sc`. -/
def Asks (E : String) (sc : ElabScope) (i : Call) (sc' : ElabScope) : Prop :=
  sc' = sc ∧ ∃ w x, i = .stmt (convert E w x)

private theorem stmts_mem {S : RawStmt → ElabM (SProg C)} {ss : List RawStmt} {s : RawStmt}
    (hs : s ∈ ss) {out} (run : ElabAgree.Out sc (elabStmtsPWith C S ss) out) :
    ∃ out, ElabAgree.Out sc (S s) out := by
  induction ss generalizing out with
  | nil => cases hs
  | cons t ts ih =>
    unfold elabStmtsPWith at run
    obtain ⟨_, first, rest⟩ := run.bind
    obtain ⟨_, second, _⟩ := rest.bind
    exact (List.mem_cons.mp hs).elim (· ▸ ⟨_, first⟩) (ih · second)

/-- **Whatever the enum is named, its block is asked for before any built-in of that name is read**: if the
internal decoder gets through once the declarations of `E` are answered by some knot `K`, then the knot `k`
is asked for one. `K` answers there only, so nothing is assumed of what `k` does with `E(w)`. -/
theorem enum_reached [FreshNames] {E : String} (enum : (lookupBy E C.enums).isSome = true)
    (plain : dynBytesTy E = false) {k K : DecodeKnot C}
    (same : ∀ i sc', ¬ Asks E sc i sc' → k i sc' = K i sc') {b : RawExpr} {i n : Nat}
    {st : ECtx × Nat} {memo : CallMemo} {out}
    (run : hoistDecode C K abiDecodeName [b, .name E, .num i, .num n] sc st memo = .ok out) :
    ∃ site, DecodeReached k (fun K => hoistDecode C K abiDecodeName [b, .name E, .num i, .num n])
      sc st memo site ∧ Asks E sc site.entry site.scope := by
  classical
  refine Classical.byContradiction fun none => ?_
  obtain ⟨sites, trace⟩ := hoistDecode_trace C k abiDecodeName [b, .name E, .num i, .num n] sc st memo
  have agree (L : DecodeKnot C) (h : ∀ i sc', ¬ Asks E sc i sc' → k i sc' = L i sc') :=
    UncheckedNegationEntryV2.trace_agree_sites (other := L) trace fun site mem =>
      congrFun (congrFun (h _ _ fun asks => none ⟨site, ⟨sites, trace, mem⟩, asks⟩) _) _
  let L : DecodeKnot C := fun i sc' => if Asks E sc i sc' then fun _ _ => .error "" else k i sc'
  have fails := (agree L fun i sc' h => (if_neg h).symm).symm.trans ((agree K same).trans run)
  obtain ⟨ms, enum⟩ := Option.isSome_iff_exists.mp enum
  have out' : ElabAgree.Out sc (hoistDecode C L _ [b, .name E, .num i, .num n]) _ := ⟨_, _, _, _, fails⟩
  unfold hoistDecode abiDecodeWith at out'
  simp only [show (abiDecodeName == "abi.decode") = false by decide, plain, enum,
    Bool.false_eq_true, if_false] at out'
  obtain ⟨_, _, out'⟩ := out'.bind; obtain ⟨⟨P, Q, d⟩, _, out'⟩ := out'.bind
  obtain ⟨_, _, out'⟩ := out'.bind; obtain ⟨w, _, out'⟩ := out'.bind; obtain ⟨x, _, out'⟩ := out'.bind
  split at out'
  · obtain ⟨_, block, _⟩ := out'.bind
    obtain ⟨_, _, _, _, _, last⟩ := stmts_mem (s := convert E (toString w) (toString x))
      (List.mem_append_right _ (.tail _ (.head _))) block
    have stops : L (.stmt (convert E (toString w) (toString x))) sc = _ := if_pos ⟨rfl, _, _, rfl⟩
    cases (congrFun (congrFun stops _) _).symm.trans last
  · obtain ⟨_, _, _, _, last⟩ := out'; cases last

/-- A contract with one enum. -/
private def named (E : String) : Contract := { vars := [], enums := [(E, ["Red"])] }

/-- Production's own hoist and statements, but `stop` answers at a statement that it knows. -/
private def spy (C : Contract) (stop : RawStmt → Option (ElabM (SProg C))) : DecodeKnot C
  | .hoist e => Solidity.hoist C e
  | .stmt s => (stop s).getD (elabStmtP C s)
  | .callRet f as res w t c rn sf => elabCallRet C f as res w t c rn sf

/-- What `#abiDecode(b, T, 0, 1)` throws after `bytes memory b = new bytes(32);`, with no declared function. -/
private def thrown (C : Contract) (T : RawExpr) (stop : RawStmt → Option (ElabM (SProg C))) : Option String :=
  match (do
    let _ ← elabStmtsP C [.declMemory (.named "bytes") "b" (some (.newArr (.named "bytes") (.num 32)))]
    hoistDecode C (spy C stop) abiDecodeName [.name "b", T, .num 0, .num 1]) { funs := [] } ([], 0) {} with
  | .ok _ => none | .error e => some e

-- For each of the 13 names the decoder gets through once that declaration is answered (`enum_reached`).
#guard (callValueName :: coders).length == 13 && (callValueName :: coders).all fun E =>
  thrown (named E) (.name E) (fun
    | .decl (.named F) _ (some (.call f [.name _])) => if F == E && f == E then some (pure []) else none
    | _ => none) == none
-- An array of such an enum asks for a loop that holds the conversion (`loop_rises`).
#guard (callValueName :: coders).all fun E =>
  thrown (named E) (.index (.name E) (.num 2)) (fun s =>
    if 1 ≤ stmtCount s && (s.flatMapDeep RawStmt.exprs).any (fun | .call f [.name _] => f == E | _ => false)
    then some (throw "loop") else none) == some "loop"
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryEnumNames.decodeBounds_refined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decodeBounds_refined
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryEnumNames.entry_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryEnumNames.rankV2_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rankV2_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryEnumNames.decoders_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decoders_fail
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryEnumNames.enum_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms enum_reached
end Solidity.ElabKnotLaws.RankClosed.EntryEnumNames
