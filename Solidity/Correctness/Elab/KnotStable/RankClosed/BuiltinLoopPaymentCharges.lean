import Solidity.Correctness.Elab.HoistArrayMeasure
import Solidity.Correctness.Elab.KnotStable.RankClosed.BuiltinCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment

/-!
# Loop payment at member and early hoists, at any charges of calls

`SlicePayment.paymentAt u` charges a call of `f` by `u f`. For an output relation `R` that does not
raise that charge (`keep`, always a hypothesis here), in every contract:

* `member_noRise`: `LexLift.NoRise` at `MemberRequest C` and `Generated R`, where byte literals are
  free and `ecrecover` is charged no less than `abi.encode`. These two conditions and `keep` are
  together also necessary (`member_noRise_iff`);
* `early_noRise`: `LexLift.NoRise` at `EarlyRequest` and `EarlyGenerated R`, where `erc7201` is
  charged for the calls nested in its masking expression, and a byte prefix no less than a
  conversion `uint0`, `uint8`, …, `uint256`. Given `keep`, both conditions are necessary
  (`early_noRise_iff`).

No condition is a bound of `LoopPayment`: the operands of a `PowerBody` are captured atoms, which
are free, so the unit charged for the power pays for the loop in its body.

`BuiltinCodings.Charges u` implies the four conditions (`noRise_of_charges`). They hold at the landed
charges and at those that also charge `#slice` (`SlicePayment.sliced`): `member_sliced` and
`early_sliced` are the results there, `member_landed` and `early_landed` those for
`LoopPayment.payment`. The relations are raw syntax and admit more than production does, as
`BuiltinCodings` explains, so necessity is about them and not about runs of production.

`keep` is not discharged at any `u`. No final potential is defined, and
`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.BuiltinLoopPaymentCharges
open Semantics ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases ElabCaptureProof
open ElabLoopMeasure LoopCodings
open LoopPayment (hoistWeights payment OutputsKeep)
open SlicePayment (withCalls cost stmtCost paymentAt paymentAt_landed sliced)
open RankPotential.LexLift (NoRise)

variable {u : String → Nat} {C : Contract} {R : RawExpr → RawExpr → Prop}

/-- Reduce the charge of concrete syntax to those of its variables. -/
local macro "charge" : tactic => `(tactic| (
  simp only [paymentAt, stmtCost, peak, peaks, most, RawStmt.exprs, RawLoopSpec.exprs,
    Option.toList, stmtCount, listCount, cost, exprPotential, exprPotentials, withCalls,
    hoistWeights, List.nil_append, List.flatMap_nil] at *
  try omega))

/-! ## Requests -/

/-- **`MemberRequest`**: of the charges, only `ecrecover` needs one. -/
theorem member_request (recover : u "abi.encode" ≤ u "ecrecover") {e a : RawExpr}
    (h : MemberRequest C e a) : cost u a ≤ cost u e := by
  cases h with
  | operand h => exact part_potential_le _ _ _ (BuiltinCodings.operand_part h)
  | named f ns args =>
    have := named_selection_potential (withCalls u) ((C.structFields f).map (·.1)) ns args
    unfold namedCall; charge
  | ecrecover args => charge

/-- **`EarlyRequest`**, in every contract. -/
theorem early_request
    (slot : 2 * u "uint256" + 2 * u "keccak256" + u "abi.encode" ≤ u "erc7201")
    (word : ∀ f n, f.startsWith "#bytesPrefix" = true → n ≤ 32 → u (tyName .uint (8 * n)) ≤ u f)
    {e a : RawExpr} (h : EarlyRequest e a) : cost u a ≤ cost u e := by
  cases h with
  | erc7201 a => unfold erc7201Synth; charge
  | @prefixWord f a n w hf hn => have := word f n hf hn; clear word; charge

/-! ## Generated statements -/

/-- A captured operand is free where byte literals are. -/
theorem atom_cost (literal : u bytesLitName = 0) {e : RawExpr} (h : CaptureAtom e) :
    cost u e = 0 := by
  have := captureAtom_potential_le (withCalls u) e h
  charge

/-- **`Generated R`**: no generated statement is charged more than the expression. -/
theorem generated_cost (literal : u bytesLitName = 0) (recover : u "abi.encode" ≤ u "ecrecover")
    (keep : ∀ e a, R e a → cost u a ≤ cost u e) {e : RawExpr} {s : RawStmt}
    (h : Generated R e s) : stmtCost u s ≤ cost u e := by
  cases h with
  | power hx hy body hs =>
    have hx := atom_cost literal hx
    have hy := atom_cost literal hy
    have panic : cost u (.bytesLit ((encodePanic 0x11).map UInt8.toNat)) = 0 :=
      Nat.le_zero.mp (Nat.le_trans (bytesLit_potential_le _ _) (Nat.le_of_eq literal))
    clear keep
    cases body
    generalize RawExpr.bytesLit ((encodePanic 0x11).map UInt8.toNat) = lit at hs panic
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    simp only [cost, withCalls, hoistWeights] at hx hy panic
    -- Every expression of the body is free, so only its loop is left to pay for.
    rcases hs with rfl | rfl <;>
      simp only [stmtCost, peak, peaks, most, RawStmt.exprs, RawLoopSpec.exprs, Option.toList,
        stmtCount, listCount, cost, exprPotential, withCalls, hoistWeights, List.nil_append,
        List.flatMap_nil, hx, hy, panic, Nat.max_self, Nat.add_zero, Nat.zero_add,
        Nat.zero_le, Nat.le_add_right]
  | shortLeft b x short h => have := keep _ _ h; clear keep; charge
  | shortRight a b x short => clear keep; split <;> charge
  | conditional h body hs =>
    have := keep _ _ h
    clear keep
    cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    all_goals first | (rcases hs with rfl | rfl <;> charge) | (subst hs; charge)
  | assign l h held =>
    have := keep _ _ h
    clear keep
    rcases held with rfl | atom
    · charge
    · have := atom_cost literal atom; charge
  | opAssign op l r => clear keep; charge
  | @array T args x s hs =>
    clear keep
    simp only [inlineArrayBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩
    · charge
    · have := argument_le (withCalls u) (List.fst_mem_of_mem_zipIdx hm); charge
  | bytes literal' hs =>
    clear keep
    simp only [bytesLiteralBody, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨a, i⟩, _, rfl⟩ <;> charge
  | hashBytes kind x h => have := keep _ _ h; clear keep; charge
  | recoverBytes x h => have := keep _ _ h; clear keep; charge
  | hashWord => clear keep; charge

/-- **`EarlyGenerated R`**: no statement of a byte prefix is charged more than the call. -/
theorem earlyGenerated_cost
    (word : ∀ f n, f.startsWith "#bytesPrefix" = true → n ≤ 32 → u (tyName .uint (8 * n)) ≤ u f)
    (keep : ∀ e a, R e a → cost u a ≤ cost u e) {e : RawExpr} {s : RawStmt}
    (h : EarlyGenerated R e s) : stmtCost u s ≤ cost u e := by
  cases h with
  | @prefixBytes f a a' x hf h =>
    have := keep _ _ h
    have : cost u (HoistBytesPrefix.operand a) ≤ cost u a := by
      unfold HoistBytesPrefix.operand
      split
      · exact part_potential_le _ _ _ (by simp [RawExpr.parts])
      · exact Nat.le_refl _
    clear keep word; charge
  | @prefixStep f w b a n s hf hn hs =>
    have byte : u "uint8" ≤ u f := word f 1 hf (by decide)
    clear keep word
    simp only [HoistBytesPrefix.stmts, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨i, _, rfl⟩
    · charge
    · unfold HoistBytesPrefix.step; charge

/-! ## Both as `NoRise` -/

/-- **`paymentAt u` does not rise at the member hoists**, in every contract. -/
theorem member_noRise (literal : u bytesLitName = 0) (recover : u "abi.encode" ≤ u "ecrecover")
    (keep : ∀ e a, R e a → cost u a ≤ cost u e) :
    NoRise (MemberRequest C) (Generated R) (paymentAt u) :=
  ⟨fun _ _ _ => member_request recover, fun _ _ _ => generated_cost literal recover keep⟩

/-- **`paymentAt u` does not rise at the early hoists.** -/
theorem early_noRise
    (slot : 2 * u "uint256" + 2 * u "keccak256" + u "abi.encode" ≤ u "erc7201")
    (word : ∀ f n, f.startsWith "#bytesPrefix" = true → n ≤ 32 → u (tyName .uint (8 * n)) ≤ u f)
    (keep : ∀ e a, R e a → cost u a ≤ cost u e) :
    NoRise EarlyRequest (EarlyGenerated R) (paymentAt u) :=
  ⟨fun _ _ _ => early_request slot word, fun _ _ _ => earlyGenerated_cost word keep⟩

/-- **The hypotheses of `member_noRise` are exact.** The panic literal in the body of `0 ** 0`
needs the first, `ecrecover()` the second, and the capture of `a` in `a && 0` the third. -/
theorem member_noRise_iff : NoRise (MemberRequest C) (Generated R) (paymentAt u) ↔
    u bytesLitName = 0 ∧ u "abi.encode" ≤ u "ecrecover" ∧
      ∀ e a, R e a → cost u a ≤ cost u e := by
  refine ⟨fun N => ⟨?_, ?_, fun e a h => ?_⟩, fun ⟨l, r, k⟩ => member_noRise l r k⟩
  · have := N.statement { funs := [] } _ _
      (.power (a := .num 0) (b := .num 0) (x := .num 0) (y := .num 0) (.inl rfl) (.inl rfl)
        (.intro 256 "r" "i") (.tail _ (.head _)))
    unfold RawExpr.bytesLit at this
    charge
  · have := N.request { funs := [] } _ _ (.ecrecover [])
    charge
  · have := N.statement { funs := [] } _ _ (.shortLeft (op := .and) (.num 0) "x" rfl h)
    charge

/-- **Given `keep`, the conditions of `early_noRise` are exact.** -/
theorem early_noRise_iff (keep : ∀ e a, R e a → cost u a ≤ cost u e) :
    NoRise EarlyRequest (EarlyGenerated R) (paymentAt u) ↔
      2 * u "uint256" + 2 * u "keccak256" + u "abi.encode" ≤ u "erc7201" ∧
      ∀ f n, f.startsWith "#bytesPrefix" = true → n ≤ 32 → u (tyName .uint (8 * n)) ≤ u f := by
  refine ⟨fun N => ⟨?_, fun f n hf hn => ?_⟩, fun ⟨s, w⟩ => early_noRise s w keep⟩ <;> clear keep
  · have := N.request { funs := [] } _ _ (.erc7201 (.num 0))
    unfold erc7201Synth at this
    charge
  · have := N.request { funs := [] } _ _ (.prefixWord (.num 0) "w" hf hn)
    charge

/-- The conditions of `BuiltinCodings` on a count of calls suffice for both. -/
theorem noRise_of_charges (c : BuiltinCodings.Charges u)
    (keep : ∀ e a, R e a → cost u a ≤ cost u e) :
    NoRise (MemberRequest C) (Generated R) (paymentAt u) ∧
      NoRise EarlyRequest (EarlyGenerated R) (paymentAt u) :=
  ⟨member_noRise c.bytes c.recover keep,
    early_noRise c.slot (fun _ n _ hn => c.cast n hn ▸ Nat.zero_le _) keep⟩

/-! ## The two charges in use -/

/-- The landed charges meet the conditions. -/
theorem charges_landed : BuiltinCodings.Charges hoistWeights.call where
  bytes := by decide
  cast n hn := (by decide : ∀ n < 33, hoistWeights.call (tyName .uint (8 * n)) = 0) n
    (Nat.lt_succ_of_le hn)
  recover := by decide
  slot := by decide

/-- So do those that also charge `#slice`. -/
theorem charges_sliced : BuiltinCodings.Charges (sliced hoistWeights.call) where
  bytes := by decide
  cast n hn := (by decide : ∀ n < 33, sliced hoistWeights.call (tyName .uint (8 * n)) = 0) n
    (Nat.lt_succ_of_le hn)
  recover := by decide
  slot := by decide

/-- **The member hoists where `#slice` is charged as its copy.** -/
theorem member_sliced
    (keep : ∀ e a, R e a → cost (sliced hoistWeights.call) a ≤ cost (sliced hoistWeights.call) e) :
    NoRise (MemberRequest C) (Generated R) (paymentAt (sliced hoistWeights.call)) :=
  (noRise_of_charges charges_sliced keep).1

/-- **The early hoists where `#slice` is charged as its copy.** -/
theorem early_sliced
    (keep : ∀ e a, R e a → cost (sliced hoistWeights.call) a ≤ cost (sliced hoistWeights.call) e) :
    NoRise EarlyRequest (EarlyGenerated R) (paymentAt (sliced hoistWeights.call)) :=
  (noRise_of_charges (C := default) charges_sliced keep).2

/-- The member hoists at the landed component. -/
theorem member_landed (keep : OutputsKeep R) :
    NoRise (MemberRequest C) (Generated R) payment :=
  paymentAt_landed ▸ (noRise_of_charges charges_landed keep).1

/-- The early hoists at the landed component. -/
theorem early_landed (keep : OutputsKeep R) :
    NoRise EarlyRequest (EarlyGenerated R) payment :=
  paymentAt_landed ▸ (noRise_of_charges (C := default) charges_landed keep).2

/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinLoopPaymentCharges.member_noRise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinLoopPaymentCharges.early_noRise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinLoopPaymentCharges.member_noRise_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_noRise_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinLoopPaymentCharges.early_noRise_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early_noRise_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinLoopPaymentCharges.member_sliced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_sliced
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinLoopPaymentCharges.early_sliced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early_sliced
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinLoopPaymentCharges.member_landed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms member_landed
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinLoopPaymentCharges.early_landed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early_landed

end Solidity.ElabKnotLaws.RankClosed.BuiltinLoopPaymentCharges
