import Solidity.Correctness.Elab.KnotStable.RankClosed.FreshCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment
import Solidity.FreshNames

/-!
# Loop payment at the captured call and the memory chain, at any charges of calls

The fields `captured` and `memoryChain` of `CallArm.CallValueBounds`, at the parent
`#callValue(h, rest…)`, for `SlicePayment.paymentAt u`: the payment in which a call of `f` costs
`u f` and its costliest argument. The parent pays for its costliest argument only.

* **`captured`.** `x = se_k(rest…)` costs `u se_k` and the costliest of `rest` (`captured_result`).
  The statement `se_k(rest…)` costs the arguments only (`captured_plain`): `LoopCodings.peak` does
  not see the call that it makes. The charge does not rise exactly when there is no result, the
  name is free, or `h` pays for both (`captured_iff`); it rises by at most `u se_k` (`captured_charge`).
* **`memoryChain`.** The chain costs the largest of its tag if there is a test, its candidates'
  names, and the byte literal if the failure is the panic (`memoryChain_le_iff`). The parent pays
  for the tag, so the names and the literal are left (`memoryChain_iff`, `memoryChain_charge`).
  `dispatch_iff` is the same for the block that a successful `memoryDispatchPrefix` writes.

**The condition on names.** A field holds at every parent exactly when the names it may call are
free: every `se_k` for `captured` (`captured_names_iff`); every name in scope, if the contract has a
function, and the marker of byte literals for `memoryChain` (`memoryChain_names_iff`). For one
parent the conditions are `captured_field_iff` and `memoryChain_field_iff`.

`Sliced` is the instance at `sliced hoistWeights.call`, where the calls `#slice` and `#sliceCopy` are
charged three; `Landed` is that at `LoopPayment.payment`, where only `#sliceCopy` is. **Neither field
follows from its guards**: `Sliced.raised` and `Landed.raised` rise from zero to three. For `captured`
this is a run of `callValueSelect`, at fresh names that the laws of `FreshNames` allow; the default
names never clash (`default_free`). There an earlier component of a rank must fall. The other fields
of `CallValueBounds` are not treated, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueRemainingPaymentCharges
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm
open LoopCodings ElabLoopMeasure StatementLexLift
open LoopPayment (hoistWeights payment)
open SlicePayment (withCalls cost paymentAt paymentAt_landed sliced)

variable {u : String → Nat} {C : Contract} {sc : ElabScope} {h : RawExpr} {rest : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {rn sf : Bool} {n : Nat}

/-- What the arguments cost: the costliest of them. -/
abbrev costs (u : String → Nat) : List RawExpr → Nat := exprPotentials (withCalls u)

/-- The parent, `#callValue(h, rest…)`. -/
abbrev parent (h : RawExpr) (rest : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (rn sf : Bool) : Call := .callRet callValueName (h :: rest) res w false false rn sf

/-- The parent pays for its costliest argument. -/
theorem parent_cost :
    paymentAt u (parent h rest res w rn sf) sc = max (cost u h) (costs u rest) := rfl

/-! ## The two fields -/

/-- **The field `captured`**, for a component `d` that need not fall. -/
def CapturedStays [FreshNames] (d : Call → ElabScope → Nat) (sc : ElabScope) (h : RawExpr)
    (rest : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (rn sf : Bool) : Prop :=
  ∀ k, Stays d (.stmt (candidateCall res rest (seName k))) sc (d (parent h rest res w rn sf) sc)

/-- **The field `memoryChain`**, for a component `d` that need not fall, under its premises. The
field is asked without a result only. -/
def MemoryChainStays (C : Contract) (d : Call → ElabScope → Nat) (sc : ElabScope) (h : RawExpr)
    (rest : List RawExpr) (w : Nat) (rn sf : Bool) : Prop :=
  ∀ tag dst as cands fail, Operand (h :: rest) tag → DispatchNames as → as.length = rest.length →
    cands.length ≤ C.funs.length → (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
    (fail = .revert ∨ fail = panicRevert) →
    Stays d (.stmt (CallArm.memoryChain tag dst as fail cands)) sc (d (parent h rest none w rn sf) sc)

/-- It is the field that `LexLift.CallValueNoRise` asks at the parent's own charge. -/
theorem captured_field [FreshNames] {d : Call → ElabScope → Nat} :
    CapturedStays d sc h rest res w rn sf ↔ ∀ k,
      WellFoundedRelation.rel (d (.stmt (candidateCall res rest (seName k))) sc)
        (d (parent h rest res w rn sf) sc + 1) :=
  forall_congr' fun _ => stays_nat_iff.trans Nat.lt_succ_iff.symm

/-- It is the field that `LexLift.CallValueNoRise` asks at the parent's own charge. -/
theorem memoryChain_field {d : Call → ElabScope → Nat} :
    MemoryChainStays C d sc h rest w rn sf ↔ ∀ tag dst as cands fail, Operand (h :: rest) tag →
      DispatchNames as → as.length = rest.length → cands.length ≤ C.funs.length →
      (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) → (fail = .revert ∨ fail = panicRevert) →
      WellFoundedRelation.rel (d (.stmt (CallArm.memoryChain tag dst as fail cands)) sc)
        (d (parent h rest none w rn sf) sc + 1) := by
  simp only [MemoryChainStays, stays_nat_iff, ← Nat.lt_succ_iff]; rfl

example [FreshNames] {d : Call → ElabScope → Nat} (B : RankPotential.LexLift.CallValueNoRise C d sc h rest none w rn
    (d (parent h rest none w rn sf) sc)) : CapturedStays d sc h rest none w rn sf ∧
      MemoryChainStays C d sc h rest w rn sf :=
  ⟨captured_field.mpr B.captured, memoryChain_field.mpr (B.memoryChain rfl)⟩

/-! ## The captured call -/

private theorem most_costs (es : List RawExpr) : most (cost u) es = costs u es := by
  induction es <;> simp_all [most, exprPotentials]

section Captured
variable [FreshNames]

/-- **The charge with a result**: the name and the costliest argument. -/
theorem captured_result (x : Var × PrimTy) (g : String) :
    paymentAt u (.stmt (candidateCall (some x) rest g)) sc = u g + costs u rest := by
  change max 0 (max (u g + costs u rest) 0) + 0 = _; omega

/-- **The charge without a result**: the costliest argument. The name is not charged. -/
theorem captured_plain (g : String) :
    paymentAt u (.stmt (candidateCall none rest g)) sc = costs u rest := by
  change max 0 (most (cost u) rest) + 0 = _; rw [most_costs]; omega

/-- **The charge bound at any name**: the parent and the name. -/
theorem captured_charge (g : String) : paymentAt u (.stmt (candidateCall res rest g)) sc ≤
    paymentAt u (parent h rest res w rn sf) sc + u g := by
  rw [parent_cost]
  rcases res with _ | x <;> simp only [captured_plain, captured_result] <;> omega

/-- **The weakest condition for one name**: no result, a free name, or a callee that pays for the
name and the arguments. -/
theorem captured_iff (g : String) :
    Stays (paymentAt u) (.stmt (candidateCall res rest g)) sc
      (paymentAt u (parent h rest res w rn sf) sc) ↔
    res = none ∨ u g = 0 ∨ u g + costs u rest ≤ cost u h := by
  rw [stays_nat_iff, parent_cost]
  rcases res with _ | x
  · rw [captured_plain]; exact iff_of_true (Nat.le_max_right _ _) (.inl rfl)
  · rw [captured_result]; simp only [reduceCtorEq, false_or]; omega

/-- **The weakest condition for the field** at one parent. -/
theorem captured_field_iff : CapturedStays (paymentAt u) sc h rest res w rn sf ↔
    res = none ∨ ∀ k, u (seName k) = 0 ∨ u (seName k) + costs u rest ≤ cost u h := by
  unfold CapturedStays
  refine (forall_congr' fun k => captured_iff (seName k)).trans ?_
  exact ⟨fun H => Classical.or_iff_not_imp_left.mpr fun some k => (H k).resolve_left some,
    fun H k => H.imp_right fun H => H k⟩

/-- **The condition on names**: the field holds at every parent exactly when they are free. -/
theorem captured_names_iff : (∀ h rest res w rn sf, CapturedStays (paymentAt u) sc h rest res w rn sf) ↔
    ∀ k, u (seName k) = 0 := by
  refine ⟨fun H k => ?_, fun free _ _ _ _ _ _ =>
    captured_field_iff.mpr (.inr fun k => .inl (free k))⟩
  have := (captured_field_iff.mp (H (.name "f") [] (some (.user "x", .uint)) 256 false false)).resolve_left
    nofun k
  exact this.elim id fun low => Nat.le_zero.mp low

end Captured

/-! ## The memory chain -/

/-- What a capture or a test reads is paid by the parent. -/
theorem operand_le {tag : RawExpr} (ht : Operand (h :: rest) tag) :
    cost u tag ≤ paymentAt u (parent h rest res w rn sf) sc := by
  rcases ht with ht | ⟨z, rfl⟩
  · exact argument_le _ ht
  · exact Nat.zero_le _

private theorem panic_cost : paymentAt u (.stmt panicRevert) sc = u bytesLitName := by
  have digits (bs : List Nat) : costs u (bs.map .num) = 0 :=
    Nat.le_zero.mp <| potentials_le _ _ _ fun e he => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; exact Nat.le_refl 0
  change max (u bytesLitName + costs u (List.map .num _)) 0 + 0 = _
  rw [digits]; omega

variable {tag : RawExpr} {dst : String} {as : List RawExpr} {fail : RawStmt}
  {cands : List (String × Nat)}

/-- **The charge of the chain**: at most `n` exactly when the tag, if there is a test, the name of
each candidate, and the literal of the panic, if that is the failure, cost at most `n`. -/
theorem memoryChain_le_iff (names : DispatchNames as)
    (hf : fail = .revert ∨ fail = panicRevert) :
    paymentAt u (.stmt (CallArm.memoryChain tag dst as fail cands)) sc ≤ n ↔
      (cands ≠ [] → cost u tag ≤ n) ∧ (∀ c ∈ cands, u c.1 ≤ n) ∧
        (fail = panicRevert → u bytesLitName ≤ n) := by
  have args : costs u as = 0 := Nat.le_zero.mp <| potentials_le _ _ _ fun e he => by
    obtain ⟨x, rfl⟩ := names e he; exact Nat.le_refl 0
  have loops : ∀ cands, stmtCount (CallArm.memoryChain tag dst as fail cands) = 0 := by
    intro cands
    induction cands with
    | nil => rcases hf with rfl | rfl <;> rfl
    | cons c cs ih =>
      change 0 + (stmtCount (CallArm.memoryChain tag dst as fail cs) + 0) = 0; omega
  induction cands with
  | nil =>
    simp only [ne_eq, not_true_eq_false, false_implies, List.not_mem_nil, implies_true, true_and]
    rcases hf with rfl | rfl
    · exact iff_of_true (Nat.zero_le _) nofun
    · change paymentAt u (.stmt panicRevert) sc ≤ n ↔ _
      rw [panic_cost]; simp
  | cons c cs ih =>
    have tail := loops cs
    have node : paymentAt u (.stmt (CallArm.memoryChain tag dst as fail (c :: cs))) sc =
        max (max (cost u tag) (u c.1)) (paymentAt u (.stmt (CallArm.memoryChain tag dst as fail cs)) sc) := by
      change max (0 + max (cost u tag) 0) (max (max (max 0 (max (u c.1 + costs u as) 0)) 0)
          (max (peak (cost u) (CallArm.memoryChain tag dst as fail cs)) 0)) +
        (0 + (stmtCount (CallArm.memoryChain tag dst as fail cs) + 0)) =
        max (max (cost u tag) (u c.1)) (peak (cost u) (CallArm.memoryChain tag dst as fail cs) +
          stmtCount (CallArm.memoryChain tag dst as fail cs))
      omega
    rw [node, Nat.max_le, Nat.max_le]
    refine (and_congr_right fun _ => ih).trans ?_
    by_cases hc : cs = [] <;> simp [hc] <;> grind

/-- **The weakest condition for one chain**, under the premises of the field on the tag, the
arguments and the failure: the parent pays for the candidates and for the literal of the panic. -/
theorem memoryChain_iff (ht : Operand (h :: rest) tag) (names : DispatchNames as)
    (hf : fail = .revert ∨ fail = panicRevert) :
    Stays (paymentAt u) (.stmt (CallArm.memoryChain tag dst as fail cands)) sc
      (paymentAt u (parent h rest res w rn sf) sc) ↔
    (∀ c ∈ cands, u c.1 ≤ paymentAt u (parent h rest res w rn sf) sc) ∧
      (fail = panicRevert → u bytesLitName ≤ paymentAt u (parent h rest res w rn sf) sc) := by
  rw [stays_nat_iff, memoryChain_le_iff names hf]
  exact and_iff_right fun _ => operand_le ht

/-- **The charge bound at any names**: the larger of the parent and a bound `n` on the names in
scope and the literal. -/
theorem memoryChain_charge (ht : Operand (h :: rest) tag) (names : DispatchNames as)
    (scope : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true)
    (hf : fail = .revert ∨ fail = panicRevert)
    (low : ∀ g, sc.funs.any (·.1 == g) = true → u g ≤ n) (literal : u bytesLitName ≤ n) :
    paymentAt u (.stmt (CallArm.memoryChain tag dst as fail cands)) sc ≤
      max (paymentAt u (parent h rest res w rn sf) sc) n :=
  (memoryChain_le_iff names hf).mpr
    ⟨fun _ => Nat.le_trans (operand_le ht) (Nat.le_max_left _ _),
      fun c hc => Nat.le_trans (low c.1 (scope c hc)) (Nat.le_max_right _ _),
      fun _ => Nat.le_trans literal (Nat.le_max_right _ _)⟩

/-- **The weakest condition for the field** at one parent: it pays for every name in scope, if the
contract has a function, and for the literal. -/
theorem memoryChain_field_iff : MemoryChainStays C (paymentAt u) sc h rest w rn sf ↔
    (C.funs ≠ [] → ∀ g, sc.funs.any (·.1 == g) = true →
      u g ≤ paymentAt u (parent h rest none w rn sf) sc) ∧
    u bytesLitName ≤ paymentAt u (parent h rest none w rn sf) sc := by
  constructor
  · intro H
    have names : DispatchNames (rest.map fun _ => .name "x") := fun a ha => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact ⟨_, rfl⟩
    have tag : Operand (h :: rest) (.name "t") := .inr ⟨_, rfl⟩
    refine ⟨fun some g hg => ?_, ?_⟩
    · exact ((memoryChain_iff tag names (.inl rfl)).mp <| H (.name "t") "d" _ [(g, 0)] .revert
        tag names (List.length_map _) (List.length_pos_iff.mpr some) (by simpa using hg)
        (.inl rfl)).1 _ (.head _)
    · exact ((memoryChain_iff tag names (.inr rfl)).mp <| H (.name "t") "d" _ [] panicRevert
        tag names (List.length_map _) (Nat.zero_le _) nofun (.inr rfl)).2 rfl
  · intro ⟨scope, literal⟩ tag dst as cands fail ht names _ short known hf
    refine (memoryChain_iff ht names hf).mpr ⟨fun c hc => scope ?_ c.1 (known c hc),
      fun _ => literal⟩
    rintro none
    rw [none] at short
    exact absurd (List.length_pos_of_mem hc) (Nat.not_lt.mpr short)

/-- **The condition on names**: the field holds at every parent exactly when the names in scope, if
the contract has a function, and byte literals are free. -/
theorem memoryChain_names_iff :
    (∀ h rest w rn sf, MemoryChainStays C (paymentAt u) sc h rest w rn sf) ↔
      (C.funs ≠ [] → ∀ g, sc.funs.any (·.1 == g) = true → u g = 0) ∧ u bytesLitName = 0 := by
  refine ⟨fun H => ?_, fun ⟨scope, literal⟩ _ _ _ _ _ => memoryChain_field_iff.mpr
    ⟨fun some g hg => scope some g hg ▸ Nat.zero_le _, literal ▸ Nat.zero_le _⟩⟩
  have ⟨scope, literal⟩ := memoryChain_field_iff.mp (H (.name "f") [] 256 false false)
  exact ⟨fun some g hg => Nat.le_zero.mp (scope some g hg), Nat.le_zero.mp literal⟩

/-- **The block that production writes**: after a successful preparation in the scope `sc`, the
condition is on its own candidates, and on the literal where that scope keeps failure data. -/
theorem dispatch_iff [FreshNames] {ty : String} {d : MemoryDispatchInput}
    (run : ElabAgree.Out sc (memoryDispatchPrefix C h ty rest) d) :
    Stays (paymentAt u) (.stmt (d.dispatch sc)) sc (paymentAt u (parent h rest res w rn sf) sc) ↔
    (∀ c ∈ d.cands, u c.1 ≤ paymentAt u (parent h rest res w rn sf) sc) ∧
      ((sc.selfFrame || sc.retainFailureData) = true →
        u bytesLitName ≤ paymentAt u (parent h rest res w rn sf) sc) := by
  obtain ⟨_, tag, names, _⟩ := memoryPrefix_out C run (Operand (h :: rest)) (.inl (.head _))
    (fun a ha => .inl (.tail _ ha)) fun z => .inr ⟨z, rfl⟩
  change Stays _ (.stmt (CallArm.memoryChain d.tag d.dst d.actuals
    (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) d.cands)) _ _ ↔ _
  cases sc.selfFrame || sc.retainFailureData
  · rw [if_neg Bool.false_ne_true, memoryChain_iff tag names (.inl rfl)]; simp [panicRevert]
  · rw [if_pos rfl, memoryChain_iff tag names (.inr rfl)]; simp

/-! ## Where the condition on names fails -/

/-- A callee that is not a name, `true ? f : f`. -/
private def pointer : RawExpr := .ternary (.bool true) (.name "f") (.name "f")
private abbrev locals : ECtx := [("f", .val .uint 256 [("#function()", 1)])]
private theorem pointer_typed (C : Contract) : ∃ ty, fnTyOfExpr C locals pointer = some ty := by
  have row : "#function()".startsWith "#function(" = true :=
    (Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk
      "#function()".data "#function(".data).trans (by decide)
  simp [pointer, fnTyOfExpr, fnTyOf?, localFn?, lookupBy, LocalTy.shape, fnRow?, row]

private theorem no_names : DispatchNames [] := fun _ h => nomatch h

/-- The scope and the contract declare `#callValue` and `y`. -/
private abbrev user (y : String) : List (Name × FunDecl) :=
  [(callValueName, { params := [], body := [] }), (y, { params := [], body := [] })]

/-- **`captured` fails at `d` for the name `y`**: fresh names that spell it, a scope that declares
`#callValue`, and a selection whose generated call costs `m` from a parent that costs nothing. -/
def CapturedRises (d : Call → ElabScope → Nat) (C : Contract) (x : Var × PrimTy) (w : Nat) (sf : Bool)
    (y : String) (m : Nat) : Prop :=
  ∃ (_ : FreshNames) (sc : ElabScope) (h : RawExpr) (Γ : ECtx) (ty : String),
    seName 0 = y ∧ sc.funs.all (·.1 != callValueName) = false ∧
    ElabAgree.Out sc (callValueSelect C h [] (some x) w false)
      (.inr ([.decl (.named ty) y (some h), candidateCall (some x) [] y], Γ)) ∧
    d (parent h [] (some x) w false sf) sc = 0 ∧ d (.stmt (candidateCall (some x) [] y)) sc = m ∧
    ¬ CapturedStays d sc h [] (some x) w false sf

/-- **`memoryChain` fails at `d` for the candidate `y`**, with the failure `fail`, in a scope that
declares it beside `#callValue`: the chain costs `m` from a parent that costs nothing. -/
def MemoryChainRises (d : Call → ElabScope → Nat) (w : Nat) (rn sf : Bool) (fail : RawStmt)
    (y : String) (m : Nat) : Prop :=
  ∃ (C : Contract) (sc : ElabScope), sc.funs.all (·.1 != callValueName) = false ∧
    d (parent (.name "h") [] none w rn sf) sc = 0 ∧
    d (.stmt (CallArm.memoryChain (.name "h") "x" [] fail [(y, 1)])) sc = m ∧
    ¬ MemoryChainStays C d sc (.name "h") [] w rn sf

/-- The laws of `FreshNames` do not exclude either slice marker. -/
theorem fresh_slice {y : String} (hy : y = "#slice" ∨ y = "#sliceCopy") :
    ∃ F : FreshNames, @seName F 0 = y := by
  rcases hy with rfl | rfl
  · exact ⟨.ofTable [("#slice", "se0")], by decide⟩
  · exact ⟨.ofTable [("#sliceCopy", "se0")], by decide⟩

/-- The default names never spell one. -/
theorem default_free (k : Nat) : @seName (.ofPrefixes "se" "sp" "ie" "mv") k ≠ "#slice" ∧
    @seName (.ofPrefixes "se" "sp" "ie" "mv") k ≠ "#sliceCopy" := by
  constructor <;> intro h <;> have := congrArg (·.data.head?) h <;>
    change some 's' = some '#' at this <;> cases this

/-- **The captured call rises** at either slice marker that `u` charges. -/
theorem captured_rises {y : String} (hy : y = "#slice" ∨ y = "#sliceCopy") (pos : 0 < u y)
    (C : Contract) (x : Var × PrimTy) : CapturedRises (paymentAt u) C x w sf y (u y) := by
  obtain ⟨F, rfl⟩ := fresh_slice hy
  obtain ⟨ty, typed⟩ := pointer_typed C
  have high : paymentAt u _ { funs := user (seName 0) } = u (seName 0) + 0 :=
    captured_result (rest := []) x (seName 0)
  exact ⟨F, _, pointer, locals, ty, rfl, rfl,
    ⟨_, {}, _, _, FreshCallValue.select_captures (n := 0) ⟨typed, rfl, nofun, nofun⟩⟩, rfl, high,
    fun stays => Nat.not_le.mpr pos (Nat.le_trans (Nat.le_of_eq high.symm) (stays_nat_iff.mp (stays 0)))⟩

/-- **The chain rises** at any name that `u` charges, no less than the literal. -/
theorem memoryChain_rises {y : String} (pos : 0 < u y) (literal : u bytesLitName ≤ u y)
    (hf : fail = .revert ∨ fail = panicRevert) :
    MemoryChainRises (paymentAt u) w rn sf fail y (u y) := by
  have chain {n} := memoryChain_le_iff (u := u) (sc := { funs := user y }) (n := n)
    (tag := .name "h") (dst := "x") (cands := [(y, 1)]) no_names hf
  have high := Nat.le_antisymm (chain.mpr ⟨fun _ => Nat.zero_le _, by simp, fun _ => literal⟩)
    ((chain.mp (Nat.le_refl _)).2.1 (y, 1) (.head _))
  exact ⟨{ vars := [], funs := user y }, _, rfl, rfl, high, fun stays =>
    Nat.not_le.mpr pos (high ▸ stays_nat_iff.mp
      (stays _ "x" [] [(y, 1)] fail (.inl (.head _)) no_names rfl (by simp) (by simp) hf))⟩

/-! ## Where a slice is charged as its copy -/

namespace Sliced

/-- The charges: those of `LoopPayment`, and three for `#slice`. -/
abbrev charges : String → Nat := sliced hoistWeights.call

/-- Among calls, exactly the two slice markers are charged. -/
theorem charge (f : String) :
    charges f = if f = "#slice" ∨ f = "#sliceCopy" then 3 else 0 := by
  simp only [charges, sliced, hoistWeights]
  by_cases h : f = "#slice" <;> simp [h]

theorem charge_le (f : String) : charges f ≤ 3 := by rw [charge]; split <;> decide

theorem free_iff (f : String) : charges f = 0 ↔ f ≠ "#slice" ∧ f ≠ "#sliceCopy" := by
  rw [charge]; by_cases h : f = "#slice" <;> simp [h]

/-- **The local inequality of `captured`**: without a result, or at names that are no slice marker,
or where the callee costs at least three more than the arguments. -/
theorem captured_field_iff [FreshNames] : CapturedStays (paymentAt charges) sc h rest res w rn sf ↔
    res = none ∨ ∀ k, (seName k ≠ "#slice" ∧ seName k ≠ "#sliceCopy") ∨
      3 + costs charges rest ≤ cost charges h := by
  rw [DeclaredCallValueRemainingPaymentCharges.captured_field_iff]
  refine or_congr_right (forall_congr' fun k => ?_)
  rw [free_iff, charge]
  split <;> simp_all

/-- **The local inequality of `memoryChain`**: no function in scope is a slice marker, or the parent
costs at least three, or the contract has no function. -/
theorem memoryChain_field_iff : MemoryChainStays C (paymentAt charges) sc h rest w rn sf ↔
    C.funs = [] ∨ 3 ≤ paymentAt charges (parent h rest none w rn sf) sc ∨
      ∀ g, sc.funs.any (·.1 == g) = true → g ≠ "#slice" ∧ g ≠ "#sliceCopy" := by
  rw [DeclaredCallValueRemainingPaymentCharges.memoryChain_field_iff,
    show charges bytesLitName = 0 by decide, and_iff_left (Nat.zero_le _)]
  generalize paymentAt charges _ sc = m
  have key (P : String → Prop) : (C.funs ≠ [] → ∀ g, P g → charges g ≤ m) ↔
      C.funs = [] ∨ 3 ≤ m ∨ ∀ g, P g → g ≠ "#slice" ∧ g ≠ "#sliceCopy" := by
    simp only [charge]; grind
  exact key _

/-- At any captured name the charge rises by at most three. -/
theorem captured_charge [FreshNames] (g : String) : paymentAt charges (.stmt (candidateCall res rest g)) sc ≤
    paymentAt charges (parent h rest res w rn sf) sc + 3 :=
  Nat.le_trans (DeclaredCallValueRemainingPaymentCharges.captured_charge g)
    (Nat.add_le_add_left (charge_le g) _)

/-- With any candidates in scope the chain costs at most the larger of the parent and three. -/
theorem memoryChain_charge (ht : Operand (h :: rest) tag) (names : DispatchNames as)
    (scope : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true)
    (hf : fail = .revert ∨ fail = panicRevert) :
    paymentAt charges (.stmt (CallArm.memoryChain tag dst as fail cands)) sc ≤
      max (paymentAt charges (parent h rest res w rn sf) sc) 3 :=
  DeclaredCallValueRemainingPaymentCharges.memoryChain_charge ht names scope hf
    (fun g _ => charge_le g) (charge_le _)

/-- **Neither field follows from its guards**: each slice marker raises both to three. -/
theorem raised {y : String} (hy : y = "#slice" ∨ y = "#sliceCopy") (C : Contract) (x : Var × PrimTy)
    (hf : fail = .revert ∨ fail = panicRevert) : CapturedRises (paymentAt charges) C x w sf y 3 ∧
      MemoryChainRises (paymentAt charges) w rn sf fail y 3 := by
  have three : charges y = 3 := by rw [charge, if_pos hy]
  exact three ▸ ⟨captured_rises (u := charges) hy (by omega) C x,
    memoryChain_rises (u := charges) (by omega) (three ▸ charge_le _) hf⟩

end Sliced

/-! ## The landed component -/

namespace Landed

/-- Among calls, exactly the slice copy is charged. -/
theorem charge (f : String) : hoistWeights.call f = if f = "#sliceCopy" then 3 else 0 := rfl

/-- **`captured` at `LoopPayment.payment`**: only the name `#sliceCopy` matters. -/
theorem captured_field_iff [FreshNames] : CapturedStays payment sc h rest res w rn sf ↔
    res = none ∨ ∀ k, seName k ≠ "#sliceCopy" ∨
      3 + exprPotentials hoistWeights rest ≤ exprPotential hoistWeights h := by
  rw [← paymentAt_landed, DeclaredCallValueRemainingPaymentCharges.captured_field_iff]
  refine or_congr_right (forall_congr' fun k => ?_)
  rw [charge]
  split <;> simp_all [costs, cost, withCalls]

/-- **`memoryChain` at `LoopPayment.payment`**: only a function `#sliceCopy` in scope matters. -/
theorem memoryChain_field_iff : MemoryChainStays C payment sc h rest w rn sf ↔
    C.funs = [] ∨ 3 ≤ payment (parent h rest none w rn sf) sc ∨
      sc.funs.any (·.1 == "#sliceCopy") = false := by
  rw [← paymentAt_landed, DeclaredCallValueRemainingPaymentCharges.memoryChain_field_iff,
    show hoistWeights.call bytesLitName = 0 by decide, and_iff_left (Nat.zero_le _)]
  generalize paymentAt hoistWeights.call _ sc = m
  have key (P : String → Bool) : (C.funs ≠ [] → ∀ g, P g = true → hoistWeights.call g ≤ m) ↔
      C.funs = [] ∨ 3 ≤ m ∨ P "#sliceCopy" = false := by
    simp only [charge]; grind
  exact key _

/-- At any captured name `payment` rises by at most the charge of the name. -/
theorem captured_charge [FreshNames] (g : String) : payment (.stmt (candidateCall res rest g)) sc ≤
    payment (parent h rest res w rn sf) sc + if g = "#sliceCopy" then 3 else 0 := by
  rw [← paymentAt_landed]; exact DeclaredCallValueRemainingPaymentCharges.captured_charge g

/-- The chain costs at most the larger of the parent and three. -/
theorem memoryChain_charge (ht : Operand (h :: rest) tag) (names : DispatchNames as)
    (scope : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true)
    (hf : fail = .revert ∨ fail = panicRevert) :
    payment (.stmt (CallArm.memoryChain tag dst as fail cands)) sc ≤
      max (payment (parent h rest res w rn sf) sc) 3 := by
  rw [← paymentAt_landed]
  exact DeclaredCallValueRemainingPaymentCharges.memoryChain_charge ht names scope hf
    (fun g _ => by rw [charge]; split <;> decide) (by decide)

/-- **Neither field follows from its guards** at `payment`: `#sliceCopy` raises both to three. -/
theorem raised (C : Contract) (x : Var × PrimTy) (hf : fail = .revert ∨ fail = panicRevert) :
    CapturedRises payment C x w sf "#sliceCopy" 3 ∧
      MemoryChainRises payment w rn sf fail "#sliceCopy" 3 := by
  rw [← paymentAt_landed]
  exact ⟨captured_rises (u := hoistWeights.call) (.inr rfl) (by decide) C x,
    memoryChain_rises (u := hoistWeights.call) (by decide) (by decide) hf⟩

end Landed

/-! Runs of the preparation, evaluated with both failures: the candidate `#slice` costs three at
`Sliced.charges` and nothing at the landed charges; `#sliceCopy` costs three there. -/

local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"

private def arrayFn : FunDecl :=
  { params := [], rets := [("r", .ref bytesR)], retMem := true, body := [] }
private def written (y : String) (u : String → Nat) (keeps : Bool) : Option (Nat × List String) :=
  let funs := [(callValueName, { params := [], body := [] }), (y, arrayFn)]
  let sc : ElabScope := { funs, selfFrame := keeps }
  match memoryDispatchPrefix { vars := [], funs } (.name "h") "function()returns(uint[]memory)" []
      sc ([], 0) {} with
  | .ok ((d, _), _) => some (paymentAt u (.stmt (d.dispatch sc)) sc, d.cands.map (·.1))
  | .error _ => none

#guard [false, true].all fun keeps => written "#slice" Sliced.charges keeps == some (3, ["#slice"])
#guard [false, true].all fun keeps => written "#slice" hoistWeights.call keeps == some (0, ["#slice"])
#guard [false, true].all fun k => written "#sliceCopy" hoistWeights.call k == some (3, ["#sliceCopy"])

/-- info: 'Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueRemainingPaymentCharges.captured_field_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms captured_field_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueRemainingPaymentCharges.memoryChain_field_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memoryChain_field_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueRemainingPaymentCharges.dispatch_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueRemainingPaymentCharges.Sliced.raised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Sliced.raised
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueRemainingPaymentCharges.Landed.raised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Landed.raised

end Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueRemainingPaymentCharges
