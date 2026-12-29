import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailLexLift

/-!
# Loop payment at struct literals, storage push and call-value dispatch

`LoopPayment.payment` from the hoist of `f(args…)` to the requests of six constructors of
`TailLexLift.TailRequest`, each under the guards of its constructor and at the scope of the call:

* `structCapture`, `structWrite`: it does not rise. `writes` is covered in both evaluation orders;
  the captures are requested in source order only.
* `push`: it does not rise if hoisted values keep the charge (`LoopPayment.OutputsKeep`).
* `dispatchCapture`: it does not rise, for each of the four declarations.
* `redirect`: it does not rise exactly when the declared name is not `#sliceCopy`
  (`redirect_iff`). For `#sliceCopy` it is the charge of the call plus three (`redirect_charge`).
* `dispatchTree`: it does not rise exactly when no candidate is named `#sliceCopy` or the call is
  charged at least three already (`dispatchTree_iff`). `dispatchTree_payment` is the exact charge,
  the same for both failure statements; it is never above the larger of the call's charge and
  three (`dispatchTree_charge`).

Neither name condition follows from the guards: `redirect_raised` and `dispatchTree_raised` are
requests at which the charge rises from zero to three. There another component must pay. In a
scope that does not declare `#sliceCopy`, no declared name is `#sliceCopy` (`undeclared_ne`).

`OutputsKeep` is not proved here, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TailDispatchPayment
open Semantics ElabV2 ElabV3 ElabV3.StructLiterals ElabAgree HoistCallTailDecreases CallArm
open LoopCodings LoopPayment StatementLexLift ElabLoopMeasure

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {f : String} {args : List RawExpr}

/-- A statement without blocks or loops is paid by the call if each of its expressions is. -/
private theorem leaf_stays {s : RawStmt} (blocks : s.blocks = []) (count : stmtCount s = 0)
    (low : ∀ e ∈ s.exprs, hoistLoops e ≤ hoistLoops (.call f args)) :
    Stays payment (.stmt s) sc (payment (.hoist (.call f args)) sc) := by
  refine stays_nat_iff.mpr ?_
  show peak hoistLoops s + stmtCount s ≤ _
  rw [count]
  exact peak_le.mpr ⟨low, by rw [blocks]; exact fun _ h => nomatch h⟩

private theorem arg_le {a : RawExpr} (h : a ∈ args) : hoistLoops a ≤ hoistLoops (.call f args) :=
  part_potential_le hoistWeights (.call f args) a h

private theorem name_le (x : String) (n : Nat) : hoistLoops (.name x) ≤ n := Nat.zero_le n

/-! ## Struct literals -/

/-- The capture of a member, in source order. -/
theorem structCapture {m : (Name × Ty) × RawExpr} {n : Name} (y : String) (_ : Literal C sc f args)
    (_ : C.evalOrder.binaryLeftToRight = true) (_ : C.structName? f = some n)
    (hm : m ∈ (C.structFields f).zip args) :
    Stays payment (.stmt (capture n m y)) sc (payment (.hoist (.call f args)) sc) := by
  have low := arg_le (f := f) (List.of_mem_zip hm).2
  unfold capture
  split <;> exact leaf_stays rfl rfl (by simpa [RawStmt.exprs] using low)

/-- The allocation and the member writes, from the arguments or from the captures. -/
theorem structWrite {values : List RawExpr} {x : String} {s : RawStmt} (_ : Literal C sc f args)
    (hv : C.evalOrder.binaryLeftToRight = false ∧ values = args ∨
      C.evalOrder.binaryLeftToRight = true ∧ ∃ ys : List String, values = ys.map .name)
    (hs : s ∈ writes C f values x) :
    Stays payment (.stmt s) sc (payment (.hoist (.call f args)) sc) := by
  simp only [writes, List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨⟨m, a⟩, hm, rfl⟩
  · exact leaf_stays rfl rfl (by simp [RawStmt.exprs])
  have ha := (List.of_mem_zip hm).2
  have low : hoistLoops a ≤ hoistLoops (.call f args) := by
    rcases hv with ⟨_, rfl⟩ | ⟨_, ys, rfl⟩
    · exact arg_le ha
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
      exact name_le y _
  have target : hoistLoops (.field (.name x) m.1) ≤ hoistLoops (.call f args) := Nat.zero_le _
  exact leaf_stays rfl rfl (by simpa [RawStmt.exprs] using And.intro target low)

/-! ## Storage push -/

/-- The storage alias of a `.push()` receiver, at its hoisted base. -/
theorem push (keep : OutputsKeep R) {b b' : RawExpr} (T : RawTy) (x : String)
    (_ : Dispatched C sc callValueName [.field b "push"]) (r : R b b') :
    Stays payment (.stmt (.declStoragePush T x b')) sc
      (payment (.hoist (.call callValueName [.field b "push"])) sc) := by
  have low := Nat.le_trans (keep _ _ r) <| Nat.le_trans
    (operand_powers (e := .field b "push") List.mem_cons_self)
    (arg_le (f := callValueName) (args := [.field b "push"]) List.mem_cons_self)
  exact leaf_stays rfl rfl (by simpa [RawStmt.exprs] using low)

/-! ## A declared name behind `#callValue` -/

private theorem call_weight (g : String) :
    hoistWeights.call g = if g = "#sliceCopy" then 3 else 0 := rfl

/-- No name that a scope declares is `#sliceCopy` if the scope does not declare `#sliceCopy`. -/
theorem undeclared_ne {g : String} (free : sc.funs.any (·.1 == "#sliceCopy") = false)
    (known : sc.funs.any (·.1 == g) = true) : g ≠ "#sliceCopy" := by
  rintro rfl; rw [free] at known; cases known

/-- **The exact charge of the redirected call**: three more than the call for `#sliceCopy`, and
the same for every other name. -/
theorem redirect_charge (g : String) (rest : List RawExpr) :
    payment (.hoist (.call g rest)) sc =
      payment (.hoist (.call callValueName (.name g :: rest))) sc +
        if g = "#sliceCopy" then 3 else 0 := by
  have free : hoistWeights.call callValueName = 0 := by decide
  have atom : hoistWeights.atom = 0 := rfl
  simp only [payment, exprPotential, exprPotentials, free, atom, call_weight]
  omega

/-- **The weakest condition for `redirect`**: the name is not `#sliceCopy`. -/
theorem redirect_iff (g : String) (rest : List RawExpr) :
    Stays payment (.hoist (.call g rest)) sc
      (payment (.hoist (.call callValueName (.name g :: rest))) sc) ↔ g ≠ "#sliceCopy" := by
  rw [stays_nat_iff, redirect_charge]
  split <;> simp_all

/-- A declared name other than `#sliceCopy`, called through the reserved one. -/
theorem redirect {g : String} {rest : List RawExpr}
    (_ : Dispatched C sc callValueName (.name g :: rest)) (_ : sc.funs.any (·.1 == g) = true)
    (other : g ≠ "#sliceCopy") :
    Stays payment (.hoist (.call g rest)) sc
      (payment (.hoist (.call callValueName (.name g :: rest))) sc) :=
  (redirect_iff g rest).mpr other

/-! ## Dispatch of a function value -/

/-- What a value call captures or tests is charged no more than the call. -/
private theorem callee_le {h e : RawExpr} {rest : List RawExpr} (v : ValueCall C sc f args h rest)
    (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : hoistLoops e ≤ hoistLoops (.call f args) := by
  have : (∃ z, e = .name z) ∨ e ∈ args := by
    rcases v.callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | he <;> simp_all
  rcases this with ⟨z, rfl⟩ | h
  · exact name_le z _
  · exact arg_le h

/-- The four declarations of a memory dispatch: three captures and the destination. -/
theorem dispatchCapture {h e : RawExpr} {rest : List RawExpr} {T : RawTy} {y : String} {s : RawStmt}
    (v : ValueCall C sc f args h rest) (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z)
    (hs : s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
      .declMemory T y none]) :
    Stays payment (.stmt s) sc (payment (.hoist (.call f args)) sc) := by
  have low := callee_le v he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;>
    exact leaf_stays rfl rfl (by simp [RawStmt.exprs, low])

private theorem names_free (ys : List String) : exprPotentials hoistWeights (ys.map .name) = 0 :=
  Nat.le_zero.mp <| potentials_le _ _ _ fun e he => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp he
    exact name_le y 0

/-- **The exact charge of a dispatch tree**: that of its tag if it has a test, and three if a
candidate is `#sliceCopy`. Neither failure statement is charged. -/
theorem dispatchTree_payment (tag : RawExpr) (dst : String) (ys : List String) (keeps : Bool)
    (cands : List (String × Nat)) :
    payment (.stmt (memoryChain tag dst (ys.map .name)
        (if keeps then panicRevert else .revert) cands)) sc =
      max (if cands = [] then 0 else hoistLoops tag)
        (if ∃ c ∈ cands, c.1 = "#sliceCopy" then 3 else 0) := by
  have panic : hoistLoops (.bytesLit ((encodePanic 0x51).map UInt8.toNat)) = 0 :=
    Nat.le_zero.mp (bytesLit_potential_le hoistWeights _)
  show stmtPayment _ = _
  induction cands with
  | nil =>
    cases keeps
    · rfl
    · simpa [memoryChain, panicRevert, stmtPayment, peak, most, RawStmt.exprs, stmtCount]
        using panic
  | cons c cands ih =>
    obtain ⟨g, n⟩ := c
    have node : stmtPayment (memoryChain tag dst (ys.map .name)
          (if keeps then panicRevert else .revert) ((g, n) :: cands)) =
        max (max (hoistLoops tag) (hoistWeights.call g)) (stmtPayment (memoryChain tag dst
          (ys.map .name) (if keeps then panicRevert else .revert) cands)) := by
      have count : stmtCount (memoryChain tag dst (ys.map .name)
          (if keeps then panicRevert else .revert) cands) = 0 := by
        clear ih
        induction cands with
        | nil => cases keeps <;> rfl
        | cons c cands ih =>
          show stmtCount (.ite _ [.assign _ _] [memoryChain _ _ _ _ cands]) = 0
          simp only [stmtCount, listCount, ih]
      show stmtPayment (.ite (.binop .eqB tag (.num n)) [.assign (.name dst)
        (.call g (ys.map .name))] [memoryChain _ _ _ _ cands]) = _
      have test : hoistWeights.binary .eqB = 0 := rfl
      have atom : hoistWeights.atom = 0 := rfl
      simp only [stmtPayment, peak, peaks, most, RawStmt.exprs, stmtCount, listCount, count,
        hoistLoops, exprPotential, names_free, test, atom]
      omega
    rw [node, ih, call_weight]
    by_cases hg : g = "#sliceCopy" <;> by_cases hc : ∃ c ∈ cands, c.1 = "#sliceCopy" <;>
      by_cases he : cands = [] <;> simp [hg, hc, he] <;> omega

section Tree
variable {h tag : RawExpr} {rest : List RawExpr} (dst : String) {ys : List String}
  {cands : List (String × Nat)}

/-- **The weakest condition for `dispatchTree`**, under the guards on the call and the tag: no
candidate is `#sliceCopy`, or the call is charged at least three. -/
theorem dispatchTree_iff (v : ValueCall C sc f args h rest)
    (ht : tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) :
    Stays payment (.stmt (memoryChain tag dst (ys.map .name)
        (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands)) sc
      (payment (.hoist (.call f args)) sc) ↔
    (∀ c ∈ cands, c.1 ≠ "#sliceCopy") ∨ 3 ≤ payment (.hoist (.call f args)) sc := by
  have low := callee_le v ht
  rw [stays_nat_iff, dispatchTree_payment]
  show _ ≤ hoistLoops (.call f args) ↔ _ ∨ 3 ≤ hoistLoops (.call f args)
  by_cases hc : ∃ c ∈ cands, c.1 = "#sliceCopy"
  · have : ¬ ∀ c ∈ cands, c.1 ≠ "#sliceCopy" := fun all => hc.elim fun c hc => all c hc.1 hc.2
    rw [if_pos hc]
    simp only [this, false_or]
    split <;> omega
  · have : ∀ c ∈ cands, c.1 ≠ "#sliceCopy" := fun c hm he => hc ⟨c, hm, he⟩
    rw [if_neg hc]
    refine iff_of_true ?_ (.inl this)
    split <;> omega

/-- The test chain of a memory dispatch under the condition of `dispatchTree_iff`, for both failure
statements. -/
theorem dispatchTree (v : ValueCall C sc f args h rest)
    (ht : tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) (_ : ys.length = rest.length)
    (_ : cands.length ≤ C.funs.length) (_ : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true)
    (other : (∀ c ∈ cands, c.1 ≠ "#sliceCopy") ∨ 3 ≤ payment (.hoist (.call f args)) sc) :
    Stays payment (.stmt (memoryChain tag dst (ys.map .name)
        (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands)) sc
      (payment (.hoist (.call f args)) sc) :=
  (dispatchTree_iff dst v ht).mpr other

/-- **The charge bound with any candidates**: the larger of the call's charge and three. -/
theorem dispatchTree_charge (v : ValueCall C sc f args h rest)
    (ht : tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) :
    payment (.stmt (memoryChain tag dst (ys.map .name)
        (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands)) sc ≤
      max (payment (.hoist (.call f args)) sc) 3 := by
  have low : _ ≤ payment (.hoist (.call f args)) sc := callee_le v ht
  rw [dispatchTree_payment]
  split <;> split <;> omega

end Tree

/-! ## Where the name condition fails -/

private abbrev user : List (Name × FunDecl) := [("#sliceCopy", { params := [], body := [] })]

/-- **`redirect` raises the charge** from zero to three at `#callValue(#sliceCopy)`, where
`#sliceCopy` is declared. -/
theorem redirect_raised : ∃ sc,
    TailLexLift.TailRequest { vars := [] } R sc callValueName [.name "#sliceCopy"]
      (.hoist (.call "#sliceCopy" [])) ∧
    payment (.hoist (.call callValueName [.name "#sliceCopy"])) sc = 0 ∧
    payment (.hoist (.call "#sliceCopy" [])) sc = 3 :=
  ⟨{ funs := user }, .redirect ⟨⟨rfl, rfl, rfl⟩, by
    unfold Conversion.select castTy? narrowTy?
    rw [HoistConditional.prefix_first_ne_export callValueName "uint" (by decide) (by decide),
      HoistConditional.prefix_first_ne_export callValueName "int" (by decide) (by decide)]
    rfl, rfl⟩ rfl, by decide, by decide⟩

/-- **`dispatchTree` raises the charge** from zero to three at `h()`, for `h` undeclared and
one candidate `#sliceCopy`, with either failure statement (`keeps`). -/
theorem dispatchTree_raised (keeps : Bool) : ∃ C sc,
    (sc.selfFrame || sc.retainFailureData) = keeps ∧
    TailLexLift.TailRequest C R sc "h" [] (.stmt (memoryChain (.name "h") "x"
      (([] : List String).map .name)
      (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert)
      [("#sliceCopy", 1)])) ∧
    payment (.hoist (.call "h" [])) sc = 0 ∧
    payment (.stmt (memoryChain (.name "h") "x" (([] : List String).map .name)
      (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert)
      [("#sliceCopy", 1)])) sc = 3 :=
  ⟨{ vars := [], funs := user }, { funs := user, selfFrame := keeps }, by cases keeps <;> rfl,
    .dispatchTree "x" ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, .inr ⟨rfl, rfl, rfl⟩,
      fun _ h => by cases h; rfl⟩ (.inl rfl) rfl (Nat.le_refl _) (by simp),
    rfl, by rw [dispatchTree_payment]; simp [exprPotential, hoistWeights]⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPayment.structCapture' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms structCapture
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPayment.structWrite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms structWrite
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPayment.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms push
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPayment.redirect_charge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms redirect_charge
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPayment.redirect_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms redirect_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPayment.redirect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms redirect
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPayment.dispatchCapture' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchCapture
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPayment.dispatchTree_payment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchTree_payment
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPayment.dispatchTree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchTree_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPayment.dispatchTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchTree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPayment.dispatchTree_charge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchTree_charge
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPayment.redirect_raised' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms redirect_raised
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPayment.dispatchTree_raised' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchTree_raised

end Solidity.ElabKnotLaws.RankClosed.TailDispatchPayment
