import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailLexLift

/-!
# Loop payment at struct literals, push and dispatch, at any charges of calls

`SlicePayment.paymentAt u` charges a call of `f` with `u f`. Here it is bounded from the hoist of
`f(args…)` to the requests of six constructors of `TailLexLift.TailRequest`, at the scope of the
call. Most guards of the constructors are not needed and left out.

* `structCapture`, `structWrite`, `dispatchCapture`: it does not rise, at every `u`. The bound of a
  capture does not depend on the evaluation order; `structWrite` covers both orders.
* `push`: it does not rise, at every `u`, for outputs `R` that do not raise `cost u` (`keep`).
* `redirect_iff`: it does not rise exactly when the declared name `g` is charged no more than the
  reserved one, `u g ≤ u callValueName`. `redirect_charge` relates the two charges.
* `dispatchTree_iff`: it does not rise exactly when no candidate is charged more than the whole
  call, nor is the byte literal of the panic (`u bytesLitName`) where failure data is kept.
  `dispatchTree_le` gives the exact charge of the tree, for both failure statements.

The guards imply none of these conditions. `redirect_raised`, `dispatchTree_raised` and
`panic_raised` are requests of `TailRequest` with their exact charges, for every `u` that charges
the name, or the byte literal, more than `callValueName`.

`Sliced` states the results at `sliced hoistWeights.call`, which charges `#slice` and `#sliceCopy`
three. There `callValueName` and byte literals are free, so what is left is a condition on these two
names. At `redirect` it is that `g` is neither. At `dispatchTree` it is that no candidate is either,
or the call is charged three already. `Landed` states the bounds and the two conditions for
`LoopPayment.payment`, where only `#sliceCopy` matters.

No bound of `LoopPayment` is needed at other charges. `keep` stays a hypothesis, and
`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TailDispatchPaymentCharges
open Semantics ElabV2 ElabV3 ElabV3.StructLiterals ElabAgree HoistCallTailDecreases CallArm
open LoopCodings SlicePayment StatementLexLift ElabLoopMeasure
open LoopPayment (hoistWeights payment OutputsKeep)
open TailLexLift (TailRequest)

variable {u : String → Nat} {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {f g : String} {args rest : List RawExpr} {h tag : RawExpr}

private theorem arg_le {a : RawExpr} (ha : a ∈ args) : cost u a ≤ cost u (.call f args) :=
  part_potential_le (withCalls u) (.call f args) a ha

private theorem name_le (x : String) (n : Nat) : cost u (.name x) ≤ n := Nat.zero_le n

/-- A statement without blocks or loops is paid by the call if each of its expressions is. -/
private theorem leaf_stays {s : RawStmt} (blocks : s.blocks = []) (count : stmtCount s = 0)
    (low : ∀ e ∈ s.exprs, cost u e ≤ cost u (.call f args)) :
    Stays (paymentAt u) (.stmt s) sc (paymentAt u (.hoist (.call f args)) sc) := by
  refine stays_nat_iff.mpr ?_
  show peak (cost u) s + stmtCount s ≤ _
  rw [count]
  exact peak_le.mpr ⟨low, by rw [blocks]; exact fun _ h => nomatch h⟩

/-! ## Struct literals and storage push -/

/-- The capture of a member, in either evaluation order. `TailRequest` asks for it in source order
only. -/
theorem structCapture {m : (Name × Ty) × RawExpr} (n : Name) (y : String)
    (hm : m ∈ (C.structFields f).zip args) :
    Stays (paymentAt u) (.stmt (StructLiterals.capture n m y)) sc
      (paymentAt u (.hoist (.call f args)) sc) := by
  have low := arg_le (u := u) (f := f) (List.of_mem_zip hm).2
  unfold StructLiterals.capture
  split <;> exact leaf_stays rfl rfl (by simpa [RawStmt.exprs] using low)

/-- The allocation and the member writes, from the arguments or from the captures. -/
theorem structWrite {values : List RawExpr} {x : String} {s : RawStmt}
    (hv : C.evalOrder.binaryLeftToRight = false ∧ values = args ∨
      C.evalOrder.binaryLeftToRight = true ∧ ∃ ys : List String, values = ys.map .name)
    (hs : s ∈ writes C f values x) :
    Stays (paymentAt u) (.stmt s) sc (paymentAt u (.hoist (.call f args)) sc) := by
  simp only [writes, List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨⟨m, a⟩, hm, rfl⟩
  · exact leaf_stays rfl rfl (by simp [RawStmt.exprs])
  have ha := (List.of_mem_zip hm).2
  have low : cost u a ≤ cost u (.call f args) := by
    rcases hv with ⟨_, rfl⟩ | ⟨_, ys, rfl⟩
    · exact arg_le ha
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
      exact name_le y _
  have target : cost u (.field (.name x) m.1) ≤ cost u (.call f args) := Nat.zero_le _
  exact leaf_stays rfl rfl (by simpa [RawStmt.exprs] using And.intro target low)

/-- The storage alias of a `.push()` receiver, at its hoisted base. -/
theorem push (keep : ∀ e a, R e a → cost u a ≤ cost u e) {b b' : RawExpr} (T : RawTy) (x : String)
    (r : R b b') :
    Stays (paymentAt u) (.stmt (.declStoragePush T x b')) sc
      (paymentAt u (.hoist (.call callValueName [.field b "push"])) sc) := by
  have low := Nat.le_trans (keep _ _ r) <| Nat.le_trans
    (part_potential_le (withCalls u) (.field b "push") b List.mem_cons_self)
    (arg_le (f := callValueName) (args := [.field b "push"]) List.mem_cons_self)
  exact leaf_stays rfl rfl (by simpa [RawStmt.exprs] using low)

/-! ## A declared name behind `#callValue` -/

/-- **The two charges differ by those of the two names.** -/
theorem redirect_charge (g : String) (rest : List RawExpr) :
    paymentAt u (.hoist (.call g rest)) sc + u callValueName =
      paymentAt u (.hoist (.call callValueName (.name g :: rest))) sc + u g := by
  have atom : (withCalls u).atom = 0 := rfl
  have call (f) : (withCalls u).call f = u f := rfl
  simp only [paymentAt, exprPotential, exprPotentials, atom, call]
  omega

/-- **The weakest condition for `redirect`**: `g` is charged no more than the reserved name. -/
theorem redirect_iff :
    Stays (paymentAt u) (.hoist (.call g rest)) sc
      (paymentAt u (.hoist (.call callValueName (.name g :: rest))) sc) ↔
    u g ≤ u callValueName := by
  have := redirect_charge (u := u) (sc := sc) g rest
  rw [stays_nat_iff]; omega

/-! ## Dispatch of a function value -/

/-- What a value call captures or tests is charged no more than the call. -/
private theorem callee_le {e : RawExpr} (v : ValueCall C sc f args h rest)
    (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : cost u e ≤ cost u (.call f args) := by
  have : (∃ z, e = .name z) ∨ e ∈ args := by
    rcases v.callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | he <;> simp_all
  rcases this with ⟨z, rfl⟩ | h
  · exact name_le z _
  · exact arg_le h

/-- The four declarations of a memory dispatch: three captures and the destination. -/
theorem dispatchCapture {e : RawExpr} {T : RawTy} {y : String} {s : RawStmt}
    (v : ValueCall C sc f args h rest) (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z)
    (hs : s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
      .declMemory T y none]) :
    Stays (paymentAt u) (.stmt s) sc (paymentAt u (.hoist (.call f args)) sc) := by
  have low := callee_le (u := u) v he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;>
    exact leaf_stays rfl rfl (by simp [RawStmt.exprs, low])

/-- **The exact charge of a dispatch tree**, by its upper bounds: it is the largest of the charge of
the tag, if there is a test, of the byte literal of the panic, if failure data is kept, and of the
candidates. -/
theorem dispatchTree_le (dst : String) (ys : List String) (keeps : Bool)
    (cands : List (String × Nat)) (n : Nat) :
    paymentAt u (.stmt (CallArm.memoryChain tag dst (ys.map .name)
        (if keeps then panicRevert else .revert) cands)) sc ≤ n ↔
      (cands ≠ [] → cost u tag ≤ n) ∧ (keeps = true → u bytesLitName ≤ n) ∧
        ∀ c ∈ cands, u c.1 ≤ n := by
  have free : exprPotentials (withCalls u) (ys.map .name) = 0 :=
    Nat.le_zero.mp <| potentials_le _ _ _ fun e he => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp he
      exact name_le y 0
  have panic : cost u (.bytesLit ((encodePanic 0x51).map UInt8.toNat)) = u bytesLitName :=
    Nat.le_antisymm (bytesLit_potential_le (withCalls u) _) (Nat.le_add_right _ _)
  suffices ∀ s, s = CallArm.memoryChain tag dst (ys.map .name)
      (if keeps then panicRevert else .revert) cands → stmtCount s = 0 ∧ (peak (cost u) s ≤ n ↔
        (cands ≠ [] → cost u tag ≤ n) ∧ (keeps = true → u bytesLitName ≤ n) ∧
          ∀ c ∈ cands, u c.1 ≤ n) by
    obtain ⟨count, low⟩ := this _ rfl
    show peak (cost u) _ + stmtCount _ ≤ n ↔ _
    rw [count]; exact low
  rintro _ rfl
  induction cands with
  | nil =>
    cases keeps <;> simp [CallArm.memoryChain, panicRevert, stmtCount, peak, most, RawStmt.exprs,
      panic]
  | cons c cands ih =>
    obtain ⟨count, low⟩ := ih
    have test : (withCalls u).binary .eqB = 0 := rfl
    have atom : (withCalls u).atom = 0 := rfl
    have call (f) : (withCalls u).call f = u f := rfl
    constructor
    · show stmtCount (.ite _ [.assign _ _] [CallArm.memoryChain _ _ _ _ cands]) = 0
      simp only [stmtCount, listCount, count]
    · show peak (cost u) (.ite (.binop .eqB tag (.num c.2)) [.assign (.name dst)
        (.call c.1 (ys.map .name))] [CallArm.memoryChain _ _ _ _ cands]) ≤ n ↔ _
      simp only [peak, peaks, most, RawStmt.exprs, cost, exprPotential, free, test, atom, call,
        Nat.max_le, low, List.forall_mem_cons, Nat.zero_add, Nat.add_zero, Nat.zero_le,
        and_true, true_and, ne_eq, reduceCtorEq, not_false_eq_true, forall_const]
      grind

/-- **The weakest condition for `dispatchTree`**, under the guards on the call and the tag:
neither a candidate nor, where failure data is kept, the byte literal is charged more than the
call. -/
theorem dispatchTree_iff (dst : String) {ys : List String} {cands : List (String × Nat)}
    (v : ValueCall C sc f args h rest) (ht : tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) :
    Stays (paymentAt u) (.stmt (CallArm.memoryChain tag dst (ys.map .name)
        (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands)) sc
      (paymentAt u (.hoist (.call f args)) sc) ↔
    ((sc.selfFrame || sc.retainFailureData) = true →
      u bytesLitName ≤ paymentAt u (.hoist (.call f args)) sc) ∧
    ∀ c ∈ cands, u c.1 ≤ paymentAt u (.hoist (.call f args)) sc := by
  rw [stays_nat_iff, dispatchTree_le]
  exact and_iff_right fun _ => callee_le v ht

/-! ## Where a condition fails -/

private abbrev declared (g : String) : List (Name × FunDecl) := [(g, { params := [], body := [] })]

/-- `#callValue(a)` is a function call where only `g` is declared. -/
private theorem reserved (g : String) (keeps : Bool) (a : RawExpr) (funs : List (Name × FunDecl)) :
    Dispatched { vars := [], funs := funs } { funs := declared g, selfFrame := keeps }
      callValueName [a] :=
  ⟨⟨rfl, rfl, by simp [show Conversion.earlierBuiltin callValueName = false from rfl]⟩, by
    unfold Conversion.select castTy? narrowTy?
    rw [HoistConditional.prefix_first_ne_export callValueName "uint" (by decide) (by decide),
      HoistConditional.prefix_first_ne_export callValueName "int" (by decide) (by decide)]
    have later : Conversion.earlierBuiltin callValueName = false := rfl
    have address : (callValueName == "address") = false := rfl
    simp only [later, address, Bool.and_false]
    rfl, by
    have fields : (({ vars := [], funs := funs } : Contract).structFields callValueName) = [] := rfl
    rw [fields]; simp⟩

/-- **`redirect` raises the charge**, from that of `callValueName` to that of `g`, at
`#callValue(g)` for each `g` charged more. -/
theorem redirect_raised (g : String) (more : u callValueName < u g) : ∃ sc,
    TailRequest { vars := [] } R sc callValueName [.name g] (.hoist (.call g [])) ∧
    paymentAt u (.hoist (.call callValueName [.name g])) sc = u callValueName ∧
    paymentAt u (.hoist (.call g [])) sc = u g ∧
    ¬ Stays (paymentAt u) (.hoist (.call g [])) sc
      (paymentAt u (.hoist (.call callValueName [.name g])) sc) :=
  ⟨{ funs := declared g }, .redirect (reserved g false _ _) (by simp), rfl, rfl,
    fun s => Nat.not_le.mpr more (redirect_iff.mp s)⟩

/-- The request of `TailRequest.dispatchTree` at `#callValue(0)`, on the tag `0`. -/
abbrev tree (sc : ElabScope) (cands : List (String × Nat)) : Call :=
  .stmt (CallArm.memoryChain (.num 0) "x" (([] : List String).map .name)
    (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands)

private theorem dispatch_raised (keeps : Bool) (g : String) (cands : List (String × Nat))
    (one : cands.length ≤ 1) (known : ∀ c ∈ cands, c.1 = g) : ∃ C sc,
    (sc.selfFrame || sc.retainFailureData) = keeps ∧
    TailRequest C R sc callValueName [.num 0] (tree sc cands) ∧
    paymentAt u (.hoist (.call callValueName [.num 0])) sc = u callValueName :=
  ⟨{ vars := [], funs := declared g }, { funs := declared g, selfFrame := keeps },
    by cases keeps <;> rfl,
    .dispatchTree "x" (h := .num 0) (rest := []) ⟨reserved g keeps _ _, .inl ⟨rfl, rfl⟩, nofun⟩
      (.inl rfl) rfl one (fun c hc => by simp [known c hc]), rfl⟩

/-- **`dispatchTree` raises the charge** at `#callValue(0)` with one candidate `g`, for each `g`
charged more than `callValueName`, with either failure statement (`keeps`). The tree is
charged `u g`, or `u bytesLitName` if that is more and failure data is kept. -/
theorem dispatchTree_raised (keeps : Bool) (g : String) (more : u callValueName < u g) : ∃ C sc,
    (sc.selfFrame || sc.retainFailureData) = keeps ∧
    TailRequest C R sc callValueName [.num 0] (tree sc [(g, 1)]) ∧
    paymentAt u (.hoist (.call callValueName [.num 0])) sc = u callValueName ∧
    paymentAt u (tree sc [(g, 1)]) sc = max (u g) (if keeps then u bytesLitName else 0) ∧
    ¬ Stays (paymentAt u) (tree sc [(g, 1)]) sc (paymentAt u (.hoist (.call callValueName [.num 0])) sc) := by
  obtain ⟨C, sc, fail, r, call⟩ := dispatch_raised (u := u) (R := R) keeps g [(g, 1)]
    (Nat.le_refl _) (by simp)
  refine ⟨C, sc, fail, r, call, ?_, ?_⟩
  · have tag : cost u (.num 0) = 0 := rfl
    rw [tree, fail]
    refine Nat.le_antisymm ((dispatchTree_le ..).mpr ?_) ?_
    · rw [tag]; cases keeps <;> simp <;> omega
    · have := (dispatchTree_le (u := u) (sc := sc) (tag := .num 0) "x" [] keeps [(g, 1)] _).mp
        (Nat.le_refl _)
      have low := this.2.2 _ (.head _)
      cases keeps
      · simpa using low
      · exact Nat.max_le.mpr ⟨low, this.2.1 rfl⟩
  · rw [stays_nat_iff, dispatchTree_le, call]
    exact fun low => Nat.not_le.mpr more (low.2.2 _ (.head _))

/-- **The panic alone raises the charge**, to that of a byte literal, where that is charged more
than `callValueName`: at `#callValue(0)` without candidates, in a frame that keeps failure data.
-/
theorem panic_raised (more : u callValueName < u bytesLitName) : ∃ C sc,
    (sc.selfFrame || sc.retainFailureData) = true ∧
    TailRequest C R sc callValueName [.num 0] (tree sc []) ∧
    paymentAt u (.hoist (.call callValueName [.num 0])) sc = u callValueName ∧
    paymentAt u (tree sc []) sc = u bytesLitName ∧
    ¬ Stays (paymentAt u) (tree sc []) sc (paymentAt u (.hoist (.call callValueName [.num 0])) sc) := by
  obtain ⟨C, sc, fail, r, call⟩ := dispatch_raised (u := u) (R := R) true "g" []
    (Nat.zero_le _) (by simp)
  refine ⟨C, sc, fail, r, call, ?_, ?_⟩
  · rw [tree, fail]
    exact Nat.le_antisymm ((dispatchTree_le ..).mpr (by simp))
      (((dispatchTree_le (u := u) (sc := sc) (tag := .num 0) "x" [] true [] _).mp
        (Nat.le_refl _)).2.1 rfl)
  · rw [stays_nat_iff, dispatchTree_le, call]
    exact fun low => Nat.not_le.mpr more (low.2.1 fail)

/-! ## One charge for some names -/

section Marked
variable {P : String → Prop} [DecidablePred P] {k : Nat} {cands : List (String × Nat)}

/-- Where the names of `P` are charged `k > 0` and all others nothing, `callValueName` among them,
`redirect` needs a name outside `P`. -/
private theorem redirect_marked (pos : 0 < k) (marked : ∀ g, u g = if P g then k else 0)
    (free : u callValueName = 0) :
    Stays (paymentAt u) (.hoist (.call g rest)) sc
      (paymentAt u (.hoist (.call callValueName (.name g :: rest))) sc) ↔ ¬ P g := by
  rw [redirect_iff, free, marked]; split <;> simp_all <;> omega

/-- There, `dispatchTree` needs candidates outside `P`, or a call that is charged `k`. -/
private theorem dispatchTree_marked (marked : ∀ g, u g = if P g then k else 0)
    (literal : u bytesLitName = 0) (dst : String) {ys : List String}
    (v : ValueCall C sc f args h rest) (ht : tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) :
    Stays (paymentAt u) (.stmt (CallArm.memoryChain tag dst (ys.map .name)
        (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands)) sc
      (paymentAt u (.hoist (.call f args)) sc) ↔
    (∀ c ∈ cands, ¬ P c.1) ∨ k ≤ paymentAt u (.hoist (.call f args)) sc := by
  rw [dispatchTree_iff dst v ht, literal, and_iff_right fun _ => Nat.zero_le _]
  by_cases paid : k ≤ paymentAt u (.hoist (.call f args)) sc
  · exact iff_of_true (fun c _ => by rw [marked]; split <;> omega) (.inr paid)
  · rw [or_iff_left paid]
    refine forall₂_congr fun c _ => ?_
    rw [marked]; split <;> simp_all

/-- There, whatever the candidates are, the tree is charged at most `k` or as much as the call. -/
private theorem dispatchTree_most (marked : ∀ g, u g = if P g then k else 0)
    (literal : u bytesLitName = 0) (dst : String) {ys : List String}
    (v : ValueCall C sc f args h rest) (ht : tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) :
    paymentAt u (.stmt (CallArm.memoryChain tag dst (ys.map .name)
        (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands)) sc ≤
      max (paymentAt u (.hoist (.call f args)) sc) k :=
  (dispatchTree_le ..).mpr ⟨fun _ => Nat.le_trans (callee_le v ht) (Nat.le_max_left ..),
    fun _ => literal ▸ Nat.zero_le _, fun c _ => by rw [marked]; split <;> omega⟩

end Marked

/-! ## With `#slice` charged as its copy -/
namespace Sliced

/-- `LoopPayment.hoistWeights.call`, but `#slice` costs what `#sliceCopy` does. -/
local notation "charges" => sliced hoistWeights.call

/-- **What these charges charge**: `#slice` and `#sliceCopy` three, every other name nothing. -/
theorem charge (g : String) : charges g = if g = "#slice" ∨ g = "#sliceCopy" then 3 else 0 := by
  unfold sliced
  by_cases slice : g = "#slice"
  · subst slice; decide
  · simp only [slice, if_false, false_or]; rfl

/-- The two conditions on the charges: the reserved name and byte literals are free. -/
theorem free : charges callValueName = 0 ∧ charges bytesLitName = 0 := by decide

/-- `structCapture` at these charges. -/
theorem structCapture {m : (Name × Ty) × RawExpr} (n : Name) (y : String)
    (hm : m ∈ (C.structFields f).zip args) :
    Stays (paymentAt charges) (.stmt (StructLiterals.capture n m y)) sc
      (paymentAt charges (.hoist (.call f args)) sc) :=
  TailDispatchPaymentCharges.structCapture n y hm

/-- `structWrite` at these charges. -/
theorem structWrite {values : List RawExpr} {x : String} {s : RawStmt}
    (hv : C.evalOrder.binaryLeftToRight = false ∧ values = args ∨
      C.evalOrder.binaryLeftToRight = true ∧ ∃ ys : List String, values = ys.map .name)
    (hs : s ∈ writes C f values x) :
    Stays (paymentAt charges) (.stmt s) sc (paymentAt charges (.hoist (.call f args)) sc) :=
  TailDispatchPaymentCharges.structWrite hv hs

/-- `push` at these charges. -/
theorem push (keep : ∀ e a, R e a → cost charges a ≤ cost charges e) {b b' : RawExpr} (T : RawTy)
    (x : String) (r : R b b') :
    Stays (paymentAt charges) (.stmt (.declStoragePush T x b')) sc
      (paymentAt charges (.hoist (.call callValueName [.field b "push"])) sc) :=
  TailDispatchPaymentCharges.push keep T x r

/-- `dispatchCapture` at these charges. -/
theorem dispatchCapture {e : RawExpr} {T : RawTy} {y : String} {s : RawStmt}
    (v : ValueCall C sc f args h rest) (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z)
    (hs : s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
      .declMemory T y none]) :
    Stays (paymentAt charges) (.stmt s) sc (paymentAt charges (.hoist (.call f args)) sc) :=
  TailDispatchPaymentCharges.dispatchCapture v he hs

/-- **`redirect` at these charges**: exactly the names other than `#slice` and `#sliceCopy`. -/
theorem redirect_iff :
    Stays (paymentAt charges) (.hoist (.call g rest)) sc
      (paymentAt charges (.hoist (.call callValueName (.name g :: rest))) sc) ↔
    ¬ (g = "#slice" ∨ g = "#sliceCopy") :=
  redirect_marked (by decide) charge free.1

/-- **`dispatchTree` at these charges**: exactly where no candidate is `#slice` or `#sliceCopy`, or
the call is charged at least three. -/
theorem dispatchTree_iff (dst : String) {ys : List String} {cands : List (String × Nat)}
    (v : ValueCall C sc f args h rest) (ht : tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) :
    Stays (paymentAt charges) (.stmt (CallArm.memoryChain tag dst (ys.map .name)
        (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands)) sc
      (paymentAt charges (.hoist (.call f args)) sc) ↔
    (∀ c ∈ cands, ¬ (c.1 = "#slice" ∨ c.1 = "#sliceCopy")) ∨
      3 ≤ paymentAt charges (.hoist (.call f args)) sc :=
  dispatchTree_marked charge free.2 dst v ht

/-- **The charge with any candidates**: at most the larger of the call's charge and three. -/
theorem dispatchTree_charge (dst : String) {ys : List String} {cands : List (String × Nat)}
    (v : ValueCall C sc f args h rest) (ht : tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) :
    paymentAt charges (.stmt (CallArm.memoryChain tag dst (ys.map .name)
        (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands)) sc ≤
      max (paymentAt charges (.hoist (.call f args)) sc) 3 :=
  dispatchTree_most charge free.2 dst v ht

/-- **`redirect` raises the charge from zero to three** at `#callValue(g)`, for both names `g`. -/
theorem redirect_raised (two : g = "#slice" ∨ g = "#sliceCopy") : ∃ sc,
    TailRequest { vars := [] } R sc callValueName [.name g] (.hoist (.call g [])) ∧
    paymentAt charges (.hoist (.call callValueName [.name g])) sc = 0 ∧
    paymentAt charges (.hoist (.call g [])) sc = 3 := by
  have three : charges g = 3 := by rw [charge, if_pos two]
  obtain ⟨sc, r, call, raised, _⟩ := TailDispatchPaymentCharges.redirect_raised (R := R)
    (u := charges) g (by rw [three]; decide)
  exact ⟨sc, r, call.trans free.1, raised.trans three⟩

/-- **`dispatchTree` raises the charge from zero to three** at `#callValue(0)` with the candidate
`g`, for both names `g` and both failure statements. -/
theorem dispatchTree_raised (keeps : Bool) (two : g = "#slice" ∨ g = "#sliceCopy") : ∃ C sc,
    (sc.selfFrame || sc.retainFailureData) = keeps ∧
    TailRequest C R sc callValueName [.num 0] (tree sc [(g, 1)]) ∧
    paymentAt charges (.hoist (.call callValueName [.num 0])) sc = 0 ∧
    paymentAt charges (tree sc [(g, 1)]) sc = 3 := by
  have three : charges g = 3 := by rw [charge, if_pos two]
  obtain ⟨C, sc, fail, r, call, raised, _⟩ :=
    TailDispatchPaymentCharges.dispatchTree_raised (R := R) (u := charges) keeps g
      (by rw [three]; decide)
  refine ⟨C, sc, fail, r, call.trans free.1, raised.trans ?_⟩
  rw [three, free.2]; cases keeps <;> rfl

end Sliced

/-! ## The landed charges -/
namespace Landed

/-- What the landed charges charge: `#sliceCopy` three, every other name nothing. -/
private theorem charge (g : String) :
    hoistWeights.call g = if g = "#sliceCopy" then 3 else 0 := rfl

/-- `structCapture` for `payment`. -/
theorem structCapture {m : (Name × Ty) × RawExpr} (n : Name) (y : String)
    (hm : m ∈ (C.structFields f).zip args) :
    Stays payment (.stmt (StructLiterals.capture n m y)) sc (payment (.hoist (.call f args)) sc) :=
  paymentAt_landed ▸ TailDispatchPaymentCharges.structCapture n y hm

/-- `structWrite` for `payment`. -/
theorem structWrite {values : List RawExpr} {x : String} {s : RawStmt}
    (hv : C.evalOrder.binaryLeftToRight = false ∧ values = args ∨
      C.evalOrder.binaryLeftToRight = true ∧ ∃ ys : List String, values = ys.map .name)
    (hs : s ∈ writes C f values x) :
    Stays payment (.stmt s) sc (payment (.hoist (.call f args)) sc) :=
  paymentAt_landed ▸ TailDispatchPaymentCharges.structWrite hv hs

/-- `push` for `payment`, under the landed name of its hypothesis. -/
theorem push (keep : OutputsKeep R) {b b' : RawExpr} (T : RawTy) (x : String) (r : R b b') :
    Stays payment (.stmt (.declStoragePush T x b')) sc
      (payment (.hoist (.call callValueName [.field b "push"])) sc) :=
  paymentAt_landed ▸ TailDispatchPaymentCharges.push keep T x r

/-- `dispatchCapture` for `payment`. -/
theorem dispatchCapture {e : RawExpr} {T : RawTy} {y : String} {s : RawStmt}
    (v : ValueCall C sc f args h rest) (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z)
    (hs : s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
      .declMemory T y none]) :
    Stays payment (.stmt s) sc (payment (.hoist (.call f args)) sc) :=
  paymentAt_landed ▸ TailDispatchPaymentCharges.dispatchCapture v he hs

/-- `redirect` for `payment`: exactly the names other than `#sliceCopy`. -/
theorem redirect_iff :
    Stays payment (.hoist (.call g rest)) sc
      (payment (.hoist (.call callValueName (.name g :: rest))) sc) ↔ ¬ g = "#sliceCopy" :=
  paymentAt_landed ▸ redirect_marked (by decide) charge (by decide)

/-- `dispatchTree` for `payment`: exactly where no candidate is `#sliceCopy`, or the call is charged
at least three. -/
theorem dispatchTree_iff (dst : String) {ys : List String} {cands : List (String × Nat)}
    (v : ValueCall C sc f args h rest) (ht : tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) :
    Stays payment (.stmt (CallArm.memoryChain tag dst (ys.map .name)
        (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands)) sc
      (payment (.hoist (.call f args)) sc) ↔
    (∀ c ∈ cands, ¬ c.1 = "#sliceCopy") ∨ 3 ≤ payment (.hoist (.call f args)) sc :=
  paymentAt_landed ▸ dispatchTree_marked charge (by decide) dst v ht

end Landed

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPaymentCharges.structWrite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms structWrite
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPaymentCharges.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms push
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPaymentCharges.redirect_raised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms redirect_raised
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPaymentCharges.dispatchTree_raised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchTree_raised
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPaymentCharges.panic_raised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms panic_raised
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPaymentCharges.Sliced.dispatchTree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Sliced.dispatchTree_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPaymentCharges.Sliced.dispatchTree_raised' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Sliced.dispatchTree_raised
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPaymentCharges.Landed.dispatchTree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Landed.dispatchTree_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPaymentCharges.structCapture' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms structCapture
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPaymentCharges.dispatchTree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchTree_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchPaymentCharges.Sliced.redirect_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Sliced.redirect_iff

end Solidity.ElabKnotLaws.RankClosed.TailDispatchPaymentCharges
