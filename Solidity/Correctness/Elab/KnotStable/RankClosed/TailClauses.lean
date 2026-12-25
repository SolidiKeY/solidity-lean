import Solidity.Correctness.Elab.KnotStable.HoistConversionConditional
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential

/-!
# The clauses of the call tail at the landed potential, one by one

Each field of `HoistCallTailDecreases.CallTailBounds`, settled separately at `potential C`
and `Within C`, for every contract `C`. The lemmas speak of the cost functions `hoistCost`,
`stmtCost` and `callCost`, to which `potential C` unfolds.

* As landed, without a side condition: `argument`, `lateCopy`, `structCapture`, `structWrite`,
  `push`, `redirect`, `dispatchCapture`.
* `callRet` fails as landed (`callRet_fails`, `callRet_literal_fails`). It holds at the requests
  of production: `declaredResult` for a declared function other than `#callValue`, and
  `valueResult` for a function value, at the source arguments. `callRet_iff` and
  `callRet_callValue_iff` give the exact inequality.
* `dispatchTree` fails as landed (`dispatchTree_fails`), at a byte literal read as a call. It holds
  at a function value that reaches the tail (`dispatchTree`). `chain_lt` gives an inequality
  that is always enough, and `chain_iff` shows that it is exact at a nonempty chain that keeps
  failure data.

The side condition of `valueResult` and `dispatchTree` is
`hoistCost C (.call f args) = weight C (.call f args)`: the call is no byte literal and not named `address`. `whole_callValue` and `whole_local` derive it
from the route of a function value.

`CallTailBounds` at `potential C` is therefore false (`no_callTailBounds`); no bundle of the
restricted clauses is stated here, and `callTailBelow_of_outputs` takes `CallTailBounds` whole, so
it does not apply: `RankCompose.OpenRoutes.tail` needs a composition that keeps the conditions of
each route. These are bounds on requests. They say nothing about the
statement arm, which `own_conflict` opposes to `MemberBounds` at `Within C`, and do not prove
`Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TailClauses
open Semantics ElabV2 ElabV3.StructLiterals ElabAgree ElabAgree.HoistCallTailDecreases
  RankPotential CallArm

variable {C : Contract} {sc : ElabScope} {f : String} {args : List RawExpr}

/-! ## Requests bounded by the arguments -/

/-- What an operand is captured as weighs no more than the operand. -/
private theorem output_weight {a b : RawExpr} (h : Output (Within C) a b) :
    weight C b ≤ weight C a := by
  rcases h with ⟨x, rfl⟩ | h
  · exact weight_pos a
  · exact h

/-- Every request of hoisting `a` costs at most the weight of `a`. -/
theorem request_cost {a : RawExpr} {i : Call} (r : Requests C (Within C) a i) :
    potential C i sc ≤ weight C a := by
  induction r with
  | call f args => exact hoistCost_le (.call f args)
  | named f ns args =>
    exact Nat.le_trans (hoistCost_le (.call f _)) (Nat.le_of_lt (named_weight (fun a ha => by
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
      cases h : lookupBy g (ns.zip args) with
      | none => exact .inr rfl
      | some a => exact .inl (List.of_mem_zip (lookupBy_eq_some_mem h)).2)
      (memberCount_named C f ns args)))
  | operand ha _ ih => exact Nat.le_trans ih (Nat.le_of_lt (operand_weight ha))
  | @generated e s g =>
    have := sixteen_le_unit (C := C)
    refine Nat.le_of_lt (show stmtCost C sc s < weight C e from ?_)
    cases g with
    | @power a b _ _ _ T r i ha hb hs =>
      refine power_lt (m := max (weight C a) (weight C b)) ?_ ?_ ?_ hs
      · have := output_weight ha; omega
      · have := output_weight hb; omega
      · simp only [weight, binary]; omega
    | @shortCircuit op a b a' _ x short ha hs =>
      simp only [Within] at ha
      simp only [weight, short_binary short]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · statement_cost
      · split <;> statement_cost
    | @ternary c a b c' _ T x hc hs =>
      simp only [Within] at hc
      simp only [weight]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> statement_cost
    | @assign l r r' h =>
      have := output_weight h
      simp only [weight]
      statement_cost
    | opAssign op l r => simp only [weight]; statement_cost

/-- **`argument`**, as landed: the call costs at least 8 more than its heaviest argument. -/
theorem argument {a : RawExpr} {i : Call} (ha : a ∈ args) (r : Requests C (Within C) a i) :
    potential C i sc < hoistCost C (.call f args) := by
  have := request_cost (sc := sc) r
  have := weight_le_weights (C := C) ha
  have := weights_lt_hoistCost (C := C) f args
  omega

/-- **`lateCopy`**, as landed: a declaration from a name costs 2. -/
theorem lateCopy (f : String) (args : List RawExpr) (T : RawTy) (y x : String) :
    stmtCost C sc (.declMemory T y (some (.name x))) < hoistCost C (.call f args) := by
  have := weights_lt_hoistCost (C := C) f args
  statement_cost

/-- **`structCapture`**, as landed. -/
theorem structCapture {a : RawExpr} (n : Name) (m : Name × Ty) (y : String) (ha : a ∈ args) :
    stmtCost C sc (capture n (m, a) y) < hoistCost C (.call f args) := by
  have := weight_le_weights (C := C) ha
  have := weights_lt_hoistCost (C := C) f args
  unfold capture
  split <;> statement_cost

/-- **`structWrite`**, as landed: the allocation, and a write from a source or a capture. -/
theorem structWrite {values : List RawExpr} {x : String} {s : RawStmt}
    (hv : values = args ∨ ∃ ys : List String, values = ys.map .name) (hs : s ∈ writes C f values x) :
    stmtCost C sc s < hoistCost C (.call f args) := by
  have := weights_lt_hoistCost (C := C) f args
  have low : weights C values ≤ 1 + weights C args := by
    rcases hv with rfl | ⟨ys, rfl⟩
    · omega
    · have := names_weights (C := C) ys; omega
  simp only [writes, List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨m, hm, rfl⟩
  · statement_cost
  · have := weight_le_weights (C := C) (List.of_mem_zip hm).2
    statement_cost

/-- **`push`**, as landed: the storage alias at the hoisted base of `b.push()`. -/
theorem push {b b' : RawExpr} (T : RawTy) (x : String) (h : Within C b b') :
    stmtCost C sc (.declStoragePush T x b') <
      hoistCost C (.call callValueName [.field b "push"]) := by
  have := weights_lt_hoistCost (C := C) callValueName [.field b "push"]
  simp only [Within] at h
  simp only [weights, weight] at this
  statement_cost

/-- The callee, an argument or a name weighs at most 1 more than the arguments. -/
private theorem site_weight {h e : RawExpr} {rest : List RawExpr} (callee : Callee sc f args h rest)
    (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : weight C e ≤ 1 + weights C args := by
  rcases callee with ⟨_, rfl⟩ | ⟨_, rfl, rfl⟩
  · simp only [weights]
    rcases he with rfl | he | ⟨z, rfl⟩
    · omega
    · have := weight_le_weights (C := C) he; omega
    · simp only [weight]; omega
  · rcases he with rfl | he | ⟨z, rfl⟩
    · simp only [weight]; omega
    · have := weight_le_weights (C := C) he; omega
    · simp only [weight]; omega

/-- **`dispatchCapture`**, as landed: a capture of the callee, of an argument or of a name,
and the destination. -/
theorem dispatchCapture {h : RawExpr} {rest : List RawExpr} (callee : Callee sc f args h rest)
    {T : RawTy} {y : String} {e : RawExpr} {s : RawStmt} (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z)
    (hs : s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
      .declMemory T y none]) : stmtCost C sc s < hoistCost C (.call f args) := by
  have := weights_lt_hoistCost (C := C) f args
  have := site_weight (C := C) callee he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> statement_cost

/-! ## The redirected call -/

/-- `#callValue` has the highest reserve of all names, and is alone at it. -/
theorem cost_lt_callValue {g : String} (h : g ≠ callValueName) :
    ElabCallHeight.cost g < ElabCallHeight.cost callValueName := by
  show _ < 9
  unfold ElabCallHeight.cost
  split <;> first | exact absurd rfl h | decide | (split <;> decide)

/-- **`redirect`**, as landed, and for an undeclared `g` too: another name reserves
at least one `unit C` less than `#callValue`, and `#callValue` itself is left with one argument less. -/
theorem redirect (g : String) (rest : List RawExpr) :
    hoistCost C (.call g rest) < hoistCost C (.call callValueName (.name g :: rest)) := by
  refine Nat.lt_of_le_of_lt (hoistCost_le _) ?_
  have whole : hoistCost C (.call callValueName (.name g :: rest)) =
      weight C (.call callValueName (.name g :: rest)) := rfl
  have := sixteen_le_unit (C := C)
  rw [whole, call_weight, call_weight]
  simp only [callReserve, weights, List.length_cons, if_true]
  by_cases h : g = callValueName
  · subst h; simp only [if_true]; omega
  · have := Nat.mul_le_mul_left (unit C) (cost_lt_callValue h)
    rw [Nat.mul_succ] at this
    rw [if_neg h]
    omega

/-! ## Calls that keep their whole weight -/

/-- A call through the reserved name costs its whole weight. -/
theorem whole_callValue (args : List RawExpr) :
    hoistCost C (.call callValueName args) = weight C (.call callValueName args) := rfl

/-- So does an undeclared name that production neither answers before the tail (`generic`,
`literal`, `later`) nor reads as a conversion (`unselected`). -/
theorem whole_local (undeclared : sc.funs.all (·.1 != f) = true)
    (generic : Conversion.dedicated f args = false) (literal : (RawExpr.call f args).bytesLit? = none)
    (later : (sc.funs.all (·.1 != f) && Conversion.earlierBuiltin f) = false)
    (unselected : Conversion.select C sc f args = none) :
    hoistCost C (.call f args) = weight C (.call f args) := by
  have adr : f ≠ "address" := by
    rintro rfl
    rw [undeclared, Bool.true_and] at later
    simp [Conversion.select, generic, literal, later, undeclared] at unselected
  simp [hoistCost, adr, literal]

/-- What a call of whole weight reserves above its arguments. -/
theorem whole_reserve (whole : hoistCost C (.call f args) = weight C (.call f args)) :
    unit C + weights C args ≤ hoistCost C (.call f args) := by
  have := unit_le_reserve (C := C) f args.length
  rw [whole, call_weight]
  omega

/-! ## The captured result -/

/-- Preparing arguments does not raise their maximum weight. -/
theorem prepared_weights {args' : List RawExpr} (h : Prepared (Within C) args args') :
    weights C args' ≤ weights C args := weights_le.mpr fun b hb => by
  rcases h b hb with hb | ⟨a, ha, hb⟩
  · exact weight_le_weights hb
  · exact Nat.le_trans (output_weight hb) (weight_le_weights ha)

/-- **`callRet` at a declared function**, whatever the number of prepared arguments. -/
theorem declaredResult {args' : List RawExpr} (ordinary : f ≠ callValueName)
    (declared : sc.funs.any (·.1 == f) = true) (prepared : Prepared (Within C) args args') :
    callCost C sc f args' < hoistCost C (.call f args) := by
  have := prepared_weights prepared
  have := weights_lt_hoistCost (C := C) f args
  rw [callCost, if_pos ⟨ordinary, declared⟩]
  omega

/-- **`callRet` at a function value**, whose arguments production passes as written. -/
theorem valueResult (whole : hoistCost C (.call f args) = weight C (.call f args)) :
    callCost C sc f args < hoistCost C (.call f args) := by
  have := whole_reserve whole
  have := sixteen_le_unit (C := C)
  unfold callCost
  split <;> omega

/-- **The exact inequality behind `callRet`** where no declared function is entered: the
prepared call may weigh as much as the source call costs, and no more. -/
theorem callRet_iff {args' : List RawExpr}
    (entered : ¬ (f ≠ callValueName ∧ sc.funs.any (·.1 == f) = true)) :
    callCost C sc f args' < hoistCost C (.call f args) ↔
      weight C (.call f args') ≤ hoistCost C (.call f args) := by
  have := weight_pos (C := C) (.call f args')
  rw [callCost, if_neg entered]
  omega

/-- At `#callValue` the argument count is part of that inequality. -/
theorem callRet_callValue_iff {args' : List RawExpr} :
    callCost C sc callValueName args' < hoistCost C (.call callValueName args) ↔
      args'.length + weights C args' ≤ args.length + weights C args := by
  rw [callRet_iff (fun h => h.1 rfl), whole_callValue, call_weight, call_weight]
  simp only [callReserve, if_true]
  omega

/-- **`callRet` fails as landed**, at every scope: `Prepared` admits two copies of the one
argument of `#callValue`. Production passes the source arguments there (`valueResult`). -/
theorem callRet_fails (C : Contract) (sc : ElabScope) : ∃ args args' : List RawExpr,
    Prepared (Within C) args args' ∧
      ¬ callCost C sc callValueName args' < hoistCost C (.call callValueName args) := by
  refine ⟨[.num 0], [.num 0, .num 0], fun b hb => .inl (by simpa using hb), ?_⟩
  rw [callRet_callValue_iff]
  simp [weights]

/-- **`callRet` fails as landed at a byte literal**, even with its arguments as written, where
no function is named `#bytes`. Production answers the literal before the tail. -/
theorem callRet_literal_fails (undeclared : sc.funs.any (·.1 == bytesLitName) = false) :
    ¬ callCost C sc bytesLitName [] < hoistCost C (.call bytesLitName []) := by
  have := sixteen_le_unit (C := C)
  have cost : hoistCost C (.call bytesLitName []) = 8 := rfl
  have heavy : weight C (.call bytesLitName []) = unit C * 1 + 0 + 0 := rfl
  rw [callRet_iff (by simp [undeclared]), cost, heavy]
  omega

/-! ## The test chain -/

/-- A revert that keeps the panic data costs 10. -/
theorem panicRevert_cost : stmtCost C sc panicRevert = 10 := by
  have low := bytes_cost (C := C) ((encodePanic 0x51).map UInt8.toNat)
  have high : 9 ≤ hoistCost C (.bytesLit ((encodePanic 0x51).map UInt8.toNat)) := by
    refine Nat.le_trans ?_ (weights_lt_hoistCost _ _)
    have := weight_le_weights (C := C) (a := .num 0x51)
      (args := ((encodePanic 0x51).map UInt8.toNat).map .num) (List.mem_map.mpr ⟨_, by decide, rfl⟩)
    simp only [weight] at this
    omega
  have cost : stmtCost C sc panicRevert =
      1 + max (max (hoistCost C (.bytesLit ((encodePanic 0x51).map UInt8.toNat))) 0) 0 := rfl
  omega

/-- One test of the chain: the comparison, the candidate call and the tests after it. -/
private theorem chain_cons (tag : RawExpr) (dst : String) (as : List RawExpr) (fail : RawStmt)
    (c : String × Nat) (cands : List (String × Nat)) :
    stmtCost C sc (memoryChain tag dst as fail (c :: cands)) =
      1 + max (4 + weight C tag) (max (stmtCost C sc (.assign (.name dst) (.call c.1 as)))
        (stmtCost C sc (memoryChain tag dst as fail cands))) := by
  have := weight_pos (C := C) tag
  have cost : stmtCost C sc (memoryChain tag dst as fail (c :: cands)) =
      1 + max (max (4 + max (weight C tag) 1) 0)
        (max (max (stmtCost C sc (.assign (.name dst) (.call c.1 as))) 0)
          (max (stmtCost C sc (memoryChain tag dst as fail cands)) 0)) := rfl
  omega

/-- The candidate call of a test, on captured arguments, costs no more than the panic. -/
private theorem candidate_cost {g : String} (dst : String) (ys : List String)
    (declared : sc.funs.any (·.1 == g) = true) :
    stmtCost C sc (.assign (.name dst) (.call g (ys.map .name))) ≤ 10 := by
  have := names_weights (C := C) ys
  have call : charge C sc true (.call g (ys.map .name)) ≤ 9 := by
    simp only [charge, root, declared, or_true, if_true]
    split <;> omega
  have cost : stmtCost C sc (.assign (.name dst) (.call g (ys.map .name))) =
      1 + max (max 1 (max (charge C sc true (.call g (ys.map .name))) 0)) 0 := rfl
  omega

/-- **The cost of the test chain** grows by at most 1 for each candidate. -/
theorem chain_cost (tag : RawExpr) (dst : String) (ys : List String) {fail : RawStmt}
    (last : fail ∈ [.revert, panicRevert]) {cands : List (String × Nat)}
    (declared : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) :
    stmtCost C sc (memoryChain tag dst (ys.map .name) fail cands) ≤
      cands.length + max 10 (4 + weight C tag) := by
  induction cands with
  | nil =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at last
    rcases last with rfl | rfl
    · have : stmtCost C sc (memoryChain tag dst (ys.map .name) .revert []) = 1 := rfl
      omega
    · have : stmtCost C sc (memoryChain tag dst (ys.map .name) panicRevert []) = 10 :=
        panicRevert_cost
      omega
  | cons c cands ih =>
    have := ih fun c hc => declared c (List.mem_cons_of_mem _ hc)
    have := candidate_cost (C := C) dst ys (declared c List.mem_cons_self)
    rw [chain_cons, List.length_cons]
    omega

/-- **An inequality that is enough for `dispatchTree`** at any call. -/
theorem chain_lt {tag : RawExpr} {fail : RawStmt} {cands : List (String × Nat)}
    (dst : String) (ys : List String) (last : fail ∈ [.revert, panicRevert])
    (declared : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true)
    (room : cands.length + max 10 (4 + weight C tag) < hoistCost C (.call f args)) :
    stmtCost C sc (memoryChain tag dst (ys.map .name) fail cands) < hoistCost C (.call f args) :=
  Nat.lt_of_le_of_lt (chain_cost tag dst ys last declared) room

/-- **No weaker inequality is enough** for a chain that tests a candidate and keeps failure
data: `chain_lt` is exact there. -/
theorem chain_iff {tag : RawExpr} {cands : List (String × Nat)} (dst : String) (ys : List String)
    (some : cands ≠ []) (declared : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) :
    stmtCost C sc (memoryChain tag dst (ys.map .name) panicRevert cands) <
        hoistCost C (.call f args) ↔
      cands.length + max 10 (4 + weight C tag) < hoistCost C (.call f args) := by
  refine ⟨Nat.lt_of_le_of_lt ?_, chain_lt dst ys (by simp) declared⟩
  clear declared
  induction cands with
  | nil => exact absurd rfl some
  | cons c cands ih =>
    rw [chain_cons, List.length_cons]
    cases cands with
    | nil =>
      have : stmtCost C sc (memoryChain tag dst (ys.map .name) panicRevert []) = 10 :=
        panicRevert_cost
      simp only [List.length_nil]
      omega
    | cons d cands => have := ih (List.cons_ne_nil _ _); omega

/-- **`dispatchTree` at a function value that keeps its whole weight**: the unit of `C` pays for
a test of every function. The tag is the callee, an argument or a capture. -/
theorem dispatchTree {h tag : RawExpr} {rest : List RawExpr} {fail : RawStmt}
    {cands : List (String × Nat)} (whole : hoistCost C (.call f args) = weight C (.call f args))
    (callee : Callee sc f args h rest) (dst : String) (ys : List String)
    (last : fail ∈ [.revert, panicRevert]) (tagged : tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t)
    (count : cands.length ≤ C.funs.length)
    (declared : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) :
    stmtCost C sc (memoryChain tag dst (ys.map .name) fail cands) <
      hoistCost C (.call f args) := by
  refine chain_lt dst ys last declared ?_
  have reserve := whole_reserve whole
  have := site_weight (C := C) callee tagged
  unfold unit at reserve
  omega

/-- **`dispatchTree` fails as landed**, where no function is named `#bytes`: the clause reads the
empty byte literal as a call through a local, and the kept panic costs more than the literal.
Production answers the literal before the tail (`dispatch_literal_conflict`). -/
theorem dispatchTree_fails (C : Contract) (dst : String)
    (undeclared : sc.funs.all (·.1 != bytesLitName) = true) :
    Callee sc bytesLitName [] (.name bytesLitName) [] ∧
      ¬ stmtCost C sc (memoryChain (.name bytesLitName) dst [] panicRevert []) <
        hoistCost C (.call bytesLitName []) := by
  refine ⟨.inr ⟨undeclared, rfl, rfl⟩, ?_⟩
  have cost : hoistCost C (.call bytesLitName []) = 8 := rfl
  have : stmtCost C sc (memoryChain (.name bytesLitName) dst [] panicRevert []) = 10 :=
    panicRevert_cost
  omega

/-- The landed potential does not meet `CallTailBounds` as a whole, in any contract. -/
theorem no_callTailBounds (C : Contract) : ¬ CallTailBounds C (Within C) (potential C) := by
  intro b
  obtain ⟨args, args', prepared, fails⟩ := callRet_fails C { funs := [] }
  exact fails (b.callRet { funs := [] } callValueName args args' none 256 false prepared)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.argument' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms argument
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.lateCopy' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lateCopy
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.structCapture' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms structCapture
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.structWrite' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms structWrite
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.push' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms push
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.redirect' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms redirect
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.dispatchCapture' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchCapture
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.declaredResult' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declaredResult
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.valueResult' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms valueResult
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.whole_local' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms whole_local
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.callRet_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callRet_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.callRet_callValue_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callRet_callValue_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.callRet_fails' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callRet_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.callRet_literal_fails' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callRet_literal_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.chain_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms chain_lt
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.chain_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms chain_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.dispatchTree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchTree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.dispatchTree_fails' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatchTree_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailClauses.no_callTailBounds' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_callTailBounds

end Solidity.ElabKnotLaws.RankClosed.TailClauses
