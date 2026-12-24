import Solidity.Correctness.Elab.KnotStable.RankPotential.CallTail

/-! # One syntax potential for the landed decrease bounds

`potential C true` is a potential for `ElabV3.weightedRank`, built from the
call reserves of `ElabCallHeight.cost`, the statement roots
`ElabV3.statementCallExprs` and the statement size `CalleeKernel.stmtWeight`.
**This does not prove `Solidity.Goals.elabKernelTotal`**, nor `RankDecreases`
for any rank: it settles which landed inequalities one potential can meet.

**Proved** for every contract, at `Within C true` ("no heavier than the input"):
`potential_scopeBounds` (`ScopeBounds`, the fields `block`, `branch`, `unchecked`
and `checked` of `StmtBounds`), `potential_memberBounds` (`MemberBounds`, which is
`BuiltinBounds` with one clause restricted) and
`potential_callTailBounds` (`CallTailBounds`). Also `initializer_descent`: a
statement costs more than hoisting its own expression, apart from byte literals
and calls of declared names, which are charged for their arguments only.

**Which bound must change** (`RankPotential.Conflicts`, about every potential).
The first and third use a scope that declares the reserved name `#callValue`,
which the bounds, asked at every scope, do not exclude. Excluding such scopes would
avoid these two proofs as well; whether it restores consistency is not shown.

* `named_redirect_conflict`: `BuiltinBounds.request` and `CallTailBounds.redirect`
  contradict each other, whatever `R` is. The arms are `.named` and `#callValue`
  of `hoistWith`. `Request.named` should bound the argument count;
  `MemberCount` is enough, and `memberCount_named` shows production's list has it.
* `dispatch_literal_conflict`: `CallTailBounds.dispatchTree` excludes the descent
  of `revertRaw` to its byte literal. `Callee` should exclude `#bytes`. Here such
  a literal is charged for its arguments only, so that descent is missing.
* `prepared_length_conflict`: `CallTailBounds.callRet` excludes the descent of a
  `.callRet` at `#callValue(g, …)` to `g(…)`. `Prepared` should bound the count.

**The relation.** `every_output_consistent`: with every output admitted the
inequalities (with `MemberBounds`) still have a solution, `potential C false`.
It is useless for a rank: `every_output_conflict` shows that no solution then puts
a memory declaration above its initializer. For a given knot the least relation is
its own input-output graph (`outputsWithin_iff`). What `potential C true` asks of a
knot is **`OutputsNeverHeavier`, the obligation the covered bounds leave**, besides
the uncovered arms below. It is not proved for the production knot.

**Not covered**; except `own_fails`, this is from reading, not proved.

* The field `own` of `StmtBounds`: a condition, after three rewriting passes at any
  typing context, against its statement. `own_fails` shows that `potential` breaks it at
  `require(f())`, where the condition itself is requested but only its arguments are
  charged. Charging conditions whole would not suffice: a pass may raise a weight, so `p`
  also needs a factor per pass that is kept through nested `#callValue`.
* The Call arm, `CallArm.CallBounds`. `callValueWith` goes from a `.callRet` at
  `#callValue` to one at a declared function or a local function value, and a call through a local is a chain
  of statements that call declared ones. So `potential` at `.callRet`, now one more
  than the arguments, must also put `#callValue` above locals above declared names,
  with a reserve per function of `C` for the chain, as `unit` is for hoisting.
* The structural Hoist arm. `&&`, `||`, `?:` and assignments reserve more than a
  captured byte literal weighs, with this arm in mind; that is not checked.
* The other statements, as loops and `try`; `potential` has no loop coordinate.
* ABI encoding, `abi.decode`, slices and the early built-ins. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabV2 ElabAgree ElabCaptureProof
variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope} {Γ : ECtx}

/-- A statement costs more than hoisting its own expression, unless that is a
byte literal or a call of a declared name. -/
theorem initializer_descent {s : RawStmt} {e : RawExpr} (h : e ∈ ElabV3.statementCallExprs s)
    (whole : ∀ g args, e = .call g args →
      g ≠ bytesLitName ∧ sc.funs.any (·.1 == g) = false) :
    potential C true (.hoist e) sc < potential C true (.stmt s) sc := by
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) (root_lt_stmtCharge h)
  cases e with
  | call g args => simp [potential, root, whole g args rfl]
  | _ => rfl

/-- At a declared name and at a byte literal, the descent is to each argument. -/
theorem argument_descent {s : RawStmt} {g : String} {args : List RawExpr} {a : RawExpr}
    (h : .call g args ∈ ElabV3.statementCallExprs s) (ha : a ∈ args) :
    potential C true (.hoist a) sc < potential C true (.stmt s) sc := by
  refine Nat.lt_of_le_of_lt ?_ (root_lt_stmtCharge h)
  have := weight_le_weights (C := C) ha
  simp only [potential, root, weight, if_true]
  split <;> omega

/-- **`potential` does not meet the field `own`**: `require(f())` for a declared `f`
requests the whole call, which is not charged. -/
theorem own_fails [FreshNames] {f : String} (declared : sc.funs.any (·.1 == f) = true)
    (prep : StmtDecreases.Prepared C sc Γ (.require (.call f [])) (.require (.call f []))) :
    ¬ StmtDecreases.StmtBounds C (potential C true) := fun b => by
  have low := b.own _ _ _ _ rfl prep (.call f []) (by simp [RawStmt.exprs]) rfl
    (.call f []) (by simp [StmtDecreases.requests])
  have := unit_le_reserve (C := C) f 0
  simp [potential, stmtCharge, RawStmt.flatMapDeep, ElabV3.statementCallExprs, RawStmt.exprs,
    roots, root, declared, weight, weights, CalleeKernel.stmtWeight] at low
  simp only [unit] at this
  omega

/-- `potential C false` admits every output. -/
theorem within_false (C : Contract) : Within C false = fun _ _ => True := by
  funext _ _; simp [Within]

/-- **Every output admitted, the inequalities are consistent.** -/
theorem every_output_consistent (C : Contract) :
    ScopeBounds (potential C false) ∧
      MemberBounds C (fun _ _ => True) (potential C false) ∧
      HoistCallTailDecreases.CallTailBounds C (fun _ _ => True) (potential C false) :=
  ⟨potential_scopeBounds C false, within_false C ▸ potential_memberBounds C false,
    within_false C ▸ potential_callTailBounds C false⟩

/-- Every output admitted, no solution puts a memory declaration above its
initializer: a hash declares its hoisted input, which may be the call itself. -/
theorem every_output_conflict {p : Call → ElabScope → Nat}
    (b : MemberBounds C (fun _ _ => True) p) (sc : ElabScope) :
    ¬ ∀ T x e, p (.hoist e) sc < p (.stmt (.declMemory T x (some e))) sc := fun init =>
  Nat.lt_asymm (init _ "x" _) (b.statement sc (.call "keccak256" [.num 0]) _
    (.hashBytes .keccak "x" trivial))

section Knot
variable [FreshNames] (k : DecodeKnot C)

/-- What hoisting `e` returns at the knot, from some scope and state. -/
def Returned (e e' : RawExpr) : Prop :=
  ∃ sc v, Out sc ((callBodyRec C k).hoist e) v ∧ v.2 = e'

/-- The graph `Returned` is the least relation a knot's outputs are within. -/
theorem outputsWithin_iff :
    HoistBuiltinDecreases.OutputsWithin R k ↔ ∀ e e', Returned k e e' → R e e' :=
  ⟨fun h e _ ⟨sc, v, run, eq⟩ => eq ▸ h e sc v run, fun h e sc v run => h e _ ⟨sc, v, run, rfl⟩⟩

/-- **The obligation on a knot** at `potential C true`, not proved here: hoisting never
returns an expression heavier than its input. -/
def OutputsNeverHeavier : Prop := HoistBuiltinDecreases.OutputsWithin (Within C true) k

end Knot
end Solidity.ElabKnotLaws.RankPotential
