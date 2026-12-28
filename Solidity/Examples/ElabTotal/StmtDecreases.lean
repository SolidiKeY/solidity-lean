import Solidity.Correctness.Elab.KnotStable.StmtDecreases
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.LoopWeight
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws

/-! `StmtBounds` is satisfiable: `weight`, a statement weight that counts source loops
twice and a `require` with a reason above the revert it generates, with every
request at zero, meets every inequality together. For positive `k`, `weightAt k`
charges `2 * k` for an assertion and `2 * k + 1` for a reasoned require. The
extra unit covers the generated revert branch. Blocks and
source loops then decrease with no other premise, and the other families under
the premises their theorems state. `pair` meets the same inequalities (`StmtBoundsV2`) in the
lexicographic order of `Nat × Nat`. A constant potential fails. A zero request
makes `own` and `clause` trivial, so this shows consistency, not a rank that also serves the
hoist arm; it is not `rankV3`. -/
namespace Solidity.Examples.ElabTotal.StmtDecreases
open Semantics ElabV2 ElabAgree ElabAgree.StmtArmConditional ElabAgree.StmtDecreases

/-- One more for a `require` that generates a revert of its own. -/
def generated : RawStmt → Nat
  | .requireMsg .. | .requireReason .. => 1
  | _ => 0

private theorem generated_le (s : RawStmt) : generated s ≤ 1 := by unfold generated; split <;> omega

/-- Twice the leaf weight, and one for a generated revert; requests cost nothing. -/
def weightAt (k : Nat) : Call → ElabScope → Nat
  | .stmt s, _ => 2 * leafWeight k s + generated s
  | _, _ => 0

/-- The original example potential, recovered at `k = 1`. -/
abbrev weight : Call → ElabScope → Nat := weightAt 1

variable {k : Nat}

private theorem weight_lt {s t : RawStmt} (h : leafWeight k t < leafWeight k s) (sc sc' : ElabScope) :
    weightAt k (.stmt t) sc < weightAt k (.stmt s) sc' := by
  have le := generated_le t
  simp only [weightAt]
  omega

private theorem weight_pos [NeZero k] (s : RawStmt) (sc : ElabScope) : 0 < weightAt k (.stmt s) sc := by
  have pos := leafWeight_pos (k := k) s
  simp only [weightAt]
  omega

theorem weightAt_bounds (C : Contract) [FreshNames] (k : Nat) [NeZero k] : StmtBounds C (weightAt k) where
  block _ _ t ht := weight_lt (by have le := leafWeight_mem (k := k) ht; simp only [leafWeight]; omega) _ _
  branch _ _ _ _ _ h := weight_lt (by
    rcases h with h | h <;> have le := leafWeight_mem (k := k) h <;> simp only [leafWeight] <;> omega) _ _
  body _ _ _ _ t ht := weight_lt (by have le := leafWeight_mem (k := k) ht; simp only [leafWeight]; omega) _ _
  message _ _ _ := by
    have pos := Nat.pos_of_ne_zero (NeZero.ne k)
    simp only [weightAt, generated, leafWeight]; omega
  reason _ _ _ _ _ _ _ _ := by simp [weightAt, generated, leafWeight]
  loop s s' _ _ ss source prep low t ht := by
    obtain ⟨_, _, h₁, h₂, h₃⟩ := prep
    obtain ⟨_, _, _, _, run⟩ := low
    have control : s'.control = s.control :=
      (bytes_control h₃).trans ((mapExprs_control h₂).trans (mapExprs_control h₁))
    have kept : sourceLoop s' = true := by
      cases s <;> cases s' <;> first | rfl | (cases control; done) | (cases source; done)
    have less := lowerLoops_leaf_lighter (k := k) s' kept _ _ _ _ _ ss run
    rw [leafWeight_control control (by cases s' <;> first | (cases kept; done) | (intro eq; cases eq))] at less
    exact weight_lt (Nat.lt_of_le_of_lt (leafWeight_mem (k := k) ht) less) _ _
  clause _ _ _ _ _ _ _ _ _ _ _ _ _ := weight_pos _ _
  own s _ _ _ _ _ _ _ _ _ _ := weight_pos s _
  unchecked ss body _ lowered t ht := weight_lt (by
    have le := leafWeight_mem (k := k) ht
    have less := (uncheck_leafWeight (k := k) _ ss body rfl lowered).1
    simp only [leafWeight]
    omega) _ _
  checked _ _ _ _ t ht := weight_lt (by have le := leafWeight_mem (k := k) ht; simp only [leafWeight]; omega) _ _

theorem weight_bounds (C : Contract) [FreshNames] : StmtBounds C weight := weightAt_bounds C 1

/-- `weight` as a pair in `Nat × Nat`: the loop weight, then the generated revert. -/
def pair : Call → ElabScope → Nat × Nat
  | .stmt s, _ => (loopWeight s, generated s)
  | _, _ => (0, 0)

/-- What is lower by `weight` is lower in the lexicographic order. -/
private theorem pair_lt {i j : Call} {sc sc' : ElabScope} (h : weight i sc < weight j sc') :
    WellFoundedRelation.rel (pair i sc) (pair j sc') := by
  have split i sc : weight i sc = 2 * (pair i sc).1 + (pair i sc).2 ∧ (pair i sc).2 ≤ 1 := by
    cases i <;> first | exact ⟨rfl, generated_le _⟩ | exact ⟨rfl, Nat.zero_le _⟩
  have ⟨eq, le⟩ := split i sc
  have ⟨eq', le'⟩ := split j sc'
  rcases Nat.lt_or_ge (pair i sc).1 (pair j sc').1 with l | g
  · exact Prod.lex_def.mpr (.inl l)
  · exact Prod.lex_def.mpr (.inr ⟨by omega, show (pair i sc).2 < (pair j sc').2 by omega⟩)

/-- `StmtBoundsV2` holds in the lexicographic order of `Nat × Nat`. -/
theorem pair_bounds (C : Contract) [FreshNames] : StmtBoundsV2 C pair :=
  have b := weight_bounds C
  { block := fun ss sc t m => pair_lt (b.block ss sc t m)
    branch := fun c t e sc s m => pair_lt (b.branch c t e sc s m)
    body := fun a c ss sc t m => pair_lt (b.body a c ss sc t m)
    clause := fun a a' c c' ss Γ sc h e m q r n => pair_lt (b.clause a a' c c' ss Γ sc h e m q r n)
    unchecked := fun ss body sc h t m => pair_lt (b.unchecked ss body sc h t m)
    checked := fun o ss sc h t m => pair_lt (b.checked o ss sc h t m)
    own := fun s s' Γ sc h h' e m q r n => pair_lt (b.own s s' Γ sc h h' e m q r n)
    message := fun c m sc => pair_lt (b.message c m sc)
    reason := fun c c' m m' Γ sc h l => pair_lt (b.reason c c' m m' Γ sc h l)
    loop := fun s s' Γ sc ss h h' l t m => pair_lt (b.loop s s' Γ sc ss h h' l t m) }

/-- A potential that ignores its entry pays for no nested statement. -/
example (C : Contract) [FreshNames] (n : Nat) (sc : ElabScope) : ¬StmtBounds C fun _ _ => n := fun b =>
  Nat.lt_irrefl _ (b.block [.brk] sc .brk (by simp))

variable (C : Contract) [FreshNames]

/-- The three families at the concrete weight, from every reader, state and memo. -/
theorem weight_selected (ss : List RawStmt) (o : OFMode) (sc st memo) :
    StmtSelectedDecreasesAt C weight (.block ss) sc st memo ∧
      StmtSelectedDecreasesAt C weight (.unchecked ss) sc st memo ∧
      StmtSelectedDecreasesAt C weight (.checked o ss) sc st memo :=
  ⟨block (weight_bounds C) ss sc st memo, unchecked (weight_bounds C) ss sc st memo,
    checked (weight_bounds C) o ss sc st memo⟩

/-- Blocks and source loops at the pair, by the general theorems. -/
theorem pair_selected (ss : List RawStmt) (s : RawStmt) (sc st memo) (source : sourceLoop s = true) :
    StmtSelectedDecreasesAt C pair (.block ss) sc st memo ∧ StmtSelectedDecreasesAt C pair s sc st memo :=
  ⟨V2.block (pair_bounds C) ss sc st memo, V2.loop (pair_bounds C) s sc st memo source⟩

/-- Every source loop at the concrete weight. -/
theorem weight_loop (s : RawStmt) (sc st memo) (source : sourceLoop s = true) :
    StmtSelectedDecreasesAt C weight s sc st memo := loop (weight_bounds C) s sc st memo source

/-- A root whose condition is `quiet` after every preprocessing: branches are arbitrary. -/
theorem weight_if (t e : List RawStmt) (sc st memo) :
    StmtSelectedDecreasesAt C weight (.ite (.bool true) t e) sc st memo := by
  refine conditional (weight_bounds C) _ t e sc st memo ?_
  rintro c' ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩
  cases h₁
  have fn : fnPure C st.1 (.bool true) = .ok (.bool true) := by
    simp [fnPure, pure, Except.pure]
  have bytes : bytesPure C st.1 (.bool true) = .ok (.bool true) := by
    simp [bytesPure, pure, Except.pure]
  have narrow : narrowPure C sc.unchecked st.1 (.bool true) = .ok (.bool true) := by
    simp [narrowPure, pure, Except.pure]
  simp only [RawStmt.mapExprsM, fn, bind, Except.bind, pure, Except.pure] at h₂
  cases h₂
  simp only [bytesStmt, RawStmt.mapExprsM, bytes, bind, Except.bind, pure, Except.pure] at h₃
  cases h₃
  simp only [RawStmt.mapExprsM, narrow, bind, Except.bind, pure, Except.pure] at h₄
  cases h₄
  rfl

/-- The passes keep the literal `"m"`. -/
private theorem literal_passes (funs : List (Name × FunDecl)) (Γ : ECtx) (u : Bool)
    (free : lookupBy "#bytes" C.funs = none) :
    RawExpr.orderNamed funs (.bytesLit [109]) = .ok (.bytesLit [109]) ∧
      fnPure C Γ (.bytesLit [109]) = .ok (.bytesLit [109]) ∧
      bytesPure C Γ (.bytesLit [109]) = .ok (.bytesLit [109]) ∧
      narrowPure C u Γ (.bytesLit [109]) = .ok (.bytesLit [109]) := by
  have ty : bytesTy? "#bytes" = none := by
    unfold bytesTy?
    rw [show "#bytes".startsWith "bytes" = false from
      (Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit "#bytes".data "bytes").trans (by decide)]
    rfl
  have pre : "#bytes".startsWith "#bytesPrefix" = false := by decide
  have mod : ModOp.ofName? "#bytes" = none := by decide
  obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + (RawExpr.call "#bytes" [.num 109]).fuel = n + 2 :=
    ⟨_, (Nat.sub_add_cancel (by simp only [RawExpr.mapMSlack]; omega)).symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [RawExpr.bytesLit, bytesLitName, RawExpr.orderNamed, RawExpr.mapM, List.map]
    rw [fuel]
    simp [RawExpr.mapMFuel, mod, pure, Except.pure, bind, Except.bind]
  · simp [RawExpr.bytesLit, bytesLitName, fnPure, encodeBuiltin, callValueName, pure, Except.pure, bind, Except.bind]
  · simp [RawExpr.bytesLit, bytesLitName, bytesPure, ty, pre, dynBytesTy, encodeBuiltin, free, pure, Except.pure,
      bind, Except.bind]
  · simp [RawExpr.bytesLit, bytesLitName, narrowPure, pure, Except.pure, bind, Except.bind]

/-- `require(true, "m");`: both premises hold, where no function bears the marker's name. -/
example (free : lookupBy "#bytes" C.funs = none) (sc st memo) :
    StmtSelectedDecreasesAt C weight (.requireReason (.bool true) (.bytesLit [109])) sc st memo := by
  refine requireReason (weight_bounds C) _ _ sc st memo ?_
  rintro c' m' ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩
  obtain ⟨o, f, b, n⟩ := literal_passes C sc.funs st.1 sc.unchecked free
  have t : RawExpr.orderNamed sc.funs (.bool true) = .ok (.bool true) := rfl
  simp only [RawStmt.mapExprsM, o, t, bind, Except.bind, pure, Except.pure] at h₁
  cases h₁
  simp only [RawStmt.mapExprsM, f, fnPure, bind, Except.bind, pure, Except.pure] at h₂
  cases h₂
  simp only [bytesStmt, RawStmt.mapExprsM, b, bytesPure, bind, Except.bind, pure, Except.pure] at h₃
  cases h₃
  simp only [RawStmt.mapExprsM, n, narrowPure, bind, Except.bind, pure, Except.pure] at h₄
  cases h₄
  exact ⟨rfl, rfl⟩

/-- A called condition is `quiet` and requests itself; a conditional expression is not. -/
example (f : String) (as : List RawExpr) (a b : RawExpr) :
    quiet (.call f as) = true ∧ requests C (.call f as) = [.call f as] ∧
      quiet (.ternary (.call f as) a b) = false := by
  simp [quiet, requests]

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.weight_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weight_selected

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.pair_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair_selected

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.weight_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weight_loop

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.weight_if' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weight_if

end Solidity.Examples.ElabTotal.StmtDecreases
