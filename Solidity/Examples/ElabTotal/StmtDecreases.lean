import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Decode
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Encoded
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Evaluated
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.LoopWeight
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.PushPop
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.PushWrap
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.RefDecl
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.RequireError
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Slice
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.ValueCall
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.WrapAssign
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws

/-! `weightAt k` meets `StmtBounds` for positive `k`. It counts twice the leaf
weight, charges `2 * k` for an assertion and `2 * k + 1` for a reasoned require,
and assigns zero to non-statement entries. The extra unit covers the generated
revert. The original `weight` uses `k = 1`, and `pair` meets `StmtBoundsV2`
in the lexicographic order of `Nat × Nat`.

At `k = 100`, `weight_hoists` supplies `HoistBounds` for `Heavy` statements
and any relation `R`. `request_light` bounds structural hoist callbacks,
including generated statements, strictly below 200. `weight_any` uses these
bounds for statements that satisfy both `Heavy` and `hoistOnly`.
`weight_transfer` covers every transfer argument list, including refusals.
`no_bounds_for_all` exhibits a conditional for which the structural request
relation with `R` always true admits a callback to that same statement.
`weight_send` proves the selected decrease for gas-forwarding value sends at
`heavyWeight`. At `extraWeight`, `extra_push` covers push arithmetic inside `unchecked`, and `extra_opAssign`
compound assignments whose prepared operands request nothing. `still_ref` needs a `settled`
right-hand side that requests nothing; at one that is not `settled`, `no_memory_for_all`
refutes the premise of `anyMemoryDecl` on calls when `R` is always true.
`still_slice` needs a base whose hoist and declaration request nothing, and `slice_decode` a
slice that is already open.
`weight_call` covers named calls, function values and evaluated builtins. `tuple_assign` and
`tuple_decl` assume that the pure passes do not raise `tupleCost`, and exclude slices and
shadowed function values. No single potential here serves all these forms.
`weight_any_call` covers every call statement, `push` and `pop` included.
At `extraWeight`, `extra_requireErr` and `extra_requireCall` cover `require(c, E(args));` at a
declared and at an undeclared error, and `extra_revertErr` a custom revert that encodes no
reference. `error_revert` covers every custom revert at `errorWeight`,
which charges the encoder's own statements nothing.
The hoist arm and `rankV3` remain open. -/
namespace Solidity.Examples.ElabTotal.StmtDecreases
open Semantics ElabV2 ElabAgree ElabAgree.StmtArmConditional ElabAgree.StmtDecreases

/-- One more for a `require` that generates a revert of its own. -/
def generated : RawStmt → Nat
  | .requireMsg .. | .requireReason .. => 1
  | _ => 0

private theorem generated_le (s : RawStmt) : generated s ≤ 1 := by unfold generated; split <;> omega

/-- Twice the leaf weight plus the generated-revert charge. Non-statement entries cost zero. -/
def weightAt (k : Nat) : Call → ElabScope → Nat
  | .stmt s, _ => 2 * leafWeight k s + generated s
  | _, _ => 0

/-- The original example potential, recovered at `k = 1`. -/
abbrev weight : Call → ElabScope → Nat := weightAt 1

/-- The example potential at `k = 100`. -/
abbrev heavyWeight : Call → ElabScope → Nat := weightAt 100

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

/-- Statements with leaf weight at least 100 at `k = 100`. -/
def Heavy (s : RawStmt) : Prop := 100 ≤ leafWeight 100 s

/-- Statements in the structural `Generated` relation have weight below 200. -/
private theorem generated_light {R : RawExpr → RawExpr → Prop} {e : RawExpr} {s : RawStmt}
    (h : ElabAgree.HoistCallTailDecreases.Generated R e s) (sc : ElabScope) : heavyWeight (.stmt s) sc < 200 := by
  cases h with
  | power T r i _ _ m =>
    simp only [ElabAgree.HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp [heavyWeight, weightAt, generated, leafWeight, leafWeights]
  | shortCircuit x _ _ m =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp [heavyWeight, weightAt, generated, leafWeight, leafWeights]
  | ternary T x _ m =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> simp [heavyWeight, weightAt, generated, leafWeight, leafWeights]
  | assign | opAssign => simp [heavyWeight, weightAt, generated, leafWeight]

/-- Each callback in the structural request relation has weight below 200. -/
private theorem request_light {C : Contract} {R : RawExpr → RawExpr → Prop} {e : RawExpr} {i : Call}
    (request : ElabAgree.HoistCallTailDecreases.Requests C R e i) (sc : ElabScope) : heavyWeight i sc < 200 := by
  induction request with
  | call | named => simp [heavyWeight, weightAt]
  | operand _ _ ih => exact ih
  | generated h => exact generated_light h sc

/-- The same potential meets `HoistBounds` at every `Heavy`, for every relation `R`. -/
theorem weight_hoists (C : Contract) [FreshNames] (R : RawExpr → RawExpr → Prop) :
    HoistBounds C R heavyWeight Heavy where
  own s _ _ sc leaf _ _ _ _ _ request :=
    Nat.lt_of_lt_of_le (request_light request sc) (by unfold Heavy at leaf; simp only [heavyWeight, weightAt]; omega)
  data w form m _ v x _ sc heavy _ _ := by
    unfold Heavy at heavy; simp only [heavyWeight, weightAt, leafWeight, generated] at heavy ⊢; omega
  held _ _ _ _ _ _ _ _ _ _ _ := by simp [heavyWeight, weightAt, generated, leafWeight]
  read _ _ _ _ _ := by simp [heavyWeight, weightAt, generated, leafWeight]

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

/-- Decrease at `heavyWeight` for every `Heavy` statement selected by `hoistOnly`. -/
theorem weight_any (s : RawStmt) (sc st memo) (heavy : Heavy s) (one : hoistOnly sc s = true) :
    StmtSelectedDecreasesAt C heavyWeight s sc st memo :=
  anyHoist (weightAt_bounds C 100).branches (weight_hoists C fun _ _ => True) (fun _ _ _ _ => trivial) s sc st memo heavy one

omit [FreshNames] in
private theorem reach_light {R : RawExpr → RawExpr → Prop} {as : List RawExpr} {i : Call} (m : ArgReaches C R as i)
    (sc : ElabScope) : heavyWeight i sc < 200 := by
  rcases m with ⟨_, _, m⟩ | ⟨_, _, _, rfl⟩
  · exact request_light m sc
  · simp [heavyWeight, weightAt, generated, leafWeight]

omit [FreshNames] in
private theorem call_bounds {R : RawExpr → RawExpr → Prop} (e : RawExpr) (f : String) (as bs : List RawExpr) (sc : ElabScope) :
    CallStmtBelow C R sc f bs fun i => heavyWeight i sc < heavyWeight (.stmt (.call e as)) sc where
  args i m := by
    rcases m with m | ⟨_, _, _, m⟩
    · simpa [heavyWeight, weightAt, generated, leafWeight] using request_light m sc
    · simpa [heavyWeight, weightAt, generated, leafWeight] using reach_light C m sc
  result _ _ _ _ := by simp [heavyWeight, weightAt, generated, leafWeight]
  ctor _ _ _ _ _ := by simp [heavyWeight, weightAt, generated, leafWeight]

/-- Every call statement that names a callee, a function value or an evaluated builtin, at
`heavyWeight`: a callee's body costs nothing here. -/
theorem weight_call (e : RawExpr) (as : List RawExpr) (sc st memo)
    (form : (∃ f, e = .name f) ∨ (∃ g, evaluatedAs C e = some g) ∨
      ∀ e', e.orderNamed sc.funs = .ok e' → functionValue e' = true) :
    StmtSelectedDecreasesAt C heavyWeight (.call e as) sc st memo := by
  have evaluation (g) (builtin : evaluatedAs C e = some g) : StmtSelectedDecreasesAt C heavyWeight (.call e as) sc st memo :=
    anyEvaluated (R := fun _ _ => True) (fun _ _ _ _ => trivial) e g as sc st memo builtin
      fun _ _ _ _ _ _ m => by simpa [heavyWeight, weightAt, generated, leafWeight] using request_light m sc
  rcases form with ⟨f, rfl⟩ | ⟨g, builtin⟩ | value
  · cases called : evaluated C f with
    | true => exact evaluation f (by simp [evaluatedAs, called])
    | false =>
      exact anyNamedCall (R := fun _ _ => True) (fun _ _ _ _ => trivial) f as sc st memo called
        fun _ _ _ => call_bounds C _ _ _ _ _
  · exact evaluation g builtin
  · exact anyValueCall (R := fun _ _ => True) (fun _ _ _ _ => trivial) e as sc st memo value
      fun _ _ _ => call_bounds C _ _ _ _ _

/-- `push` and `pop`, on every receiver. -/
theorem weight_member (e : RawExpr) (m : String) (as : List RawExpr) (hm : m = "push" ∨ m = "pop") (sc st memo) :
    StmtSelectedDecreasesAt C heavyWeight (.call (.field e m) as) sc st memo := by
  have light {i} (small : heavyWeight i sc < 200) : heavyWeight i sc < heavyWeight (.stmt (.call (.field e m) as)) sc := by
    simpa [heavyWeight, weightAt, generated, leafWeight] using small
  refine anyMember (R := fun _ _ => True) (fun _ _ _ _ => trivial) e m as hm sc st memo
    (fun _ _ _ _ i request => light ?_) fun _ _ _ _ _ _ _ =>
      ⟨light (by simp [heavyWeight, weightAt]), fun _ _ _ _ _ request => light (request_light request sc)⟩
  rcases request with (own | ⟨_, _, _, ⟨_, _, own⟩ | ⟨_, _, _, rfl⟩⟩) | ⟨_, _, own⟩
  · exact request_light own sc
  · exact request_light own sc
  · simp [heavyWeight, weightAt, generated, leafWeight]
  · exact request_light own sc

/-- `transfer` with any number of arguments. -/
theorem weight_transfer (e : RawExpr) (as : List RawExpr) (sc st memo) :
    StmtSelectedDecreasesAt C heavyWeight (.call (.field e "transfer") as) sc st memo :=
  anyTransferArgs (R := fun _ _ => True) (fun _ _ _ _ => trivial) e as sc st memo fun _ _ _ _ i request => by
    rcases request with own | ⟨_, _, own⟩ <;>
      simpa [heavyWeight, weightAt, generated, leafWeight] using request_light own sc

/-- Every call statement, with no premise on its callee. -/
theorem weight_any_call (e : RawExpr) (as : List RawExpr) (sc st memo) :
    StmtSelectedDecreasesAt C heavyWeight (.call e as) sc st memo := by
  rcases callee_cases C sc e with name | builtin | ⟨_, m, rfl, rfl | own⟩ | value
  · exact weight_call C e as sc st memo (.inl name)
  · exact weight_call C e as sc st memo (.inr (.inl builtin))
  · exact weight_transfer C _ as sc st memo
  · exact weight_member C _ m as own sc st memo
  · exact weight_call C e as sc st memo (.inr (.inr value))

/-- Selected decrease for a raw gas-forwarding send at `heavyWeight`. -/
theorem weight_send (T : Option RawTy) (x r a : RawExpr) (sc st memo) :
    StmtSelectedDecreasesAt C heavyWeight (.send T x r a true) sc st memo :=
  anyValueSend (R := fun _ _ => True) (fun _ _ _ _ => trivial) T x r a sc st memo
    (fun _ _ _ _ _ _ _ _ m => by simpa [heavyWeight, weightAt, generated, leafWeight] using request_light m sc)
    (fun _ _ _ _ _ _ _ _ _ _ => by simp [heavyWeight, weightAt, generated, leafWeight])
    (fun _ _ _ _ _ _ => by simp [heavyWeight, weightAt, generated, leafWeight])
    (fun _ _ _ _ _ => by simp [heavyWeight, weightAt, generated, leafWeight])

/-- What a tuple costs by its right-hand side: a call of a declared function little, any
other call more than a test chain over all functions. -/
def tupleCost (C : Contract) (sc : ElabScope) : RawExpr → Nat
  | .ternary _ a b => tupleCost C sc a + tupleCost C sc b + 700
  | .call f _ => if sc.funs.any (·.1 == f) && f != callValueName then 0 else 400 * C.funs.length + 700
  | _ => 0

/-- A potential for tuples; conditionals add up what their branches hold. -/
def tupleWeight (C : Contract) (sc : ElabScope) : RawStmt → Nat
  | .tupleAssign _ r | .tupleDecl _ r => 300 + tupleCost C sc r
  | .ite _ [s] [t] => tupleWeight C sc s + tupleWeight C sc t + 1
  | .ite _ _ _ => 1
  | s => leafWeight 100 s

/-- The potential itself: only statements cost. -/
def tuplePotential (C : Contract) : Call → ElabScope → Nat
  | .stmt s, sc => tupleWeight C sc s
  | _, _ => 0

omit [FreshNames] in
private theorem tuple_light {C : Contract} {R : RawExpr → RawExpr → Prop} {e : RawExpr} {i : Call}
    (request : ElabAgree.HoistCallTailDecreases.Requests C R e i) (sc : ElabScope) : tuplePotential C i sc < 300 := by
  induction request with
  | call | named => simp [tuplePotential]
  | operand _ _ ih => exact ih
  | generated h =>
    cases h with
    | power T r i _ _ m =>
      simp only [ElabAgree.HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> simp [tuplePotential, tupleWeight, leafWeight]
    | shortCircuit x _ _ m =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> simp [tuplePotential, tupleWeight, leafWeight]
    | ternary T x _ m =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> simp [tuplePotential, tupleWeight, leafWeight]
    | assign | opAssign => simp [tuplePotential, tupleWeight, leafWeight]

omit [FreshNames] in
/-- A test chain over declared functions costs at most `301` a test. -/
private theorem chain_light (sc : ElabScope) (free : sc.funs.any (·.1 == callValueName) = false) (tag : RawExpr)
    (ts : List (Option RawExpr)) (as : List RawExpr) (fail : RawStmt) (light : tupleWeight C sc fail ≤ 100)
    (cands : List (String × Nat)) (known : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) :
    tupleWeight C sc (tupleChain tag ts as fail cands) ≤ 301 * cands.length + 100 := by
  induction cands with
  | nil => simpa [tupleChain] using light
  | cons c cands ih =>
    have rest := ih fun d m => known d (List.mem_cons_of_mem _ m)
    have here := known c (by simp)
    have other : (c.1 != callValueName) = true := by
      rw [bne_iff_ne]; rintro same; rw [same, free] at here; cases here
    have step : tupleWeight C sc (tupleChain tag ts as fail (c :: cands)) =
        300 + 0 + tupleWeight C sc (tupleChain tag ts as fail cands) + 1 := by
      change tupleWeight C sc (.ite _ [.tupleAssign ts (.call c.1 as)] [tupleChain tag ts as fail cands]) = _
      simp only [tupleWeight, tupleCost, here, other, Bool.and_self, if_true]
    rw [step, List.length_cons]
    omega

omit [FreshNames] in
private theorem dispatch_bounds (sc : ElabScope) (free : sc.funs.any (·.1 == callValueName) = false)
    (ts : List (Option RawExpr)) (h : String) (rest : List RawExpr) (n : Nat) (big : 400 * C.funs.length + 700 ≤ n) :
    TupleDispatch C sc ts h rest fun s => tuplePotential C (.stmt s) sc < n where
  capture T y e s _ m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> simp only [tuplePotential, tupleWeight, leafWeight] <;> omega
  tree z fail ys cands _ count known m := by
    have light : tupleWeight C sc fail ≤ 100 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> simp [tupleWeight, leafWeight]
    have := chain_light C sc free (.name z) ts (ys.map .name) fail light cands known
    simp only [tuplePotential]
    omega

omit [FreshNames] in
private theorem tuple_bounds {R : RawExpr → RawExpr → Prop} (sc : ElabScope) (free : sc.funs.any (·.1 == callValueName) = false)
    (direct : Bool) (ts : List (Option RawExpr)) (r : RawExpr) (n : Nat) (cost : 300 + tupleCost C sc r ≤ n) :
    TupleBelow C R sc direct ts r fun i => tuplePotential C i sc < n where
  parts es _ s part := by
    cases part <;> simp only [tuplePotential, tupleWeight, leafWeight] <;> omega
  either c a b eq := by subst eq; simp only [tuplePotential, tupleWeight, tupleCost] at cost ⊢; omega
  args f as _ i m := by
    have light : tuplePotential C i sc < 300 := by
      rcases m with ⟨_, _, m⟩ | ⟨_, _, _, rfl⟩
      · exact tuple_light m sc
      · simp [tuplePotential, tupleWeight, leafWeight]
    omega
  call f as eq := by
    subst eq
    have big (h : (sc.funs.any (·.1 == f) && f != callValueName) = false) :
        400 * C.funs.length + 700 ≤ n := by
      simp only [tupleCost, h, Bool.false_eq_true, if_false] at cost; omega
    refine ⟨fun _ _ => by simp only [tuplePotential]; omega,
      fun _ _ _ => by simp only [tuplePotential, tupleWeight, leafWeight]; omega,
      fun h rest same _ ty y => ⟨by simp only [tuplePotential, tupleWeight, leafWeight]; omega,
        dispatch_bounds C sc free ts y rest _ (big (by simp [same]))⟩,
      fun undeclared => dispatch_bounds C sc free ts f as _ (big ?_)⟩
    have none : sc.funs.any (·.1 == f) = false := by
      rw [List.any_eq_false]; intro x m; simpa using List.all_eq_true.mp undeclared x m
    simp [none]

omit [FreshNames] in
private theorem decode_light (sc : ElabScope) (x : String) (d r : RawExpr) (rest : List RawStmt)
    (h : ∀ s ∈ rest, tupleWeight C sc s ≤ 100) :
    ∀ s ∈ decodeData x d ++ rest, tupleWeight C sc s < 300 + tupleCost C sc r := by
  intro s m
  rcases List.mem_append.mp m with m | m
  · unfold decodeData at m
    split at m
    · cases m
    · cases List.mem_singleton.mp m; simp only [tupleWeight, leafWeight]; omega
  · have := h s m; omega

omit [FreshNames] in
private theorem decl_light (sc : ElabScope) (T : RawTy) (y : String) (e : RawExpr) :
    tupleWeight C sc (decodeDecl C T y e) ≤ 100 := by
  unfold decodeDecl
  split
  · split <;> simp [tupleWeight, leafWeight]
  · simp [tupleWeight, leafWeight]

/-- Every tuple assignment at `tuplePotential` whose right-hand side the pure passes make no
costlier (`kept`), but the slice form of `abi.decode`, where function values are not
shadowed (`free`). -/
theorem tuple_assign (ls : List (Option RawExpr)) (r : RawExpr) (sc st memo)
    (slice : slicedDecode? (.tupleAssign ls r) = none)
    (free : sc.funs.any (·.1 == callValueName) = false)
    (kept : ∀ Γ ls' r', Prepared C sc Γ (.tupleAssign ls r) (.tupleAssign ls' r') → tupleCost C sc r' ≤ tupleCost C sc r) :
    StmtSelectedDecreasesAt C (tuplePotential C) (.tupleAssign ls r) sc st memo := by
  rcases decode_cases C sc st.1 r with h | ⟨decode, shape⟩
  case inr =>
    refine anyTupleDecodeAssign ls r st memo slice decode shape fun Γ _ _ ls₂ d ts _ _ _ x =>
      decode_light C sc x d r _ fun s m => ?_
    obtain ⟨_, _, eq⟩ := List.mem_filterMap.mp m
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq
    simp [tupleWeight, leafWeight]
  · exact anyTupleAssign (R := fun _ _ => True) (fun _ _ _ _ => trivial) ls r st memo slice
      h fun Γ _ ls' r' prep => tuple_bounds C sc free _ _ _ _
        (Nat.add_le_add_left (kept Γ ls' r' prep) 300)

/-- Every tuple declaration, likewise. -/
theorem tuple_decl (vs : List (Option (RawTy × String))) (r : RawExpr) (sc st memo)
    (slice : slicedDecode? (.tupleDecl vs r) = none)
    (free : sc.funs.any (·.1 == callValueName) = false)
    (kept : ∀ Γ r', Prepared C sc Γ (.tupleDecl vs r) (.tupleDecl vs r') → tupleCost C sc r' ≤ tupleCost C sc r) :
    StmtSelectedDecreasesAt C (tuplePotential C) (.tupleDecl vs r) sc st memo := by
  rcases decode_cases C sc st.1 r with h | ⟨decode, shape⟩
  case inr =>
    refine anyTupleDecodeDecl vs r st memo slice decode shape fun Γ _ d ts _ _ _ x =>
      decode_light C sc x d r _ fun s m => ?_
    obtain ⟨_, _, eq⟩ := List.mem_filterMap.mp m
    obtain ⟨⟨T, y⟩, _, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact decl_light C sc T y _
  · exact anyTupleDecl (R := fun _ _ => True) (fun _ _ _ _ => trivial) vs r st memo slice h
      (fun _ _ _ => by simp only [tuplePotential, tupleWeight, leafWeight]; omega)
      fun Γ _ r' prep => tuple_bounds C sc free _ _ _ _ (Nat.add_le_add_left (kept Γ r' prep) 300)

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

/-- `true ? true : false`, which every pass keeps. -/
private abbrev choice : RawExpr := .ternary (.bool true) (.bool true) (.bool false)

omit [FreshNames] in
private theorem order_choice (funs : List (Name × FunDecl)) : RawExpr.orderNamed funs choice = .ok choice := by
  simp [RawExpr.orderNamed, RawExpr.mapM, RawExpr.mapMSlack, RawExpr.fuel, RawExpr.mapMFuel, pure, Except.pure,
    bind, Except.bind]
private theorem fn_choice : fnPure C [] choice = .ok choice := by
  simp [fnPure, pure, Except.pure, bind, Except.bind]
private theorem bytes_choice : bytesPure C [] choice = .ok choice := by
  have none (b : Bool) : bytesOf? C [] (.bool b) = none := by with_unfolding_all rfl
  simp [bytesPure, none, joinBytes, toBytesAt?, pure, Except.pure, bind, Except.bind]
private theorem narrow_choice (u : Bool) : narrowPure C u [] choice = .ok choice := by
  simp [narrowPure, pure, Except.pure, bind, Except.bind]

/-- A conditional admitted as its own generated callback by the all-true relation:
`if (true ? true : false) x = true; else x = false;`. -/
private def looping (x : String) : RawStmt :=
  .ite choice [.assign (.name x) (.bool true)]
    [.assign (.name x) (.bool false)]

/-- When `R` is always true, the structural request relation for the condition includes
`looping` itself. Bounds of this form for every conditional need a relation that
constrains the hoist result. -/
theorem no_bounds_for_all (p : Call → ElabScope → Nat) (S : RawStmt → Prop) (x : String) (sc : ElabScope)
    (chosen : S (looping x)) : ¬HoistBounds C (fun _ _ => True) p S := fun b => by
  have order := order_choice sc.funs
  have fn := fn_choice C
  have bytes := bytes_choice C
  have narrow := narrow_choice C sc.unchecked
  have kept : Prepared C sc ([] : ECtx) (looping x) (looping x) := by
    refine ⟨looping x, looping x, looping x, ?_, ?_, ?_, ?_⟩ <;>
      simp only [looping, choice, RawStmt.mapExprsM, bytesStmt, order, fn, bytes, narrow, pure, Except.pure, bind,
        Except.bind] at *
  exact Nat.lt_irrefl _ (b.own _ _ _ sc chosen rfl kept choice
    (by simp [looping, RawStmt.exprs]) (.stmt (looping x))
    (.generated (.ternary (c' := choice) (.named "bool") x trivial
      (by simp [looping]))))

/-- What custom errors, wrapped pushes and compound assignments weigh beyond `heavyWeight`. -/
def extra : RawStmt → Nat
  | .opAssign .. => 300
  | .pushOpAssign .. | .pushIncDec .. | .revertErr .. => 1000
  | .requireErr .. => 2000
  | _ => 0

def extraWeight : Call → ElabScope → Nat
  | .stmt s, sc => heavyWeight (.stmt s) sc + extra s
  | _, _ => 0

omit [FreshNames] in
private theorem extra_light {R : RawExpr → RawExpr → Prop} {e : RawExpr} {i : Call}
    (request : ElabAgree.HoistCallTailDecreases.Requests C R e i) (sc : ElabScope) : extraWeight i sc < 1000 := by
  induction request with
  | call | named => simp [extraWeight]
  | operand _ _ ih => exact ih
  | @generated e s h =>
    have light := generated_light h sc
    have more : extra s ≤ 300 := by
      cases h with
      | power T r i _ _ m =>
        simp only [ElabAgree.HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl <;> simp [extra]
      | shortCircuit x _ _ m | ternary T x _ m =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl <;> simp [extra]
      | assign | opAssign => simp [extra]
    simp only [extraWeight]
    omega

/-- Push arithmetic inside `unchecked`, at every operator and operand. -/
theorem extra_push (s : RawStmt) (sc st memo) (wraps : sc.unchecked = true)
    (form : (∃ op b r, s = .pushOpAssign op b r) ∨ ∃ op b, s = .pushIncDec op b) :
    StmtSelectedDecreasesAt C extraWeight s sc st memo := by
  refine anyWrappedPush s sc st memo wraps form fun _ _ _ _ _ _ _ t ht => ?_
  rcases form with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases ht <;>
    simp [extraWeight, heavyWeight, weightAt, extra, generated, leafWeight]

/-- `revert e(args);`, whatever the arguments, where no reference is encoded (`FlatData`). -/
theorem extra_revertErr (e : String) (args : List RawExpr) (sc st memo) (flat : FlatData C sc e) :
    StmtSelectedDecreasesAt C extraWeight (.revertErr e args) sc st memo :=
  anyRevertErr (R := fun _ _ => True) (fun _ _ _ _ => trivial) e args sc st memo flat fun _ _ _ _ _ _ request =>
    Nat.lt_of_lt_of_le (extra_light C request sc) (by simp [extraWeight, extra])

/-- One for a custom revert and nothing for any other request. -/
def errorWeight : Call → ElabScope → Nat
  | .stmt (.revertErr ..), _ => 1
  | _, _ => 0

/-- `revert e(args);`, whatever the arguments, the data kept and the callback: `errorWeight` is
above every statement the encoder issues. It charges those nothing, so this does not show a
bound for a potential that also descends into the encoder's loops. -/
theorem error_revert (e : String) (args : List RawExpr) (sc st memo) :
    StmtSelectedDecreasesAt C errorWeight (.revertErr e args) sc st memo := by
  refine anyRevertData (R := fun _ _ => True) (S := fun _ => True) (fun _ _ _ _ => trivial) trivial e args sc st memo fun _ _ _ =>
    ⟨fun _ _ i request => ?_, fun _ _ s data => ?_⟩
  · have light := extra_light C request sc
    unfold errorWeight
    split
    · simp only [extraWeight, extra] at light; omega
    · exact Nat.one_pos
  · have form := errorData_written data
    cases s <;> first | exact Nat.one_pos | cases form

/-- `require(c, e(args));` at a declared error, whatever the condition and the arguments. -/
theorem extra_requireErr (c : RawExpr) (e : String) (args : List RawExpr) (sc st memo)
    (declared : (lookupBy e C.errors).isSome = true) :
    StmtSelectedDecreasesAt C extraWeight (.requireErr c e args) sc st memo := by
  refine anyRequireErr (R := fun _ _ => True) (fun _ _ _ _ => trivial) c e args sc st memo declared fun _ args' w c' prep =>
    ⟨fun i request => Nat.lt_of_lt_of_le (extra_light C request sc) (by simp only [extraWeight, extra]; omega), ?_⟩
  rintro t els same s mem
  have eq := congrFun same (.num 0)
  cases prep.1 with
  | plain => cases eq
  | kept total =>
    cases eq
    cases total <;> simp at mem <;> rcases mem with rfl | rfl <;>
      simp [extraWeight, heavyWeight, weightAt, extra, generated, leafWeight]
  | dropped =>
    cases eq
    simp at mem
    rcases mem with rfl | rfl <;> simp [extraWeight, heavyWeight, weightAt, extra, generated, leafWeight]

/-- The same at an undeclared error. -/
theorem extra_requireCall (c : RawExpr) (e : String) (args : List RawExpr) (sc st memo)
    (absent : lookupBy e C.errors = none) :
    StmtSelectedDecreasesAt C extraWeight (.requireErr c e args) sc st memo := by
  refine anyRequireCall (R := fun _ _ => True) (fun _ _ _ _ => trivial) c e args sc st memo absent
    (fun _ _ _ _ => ⟨fun i request => ?_, fun _ _ _ => ?_, fun _ => ?_⟩) fun _ => ?_
  · rcases request with request | request <;>
      exact Nat.lt_of_lt_of_le (extra_light C request sc) (by simp only [extraWeight, extra]; omega)
  all_goals simp [extraWeight, heavyWeight, weightAt, extra, generated, leafWeight]

/-- `l op= r;` where hoisting the prepared operands requests nothing. -/
theorem extra_opAssign (op : BinOp) (l r : RawExpr) (sc st memo)
    (still : ∀ Γ l' r', Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r') → ∀ i,
      ¬(ElabAgree.HoistCallTailDecreases.Requests C (fun _ _ => True) l' i ∨
        ElabAgree.HoistCallTailDecreases.Requests C (fun _ _ => True) r' i)) :
    StmtSelectedDecreasesAt C extraWeight (.opAssign op l r) sc st memo :=
  anyOpAssign (fun _ _ _ _ => trivial) op l r sc st memo (fun Γ l' r' prep i request => absurd request (still Γ l' r' prep i))
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp [extraWeight, heavyWeight, weightAt, extra, generated, leafWeight]

omit [FreshNames] in
/-- No call is left of a `settled` right-hand side. -/
private theorem uncalled {R : RawExpr → RawExpr → Prop} {sc : ElabScope} {r : RawExpr} {f as} (h : settled r = true) :
    ¬LeftRef sc R r (.call f as) := by
  rintro ⟨⟨form, _⟩ | value | ⟨_, _, _, rfl, _⟩, _⟩
  · rw [h] at form; cases form
  · cases value
  · cases h

/-- A reference declaration whose prepared right-hand side is `settled` and requests nothing,
at any potential. -/
theorem still_ref (p : Call → ElabScope → Nat) (T : RawTy) (x : String) (r : RawExpr) (sc st memo)
    (plain : T ≠ .named "#sliceBase")
    (still : ∀ w, IsRefDecl w → ∀ Γ r', Prepared C sc Γ (w T x (some r)) (w T x (some r')) →
      settled r' = true ∧ ∀ i, ¬Reaches C (fun _ _ => True) r' i) :
    StmtSelectedDecreasesAt C p (.declMemory T x (some r)) sc st memo ∧
      StmtSelectedDecreasesAt C p (.declStorage T x (some r)) sc st memo := by
  exact ⟨anyMemoryDecl (fun _ _ _ _ => trivial) T x r sc st memo plain
      (fun Γ r' prep i m => absurd m ((still _ (.inl rfl) Γ r' prep).2 i))
      fun Γ r' prep _ _ left => absurd left (uncalled (still _ (.inl rfl) Γ r' prep).1),
    anyStorageDecl (fun _ _ _ _ => trivial) T x r sc st memo
      (fun Γ r' prep i m => absurd m ((still _ (.inr rfl) Γ r' prep).2 i))
      fun Γ r' prep _ _ left => absurd left (uncalled (still _ (.inr rfl) Γ r' prep).1)⟩

omit [FreshNames] in
/-- The premise of `anyMemoryDecl` on calls left over fails when `R` is always true and the
prepared right-hand side is not `settled`: a function value's call may then carry `r`. -/
theorem no_memory_for_all (p : Call → ElabScope → Nat) (T : RawTy) (x : String) (r r' : RawExpr) (sc : ElabScope)
    (moving : settled r' = false) :
    ¬∀ f as, LeftRef sc (fun _ _ => True) r' (.call f as) →
      CallBelow C sc f as fun i => p i sc < p (.stmt (.declMemory T x (some r))) sc := fun called =>
  Nat.lt_irrefl _ ((called callValueName [r, r] ⟨.inl ⟨moving, trivial⟩, fun _ _ _ => .inl ⟨moving, trivial⟩⟩).capture
    r [r] (.inl ⟨by simp, rfl⟩) T x r _ (.inl rfl) (by simp))

/-- The base of a slice, at any potential, where neither hoisting it nor the declaration of what
its hoist returns requests anything. -/
theorem still_slice {R : RawExpr → RawExpr → Prop} (p : Call → ElabScope → Nat) (x : String) (e : RawExpr) (sc st memo)
    (out : Within C R p) (base : ∀ i, ¬ElabAgree.HoistCallTailDecreases.Requests C R e i)
    (still : ∀ e', R e e' → ∀ T Γ r, Prepared C sc Γ (.declMemory (.array T) x (some e')) (.declMemory (.array T) x (some r)) →
      settled r = true ∧ ∀ i, ¬Reaches C R r i) :
    StmtSelectedDecreasesAt C p (.declMemory (.named "#sliceBase") x (some e)) sc st memo :=
  anySliceBase out x e st memo (fun i m => absurd m (base i))
    (fun e' h T Γ r prep i m => absurd m ((still e' h T Γ r prep).2 i))
    fun e' h T Γ r prep _ _ left => absurd left (uncalled (still e' h T Γ r prep).1)

/-- One for a tuple assignment and nothing for any other request. -/
def decodeWeight : Call → ElabScope → Nat
  | .stmt (.tupleAssign ..), _ => 1
  | _, _ => 0

/-- A tuple from a slice that is already open, where the passes leave the shape of `abi.decode`. -/
theorem slice_decode (ls : List (Option RawExpr)) (b : String) (i j : RawExpr) (ts : List RawExpr) (sc st memo)
    (free : sc.funs.all (·.1 != "abi.decode") = true)
    (shape : ∀ Γ r₁ r₂, (RawExpr.call "abi.decode" [viewOf ⟨b, i, j⟩, .tuple ts]).orderNamed sc.funs = .ok r₁ →
      fnPure C Γ r₁ = .ok r₂ → ∃ d ts, r₂ = .call "abi.decode" [d, .tuple ts]) :
    StmtSelectedDecreasesAt C decodeWeight
      (.tupleAssign ls (.call "#sliceDecode" [.call "#sliceDesc" [.name b, i, j], .tuple ts])) sc st memo := by
  have opening {t v pre} (h : inlineSliceOpen t (.call "#sliceDesc" [.name b, i, j]) = .ok (v, pre)) :
      v = ⟨b, i, j⟩ ∧ pre = [] := by cases h; exact ⟨rfl, rfl⟩
  refine anySliceDecodeAssign (R := fun _ _ => True) (fun _ _ _ _ => trivial) ls _ _ st memo (fun t v pre h q m => ?_)
    (fun t v pre h _ _ _ _ d ts _ _ _ x s m => ?_) fun t v pre h Γ _ _ un prep => ?_
  · rw [(opening h).2] at m; cases m
  · unfold decodeAssigns decodeData at m
    rcases List.mem_append.mp m with m | m
    · split at m
      · cases m
      · rw [List.mem_singleton.mp m]; exact Nat.one_pos
    · obtain ⟨_, _, eq⟩ := List.mem_filterMap.mp m
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq
      exact Nat.one_pos
  · obtain ⟨_, _, _, one, two, _⟩ := prep
    obtain ⟨_, _, rfl, first⟩ := map_tuple one
    obtain ⟨_, _, rfl, second⟩ := map_tuple two
    rw [(opening h).1] at un first
    obtain ⟨d, ts, eq⟩ := shape _ _ _ first second
    exact absurd eq (un free _ _ first second d ts)

/-- `uint x = 1;` at the concrete weight. -/
theorem weight_decl (x : String) (sc st memo) :
    StmtSelectedDecreasesAt C weight (.decl (.named "uint") x (some (.num 1))) sc st memo := by
  suffices kept : ∀ Γ r', Prepared C sc Γ (.decl (.named "uint") x (some (.num 1)))
      (.decl (.named "uint") x (some r')) → r' = .num 1 by
    refine anyDecl (R := fun _ _ => True) (fun _ _ _ _ => trivial) _ _ _ sc st memo ?_ ?_ <;> intro Γ r' prep <;>
      cases kept Γ r' prep
    · rintro i (request | ⟨_, _, eq, _⟩)
      · cases request with
        | operand m => simp [ElabAgree.HoistCallTailDecreases.operands] at m
        | generated g => cases g
      · cases eq
    · rintro f as (⟨form, _⟩ | value | ⟨_, _, _, eq, _⟩)
      · cases form
      · cases value
      · cases eq
  rintro Γ r' ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩
  have ty : bytesTy? "uint" = none := by
    unfold bytesTy?
    rw [show "uint".startsWith "bytes" = false from
      (Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit "uint".data "bytes").trans (by decide)]
    rfl
  cases h₁
  have fn : fnPure C Γ (.num 1) = .ok (.num 1) := by simp [fnPure, pure, Except.pure]
  have bytes : bytesPure C Γ (.num 1) = .ok (.num 1) := by simp [bytesPure, pure, Except.pure]
  have narrow : narrowPure C sc.unchecked Γ (.num 1) = .ok (.num 1) := by simp [narrowPure, pure, Except.pure]
  simp only [RawStmt.mapExprsM, Option.mapM, fn, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at h₂
  cases h₂
  simp only [bytesStmt, RawStmt.mapExprsM, Option.mapM, bytes, ty, toBytesAt?, bind, Except.bind, pure, Except.pure,
    Functor.map, Except.map] at h₃
  cases h₃
  simp only [RawStmt.mapExprsM, Option.mapM, narrow, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] at h₄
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

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.weight_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms weight_any

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.weight_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms weight_decl

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.no_bounds_for_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_bounds_for_all

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.no_memory_for_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms no_memory_for_all

/-- info: 'Solidity.ElabAgree.StmtDecreases.anyAssign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms anyAssign

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.weight_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weight_loop

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.weight_if' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weight_if

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.weight_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms weight_call

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.weight_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms weight_member

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.weight_send' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms weight_send

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.tuple_assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tuple_assign

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.weight_any_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms weight_any_call

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.tuple_decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tuple_decl

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.extra_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extra_push

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.extra_requireErr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extra_requireErr

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.extra_requireCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extra_requireCall

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.extra_opAssign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extra_opAssign

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.still_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms still_ref

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.still_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms still_slice

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.slice_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slice_decode

/-- info: 'Solidity.Examples.ElabTotal.StmtDecreases.error_revert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms error_revert

end Solidity.Examples.ElabTotal.StmtDecreases
