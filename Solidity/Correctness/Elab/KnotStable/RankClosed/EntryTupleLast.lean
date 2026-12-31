import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPreparationPeak
import Solidity.Correctness.Elab.KnotStable.RankClosed.ReasonTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleCallTernary
import Solidity.Correctness.Elab.KnotStable.HoistBytesPrefixConditional
import Solidity.Syntax.Elab.ModifiedCallbackClosureV2.Stratified

/-!
# A last component that drops at the literal and dispatched tuple statements

For `(a, b) = (c, d);` and `(a, b) = f(x);`, `refined C` need not drop where the leading and the payment component tie.
`settled t` puts a **turn** before a base component `t`, and `rank d t` orders the layers: `d` (leading, payment), the turn, `t`. The turn is
lexicographic: how deep conditionals nest in the right sides of the tuple statements in a call, then whether one may still be dispatched.

* **The gap.** `literal_misses` gives families of requests of the literal arm that cost `refined C` no less than the statement: the write
  of a costliest target, and a component that costs as much as the statement. The two known cases are instances (`recorded_misses`).
* **The drops**, for every `t`: the requests of the literal arm (`assign_selected`, `decl_selected`), and for a call or a conditional those
  that `Asked` lists (`arm_bounds`) and the declarations before them (`declare_falls`). These are the premises `low` and `declared` of
  `StatementTupleCallTernary`. Asked of the scope: no function has a `special` name, `#callValue`, `bytes`, `string` or `bytesN`.
* **What stays of `t`.** Where `d` ties, a drop of `t` is one of the rank exactly where the turn does not rise (`transfer_iff`). It ties
  from a hoist to its `Requests` and at a byte step of `#bytesPrefixN` (`requests_tie`, `prefix_ties`), and does not rise into a block
  (`nested_stays`). A call without a tuple statement keeps the drops exactly where it requests none (`free_iff`). So the turn rises into an
  inlined body with one, where the scope part has to pay. Lowered loops are not examined.
* **What no last component repairs.** If the first component charges a candidate more than the statement, no `q` after it helps
  (`no_last`). `RaisedEntry.leading` does so for `(a, b) = bool8();` at a candidate `#callValue` (`bool8_rises`): the charge of
  `#callValue` as a candidate, or of `bool8`, would have to change. `chain_peak` says exactly what the chain costs at any measure.
* **Names of `bytesN`.** `(a, b) = bytes4(z);`, with a function `bytes4` and a local `uint32` of its type, runs production 40 calls deep in a
  `#guard`: evidence, no proof, that no rank drops there. `bytes4` is a keyword of Solidity. For the other special names nothing is claimed.

That `d` does not rise at each request is a premise. `abi.decode` right sides are not treated, and
**`Solidity.Goals.elabKernelTotal` is not proved here**.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryTupleLast
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.StmtDecreases DispatchReserve CallDispatchConditional CallArm
open HoistCallTailDecreases (Requests powerBlock)
open LoopPreparationPeak (ArgsLE Constructors OrderTerms ByteCasts ByteTerms FunctionTerms orderNamed_keep fnPure_keep bytesPure_keep)
open ElabNarrowBounds (Obs obs_pure obs_any)
open StatementLexLift (Stays)
open StatementTupleDispatch (tree DispatchBounds)
open StatementTupleCallTernary (ArmBounds)
open ReasonTrailing (Passes)
open LoopCodings (peak peaks)
open RankPotential (hoistCost weight weights stmtCost charge direct)
open FreshCallValue (refined selfCall?)
open StmtArmConditional (StmtSelectedDecreasesAt)
variable {C : Contract} {sc sc' : ElabScope} {e r r' x tag : RawExpr} {f g : String} {as actuals args : List RawExpr} {i j : Call} {n m : Nat}
  {s s' u fail : RawStmt} {ts : List (Option RawExpr)} {cands : List (String × Nat)} {μ : RawExpr → Nat} {S : ElabScope → Scheme}
  {α β : Type} [WellFoundedRelation α] [WellFoundedRelation β] {d : Call → ElabScope → α} {t : Call → ElabScope → β}

/-! ## The turn of a statement -/
mutual
/-- How deep conditional expressions nest where a split or a conversion can make them a right side: not in a
condition, nor under an operator, where `narrowPure` writes some. -/
def forks : RawExpr → Nat
  | .field a _ => forks a
  | .index a b => max (forks a) (forks b)
  | .ternary _ a b => 1 + max (forks a) (forks b)
  | .call _ as | .named _ _ as | .tuple as => forksList as
  | _ => 0
def forksList : List RawExpr → Nat
  | [] => 0
  | a :: as => max (forks a) (forksList as)
end
/-- The names whose calls the elaborator rewrites or dispatches even if a function has them. -/
def special (g : String) : Bool := (bytesTy? g).isSome || dynBytesTy g || g == callValueName
/-- A call of `g` starts no dispatch and keeps its head: `g` is in scope and not special. -/
def settledName (sc : ElabScope) (g : String) : Bool := sc.funs.any (·.1 == g) && !special g
/-- Whether a right side may still be dispatched: 0 for a call of a settled name, else 1. -/
def kind (sc : ElabScope) : RawExpr → Nat
  | .call g _ => if settledName sc g then 0 else 1
  | _ => 1
/-- The right side that a statement assigns to a tuple. -/
def source? : RawStmt → Option RawExpr
  | .tupleAssign _ r | .tupleDecl _ r => some r
  | _ => none
/-- The largest `h` of the right side of a tuple statement in `s`, however deep. -/
def deep (h : RawExpr → Nat) (s : RawStmt) : Nat := (s.flatMapDeep fun u => [((source? u).map h).getD 0]).foldr max 0
/-- **The turn**: what the tuple statements in a call have yet to split, then to dispatch; zero without any. -/
def turn : Call → ElabScope → Nat × Nat
  | .stmt s, sc => (deep (forks · + 1) s, deep (kind sc) s)
  | _, _ => (0, 0)
/-- **The component** over a base `t`: the turn, then `t`. -/
def settled (t : Call → ElabScope → β) (i : Call) (sc : ElabScope) : (Nat × Nat) × β := (turn i sc, t i sc)
private theorem fold_le {l : List Nat} {n : Nat} : l.foldr max 0 ≤ n ↔ ∀ x ∈ l, x ≤ n := by induction l <;> simp_all [Nat.max_le]
theorem deep_le {h : RawExpr → Nat} : deep h s ≤ n ↔ ((source? s).map h).getD 0 ≤ n ∧ ∀ b ∈ s.blocks, ∀ u ∈ b, deep h u ≤ n := by
  unfold deep; rw [RawStmt.flatMapDeep_eq, fold_le]
  simp only [List.singleton_append, List.forall_mem_cons, List.mem_flatMap, fold_le]
  exact and_congr_right fun _ => ⟨fun h b hb u hu x hx => h x ⟨b, hb, u, hu, hx⟩, fun h x ⟨b, hb, u, hu, hx⟩ => h b hb u hu x hx⟩
theorem forksList_le : forksList as ≤ n ↔ ∀ a ∈ as, forks a ≤ n := by induction as <;> simp_all [forksList, Nat.max_le]
/-! ## The passes -/
private theorem args_le {bs : List RawExpr} (h : ArgsLE forks bs as) : forksList bs ≤ forksList as := by
  induction h <;> simp only [forksList] <;> omega
private theorem constructors : Constructors forks := by
  constructor
  case call | named | tuple => intros; exact args_le ‹_›
  all_goals intros; simp only [forks] at *; omega
/-- Reduce the depths to those of the variables. -/
local macro "forked" : tactic => `(tactic| (simp only [forks, forksList]; try omega))
private theorem casts : ByteCasts forks := by constructor <;> intros <;> (try unfold widenBytes) <;> forked
private theorem orders : OrderTerms forks where
  modular := by intros; forked
  select f ns args ps := forksList_le.2 fun a ha => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    cases hl : lookupBy p (ns.zip args); · exact Nat.zero_le _
    exact forksList_le.1 (Nat.le_refl _) _ (List.of_mem_zip (lookupBy_eq_some_mem hl)).2
private theorem maps {F : RawExpr → Except String RawExpr} {bs : List RawExpr} (run : as.mapM F = .ok bs)
    (keep : ∀ a ∈ as, ∀ b, F a = .ok b → forks b ≤ forks a) : forksList bs ≤ forksList as := by
  induction as generalizing bs with
  | nil => cases run; exact Nat.le_refl _
  | cons a as ih =>
    rw [List.mapM_cons] at run; obtain ⟨b, hb, run⟩ := bind_ok run; obtain ⟨cs, hs, run⟩ := bind_ok run
    cases run; have := keep a (.head _) b hb; have := ih hs fun x hx => keep x (.tail _ hx)
    simp only [forksList]; omega
/-- `out` is a call of `g`. -/
abbrev Heads (g : String) (out : RawExpr) : Prop := ∃ bs, out = .call g bs
private theorem order_head (safe : settledName sc g = true) (run : (RawExpr.call g as).orderNamed sc.funs = .ok e) : Heads g e := by
  obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + (RawExpr.call g as).fuel = n + 1 :=
    ⟨_, (Nat.sub_add_cancel (by simp only [RawExpr.mapMSlack]; omega)).symm⟩
  unfold RawExpr.orderNamed RawExpr.mapM at run; rw [fuel, RawExpr.mapMFuel_succ] at run
  obtain ⟨_, first, run⟩ := bind_ok run; dsimp only at first
  rw [if_pos (Bool.and_eq_true_iff.mp safe).1] at first; cases first
  obtain ⟨_, _, run⟩ := bind_ok run; cases run; exact ⟨_, rfl⟩
/-! ## Turns that drop, tie or stay -/
theorem deep_flat {h : RawExpr → Nat} (flat : s.blocks = []) : deep h s = ((source? s).map h).getD 0 := by
  simp [deep, RawStmt.flatMapDeep_eq, flat]
theorem deep_own (h : RawExpr → Nat) (hs : source? s = some r) : h r ≤ deep h s := by
  simpa [hs] using (deep_le.1 (Nat.le_refl (deep h s))).1
private theorem lex {a b x y : Nat} (h : a < x ∨ a ≤ x ∧ b < y) : WellFoundedRelation.rel (a, b) (x, y) := by
  rcases Nat.lt_or_eq_of_le (show a ≤ x by omega) with l | rfl; · exact .left _ _ l
  exact .right _ (show b < y by omega)
/-- **What contains no tuple statement** is below every tuple statement, at any two scopes. -/
theorem free_falls (hs : source? s = some r) (free : turn i sc' = (0, 0)) : WellFoundedRelation.rel (turn i sc') (turn (.stmt s) sc) := by
  rw [free]; exact lex (.inl (Nat.lt_of_lt_of_le (Nat.succ_pos _) (deep_own (forks · + 1) hs)))
/-- The captures, the writes and the evaluations of the literal arm contain none. -/
theorem component_free {d : Bool} {es : List RawExpr} (h : Component d ts es s) : turn (.stmt s) sc = (0, 0) := by
  cases h <;> simp [turn, deep_flat, RawStmt.blocks, source?]
/-- **From a hoist to its `Requests`** the turn ties: the generated statements assign no tuple. -/
theorem requests_tie {R : RawExpr → RawExpr → Prop} (q : Requests C R e i) : turn i sc' = turn (.hoist e) sc := by
  induction q with
  | generated g =>
    cases g with
    | power _ _ _ _ _ m | shortCircuit _ _ _ m | ternary _ _ _ m =>
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl <;> simp [turn, deep, RawStmt.flatMapDeep_eq, RawStmt.blocks, source?]
    | _ => simp [turn, deep_flat, RawStmt.blocks, source?]
  | operand _ _ ih => exact ih
  | _ => rfl
/-- **At a byte step of `#bytesPrefixN`** it ties as well. -/
theorem prefix_ties {w b : String} : turn (.stmt (HoistBytesPrefix.step w b n)) sc' = turn (.hoist e) sc := by
  simp [HoistBytesPrefix.step, turn, deep, RawStmt.flatMapDeep_eq, RawStmt.blocks, source?]
/-- **From a statement to one in its blocks** the turn does not rise, where the functions in scope are the same. -/
theorem nested_stays {b : List RawStmt} (hb : b ∈ s.blocks) (hu : u ∈ b) (same : sc'.funs = sc.funs) :
    Stays turn (.stmt u) sc' (turn (.stmt s) sc) := by
  have k : kind sc' = kind sc := by funext r; unfold kind settledName; rw [same]
  have low (h) : deep h u ≤ deep h s := (deep_le.1 (Nat.le_refl _)).2 b hb u hu
  have := low (forks · + 1); have := low (kind sc)
  simp only [Stays, turn, k, Prod.mk.injEq]
  exact Classical.byCases .inr fun ne => .inl (lex (by omega))
/-- **From a call without a tuple statement** the turn stays exactly where none is generated. -/
theorem free_iff (free : turn j sc = (0, 0)) : Stays turn i sc' (turn j sc) ↔ turn i sc' = (0, 0) := by
  rw [free, Stays, or_iff_right]; intro h; obtain ⟨a, b⟩ := turn i sc'
  rcases Prod.lex_def.mp h with h | ⟨-, h⟩ <;> exact Nat.not_lt_zero _ h
theorem chain_deep {h : RawExpr → Nat} (low : ∀ c ∈ cands, h (.call c.1 actuals) ≤ n)
    (stop : fail = .revert ∨ fail = panicRevert) : deep h (tree ts tag actuals cands fail) ≤ n := by
  induction cands with
  | nil => rcases stop with rfl | rfl <;> simp [deep_flat, RawStmt.blocks, source?, panicRevert]
  | cons c cs ih =>
    refine deep_le.mpr ⟨Nat.zero_le _, ?_⟩
    simp only [tree, List.foldr_cons, RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by simpa [deep_flat, RawStmt.blocks, source?] using low c (.head _), ih fun c hc => low c (.tail _ hc)⟩
/-! ## The rank -/
/-- **The order of the layers**: the earlier components `d` (leading, payment), the turn, the base `t`. -/
abbrev rank (d : Call → ElabScope → α) (t : Call → ElabScope → β) := TailLexLift.pair d (settled t)
/-- **A drop of the turn is one of the rank** where `d` drops or ties, whatever `t` is. -/
theorem rank_falls (stay : Stays d i sc' (d j sc)) (low : WellFoundedRelation.rel (turn i sc') (turn j sc)) :
    WellFoundedRelation.rel (rank d t i sc') (rank d t j sc) :=
  Prod.lex_def.mpr (stay.imp_right (⟨·, .left _ _ low⟩))
/-- **The declarations** that come before the requests of a `tupleDecl`. -/
theorem declare_falls {T : RawTy} {y : String} (hs : source? s = some r) (stay : Stays d (.stmt (.decl T y none)) sc (d (.stmt s) sc)) :
    WellFoundedRelation.rel (rank d t (.stmt (.decl T y none)) sc) (rank d t (.stmt s) sc) :=
  rank_falls stay (free_falls hs (by simp [turn, deep_flat, RawStmt.blocks, source?]))
/-- **The transfer**: at a tie of `d`, a drop of `t` is one of the rank exactly where the turn does not rise. -/
theorem transfer_iff (tie : d i sc' = d j sc) (low : WellFoundedRelation.rel (t i sc') (t j sc)) :
    WellFoundedRelation.rel (rank d t i sc') (rank d t j sc) ↔ Stays turn i sc' (turn j sc) := by
  refine ⟨fun h => ?_, fun h => Prod.lex_def.mpr (.inr ⟨tie, Prod.lex_def.mpr (h.imp_right (⟨·, low⟩))⟩)⟩
  rcases Prod.lex_def.mp h with h | ⟨-, h⟩
  · dsimp only at h; rw [tie] at h; exact (Stratified.irrefl _ h).elim
  · exact (Prod.lex_def.mp h).imp_right And.left
/-! ## What the earlier components and `refined C` leave open -/
/-- **The families of the literal arm where `refined C` does not drop**: the request `u` has an expression `x`
that costs as much as each expression of the tuple statement `s`. So the write of a costliest target; and the
capture, the direct assignment or the evaluation of a component that costs as much as all of `s`, as where the
passes raise it. Assigning a call or calling `#callValue` costs less, and is left out by `own` and `other`. -/
theorem literal_misses (hs : source? s = some r) (other : selfCall? u = none)
    (hx : x ∈ statementCallExprs u) (own : hoistCost C x ≤ charge C sc (direct u) x)
    (high : ∀ e ∈ s.exprs, hoistCost C e ≤ hoistCost C x) : refined C (.stmt s) sc ≤ refined C (.stmt u) sc := by
  have up := RankPotential.charge_lt_stmtCost (C := C) (sc := sc) hx
  have low : stmtCost C sc s ≤ 1 + hoistCost C x := by
    have : RankPotential.own C sc s ≤ hoistCost C x := by cases s <;> cases hs <;> exact RankPotential.charges_le.mpr high
    cases s <;> cases hs <;> simp only [stmtCost, RankPotential.nested] at * <;> omega
  have self : selfCall? s = none := by cases s <;> cases hs <;> rfl
  simp only [refined, other, self]; omega
/-- **What a dispatch chain costs**, at any measure of expressions. -/
theorem chain_peak : peak μ (tree ts tag actuals cands fail) ≤ m ↔ (∀ c ∈ cands, μ (.binop .eqB tag (.num c.2)) ≤ m ∧
    peak μ (.tupleAssign ts (.call c.1 actuals)) ≤ m) ∧ peak μ fail ≤ m := by
  induction cands with
  | nil => simp
  | cons c cs ih => simp only [tree] at ih; simp [tree, peak, peaks, Nat.max_le, ih, and_assoc]
/-- **No last component helps** where the first component charges a candidate more than the statement, whatever `q` is. -/
theorem no_last (q : Call → ElabScope → β) {c : String × Nat} (hc : c ∈ cands)
    (more : value S (.stmt s) sc < exprPotential (S sc).w (.call c.1 actuals)) :
    ¬ WellFoundedRelation.rel (TailLexLift.pair (value S) q (.stmt (tree ts tag actuals cands fail)) sc)
      (TailLexLift.pair (value S) q (.stmt s) sc) := fun h => by
  have low := LoopCodings.peak_le.mp ((chain_peak (μ := exprPotential (S sc).w) (tag := tag) (ts := ts)
    (actuals := actuals) (fail := fail)).mp (Nat.le_refl _) |>.1 c hc).2
  have up := low.1 (.call c.1 actuals) (by simp [RawStmt.exprs])
  have : value S (.stmt s) sc < value S (.stmt (tree ts tag actuals cands fail)) sc :=
    Nat.lt_of_lt_of_le more (Nat.le_trans up (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _)))
  rcases Prod.lex_def.mp h with h | ⟨h, -⟩; · exact Nat.lt_asymm this h
  dsimp only at h; omega
/-- `(l, l') = r;` -/
abbrev pairOf (l l' : RawExpr) (r : RawExpr) : RawStmt := .tupleAssign [some l, some l'] r
/-- `a[0][1]` -/
abbrev deepPlace : RawExpr := .index (.index (.name "a") (.num 0)) (.num 1)
/-- `(a[0][1], b) = (1, 2);` with its write, and `(b, y) = (x[y], 1);` with its capture after the passes. -/
def recorded (v : String) : List (RawStmt × RawStmt) :=
  [(pairOf deepPlace (.name "b") (.tuple [.num 1, .num 2]), .assign deepPlace (.name v)),
   (pairOf (.name "b") (.name "y") (.tuple [.index (.name "x") (.name "y"), .num 1]),
      .decl (.named "bytes1") v (some (RankPotential.byteAt (.name "y"))))]
/-- **The two counterexamples**: `A` and `B`, such as the leading and payment components, are zero at the statements
and `refined C` does not drop, so no rank of these three drops. The turn does (`free_falls`). The `#guard`s run the requests. -/
theorem recorded_misses {A B : ElabScope → Scheme} {v : String} (hA : ∃ c h p, A sc = scheme c h p)
    (hB : ∃ c h p, B sc = scheme c h p) : ∀ p ∈ recorded v, ¬ WellFoundedRelation.rel
      (TailLexLift.pair (value A) (TailLexLift.pair (value B) (refined C)) (.stmt p.2) sc)
      (TailLexLift.pair (value A) (TailLexLift.pair (value B) (refined C)) (.stmt p.1) sc) := by
  intro p hp; simp only [recorded, List.mem_cons, List.not_mem_nil, or_false] at hp
  have zero {S : ElabScope → Scheme} (hS : ∃ c h p, S sc = scheme c h p) : value S (.stmt p.1) sc = 0 := by
    obtain ⟨c, h, q, eq⟩ := hS
    rcases hp with rfl | rfl <;> refine Nat.le_zero.mp (Fits.value ⟨rfl, weight_le.mpr ⟨?_, Nat.zero_le _, nofun⟩⟩) <;>
      cases q <;> simp [RawStmt.exprs, exprPotential, exprPotentials, eq, scheme] <;> (repeat' constructor)
  have miss : refined C (.stmt p.1) sc ≤ refined C (.stmt p.2) sc := by
    rcases hp with rfl | rfl
    · exact literal_misses rfl rfl (x := deepPlace) (.head _) (Nat.le_refl _) (by simp [RawStmt.exprs, hoistCost, weight, weights])
    · have big := RankPotential.weights_lt_hoistCost (C := C) "uint8" [.call bytesIndexName [.name "x", .name "y", .num 32]]
      refine literal_misses rfl rfl (.head _) (Nat.le_refl _) fun e he => Nat.le_trans ?_ big
      revert e; simp [RawStmt.exprs, hoistCost, weight, weights]; omega
  intro h; rcases Prod.lex_def.mp h with h | ⟨-, h⟩; · exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq h (zero hA))
  rcases Prod.lex_def.mp h with h | ⟨-, h⟩; · exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq h (zero hB))
  exact Nat.not_lt.mpr miss h
/-- **A name of `Written` with a raised candidate**: a call of `#callValue` costs more at the leading count than
`(a, b) = bool8();`. So `no_last` applies to a chain with that candidate. -/
theorem bool8_rises : value RaisedEntry.leading (.stmt (pairOf (.name "a") (.name "b") (.call "bool8" []))) sc <
    exprPotential (RaisedEntry.leading sc).w (.call callValueName []) := by
  have low : (RaisedEntry.leading sc).w.call "bool8" = 0 := (if_neg (RaisedEntry.raised_written (.type .bool 8))).trans
    (LeadingCount.lead_other (by decide))
  have high : 1 ≤ (RaisedEntry.leading sc).w.call callValueName :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_eq (if_pos (.inl rfl)).symm)
  have zero : value RaisedEntry.leading (.stmt (pairOf (.name "a") (.name "b") (.call "bool8" []))) sc ≤ 0 := by
    refine Fits.value ⟨rfl, weight_le.mpr ⟨?_, Nat.zero_le _, nofun⟩⟩; simp [RawStmt.exprs, exprPotential, exprPotentials, low]; rfl
  simp only [exprPotential]; omega
variable [FreshNames] {Γ : ECtx}
private theorem functions : FunctionTerms C Γ forks := by
  constructor
  case receiver =>
    intro e r f hm; unfold extMember? extRecv? at hm; repeat' split at hm
    all_goals simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hm
    all_goals obtain ⟨rfl, rfl⟩ := hm; forked
  case project => intro m e _; dsimp only; split <;> forked
  case cast =>
    intro T a b run
    rcases FreshBounds.encodeCallArg_primitive run with rfl | ⟨rfl, _⟩ <;> first | exact Nat.le_refl _ | forked
  all_goals intros; forked
private theorem bytesTerms : ByteTerms C Γ forks := by
  constructor
  case fixed =>
    intro f n o a out _ run; cases lit : o.bytesLit? <;> simp only [lit, pure_bind] at run
    case some => obtain ⟨_, _, run⟩ := bind_ok run; cases run; exact Nat.zero_le _
    split at run <;> cases run <;> (repeat' split) <;> first | (unfold widenBytes; forked; done) | forked
  case byteIndex => intro n b i y run; unfold bytesAt at run; (repeat' split at run) <;> cases run <;> forked
  all_goals intros; forked
private theorem node_keep (unc : Bool) (e : RawExpr) : Obs (narrowWrapNode C unc Γ e) (forks · ≤ forks e) := by
  unfold narrowWrapNode; dsimp only
  repeat' first
    | cases ‹RawExpr.binop _ _ _ = .binop .shl _ _› | with_reducible exact obs_pure (Nat.le_refl _)
    | (with_reducible refine obs_pure ?_; (repeat' split) <;> forked; done) | (intro _ run; cases run; done)
    | rw [pure_bind] | with_reducible refine iteInduction (motive := (Obs · _)) (fun _ => ?_) fun _ => ?_
    | with_reducible refine obs_any fun _ => ?_ | split
private theorem narrow_keep (unc : Bool) (e out : RawExpr) (run : narrowPure C unc Γ e = .ok out) : forks out ≤ forks e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : narrowPure C unc Γ a = .ok b) := narrow_keep unc a b hb
  obtain ⟨num, name, bool, env, tuple, assign, opAssign⟩ := narrowPure_other C unc Γ
  cases e <;> simp only [RawExpr.nodes] at ih
  all_goals simp only [num, name, bool, env, tuple, assign, opAssign, narrowPure_binop, narrowPure_unop, narrowPure_field,
    narrowPure_index, narrowPure_ternary, narrowPure_incDec, narrowPure_newArr, narrowPure_call, narrowPure_modular,
    narrowPure_named] at run
  case' index a k =>
    replace run : (do pure (RawExpr.index (← narrowPure C unc Γ a) (← narrowPure C unc Γ k))) = Except.ok out := by
      repeat' split at run
      · exact (bind_ok run).choose_spec.2
      all_goals simpa only [pure_bind] using run
  all_goals
    repeat' first
      | (obtain ⟨b, hb, run⟩ := bind_ok run; have := ih _ (by omega) b hb)
      | (obtain ⟨bs, hs, run⟩ := bind_ok run
         have := maps hs fun a ha b hb => ih a (by have := RawExpr.nodes_lt_of_mem ha; omega) b hb)
    first
      | (refine Nat.le_trans (node_keep unc _ _ run) ?_; simp only [forks] at *; omega)
      | (cases run; simp only [forks] at *; omega)
termination_by e.nodes
/-- **No pass nests a conditional deeper.** -/
theorem forks_keep : Passes C sc Γ r r' → forks r' ≤ forks r := fun ⟨_, _, _, h₁, h₂, h₃, h₄⟩ =>
  Nat.le_trans (narrow_keep _ _ _ h₄) (Nat.le_trans (bytesPure_keep constructors casts bytesTerms _ _ h₃)
    (Nat.le_trans (fnPure_keep constructors casts functions _ _ h₂) (orderNamed_keep constructors orders _ _ _ h₁)))
theorem prepared_source (h : Prepared C sc Γ s s') (hs : source? s = some r) : ∃ r', source? s' = some r' ∧ Passes C sc Γ r r' := by
  obtain ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩ := h; unfold bytesStmt at h₃
  cases s <;> cases hs
  all_goals
    repeat obtain ⟨_, _, h₁⟩ := bind_ok h₁
    cases h₁; repeat obtain ⟨_, _, h₂⟩ := bind_ok h₂
    cases h₂; obtain ⟨_, h₃, h₃'⟩ := bind_ok h₃; repeat obtain ⟨_, _, h₃⟩ := bind_ok h₃
    cases h₃; cases h₃'; repeat obtain ⟨_, _, h₄⟩ := bind_ok h₄
    cases h₄; exact ⟨_, rfl, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›⟩
/-- Read off a run that ends in a call of the same name. -/
local macro "headed" h:ident : tactic => `(tactic| repeat' first
  | (cases $h:ident; done) | (cases $h:ident; exact ⟨_, rfl⟩) | split at $h:ident | simp only [pure_bind] at $h:ident
  | obtain ⟨_, _, $h⟩ := bind_ok $h)
private theorem fn_head (run : fnPure C Γ (.call g as) = .ok e) : Heads g e := by
  cases as with
  | nil => rw [fnPure_call_nil] at run; cases run; exact ⟨_, rfl⟩
  | cons h as =>
    by_cases enc : (g == "abi.encodeCall") = true
    · rw [fnPure_encodeCall C Γ g h as enc] at run; headed run
    by_cases builtin : (encodeBuiltin g && (lookupBy g C.funs).isNone) = true
    · rw [fnPure_encodeBuiltin C Γ g h as enc builtin] at run; headed run
    by_cases value : (g == callValueName) = true
    · rw [fnPure_callValue C Γ g h as enc builtin value] at run; headed run
    · rw [fnPure_call_cons C Γ g h as enc builtin value] at run; headed run
private theorem bytes_head (plain : special g = false) (run : bytesPure C Γ (.call g as) = .ok e) : Heads g e := by
  simp only [special, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at plain
  by_cases hf : g = "#array"; · subst hf; rw [bytesPure_call_array] at run; cases run; exact ⟨_, rfl⟩
  rw [bytesPure_call C Γ g as hf] at run
  extract_lets mark body erc isBytes bytes strings rebuild prefixStep at run
  have main (u : PUnit) (h : body u = .ok e) : Heads g e := by
    dsimp -zeta only [body] at h; obtain ⟨bs, hs, h⟩ := bind_ok h
    extract_lets user abi dyn at h
    have userHead (u : PUnit) (h : user u = .ok e) : Heads g e := by dsimp -zeta only [user] at h; headed h
    simp only [plain.1.1, pure_bind] at h; dsimp -zeta only [dyn] at h
    simp only [plain.1.2, Bool.false_eq_true, if_false, pure_bind] at h; dsimp -zeta only [abi] at h
    split at h; · cases h; exact ⟨_, rfl⟩
    simp only [pure_bind] at h; exact userHead PUnit.unit h
  have pref (u : PUnit) (h : prefixStep u = .ok e) : Heads g e := by
    dsimp -zeta only [prefixStep] at h; split at h
    · extract_lets go at h; split at h
      · simp only [pure_bind] at h; dsimp only [go] at h
        split at h <;> obtain ⟨_, _, h⟩ := bind_ok h <;> dsimp only [rebuild] at h <;> cases h <;> exact ⟨_, rfl⟩
      · cases h
    · cases h
  split at run
  · split at run <;> try cases run
    split at run <;> try cases run
    simp only [pure_bind] at run; exact pref PUnit.unit run
  · simp only [pure_bind, strings, bytes, erc] at run
    repeat' first | exact main PUnit.unit run | simp only [pure_bind] at run | split at run | cases run
/-- **A call of a settled name keeps its head** under the passes. -/
theorem head_keeps (safe : settledName sc g = true) : Passes C sc Γ (.call g as) r' → Heads g r' := fun ⟨_, _, _, h₁, h₂, h₃, h₄⟩ => by
    obtain ⟨_, rfl⟩ := order_head safe h₁; obtain ⟨_, rfl⟩ := fn_head h₂
    obtain ⟨_, rfl⟩ := bytes_head (by simpa using (Bool.and_eq_true_iff.mp safe).2) h₃; rw [narrowPure_call] at h₄
    obtain ⟨_, _, h₄⟩ := bind_ok h₄; cases h₄; exact ⟨_, rfl⟩

/-! ## The requests of the tuple statements -/
/-- **The conditional written for a conditional right side.** -/
theorem split_falls {c a b : RawExpr} (prep : Prepared C sc Γ s s') (hs : source? s = some r) (to : source? s' = some (.ternary c a b)) :
    WellFoundedRelation.rel (turn (.stmt (.ite c [.tupleAssign ts a] [.tupleAssign ts b])) sc) (turn (.stmt s) sc) := by
  obtain ⟨_, eq, pass⟩ := prepared_source prep hs; cases to.symm.trans eq
  have low := forks_keep pass; have := deep_own (forks · + 1) hs
  have : deep (forks · + 1) (.ite c [.tupleAssign ts a] [.tupleAssign ts b]) ≤ forks (.ternary c a b) :=
    deep_le.mpr ⟨Nat.zero_le _, by simp [RawStmt.blocks, deep_flat, source?, forks]; omega⟩
  exact lex (.inl (by dsimp only at *; omega))
/-- **The chain of a dispatch**, of a name that is not settled, where every function in scope is. -/
theorem chain_falls (prep : Prepared C sc Γ s s') (hs : source? s = some r) (to : source? s' = some (.call f args))
    (via : settledName sc f = false) (names : DispatchNames actuals) (stop : fail = .revert ∨ fail = panicRevert)
    (scope : ∀ c ∈ cands, settledName sc c.1 = true) :
    WellFoundedRelation.rel (turn (.stmt (tree ts tag actuals cands fail)) sc) (turn (.stmt s) sc) := by
  obtain ⟨_, eq, pass⟩ := prepared_source prep hs; cases to.symm.trans eq
  have one : kind sc r = 1 := by
    cases r with
    | call g as =>
      by_cases safe : settledName sc g = true
      · obtain ⟨_, eq⟩ := head_keeps safe pass; cases eq; simp [safe] at via
      · simp [kind, safe]
    | _ => rfl
  have d : deep (forks · + 1) (tree ts tag actuals cands fail) ≤ 1 := chain_deep (fun c _ => by
    have : forksList actuals ≤ 0 := forksList_le.2 fun a ha => by obtain ⟨_, rfl⟩ := names a ha; exact Nat.le_refl _
    simpa [forks] using this) stop
  have k : deep (kind sc) (tree ts tag actuals cands fail) ≤ 0 := chain_deep (fun c hc => by simp [kind, scope c hc]) stop
  have d' := deep_own (forks · + 1) hs; have k' := deep_own (kind sc) hs; dsimp only at d'
  exact lex (.inr ⟨by omega, by omega⟩)
open Classical in
/-- **The literal arm of an assignment** is selected at the rank, for any base `t`. -/
theorem assign_selected {es : List RawExpr} {st memo}
    (stay : ∀ ts' es' u, Prepared C sc st.1 (.tupleAssign ts (.tuple es)) (.tupleAssign ts' (.tuple es')) →
      Component false ts' es' u → Stays d (.stmt u) sc (d (.stmt (.tupleAssign ts (.tuple es))) sc)) :
    StmtSelectedDecreasesAt C (rank d t) (.tupleAssign ts (.tuple es)) sc st memo :=
  StatementLiteralTuples.tupleAssign (R := fun _ _ => True) ts es sc st memo (fun _ _ _ _ => trivial)
    fun _ _ prep _ _ h => rank_falls (stay _ _ _ prep h) (free_falls rfl (component_free h))
open Classical in
/-- **And of a declaration**, whose locals are declared first. -/
theorem decl_selected {vs : List (Option (RawTy × String))} {es : List RawExpr} {st memo}
    (declare : ∀ T x, Stays d (.stmt (.decl T x none)) sc (d (.stmt (.tupleDecl vs (.tuple es))) sc))
    (stay : ∀ es' u, Prepared C sc st.1 (.tupleDecl vs (.tuple es)) (.tupleDecl vs (.tuple es')) →
      Component true (vs.map fun v => v.map fun (_, x) => .name x) es' u →
      Stays d (.stmt u) sc (d (.stmt (.tupleDecl vs (.tuple es))) sc)) :
    StmtSelectedDecreasesAt C (rank d t) (.tupleDecl vs (.tuple es)) sc st memo := by
  refine StatementLiteralTuples.tupleDecl (R := fun _ _ => True) vs es sc st memo (fun _ _ _ _ => trivial)
    (fun _ _ _ u hu => ?_) fun _ prep _ _ _ _ h => rank_falls (stay _ _ prep h) (free_falls rfl (component_free h))
  obtain ⟨_ | ⟨T, x⟩, _, eq⟩ := List.mem_filterMap.mp hu <;> cases eq
  exact declare_falls rfl (declare T x)
/-- The requests at a prepared right side that is a call or a conditional. -/
inductive Asked (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) (ts : List (Option RawExpr)) : RawExpr → Call → Prop
  | argument {f args a i} : a ∈ args → Requests C R a i → Asked C R sc ts (.call f args) i
  | copy {f args} (T y x) : Asked C R sc ts (.call f args) (.stmt (.declMemory T y (some (.name x))))
  | result {f args as} : HoistCallTailDecreases.Prepared R args as → as.length ≤ args.length →
      Asked C R sc ts (.call f args) (.callRet f as none 256 true false false false)
  | write {f args l} (x) : some l ∈ ts → Asked C R sc ts (.call f args) (.stmt (.assign l (.name x)))
  | callee {r args} (T y) : Asked C R sc ts (.call callValueName (r :: args)) (.stmt (.decl T y (some r)))
  | capture {f args h rest u} : (∀ a ∈ rest, a ∈ args) → Capture (Operand (.name h :: rest)) u → Asked C R sc ts (.call f args) (.stmt u)
  | chain {f args as cands} (z) : DispatchNames as → (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
      Asked C R sc ts (.call f args) (.stmt (tree ts (.name z) as cands (StatementTupleDispatch.failure sc)))
  | split (c a b) : Asked C R sc ts (.ternary c a b) (.stmt (.ite c [.tupleAssign ts a] [.tupleAssign ts b]))
/-- **The other right sides**: the premise `low` of `StatementTupleCallTernary.tupleAssign` and `tupleDecl`, for any base `t`. -/
theorem arm_bounds {R : RawExpr → RawExpr → Prop} (prep : Prepared C sc Γ s s') (hs : source? s = some r) (to : source? s' = some r')
    (form : r' matches .call .. | .ternary ..) (plain : ∀ g, sc.funs.any (·.1 == g) = true → special g = false)
    (stay : ∀ i, Asked C R sc ts r' i → Stays d i sc (d (.stmt s) sc)) :
    ArmBounds C R sc ts (rank d t) (rank d t (.stmt s) sc) r' := by
  have free {i} (q : Asked C R sc ts r' i) (z : turn i sc = (0, 0)) := rank_falls (t := t) (stay i q) (free_falls hs z)
  cases r' <;> try cases form
  case ternary c a b => exact .ternary (rank_falls (stay _ (.split c a b)) (split_falls prep hs to))
  case call f args =>
    have dispatch {h ty rest} (sub : ∀ a ∈ rest, a ∈ args) (via : settledName sc f = false) :
        DispatchBounds C (rank d t) (rank d t (.stmt s) sc) sc ts h ty rest := by
      refine ⟨fun _ _ ho u hu => ?_, fun _ hc ho => ?_⟩
      · have cap := (shape_captures (dispatchCaptures_shape C sc _ _ _ _ _ ho) (Operand (.name h :: rest))
          (.inl (.head _)) (fun a ha => .inl (.tail _ ha)) fun z => .inr ⟨z, rfl⟩).1 u hu
        refine free (.capture sub cap) ?_
        obtain ⟨_, _, _, _, rfl | rfl | rfl⟩ := cap <;> simp [turn, deep_flat, RawStmt.blocks, source?]
      · obtain ⟨_, _, _, tag, trace, _⟩ := dispatchCaptures_shape C sc _ _ _ _ _ ho
        have scope := (internalCandidates_out C hc).2; have names := trace.names_length.1
        obtain ⟨z, rfl⟩ : ∃ z, _ = RawExpr.name z := by
          unfold DispatchTag at tag; split at tag; · exact ⟨_, tag.choose_spec.2⟩
          exact ⟨_, tag.2⟩
        refine rank_falls (stay _ (.chain z names scope)) (chain_falls prep hs to via names ?_
          fun c hc => by simp [settledName, scope c hc, plain _ (scope c hc)])
        unfold StatementTupleDispatch.failure; split <;> simp
    refine .call ⟨fun _ _ _ => ⟨fun a ha i q => ?_, fun _ _ T y x => ?_, fun as p l => ?_, fun rs _ l q u m => ?_⟩, ?_, ?_⟩
    · exact free (.argument ha q) (requests_tie (sc := sc) q)
    · exact free (.copy T y x) (by simp [turn, deep_flat, RawStmt.blocks, source?])
    · exact free (.result p l) rfl
    · exact free (.write _ (List.of_mem_zip m).1) (by simp [turn, deep_flat, RawStmt.blocks, source?])
    · rintro _ h rest ty rfl rfl _ n
      exact ⟨free (.callee _ _) (by simp [turn, deep_flat, RawStmt.blocks, source?]),
        dispatch (fun _ => .tail _) (by simp [settledName, special])⟩
    · exact fun _ ty _ no _ => dispatch (fun _ => id) (by simp_all [settledName]; exact fun x h => (no _ x h rfl).elim)
/-! ## What production asks for -/
/-- Whether `k` nested runs of the elaborator reach a statement of the form `hit`, where only the deepest ones are cut off. -/
private def seek (C : Contract) [FreshNames] (hit : RawStmt → Bool) : Nat → DecodeKnot C
  | 0 => fun _ => throw "deeper"
  | k + 1 => fun i => if (match i with | .stmt s => hit s | _ => false) then throw "hit" else knotF C (seek C hit k) i
private def reach (g : String) (as : List (String × PrimTy)) (Γ : ECtx) (s : RawStmt) (hit : RawStmt → Bool) : String :=
  let d : FunDecl := { params := as.map fun (x, p) => (x, .prim p), rets := [("r", .prim .uint), ("s", .prim .uint)], body := [] }
  let C : Contract := { vars := [], funs := [(g, d)] }
  letI : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
  match seek C hit 40 (.stmt s) { funs := C.funs } (Γ, 0) {} with | .error m => m | .ok _ => "ends"
private def context (f ty : String) : ECtx := [(f, .val .uint 256 [("#" ++ ty, 1)]), ("a", .val .uint), ("b", .val .uint), ("z", .val .uint)]
#guard "hit" == reach "f" [] RankPotential.byteCtx (pairOf (.name "b") (.name "y") (.tuple [.index (.name "x") (.name "y"), .num 1]))
  fun | .decl (.named "bytes1") _ (some (.call "uint8" [.call "#bytesIndex" _])) => true | _ => false
#guard "hit" == reach "f" [] [("a", .mem (.array (.array .uint))), ("b", .val .uint)] (pairOf deepPlace (.name "b") (.tuple [.num 1, .num 2]))
  fun | .assign (.index (.index (.name "a") (.num 0)) (.num 1)) (.name _) => true | _ => false
#guard "hit" == reach callValueName [] (context "bool8" "function()returns(uint,uint)") (pairOf (.name "a") (.name "b") (.call "bool8" []))
  fun | .ite _ [.tupleAssign _ (.call "#callValue" [])] _ => true | _ => false
#guard ["deeper", "ends"] == ["bytes4", "g"].map fun g => reach g [("x", .uint)] (context "uint32" "function(uint)returns(uint,uint)")
  (pairOf (.name "a") (.name "b") (.call "bytes4" [.name "z"])) fun _ => false
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleLast.recorded_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms recorded_misses
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleLast.assign_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assign_selected
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleLast.decl_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decl_selected
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleLast.arm_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms arm_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleLast.transfer_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleLast.no_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms no_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTupleLast.bool8_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bool8_rises

end Solidity.ElabKnotLaws.RankClosed.EntryTupleLast
