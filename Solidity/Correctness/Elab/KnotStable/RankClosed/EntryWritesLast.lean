import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementPush
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementWrites
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementSliceBaseGeneralOrder

/-! # A last component for the write statements
`level` is a component between the two charges and a base `t`, for every contract and `FreshNames`. A hoist, or a call,
costs twice the depth of nested assignments; a statement also adds a `bonus` for what it writes. `final` is the rank.
* **The exact condition** (`keeps_iff`): where the charges tie, a drop of the base stays one iff `level` does not rise.
  From a hoist (`requests_bound`) and from a call (`called_bound`) it rises, by one, only to a declaration or an
  `if` that writes a source name. Those that production writes for structural nodes and calls use names of
  `freshCapture` and add nothing (`capture_fresh`, `written_quiet`); the literal writes of built-ins are not treated.
* **Nothing is asked of the base** at `opAssignOther`, `pushOpAssign` (but `**`) and `pushIncDec` (`pushes`), nor at
  the statements `b.push(…);` and `b.pop(…);` (`push_last`). Built-ins as statements are left to `CallTrailing`.
* **Initializers and assignments** (`Pays`): where a source name is written, but not declared as the copy of a name,
  only the requests that are not `Quiet` are left to the base: no hoist and no `.callRet`.
* **`sliceBase`** leaves the base the requests that it `Asks` for and that are not `Quiet`. That can be met where no
  opened initializer leaves a call (`sliceBase_met`); where one does, the landed comparisons admit captures of every type (`asks_slice`).
* **What is left** (`assign_call`): at a fresh name, such as a local of an inlined callee, `x = f(…)` ties in `level`
  with the hoist of `f(…)`, so the base must drop. A source name that `FreshNames.parse` reads counts as fresh.
`Suits`, `Covers` and `keep` (outputs are no deeper) are premises. `Solidity.Goals.elabKernelTotal` is not proved. -/
namespace Solidity.ElabKnotLaws.RankClosed.EntryWritesLast
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional DispatchReserve LoopPreparationPeak
open ElabAgree.StmtDecreases (LoopPrepared Prepared Passed Pushes Left Reaches bind_ok CallBelow lift_ok)
open HoistCallTailDecreases (Requests Output Callee powerBlock) open LoopCodings (most peak peaks most_le peak_le)
open EntryStatementWrites (Charges Suits headed Covers) open ElabNarrowBounds (obs_pure obs_any)
open StatementSliceBaseGeneralOrder (initializerHoist keepsCall SliceBaseComparisons)
local infix:50 " ≺ " => WellFoundedRelation.rel
/-! ## The component -/
/-- Weights that count the assignments and compound assignments nested in an expression, and nothing else. -/
abbrev nesting : ExprWeights := ⟨0, 0, fun _ => 0, 0, 1, fun _ => 1, fun _ => 0, 0, 0⟩
/-- **The depth**: the most assignments on one path of an expression. -/
abbrev depth (e : RawExpr) : Nat := exprPotential nesting e
private theorem most_depth (es : List RawExpr) : exprPotentials nesting es = most depth es := by
  induction es <;> simp_all [exprPotentials, most]
variable {C : Contract} {R : RawExpr → RawExpr → Prop} {c : Charges} {t : Call → ElabScope → Nat} {sc sc' : ElabScope}
  {s : RawStmt} {i j : Call} {n : Nat} {e : RawExpr} {f : String} {as bs : List RawExpr}
private theorem nums (ns : List Nat) : exprPotentials nesting (ns.map .num) = 0 := by
  induction ns <;> simp_all [exprPotentials, exprPotential]
private theorem names (ys : List String) : exprPotentials nesting (ys.map .name) = 0 := by
  induction ys <;> simp_all [exprPotentials, exprPotential]
/-- Compute depths: no name and no operator counts. -/
local macro "weigh" : tactic => `(tactic| (
  simp only [depth, peak, peaks, most, RawStmt.exprs, RawLoopSpec.exprs, RawExpr.bytesLit, List.flatMap_nil,
    List.nil_append, Option.toList, exprPotential, exprPotentials, nums, names] at *
  try omega))
private theorem args_le (le : ArgsLE depth bs as) : exprPotentials nesting bs ≤ exprPotentials nesting as := by
  induction le <;> simp only [depth, exprPotentials] at * <;> omega
private theorem mapM_args {F : RawExpr → Except String RawExpr} : {as bs : List RawExpr} →
    (∀ a ∈ as, ∀ b, F a = .ok b → depth b ≤ depth a) → as.mapM F = .ok bs → ArgsLE depth bs as
  | [], _, _, run => by cases run; exact .nil
  | a :: as, _, keep, run => by
    rw [List.mapM_cons] at run; obtain ⟨b, hb, run⟩ := bind_ok run; obtain ⟨bs, hs, run⟩ := bind_ok run; cases run
    exact .cons (keep a (.head _) b hb) (mapM_args (fun a h => keep a (.tail _ h)) hs)
private theorem constructors : Constructors depth := by
  constructor <;> intros <;> (try have := args_le ‹_›) <;> weigh
private theorem selected (f : String) (ns ps : List String) (args : List RawExpr) :
    depth (.call f (ps.map fun p => (lookupBy p (ns.zip args)).getD (.num 0))) ≤ depth (.named f ns args) := by
  have := named_selection_potential nesting ps ns args; weigh
private theorem orderTerms : OrderTerms depth := ⟨fun f op a b k _ => by weigh, fun f ns args ps => selected f ns ps args⟩
private theorem byteCasts : ByteCasts depth := ⟨fun _ _ => Nat.zero_le _, fun m n e _ => by unfold widenBytes; weigh⟩
private theorem own_depth (h : e ∈ s.exprs) : depth e ≤ peak depth s := (peak_le.mp (Nat.le_refl _)).1 e h
private theorem arg_depth {a} (h : a ∈ as) : depth a ≤ most depth as := most_le.mp (Nat.le_refl _) a h
private theorem output_depth (keep : ∀ e a, R e a → depth a ≤ depth e) {a b : RawExpr} (h : Output R a b) :
    depth b ≤ depth a := h.elim (fun ⟨_, eq⟩ => eq ▸ Nat.zero_le _) (keep _ _)
private theorem prepared_args (keep : ∀ e a, R e a → depth a ≤ depth e) (h : HoistCallTailDecreases.Prepared R as bs) :
    most depth bs ≤ most depth as := most_le.mpr fun b hb => (h b hb).elim arg_depth
  fun ⟨_, ha, h⟩ => Nat.le_trans (output_depth keep h) (arg_depth ha)
/-- A call left on the right is no deeper than the right-hand side. -/
private theorem left_depth (keep : ∀ e a, R e a → depth a ≤ depth e) (h : Left R e (.call f as)) :
    most depth as ≤ depth e := by
  rcases h with ⟨_, h⟩ | ⟨⟨⟩⟩ | ⟨g, args, _, rfl, ⟨⟩, prep, _⟩
  · have := keep _ _ h; rw [← most_depth]; weigh
  · have := prepared_args keep prep; simp only [exprPotential, most_depth] at *; omega
variable [FreshNames]
/-- `FreshNames` reads the name as one that it makes. -/
def fresh (x : String) : Bool := (FreshNames.parse x).isSome
/-- The variable that a target writes to, through its members and elements, is fresh. -/
def freshTarget : RawExpr → Bool
  | .name x => fresh x | .field a _ | .index a _ => freshTarget a | _ => false
/-- What a declaration of `x` adds: nothing at a fresh name or for the copy of a name. -/
def declared (x : String) : Option RawExpr → Nat
  | none | some (.name _) => 0 | some _ => if fresh x then 0 else 1
/-- **What a statement adds to its depth**: one at a write to a source name, two at a compound assignment and
at a call statement, three at a compound or step update of a push. -/
def bonus : RawStmt → Nat
  | .assign l _ => if freshTarget l then 0 else 1
  | .declMemory (.named "#sliceBase") _ (some _) => 1
  | .decl _ x e | .declStorage _ x e | .declMemory _ x e => declared x e
  | .opAssign .. | .call .. => 2 | .pushOpAssign .. | .pushIncDec .. => 3 | _ => 0
/-- The largest `bonus` of a statement and of those nested in it. -/
def mark (s : RawStmt) : Nat := (s.flatMapDeep fun t => [bonus t]).foldr max 0
/-- **The component.** It reads neither the contract nor the scope. -/
def level : Call → ElabScope → Nat
  | .hoist e, _ => 2 * depth e | .callRet _ as .., _ => 2 * most depth as | .stmt s, _ => 2 * peak depth s + mark s
/-- **The rank for the write statements**: `level` between the components `d` and a base `t`. -/
abbrev closed {α : Type} (d : Call → ElabScope → α) (t : Call → ElabScope → Nat) : Call → ElabScope → (α × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair d level) t
/-! ## When a drop of the base stays one -/
/-- **The exact condition**: where `d` ties, a drop of the base `t` is one of the rank exactly if `level` does not rise. -/
theorem keeps_iff {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α} (tie : d i sc = d j sc')
    (drop : t i sc < t j sc') : closed d t i sc ≺ closed d t j sc' ↔ level i sc ≤ level j sc' := by
  have irrefl (a : α) : ¬ a ≺ a := WellFoundedRelation.wf.induction (C := fun a => ¬ a ≺ a) a fun a ih h => ih a h h
  change Prod.Lex (Prod.Lex _ _) _ _ _ ↔ _
  simp only [Prod.lex_def, Prod.mk.injEq, tie, irrefl, false_or, true_and]
  change (level i sc < level j sc' ∨ level i sc = level j sc' ∧ t i sc < t j sc') ↔ _
  omega
/-- **The definition for the final rank**: the leading count, the payment, `level`, then a base `t`. -/
abbrev final (c : Charges) (t : Call → ElabScope → Nat) : Call → ElabScope → ((Nat × Nat) × Nat) × Nat :=
  closed (StatementLexLift.pair (value (headed c .leading)) (value (headed c .payment))) t
/-- **Where neither charge rises** the rank drops exactly if, at a tie of both, `level` drops, or ties and the base drops. -/
theorem final_iff (low : ∀ p, value (headed c p) i sc ≤ value (headed c p) j sc') : final c t i sc ≺ final c t j sc' ↔
    ((∀ p, value (headed c p) i sc = value (headed c p) j sc') →
      level i sc < level j sc' ∨ level i sc = level j sc' ∧ t i sc < t j sc') := by
  have a := low .leading; have b := low .payment
  rw [show (∀ p, value (headed c p) i sc = value (headed c p) j sc') ↔ _ ∧ _ from
    ⟨fun h => ⟨h .leading, h .payment⟩, fun h p => p.casesOn h.2 h.1⟩]
  change Prod.Lex (Prod.Lex (Prod.Lex _ _) _) _ _ _ ↔ _
  simp only [Prod.lex_def, Prod.mk.injEq]
  change (((value _ i sc < value _ j sc' ∨ _ ∧ value _ i sc < value _ j sc') ∨ _ ∧ level i sc < level j sc') ∨
    _ ∧ t i sc < t j sc') ↔ _
  omega
/-! ## The depth under the passes -/
private theorem functionTerms {Γ : ECtx} : FunctionTerms C Γ depth := by
  constructor
  case receiver =>
    intro e r f hm; unfold extMember? extRecv? at hm; repeat' split at hm
    all_goals simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hm
    all_goals obtain ⟨rfl, rfl⟩ := hm; weigh
  case project => intro m e _; dsimp only; split <;> weigh
  case cast => intro T a b run; rcases FreshBounds.encodeCallArg_primitive run with rfl | ⟨rfl, -⟩ <;> weigh
  all_goals intros; weigh
private theorem byteTerms {Γ : ECtx} : ByteTerms C Γ depth := by
  constructor
  case fixed =>
    intro f n o a out _ run; refine Nat.le_trans (m := depth a) ?_ (by weigh)
    cases lit : o.bytesLit? with
    | some bs => simp only [lit] at run; obtain ⟨_, _, run⟩ := bind_ok run; cases run; exact Nat.zero_le _
    | none =>
      simp only [lit, pure_bind] at run; split at run <;> cases run <;> (repeat' split) <;>
        first | exact byteCasts.widen _ _ _ ‹_› | weigh
  case byteIndex => intro n b i y run; unfold bytesAt at run; (repeat' split at run) <;> cases run <;> weigh
  all_goals intros; weigh
private theorem narrowNode (unc : Bool) (Γ : ECtx) (e : RawExpr) :
    ElabNarrowBounds.Obs (narrowWrapNode C unc Γ e) (depth · ≤ depth e) := by
  unfold narrowWrapNode; dsimp only
  repeat' first
    | cases ‹RawExpr.binop _ _ _ = .binop .shl _ _› | with_reducible exact obs_pure (Nat.le_refl _) | (intro _ run; cases run; done) | rw [pure_bind]
    | (with_reducible refine obs_pure ?_; (repeat' split) <;> weigh; done)
    | with_reducible refine iteInduction (motive := (ElabNarrowBounds.Obs · _)) (fun _ => ?_) fun _ => ?_
    | with_reducible refine obs_any fun _ => ?_ | split
private theorem narrow_keep (unc : Bool) (Γ : ECtx) (e out : RawExpr) (run : narrowPure C unc Γ e = .ok out) :
    depth out ≤ depth e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : narrowPure C unc Γ a = .ok b) :=
    narrow_keep unc Γ a b hb
  have many {as bs : List RawExpr} (small : ∀ a ∈ as, a.nodes < e.nodes)
      (hs : as.mapM (narrowPure C unc Γ) = .ok bs) : exprPotentials nesting bs ≤ exprPotentials nesting as :=
    args_le (mapM_args (fun a ha b hb => ih a (small a ha) b hb) hs)
  have other := narrowPure_other C unc Γ; cases e <;> simp only [RawExpr.nodes] at ih many
  all_goals simp only [other, narrowPure_binop, narrowPure_unop, narrowPure_field, narrowPure_index, narrowPure_ternary,
    narrowPure_incDec, narrowPure_newArr, narrowPure_call, narrowPure_modular, narrowPure_named] at run
  case' index a k =>
    replace run : (do pure (RawExpr.index (← narrowPure C unc Γ a) (← narrowPure C unc Γ k))) = Except.ok out := by
      (repeat' split at run) <;> first | exact (bind_ok run).choose_spec.2 | simpa only [pure_bind] using run
  all_goals
    repeat' first
      | (obtain ⟨b, hb, run⟩ := bind_ok run; have := ih _ (by omega) b hb)
      | (obtain ⟨bs, hs, run⟩ := bind_ok run
         have := many (fun a ha => by have := RawExpr.nodes_lt_of_mem ha; omega) hs)
    clear ih many other; first | (have := narrowNode _ _ _ _ run; weigh) | (cases run; weigh)
termination_by e.nodes
decreasing_by assumption
/-- **No pass raises the depth**: `Prepared` runs all four, `Passed` the first three. -/
theorem prepared_depth {Γ : ECtx} {s' : RawStmt} (prep : Prepared C sc Γ s s' ∨ Passed C sc Γ s s')
    (h : e ∈ s'.exprs) : depth e ≤ peak depth s := by
  have three {t} (h : LoopPrepared C sc Γ s t) : peak depth t ≤ peak depth s :=
    passesKeep constructors orderTerms functionTerms byteCasts byteTerms sc s t h
  exact Nat.le_trans (own_depth h) (prep.elim (fun ⟨a, b, _, h₁, h₂, h₃, run⟩ => Nat.le_trans
    (PassCodings.mapExprsM_kept (narrow_keep _ Γ) run).peak (three ⟨a, b, h₁, h₂, h₃⟩)) three)
/-! ## What a statement or a hoist requests -/
/-- An assignment or a compound assignment. -/
def compound : RawStmt → Bool | .assign .. | .opAssign .. => true | _ => false
/-- **Not a statement that adds to its depth**, an assignment or a compound assignment apart. -/
def Quiet (i : Call) : Prop := ∀ t, i = .stmt t → mark t = 0 ∨ compound t = true
/-- What `level` owes at a request below the depth `n`: at most one more, and none if the request is `Quiet`. -/
def Bound (n : Nat) (i : Call) (sc : ElabScope) : Prop := level i sc ≤ 2 * n + 1 ∧ (Quiet i → level i sc ≤ 2 * n)
theorem Bound.mono {m : Nat} (h : Bound n i sc) (le : n ≤ m) : Bound m i sc :=
  ⟨by have := h.1; omega, fun q => by have := h.2 q; omega⟩
private theorem Bound.even (h : level i sc ≤ 2 * n) : Bound n i sc := ⟨by omega, fun _ => h⟩
private theorem mark_nil {t : RawStmt} (h : t.blocks = []) : mark t = bonus t := by simp [mark, RawStmt.flatMapDeep_eq, h]
private theorem mark_low {t : RawStmt} (h : t.blocks = []) (low : bonus t ≤ n) : mark t ≤ n := mark_nil h ▸ low
private theorem mark_ite (g : RawExpr) (a b : RawStmt) : mark (.ite g [a] [b]) = max (mark a) (mark b) := by
  have app (as bs : List Nat) : (as ++ bs).foldr max 0 = max (as.foldr max 0) (bs.foldr max 0) := by
    induction as <;> simp only [List.nil_append, List.cons_append, List.foldr_nil, List.foldr_cons, *] <;> omega
  unfold mark; rw [RawStmt.flatMapDeep_eq]
  simp only [RawStmt.blocks, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.singleton_append,
    List.foldr_cons, app, show bonus (.ite g [a] [b]) = 0 from rfl, Nat.zero_max]
/-- Compute what statements add, by the spelling of the names they write. -/
local macro "marks" : tactic => `(tactic| (
  simp only [mark, RawStmt.flatMapDeep_eq, RawStmt.blocks, bonus, freshTarget, declared, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.singleton_append, List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil]
  (repeat' split) <;> omega))
/-- A statement of depth at most `n` that adds at most one. -/
private theorem bound_stmt {t : RawStmt} (deep : peak depth t ≤ n) (one : mark t ≤ 1) (own : compound t = false) :
    Bound n (.stmt t) sc := ⟨by simp only [level]; omega, fun q => by
  have := (q t rfl).resolve_right (by simp [own]); simp only [level]; omega⟩
private theorem assign_le (l r : RawExpr) : bonus (.assign l r) ≤ 1 := by simp only [bonus]; split <;> omega
private theorem decls (T : RawTy) (x : String) {o : Option RawExpr} (deep : most depth o.toList ≤ n) :
    Bound n (.stmt (.decl T x o)) sc ∧ Bound n (.stmt (.declMemory T x o)) sc ∧ Bound n (.stmt (.declStorage T x o)) sc := by
  have one : declared x o ≤ 1 := by unfold declared; (repeat' split) <;> omega
  refine ⟨bound_stmt deep (mark_low rfl one) rfl, bound_stmt deep (mark_low rfl ?_) rfl, bound_stmt deep (mark_low rfl one) rfl⟩
  unfold bonus; split <;> first
    | exact Nat.le_refl _ | exact Nat.zero_le _ | (rename_i h; cases h; exact one) | (rename_i h; cases h)
private theorem power_tail (ps : List Nat) (r i : String) {a b : RawExpr} (ha : depth a ≤ n) (hb : depth b ≤ n) :
    Bound n (.stmt (.ite (.binop .le a (.num 1)) [.assign (.name r) (.ternary (.binop .eqB b (.num 0)) (.num 1) a)]
      [.ite (.binop .lt b (.num 256)) [] [.revertRaw (.bytesLit ps)], .decl (.named "uint") i (some (.num 0)),
        .whileLoop {} (.binop .lt (.name i) b) [.assign (.name r) (.binop .mul (.name r) a),
          .assign (.name i) (.binop .add (.name i) (.num 1))]])) sc := bound_stmt (by weigh) (by marks) rfl
/-- **The step from a hoist to a statement that it generates**, and to every other request of the hoist. -/
theorem requests_bound (keep : ∀ e a, R e a → depth a ≤ depth e) (h : Requests C R e i) : Bound (depth e) i sc := by
  induction h with
  | call f args => exact .even (Nat.le_refl _)
  | named f ns args =>
    have := selected f ns ((C.structFields f).map (·.1)) args; exact .even (by simp only [level]; omega)
  | @operand e a _ ha _ ih =>
    refine ih.mono ?_; cases e <;> simp only [HoistCallTailDecreases.operands, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      (try rcases ha with rfl | rfl | rfl) <;> (try subst ha) <;> weigh
  | @generated e t g =>
    cases g with
    | @power a b a' b' _ T r i ha hb hs =>
      have := output_depth keep ha; have := output_depth keep hb
      simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> first | exact (decls _ _ (Nat.zero_le _)).1 | exact power_tail _ r i (by weigh) (by weigh)
    | @shortCircuit op a b a' _ x _ ha hs =>
      have := keep _ _ ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> first
        | exact (decls _ _ (by weigh)).1 | exact bound_stmt (by split <;> weigh) (by marks) rfl
    | @ternary c a b c' _ T x hc hs =>
      have := keep _ _ hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> first
        | exact (decls _ _ (Nat.zero_le _)).1 | exact (decls _ _ (Nat.zero_le _)).2.1 | exact bound_stmt (by weigh) (by marks) rfl
    | @assign l r r' hr =>
      have := output_depth keep hr; have := assign_le l r'; exact .even (by rw [level, mark_nil rfl]; weigh)
    | opAssign op l r => exact .even (by rw [level, mark_nil rfl, show bonus (.opAssign op l r) = 2 from rfl]; weigh)
/-- What a right-hand side may request, its late copy included. -/
theorem reaches_bound (keep : ∀ e a, R e a → depth a ≤ depth e) (h : Reaches C R e i) : Bound (depth e) i sc := by
  rcases h with h | ⟨f, args, rfl, ⟨a, ha, h⟩ | ⟨T, y, x, rfl⟩⟩
  · exact requests_bound keep h
  · exact (requests_bound keep h).mono (by have := argument_le nesting ha; weigh)
  · exact (decls _ _ (Nat.zero_le _)).2.1
/-- **The captures and the dispatch chain** of a call, now that writes cost more as the smaller request too. -/
theorem called_bound : CallBelow C sc f as (Bound (most depth as) · sc) := by
  have operand {h rest a} (callee : Callee sc f as h rest) (ha : a = h ∨ a ∈ rest ∨ ∃ z, a = .name z) :
      depth a ≤ most depth as := by
    rcases callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases ha with rfl | ha | ⟨z, rfl⟩ <;>
      first | exact Nat.zero_le _ | exact arg_depth (by simp_all)
  refine ⟨fun _ _ => .even (Nat.le_refl _), fun h rest callee T y a s ha hs => ?_,
    fun h rest callee tag dst fail ys cands ht _ len known hf => ?_⟩
  · have := operand callee ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> first
      | exact (decls _ _ (Nat.zero_le _)).2.1 | exact (decls (o := some a) _ _ (by weigh)).1
      | exact (decls (o := some a) _ _ (by weigh)).2.1 | exact (decls (o := some a) _ _ (by weigh)).2.2
  · have tagged := operand callee ht; clear len known
    have ⟨deep, one, own⟩ : peak depth (CallArm.memoryChain tag dst (ys.map .name) fail cands) ≤ most depth as ∧
        mark (CallArm.memoryChain tag dst (ys.map .name) fail cands) ≤ 1 ∧
        compound (CallArm.memoryChain tag dst (ys.map .name) fail cands) = false := by
      induction cands with
      | nil =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> refine ⟨?_, mark_low rfl (Nat.zero_le _), rfl⟩ <;>
          first | exact Nat.zero_le _ | (simp only [CallArm.memoryChain, List.foldr_nil]; weigh)
      | cons a cands ih =>
        have ⟨low, one, _⟩ := ih
        rw [show CallArm.memoryChain tag dst (ys.map .name) fail (a :: cands) = .ite (.binop .eqB tag (.num a.2))
          [.assign (.name dst) (.call a.1 (ys.map .name))] [CallArm.memoryChain tag dst (ys.map .name) fail cands] from rfl]
        exact ⟨by weigh, by rw [mark_ite]; exact Nat.max_le.mpr ⟨mark_low rfl (assign_le _ _), one⟩, rfl⟩
    exact bound_stmt deep one own
/-! ## Fresh names -/
/-- A name that `freshCapture` makes at one of these eight bases is fresh, at every `FreshNames`. -/
theorem capture_fresh {b : String} (h : b ∈ ["se", "sp", "ie", "mv", "cnt", "brk", "first", "ret"]) (k : Nat) :
    fresh (toString (Var.fresh b k)) = true := by
  simp only [fresh, show toString (Var.fresh b k) = FreshNames.name b k from rfl, FreshNames.roundTrip b h k,
    Option.isSome_some]
/-- **At fresh names what hoisting writes for a structural node, the captures and the dispatch chain add nothing.** -/
theorem written_quiet {x y : String} (hx : fresh x = true) (hy : fresh y = true) (T : RawTy) (a b g : RawExpr)
    (v : Option RawExpr) (cands : List (String × Nat)) {fail : RawStmt} (none : mark fail = 0) :
    (∀ u ∈ powerBlock T x y a b, mark u = 0) ∧ mark (.decl T x v) = 0 ∧ mark (.ite g [.assign (.name x) a] []) = 0 ∧
      mark (.ite g [.assign (.name x) a] [.assign (.name x) b]) = 0 ∧
      mark (CallArm.memoryChain g x as fail cands) = 0 := by
  have decl v : declared x v = 0 ∧ declared y v = 0 := by
    constructor <;> (unfold declared; split <;> simp [hx, hy])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  case refine_5 => induction cands with
    | nil => exact none
    | cons a cands ih => exact (mark_ite ..).trans (by
        rw [show mark (List.foldr _ _ cands) = 0 from ih, mark_nil rfl]; simp [bonus, freshTarget, hx])
  all_goals simp [powerBlock, mark, RawStmt.flatMapDeep_eq, RawStmt.blocks, bonus, freshTarget, hx, hy, decl]
/-! ## The comparisons -/
/-- The statement `s` costs and is as deep as the expression `e`, at least. -/
structure Pays (c : Charges) (s : RawStmt) (sc : ElabScope) (e : RawExpr) : Prop where
  charge : ∀ p, exprPotential (headed c p sc).w e ≤ value (headed c p) (.stmt s) sc
  deep : depth e ≤ peak depth s
/-- **What is left to the base**: nothing below a statement that adds two, nor at a `Quiet` request of one that adds;
else a drop, and the request must be `Quiet` if the statement adds nothing. -/
def Rest (t : Call → ElabScope → Nat) (s : RawStmt) (sc : ElabScope) (i : Call) : Prop :=
  2 ≤ mark s ∨ 0 < mark s ∧ Quiet i ∨ (0 < mark s ∨ Quiet i) ∧ t i sc < t (.stmt s) sc
theorem falls (low : ∀ p, value (headed c p) i sc ≤ value (headed c p) (.stmt s) sc)
    (b : Bound (peak depth s) i sc) (rest : Rest t s sc i) : final c t i sc ≺ final c t (.stmt s) sc :=
  (final_iff low).mpr fun _ => by
    have one := b.1; have none := b.2; change level i sc < 2 * _ + _ ∨ level i sc = 2 * _ + _ ∧ _
    rcases rest with two | ⟨own, quiet⟩ | ⟨own | quiet, drop⟩ <;> first | omega | (have := none quiet; omega)
private theorem Pays.own (h : e ∈ s.exprs) : Pays c s sc e :=
  ⟨fun _ => Nat.le_trans ((weight_le.mp (Nat.le_refl _)).1 e h) (Nat.le_add_right _ _), own_depth h⟩
private theorem Pays.args (P : Pays c s sc (.call f as)) : most depth as ≤ peak depth s := by
  have := P.deep; simp only [exprPotential, most_depth] at *; omega
/-- **The `.callRet` of a call left there** (`Pays.left`, `Pays.output`): `declInitCalled` and `storageResult`. -/
theorem Pays.result (P : Pays c s sc (.call f as)) {res w a b rn sf} (rest : Rest t s sc (.callRet f as res w a b rn sf)) :
    final c t (.callRet f as res w a b rn sf) sc ≺ final c t (.stmt s) sc :=
  falls (fun p => Nat.le_trans (hoist_callRet_iff.mpr (Nat.le_of_eq ((scheme_call f).2.trans (scheme_call f).1.symm)))
    (P.charge p)) (.even (Nat.mul_le_mul_left 2 P.args)) rest
/-- **The site `x = f(…)` of `EntryStatementWrites.assign_fails`**: the hoist of the whole call drops outright at a source
name, and at a fresh name exactly if the base drops, since both charges and `level` tie there. -/
theorem assign_call {x : String} : final c t (.hoist (.call f as)) sc ≺ final c t (.stmt (.assign (.name x) (.call f as))) sc ↔
    (fresh x = true → t (.hoist (.call f as)) sc < t (.stmt (.assign (.name x) (.call f as))) sc) := by
  have low p : value (headed c p) (.hoist (.call f as)) sc ≤ value (headed c p) (.stmt (.assign (.name x) (.call f as))) sc :=
    (Pays.own (.tail _ (.head _))).charge p
  have tie p : value (headed c p) (.stmt (.assign (.name x) (.call f as))) sc ≤ value (headed c p) (.hoist (.call f as)) sc :=
    Fits.value ⟨rfl, weight_le.mpr ⟨fun a ha => (List.mem_cons.mp ha).elim
      (fun eq => eq ▸ Nat.le_trans (Nat.le_of_eq (scheme_light _ _ p).atom) (Nat.zero_le _))
      fun ha => List.mem_singleton.mp ha ▸ Nat.le_refl _, Nat.zero_le _, nofun⟩⟩
  have one : mark (.assign (.name x) (.call f as)) = if fresh x = true then 0 else 1 := mark_nil rfl
  have deep : peak depth (.assign (.name x) (.call f as)) = depth (.call f as) := by weigh
  rw [final_iff low]; simp only [fun p => Nat.le_antisymm (low p) (tie p), level, one, deep, implies_true, true_implies]
  split <;> simp_all <;> omega
/-- `#sliceBase x = e;` -/
abbrev slice (x : String) (e : RawExpr) : RawStmt := .declMemory (.named "#sliceBase") x (some e)
/-- `r` is an initializer that the slice base `x = e` declares: `v`, the hoisted `e`, after the passes. -/
def Opened (C : Contract) (R : RawExpr → RawExpr → Prop) (x : String) (e : RawExpr) (sc : ElabScope) (r : RawExpr) : Prop :=
  ∃ (Γ : ECtx) (v : RawExpr) (E : Ty) (path : MPath C Γ.toNCtx.ctx (.ref (.array E))), R e v ∧
    synth C Γ.toNCtx v = .ok (.mpath (.ref (.array E)) path) ∧
      Prepared C sc Γ (.declMemory (.array (rawTyW (exprShape C Γ v) E "[]")) x (some v))
        (.declMemory (.array (rawTyW (exprShape C Γ v) E "[]")) x (some r))
/-- **What a slice base asks for**: the requests that the fields of `SliceBaseComparisons` compare, with their guards. -/
inductive Asks (C : Contract) (R : RawExpr → RawExpr → Prop) (x : String) (e : RawExpr) (sc : ElabScope) : Call → Prop
  | base {q} : Requests C R e q → Asks C R x e sc q
  | hoist {q r a} : Opened C R x e sc r → initializerHoist sc r = some a → Requests C R a q → Asks C R x e sc q
  | argument {q f args a} : Opened C R x e sc (.call f args) → keepsCall sc f = true → a ∈ args → Requests C R a q →
      Asks C R x e sc q
  | lateCopy {f args} (T : RawTy) (y z : String) : Opened C R x e sc (.call f args) → keepsCall sc f = true →
      C.evalOrder.binaryLeftToRight = true → (f = "constructor" ∨ sc.funs.any (·.1 == f) = true) →
      Asks C R x e sc (.stmt (.declMemory T y (some (.name z))))
  | called {q r f as} : Opened C R x e sc r → Left R r (.call f as) → (∀ P : Call → Prop, CallBelow C sc f as P → P q) →
      Asks C R x e sc q
private theorem requests_slice {y : String} {a : RawExpr} : ¬ Requests C R e (.stmt (slice y a)) := by
  generalize same : Call.stmt (slice y a) = i; intro h
  induction h with
  | call | named => cases same | operand _ _ ih => exact ih same
  | generated g => cases same; cases g <;> simp_all [powerBlock]
/-- **No slice base is asked for, itself included, unless an opened initializer leaves a call.** There the landed fields
compare captures of every type, also of type `#sliceBase`; one that is the statement itself has no strict drop. -/
theorem asks_slice {x y : String} {a : RawExpr} (h : Asks C R x e sc (.stmt (slice y a))) :
    ∃ r f as, Opened C R x e sc r ∧ Left R r (.call f as) := by
  cases h with
  | base h | hoist _ _ h | argument _ _ _ h => exact absurd h requests_slice
  | lateCopy _ _ _ o => exact ⟨_, _, [], o, .inr (.inr ⟨_, _, [], rfl, rfl, nofun, Nat.zero_le _⟩)⟩
  | called o l => exact ⟨_, _, _, o, l⟩
/-- **The premise of `sliceBase` can be met** where no opened initializer leaves a call. -/
theorem sliceBase_met (none : ∀ x e sc r f as, Opened C R x e sc r → ¬ Left R r (.call f as)) :
    ∃ t : Call → ElabScope → Nat, ∀ x e sc i, Asks C R x e sc i → t i sc < t (.stmt (slice x e)) sc := by
  refine ⟨fun | .stmt (.declMemory (.named "#sliceBase") _ (some _)), _ => 1 | _, _ => 0, fun x e sc i h => ?_⟩
  dsimp only; split <;> first
    | exact Nat.one_pos | (obtain ⟨_, _, _, o, l⟩ := asks_slice h; exact absurd l (none _ _ _ _ _ _ o))
section Sites
variable (H : Suits R c) include H
theorem Pays.passed {Γ : ECtx} {s' : RawStmt} (prep : Prepared C sc Γ s s' ∨ Passed C sc Γ s s') (he : e ∈ s'.exprs) :
    Pays c s sc e := ⟨fun _ => EntryStatementWrites.prepared_low H prep he, prepared_depth prep he⟩
/-- **All that binding such a call requests**: `assignCalled` and, by weakening, `memoryCalled`. -/
theorem Pays.called (P : Pays c s sc (.call f as)) (cover : Covers c sc f) (rest : CallBelow C sc f as (Rest t s sc)) :
    CallBelow C sc f as fun i => final c t i sc ≺ final c t (.stmt s) sc := by
  have A (p) := EntryStatementWrites.called_low (C := C) (p := p) H cover (P.charge p)
  have B := called_bound (C := C) (sc := sc) (f := f) (as := as)
  exact ⟨fun res w => P.result (rest.result res w),
    fun _ _ k T y _ _ he hs => falls (fun p => (A p).capture _ _ k T y _ _ he hs)
      ((B.capture _ _ k T y _ _ he hs).mono P.args) (rest.capture _ _ k T y _ _ he hs),
    fun _ _ k _ dst _ ys _ ht len n known hf => falls (fun p => (A p).tree _ _ k _ dst _ ys _ ht len n known hf)
      ((B.tree _ _ k _ dst _ ys _ ht len n known hf).mono P.args) (rest.tree _ _ k _ dst _ ys _ ht len n known hf)⟩
/-- **`pushOpAssign` and `pushIncDec`** after the passes (`Pays.passed`), **with no premise on the base**, but for `**`. -/
theorem pushes {op : BinOp} {b r : RawExpr} {u : RawStmt} (h : Pushes op b r u) (power : op ≠ .pow)
    (own : (∃ op b r, s = .pushOpAssign op b r) ∨ ∃ op b, s = .pushIncDec op b) (B : Pays c s sc b) (Q : Pays c s sc r) :
    final c t (.stmt u) sc ≺ final c t (.stmt s) sc := by
  have three : mark s = 3 := by rcases own with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact mark_nil rfl
  refine (final_iff fun p => EntryStatementWrites.pushes_low H h power (B.charge p) (Q.charge p)).mpr fun _ => .inl ?_
  have hb := B.deep; have hr := Q.deep; clear B Q own
  have arg {v : RawExpr} (h : StmtDecreases.Operand r v) : depth v ≤ peak depth s := by
    rcases h with ⟨a, m, rfl⟩ | ⟨y, rfl⟩ <;> weigh
  have : peak depth u ≤ peak depth s ∧ mark u ≤ 2 := by
    cases h with
    | capture q n y =>
      have low : bonus (.decl (.named (tyName q n)) y (some r)) ≤ 1 := by simp only [bonus, declared]; (repeat' split) <;> omega
      exact ⟨by simp only [peak, RawStmt.exprs, Option.toList, most]; omega, mark_low rfl (Nat.le_succ_of_le low)⟩
    | push v =>
      refine ⟨?_, mark_low rfl (Nat.le_refl _)⟩; cases v <;> (try have := arg ‹_›) <;> simp only [depth, peak, RawStmt.exprs, most, exprPotential] at * <;> omega
  simp only [level]; omega
variable (keep : ∀ e a, R e a → depth a ≤ depth e) include keep
theorem Pays.output (P : Pays c s sc e) {a : RawExpr} (h : R e a) : Pays c s sc a :=
  ⟨fun p => Nat.le_trans (H.keep p sc _ _ h) (P.charge p), Nat.le_trans (keep _ _ h) P.deep⟩
theorem Pays.left (P : Pays c s sc e) (h : Left R e (.call f as)) : Pays c s sc (.call f as) :=
  ⟨fun p => Nat.le_trans (EntryStatementWrites.left_low H h) (P.charge p), by
    have := left_depth keep h; have := P.deep; simp only [exprPotential, most_depth] at *; omega⟩
/-- **Every request of an expression that the passes leave** (`Pays.passed`): `declInitLow`, `assignLow`, `storageWhole`,
`storageArgument`, `storageLateCopy` and `memoryLow` of `StatementClosed.Own`. -/
theorem Pays.reached (P : Pays c s sc e) (h : Reaches C R e i) (rest : Rest t s sc i) :
    final c t i sc ≺ final c t (.stmt s) sc :=
  falls (fun p => Nat.le_trans (EntryStatementWrites.reaches_low H h) (P.charge p)) ((reaches_bound keep h).mono P.deep) rest
/-- **`opAssignOther`, with no premise on the base**: both operands and the rewritten assignment. -/
theorem opAssignOther : StatementOpAssignGeneralOrder.SiteComparisons C R (final c t) := by
  have two (op l r) : 2 ≤ mark (.opAssign op l r) := by rw [mark_nil rfl]; exact Nat.le_refl _
  refine ⟨fun _ _ _ _ _ _ _ _ prep _ h => (Pays.passed H (.inl prep) (.head _)).reached H keep (.inl h) (.inl (two ..)),
    fun _ _ _ _ _ _ _ _ prep _ h => (Pays.passed H (.inl prep) (.tail _ (.head _))).reached H keep (.inl h) (.inl (two ..)),
    fun op l r sc Γ l' r' _ rewrites prep l₂ r₂ Γ' e hl hr run _ => ?_⟩
  have L := Pays.passed H (.inl prep) (.head _); have Q := Pays.passed H (.inl prep) (.tail _ (.head _))
  refine (final_iff fun _ => EntryStatementWrites.rewritten_low H rewrites hl hr run (L.charge _) (Q.charge _)).mpr fun _ => .inl ?_
  have := L.deep; have := Q.deep; have := keep _ _ hl; have := output_depth keep hr; have node := narrowNode _ _ _ _ run
  have := assign_le l₂ e; have := two op l r
  simp only [level, mark_nil (t := .assign l₂ e) rfl, show peak depth (.assign l₂ e) = max (depth l₂) (max (depth e) 0) from rfl]
  simp only [depth, exprPotential] at *; omega
/-- **`sliceBase`**: `Covers` at the calls that opened initializers leave, and a drop of the base at what the statement `Asks`
for and is not `Quiet`. -/
theorem sliceBase (cover : ∀ x e sc r f as, Opened C R x e sc r → Left R r (.call f as) → Covers c sc f)
    (rest : ∀ x e sc i, Asks C R x e sc i → ¬ Quiet i → t i sc < t (.stmt (slice x e)) sc) : SliceBaseComparisons C R (final c t) := by
  have left {x e sc i} (h : Asks C R x e sc i) : Rest t (slice x e) sc i := by
    have own : 0 < mark (slice x e) := by rw [mark_nil rfl]; exact Nat.one_pos
    exact .inr ((Classical.em (Quiet i)).elim (fun q => .inl ⟨own, q⟩) fun q => .inr ⟨.inl own, rest x e sc i h q⟩)
  have base x e sc : Pays c (slice x e) sc e := .own (.head _)
  refine ⟨fun x e sc i h => (base x e sc).reached H keep (.inl h) (left (.base h)), fun x e sc Γ v hv E path hs r prep => ?_⟩
  have o : Opened C R x e sc r := ⟨Γ, v, E, path, hv, hs, prep⟩
  have V := (base x e sc).output H keep hv; have N : Pays c _ sc r := .passed H (.inl prep) (List.mem_singleton.mpr rfl)
  have P : Pays c (slice x e) sc r := ⟨fun p => Nat.le_trans (N.charge p)
    (Fits.value ⟨rfl, weight_le.mpr ⟨fun a ha => List.mem_singleton.mp ha ▸ V.charge p, Nat.zero_le _, nofun⟩⟩), by
    have := N.deep; have := V.deep; simp only [depth, peak, RawStmt.exprs, Option.toList, most] at *; omega⟩
  refine ⟨fun a ha i h => P.reached (C := C) H keep (.inl ?_) (left (.hoist o ha h)),
    fun f as eq k a ha i h => P.reached (C := C) H keep (.inr ⟨f, as, eq, .inl ⟨a, ha, h⟩⟩) (left (.argument (eq ▸ o) k ha h)),
    fun f as eq k order known T y z => P.reached (C := C) H keep (.inr ⟨f, as, eq, .inr ⟨T, y, z, rfl⟩⟩)
      (left (.lateCopy T y z (eq ▸ o) k order known)), fun f as h => ?_⟩
  · cases r <;> simp only [initializerHoist] at ha
    case newArr => cases ha; exact .operand (by simp [HoistCallTailDecreases.operands]) h
    case call => split at ha <;> cases ha; exact h
    all_goals cases ha; exact h
  · have A := (P.left H keep h).called (C := C) (t := t) H (cover _ _ _ _ _ _ o h)
      ⟨fun res w => left (.called o h fun _ B => B.result res w),
        fun _ _ k T y _ _ he hs => left (.called o h fun _ B => B.capture _ _ k T y _ _ he hs), fun _ _ k _ dst _ ys _ ht len n
          known hf => left (.called o h fun _ B => B.tree _ _ k _ dst _ ys _ ht len n known hf)⟩
    exact ⟨fun res w _ => A.result res w, fun _ _ k T y _ _ he hs _ => A.capture _ _ k T y _ _ he hs,
      fun _ _ k _ dst _ ys _ ht len n known hf _ => A.tree _ _ k _ dst _ ys _ ht len n known hf⟩
end Sites
/-- **`EntryStatementPush.Last` holds at `level`** at every `b.push(…);` and `b.pop(…);`, so at `x.push(f());` and
`x.pop(f());` too, where `trailing C` does not drop (`EntryStatementPush.trailing_stuck`). -/
theorem push_last (keep : ∀ e a, R e a → depth a ≤ depth e) {V W : Call → ElabScope → Nat} {m : String} {b : RawExpr} :
    EntryStatementPush.Last C R V W level m b as sc := by
  intro i ask _ _; suffices h : Bound (peak depth (EntryStatementPush.own m b as)) i sc by
    have := h.1; have two : mark (EntryStatementPush.own m b as) = 2 := mark_nil rfl; simp only [level] at *; omega
  have deep {Γ r args' a} (prep : Prepared C sc Γ (EntryStatementPush.own m b as) (EntryStatementPush.own m r args'))
      (ha : a ∈ r :: args') : depth a ≤ peak depth (EntryStatementPush.own m b as) := (List.mem_cons.mp ha).elim
    (fun eq => Nat.le_trans (by subst eq; simp only [depth, exprPotential]; omega) (prepared_depth (.inl prep) (.head _)))
    fun ha => prepared_depth (.inl prep) (.tail _ ha)
  have inner {g : String} {as : List RawExpr} : most depth as ≤ depth (.call g as) := by simp only [exprPotential, most_depth]; omega
  have getter {g : String} {as : List RawExpr} {n : Nat} (h : most depth as ≤ n) :
      Bound n (ReceiverPushDecreases.getterCall g as) sc := .even (Nat.mul_le_mul_left 2 h)
  cases ask with
  | copy | late => exact (decls _ _ (Nat.zero_le _)).2.1
  | getterArgument p he q =>
    exact (requests_bound keep q).mono (Nat.le_trans (Nat.le_trans (arg_depth he) inner) (deep p (.head _)))
  | ordinary p _ he q => exact (requests_bound keep q).mono (deep p he)
  | getter p _ _ out _ => exact getter (Nat.le_trans (prepared_args keep out) (Nat.le_trans inner (deep p (.head _))))
  | hoistedGetter p _ _ to => exact getter (Nat.le_trans inner (Nat.le_trans (keep _ _ to) (deep p (.head _))))
  | argument p _ q => exact (requests_bound keep q).mono (deep p (.tail _ (.head _)))
  | hoistedArgument p _ _ _ low q =>
    exact (requests_bound keep q).mono (Nat.le_trans (keep _ _ low) (deep p (.tail _ (.head _))))
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesLast.sliceBase_met' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliceBase_met
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesLast.keeps_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms keeps_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesLast.capture_fresh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms capture_fresh
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesLast.written_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms written_quiet
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesLast.assign_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assign_call
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesLast.pushes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushes
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesLast.opAssignOther' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms opAssignOther
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesLast.sliceBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliceBase
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryWritesLast.push_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms push_last
end Solidity.ElabKnotLaws.RankClosed.EntryWritesLast
